import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 61026184060967) (lf 9150341752166807830558) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 91268592222216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976939) (lf 882798992701292586) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 16107044931) (lf 11476787339) (lf 11476787339)) (node (lf 7852204053) (lf 918839882200645678) (lf 7852204053) (lf 7852204053)) (node (lf 1745107) (lf 1098971775351734284) (lf 1745107) (lf 1745107)) (node (lf 1085498367650955440) (lf 7674701319752812838968) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 34636696838159) (lf 1008922877850550356) (lf 34636696838159) (lf 34636696838159)) (node (lf 137451705614506) (lf 9371864833728054919240) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827037) (lf 7674692289463813898254) (lf 1827037) (lf 1827037)) (lf 8523849851)) (node (node (lf 101716705222823) (lf 16107044910) (lf 101716705222823) (lf 101716705222823)) (node (lf 7822338331541218279556) (lf 116008409726996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 792723701618835492) (lf 7047258181) (lf 7047258181)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 7379562407478526738462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 101164197019656) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 8560118009296671146032) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86871016292486) (lf 1144021519011135528) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091735) (lf 113258019799086) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 846777889042399244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867123) (lf 9002866895261339729980) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 417827) (lf 1144050657881211000) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 9371954909019137376334) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 1071934784022609934) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902529118)) (node (node (lf 8560118009301034123400) (lf 113262583201856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 950367285460631602) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 9002857874867945439268) (lf 7047274567) (lf 7047274567)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 7583703081) (lf 954849990743326750) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 134149546344456) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 114361021104176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457404407816) (lf 139648916504622) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1515577) (lf 900819989354315830) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 114356457701388) (lf 2023635) (lf 2023635)) (node (lf 8121147495) (lf 8560226103384309628990) (lf 8121147495) (lf 8121147495))) (node (node (lf 88858040197222780681601030) (lf 139648580960286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356260913) (lf 950340894362599432) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 792714905525813268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 59926672416811) (lf 116561923440716) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 950373883335802942) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 96768163708966) (lf 66528037642341) (lf 66528037642341)) (lf 3359055))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 8855446054063609479208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 90167201529868) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 103366038880306) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 1144019866924638272) (lf 3691241495) (lf 3691241495)) (node (lf 136351858475176) (lf 8855365002464456196160) (lf 136351858475176) (lf 136351858475176)) (node (lf 14564368585) (lf 7010528438015769264142) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164280) (lf 127557308317776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061863) (lf 109962706092076) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 116011630624780) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 107762072190996) (lf 1876163) (lf 1876163)) (lf 3293467)) (node (node (lf 59927477723149) (lf 139652204838996) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 74774038544392) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 6936768498711723900970) (lf 128108608430249) (lf 128108608430249)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 864777994169073694) (lf 34637770743847) (lf 34637770743847)) (node (lf 120960038027460) (lf 6936768480020026228744) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943819) (lf 127554758180906) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 1335420) (lf 5167489035) (lf 5167489035)) (node (lf 7852040213) (lf 1116998268757737518) (lf 7852040213) (lf 7852040213)) (node (lf 1744981) (lf 846773490995822604) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 8560226100085774745656) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 1144030864524427348) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723839311917) (lf 1144024264971616328) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827019) (lf 8781505941087655018510) (lf 1827019) (lf 1827019)) (lf 17114816747)) (node (node (lf 101716705222821) (lf 105565330604086) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 14161313828) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8781451909986754379812) (lf 7315693605) (lf 7315693605)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 864777998195752990) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405532717199) (lf 103363220307976) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 7674692308155511570480) (lf 1957999) (lf 1957999))) (node (node (lf 113260302033030) (lf 1144021519279570988) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015642841255) (lf 1080987063388209198) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 12348489740) (lf 729111) (lf 729111)) (node (lf 8389566549) (lf 936852083834486844) (lf 8389566549) (lf 8389566549))) (node (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 9150666041026793046100) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 6493992585651732906004) (lf 14832804045) (lf 14832804045)) (lf 115457101795695841518534718)) (node (node (lf 58827026571307) (lf 136352327729216) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874249) (lf 950362887816708152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 107763145932836) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 1116979577328959518) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965263) (lf 78072573444108) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 11812044848) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 954870335600754742) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 9371900852629469298742) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 15570108428) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 1098982770468552766) (lf 17114800375) (lf 17114800375))) (node (node (lf 100616656707719) (lf 105564391079976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 950362884595482632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 6936777493816350752788) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211529)) (node (node (lf 33538124898317) (lf 13691224140) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 127557509677160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 7674692302657953431590) (lf 66527500509225) (lf 66527500509225)) (lf 3490127))) (node (node (node (lf 110512261111941) (lf 13691543628) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852204083) (lf 927836086473179180) (lf 7852204083) (lf 7852204083)) (node (lf 132506252353743) (lf 792724797103849484) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 114361155321906) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 954873085252239432) (lf 12282224791) (lf 12282224791)) (node (lf 12819341483) (lf 954868682440998976) (lf 12819341483) (lf 12819341483)) (node (lf 16711885001) (lf 7010555459613533536270) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 134154378182736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999399) (lf 123156845821996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1728524) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1098959680724369428) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 846773498580123812) (lf 139653010145376) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551710733) (lf 6493893499862860808200) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899593) (lf 792727000153718826) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 1116979577059917854) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 792708308456046600) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1126030764498567338) (lf 134151828045866) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 89620801241118) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 109959484866606) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1044931877552914444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1044936275868319800) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552427150) (lf 123158389555296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548461) (lf 8855446073854818779212) (lf 1548461) (lf 1548461)) (node (lf 2056395) (lf 107761669537806) (lf 2056395) (lf 2056395)) (lf 68727329366077)) (node (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 14161330214) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 7010591500505180471332) (lf 15638241477) (lf 15638241477)) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 9150485867354883948574) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 104462731952136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 855780693471903792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435940877) (lf 109964249595950) (lf 5435940877) (lf 5435940877)) (node (lf 105015642742935) (lf 1117024657037197358) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 1098981670956531724) (lf 974871) (lf 974871)) (node (lf 136355885498596) (lf 127555966140476) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 125905692598437) (lf 109961766567966) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117047) (lf 1080987064193646688) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 9002749779680795328532) (lf 778319) (lf 778319)) (lf 140204310388927)) (node (node (lf 11611234443) (lf 113263120072776) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 950363987596787772) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 11006738468) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 131953275011240) (lf 927833887449923624) (lf 131953275011240) (lf 131953275011240)) (node (lf 62128917192781) (lf 792714901499052044) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374734) (lf 828760195219259442) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 945853788350218387) (lf 900827140743299136) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639529) (lf 7527172407557188288576) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 16375513100) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 114362363281476) (lf 16577880247) (lf 16577880247))) (node (node (lf 1035927981128999074) (lf 116559507521576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953575613) (lf 116008409006092) (lf 12953575613) (lf 12953575613)) (node (lf 1013431976714764496) (lf 6936804515414115024916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195149)) (node (node (lf 26941055082509) (lf 131955220676686) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 1728620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 107763280150566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424597))) (node (node (node (lf 900812293645844612) (lf 14227767331) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3422855189) (lf 8855392013067104190508) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353737) (lf 792726996127137804) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 11946262578) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080595979) (lf 1144024269602144328) (lf 2080595979) (lf 2080595979)) (node (lf 12819259563) (lf 9150666030031676768320) (lf 12819259563) (lf 12819259563)) (node (lf 761883) (lf 96766553096206) (lf 761883) (lf 761883)) (node (lf 136905641107641) (lf 134155988795496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999397) (lf 139649520484396) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 950362884998135822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 103365704237220) (lf 16644014200) (lf 103365704237220) (lf 103365704237220)) (node (lf 59928551661581) (lf 78074452492296) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 97867943788586) (lf 132506789159081) (lf 132506789159081)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 7379517371482252951582) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 8560090965708674318344) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 801737497943359536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301985295) (lf 1080971123556745246) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 112158508154926) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 11811553292) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 12348915768) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033958558) (lf 131954482577520) (lf 15033958558) (lf 15033958558)) (node (lf 35738356211743) (lf 8855392031758801862734) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 9002947934765865107470) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 128104984289417) (lf 12214829110) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503777927) (lf 950373882396278832) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 101166076067876) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 918821193724297246) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 127552476479496) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834702) (lf 882802291236175920) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3288440841) (lf 131954482479150) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 936856480001851404) (lf 1777863) (lf 1777863)) (node (lf 136355885383892) (lf 134153036005436) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1026913085091496068) (lf 123155906297886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551833759) (lf 1117024657305698416) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 93468420816916) (lf 1827023) (lf 1827023)) (lf 1148553160883421374)) (node (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 12617146428) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 765703203366191142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 8265006128515753967656) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 792723697592205324) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 7674692309255023198258) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558232961156) (lf 1080971125838446656) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184553) (lf 8855355995265201438784) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 7674584203072756809742) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363702) (lf 13154222148) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557171377) (lf 116010825220108) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 9002857866071852417044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 765686706262343688) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 11140956198) (lf 132506789404873) (lf 132506789404873)) (lf 3424599))) (node (node (node (lf 1006739467) (lf 15033172035) (lf 1006739467) (lf 1006739467)) (node (lf 4094107669) (lf 1008906378532012078) (lf 4094107669) (lf 4094107669)) (node (lf 1080987069898670280) (lf 855777391849848844) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 846777892263657528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1810621) (lf 1117004870861127756) (lf 1810621) (lf 1810621)) (node (lf 104466222563498) (lf 1144019866925105216) (lf 104466222563498) (lf 104466222563498)) (node (lf 1007691) (lf 6936804512115580141582) (lf 1007691) (lf 1007691)) (lf 9187586568371679461560)) (node (node (lf 97318121824421) (lf 13690830894) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 950350790772703252) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 765702103854563364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 26941189349391) (lf 7379454321087469649950) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 6936714436824497684488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 101166478721066) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3195245) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 774706000413687838) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280989769924) (lf 6494019600652427411464) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315742763) (lf 107763548586026) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 4093943829) (lf 927847081589604398) (lf 4093943829) (lf 4093943829)) (node (lf 1728707) (lf 11408850956) (lf 1728707) (lf 1728707)) (node (lf 132507124760752) (lf 9002866893062316474424) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10551960965571011592206) (lf 1080980471888609364) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 8855365006862502707272) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9002857862773317533710) (lf 1810643) (lf 1810643)) (lf 8389615731)) (node (node (lf 97318121824393) (lf 16643981358) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 14161182740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 96768029491236) (lf 7047258149) (lf 7047258149)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 7600923336363444011038) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 7674692286165279014920) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 828759095707631664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 918841537910636588) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505339063) (lf 1008922871206674478) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 936849882931986444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 104466221613116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 139648916504700) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 1080977168588996686) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 9530343438) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902398014)) (node (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 1044951123972915250) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 103365099356196) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 882795696851320965) (lf 3408255) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7583834161) (lf 9150593953745941037086) (lf 7583834161) (lf 7583834161)) (node (lf 5436465225) (lf 792711602964119564) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 1044931877821808688) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023082331226124) (lf 139651063988270) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543159) (lf 8265060179407863906358) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 1071971067906097164) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 9002947961154144174142) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811120685952419553314) (lf 94569274638376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 9002803822876323872788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 33538124898341) (lf 123158993305676) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668971721) (lf 116011630952516) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 801732000385220646) (lf 66528037642313) (lf 66528037642313)) (lf 3408207))) (node (node (node (lf 4899282953) (lf 13423108168) (lf 4899282953) (lf 4899282953)) (node (lf 4094107699) (lf 1008898683830009896) (lf 4094107699) (lf 4094107699)) (node (lf 132505178595533) (lf 1071946878649925644) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 855781792983531570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120780456) (lf 927847084676726848) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 93468018163726) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466033208) (lf 1098992666073202768) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 127557509644300) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 114359142055956) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 97318390292645) (lf 131956428636256) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 1071931485486940168) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 7010555475006696325162) (lf 136905372803301) (lf 136905372803301)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 900806791724908574) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960239378628) (lf 7231916385199915925512) (lf 120960239378628) (lf 120960239378628)) (node (lf 16040943787) (lf 1098971775352274986) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489029) (lf 1597564) (lf 5167489029) (lf 5167489029)) (node (lf 11363716799950965997588) (lf 1144019866924613678) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 64327672045637) (lf 855780690384781324) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 936849884811231288) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546511) (lf 1144030866671910996) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 8265069198701746569292) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 9002866869972572291086) (lf 2056415) (lf 2056415)) (lf 2089211)) (node (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 14966620196) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 9002812838871671652388) (lf 7852564549) (lf 7852564549)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622121) (lf 9371810767442782191646) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 7231979435594699227144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 846773494217146416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927828394254614662) (lf 107214597963822) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841239) (lf 1117015860944044078) (lf 105015642841239) (lf 105015642841239)) (node (lf 778263) (lf 936852081955274764) (lf 778263) (lf 778263)) (node (lf 136905641320661) (lf 8781587031169715273788) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1351717) (lf 10603577374) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 1080980467123880020) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 6567779561946705330196) (lf 1810645) (lf 1810645)) (lf 140204578889967)) (node (node (lf 10994736874783114616866) (lf 12885917760) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 99135754527527676485877828) (lf 950367285863284792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 936838889694953508) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 9372062969021915398174) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 1071934784021839884) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 130853695766576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 100066497888310) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 9150593966940080570422) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 134148204101644) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 12751568958) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005875314855) (lf 109962437656616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702576) (lf 116007604420616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305049) (lf 801722104780570644) (lf 15101305049) (lf 15101305049)) (lf 3293449)) (node (node (lf 59927477723179) (lf 139651667968076) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 15570985064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820872) (lf 8781496947082539794470) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3539279))) (node (node (node (lf 92368171745412) (lf 13690830915) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094058533) (lf 7527172396562072010796) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556937) (lf 846767993437601804) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 1044932977333436466) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 1008916280780783688) (lf 12282159239) (lf 12282159239)) (node (lf 16845889725) (lf 8855446067257749012544) (lf 16845889725) (lf 16845889725)) (node (lf 1117015867454554312) (lf 7674638246268285353998) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775554745) (lf 1099005860212736104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241161) (lf 131952938975276) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1826828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 9932996628) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 846773498580123812) (lf 136355548954736) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928820162629) (lf 7674485120582419595272) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 9002803834970951778346) (lf 136904835899561) (lf 136904835899561)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 86869740470302) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 96766150443016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 6789203556619568693296) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080497671) (lf 107212987285534) (lf 2080497671) (lf 2080497671)) (node (lf 34638307680295) (lf 1144024264971190318) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 96764271394828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 127555697705016) (lf 16846332147) (lf 16846332147))) (node (node (lf 1581215) (lf 1144037463741677664) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 1008918475039309900) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967398977738) (lf 8560226076996030562318) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 14020088513050675347548)) (node (node (lf 128104447385737) (lf 123157516910646) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 14161362986) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 828752498637864996) (lf 15638241445) (lf 15638241445)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 9371846796239801221150) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 107761266884616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 104465416306736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288457225) (lf 112163272884270) (lf 3288457225) (lf 3288457225)) (node (lf 135802505322663) (lf 131949717749806) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 12616957964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136355885498580) (lf 12617351228) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 774711505958748292) (lf 112160789856286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819292319) (lf 1117015861212676192) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 90169885884436) (lf 1040479) (lf 1040479)) (lf 1148555360443678942)) (node (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 950373883201585212) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 130852890460196) (lf 16040911015) (lf 16040911015)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 13087637548) (lf 13355786375) (lf 13355786375)) (node (lf 131954281685164) (lf 1008898681950552104) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223437) (lf 81371108376588) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788341966) (lf 8781478939281100046386) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 9371846814931498893376) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288981) (lf 6493920524759159963662) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 1044942872938086468) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035920284480454790) (lf 123156577386536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691389105) (lf 116009482878988) (lf 106115691389105) (lf 106115691389105)) (node (lf 843877) (lf 828743702544842772) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 59926672416805) (lf 136353267253326) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1826924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 114360350015526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473749))) (node (node (node (lf 109962438189190) (lf 14227767363) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852154917) (lf 8855446056262632734764) (lf 7852154917) (lf 7852154917)) (node (lf 1008921229322191048) (lf 801734195516096524) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312604388730732592) (lf 130853829984306) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1270031589404983306) (lf 954875284275494988) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16845889715) (lf 1080969472007602240) (lf 16845889715) (lf 16845889715)) (node (lf 680011) (lf 7231925395697705566222) (lf 680011) (lf 680011)) (node (lf 1121531563521933528) (lf 15972810860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 12214255662) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 9530138638) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 6494019616045590200356) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 103365905588388) (lf 139654620758136) (lf 103365905588388) (lf 103365905588388)) (node (lf 100344827939109294114947140) (lf 666607518889443336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 6936804527508742930474) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 9150404802561591132190) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967755) (lf 801715507710803976) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792429645) (lf 97868346441776) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863667727) (lf 89620801880094) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 954876376337989678) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 846774590507466764) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 130854232637496) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 1144046257687216240) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 9371900865823608832078) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389402717) (lf 114358739402766) (lf 8389402717) (lf 8389402717)) (lf 114852565098911132447113276)) (node (node (lf 128105521160329) (lf 139650191573046) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 1098994319367241776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099005867796758692) (lf 7674692301558441803812) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 9150512888952648220702) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 1098953083654602760) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 107763951239216) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435924489) (lf 136347495284771) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 107759387836428) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 7674728344649111994430) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284114751620) (lf 131951999451166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019871287656606) (lf 1144046255204171888) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 6567833605142233874452) (lf 2089183) (lf 2089183)) (lf 9408965512754617893054)) (node (node (lf 26941055131685) (lf 13422788680) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 14161510460) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 93469628776486) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 8855301938875533361192) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 828752495148040204) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 846774593728774194) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 9150503900445091135552) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967257) (lf 90169483231246) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 130855037943876) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 11543101484) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559217) (lf 116011093688332) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 103364025614356) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 33538124849165) (lf 131955623329876) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 792708304429219848) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 130853024677926) (lf 132506789404841) (lf 132506789404841)) (lf 3473751))) (node (node (node (lf 1812045835) (lf 15033983072) (lf 1812045835) (lf 1812045835)) (node (lf 7852236857) (lf 100063880069166) (lf 7852236857) (lf 7852236857)) (node (lf 1080987069898653896) (lf 882798990016725004) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789224625) (lf 8781496956978144444472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14765490324) (lf 112161125793868) (lf 14765490324) (lf 14765490324)) (node (lf 137451705696434) (lf 7600977402648716738632) (lf 137451705696434) (lf 137451705696434)) (node (lf 614427) (lf 7674674275065304383502) (lf 614427) (lf 614427)) (lf 1121531562716496056)) (node (node (lf 101716168335525) (lf 13825065006) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 950356288330924052) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 93469494558756) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 61026184060971) (lf 7600815249972386922526) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114897932) (lf 8560027915313891016712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 846770195682263082) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228009))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123601455) (lf 9371720695450234617886) (lf 61027123601455) (lf 61027123601455)) (node (lf 114362968260804) (lf 765686710691774472) (lf 114362968260804) (lf 114362968260804)) (node (lf 7449960491) (lf 114360618450986) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (node (lf 7852236837) (lf 1008911876090232878) (lf 7852236837) (lf 7852236837)) (node (lf 1990867) (lf 801737494051029004) (lf 1990867) (lf 1990867)) (node (lf 1085498367650955440) (lf 104465953177656) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10551960982613777399830) (lf 1117009268907638868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 8855446071655795523656) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 103363622961166) (lf 1810635) (lf 1810635)) (lf 8389615723)) (node (node (lf 128104984289447) (lf 1015854) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 950360687451242532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 6789203550022498926628) (lf 7852630117) (lf 7852630117)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 8855301933377975222302) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532717255) (lf 8560136001704948105224) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630434348) (lf 8781478938181588418608) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 113259295359110) (lf 1080971124496269356) (lf 113259295359110) (lf 113259295359110)) (node (lf 101717107859607) (lf 1080980466318344238) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 101162317971468) (lf 729159) (lf 729159)) (node (lf 8389599349) (lf 7674728343549600366652) (lf 8389599349) (lf 8389599349))) (node (node (lf 1368227) (lf 139651063988348) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 1144027563506499662) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 130851414065166) (lf 15101305037) (lf 15101305037)) (lf 14093884496544365527102)) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 116010422992946) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7674701308757696561188) (lf 7449927719) (lf 7449927719)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 91882494649641645491191848) (lf 9150666011339979096094) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 846754799297871884) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 127555160834096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023082331226120) (lf 900827140072210486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 3825655849) (lf 918834387863830582) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 13959299084) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 114361960628286) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811084653856798556166) (lf 11274666024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 950357387037261832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 96766955749396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795)) (node (node (lf 24741897609229) (lf 131955086458956) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 14161576004) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 7674674288259443916838) (lf 66528037642281) (lf 66528037642281)) (lf 3440975))) (node (node (node (lf 9740205152082650513412) (lf 13423370312) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825623077) (lf 9371954888128416448552) (lf 3825623077) (lf 3825623077)) (node (lf 123709085573321) (lf 11006148620) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 882803390747803698) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 918844280247222307) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261800) (lf 9371873836529263165504) (lf 136352328261800) (lf 136352328261800)) (node (lf 15101272265) (lf 6567833601843698991118) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 13959528528) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727649128487) (lf 113261241024556) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 14160855052) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9003056024455457079316) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 1098953083653816328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 7231916403891613597738) (lf 132506789388489) (lf 132506789388489)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 918821190502826014) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 7674638242969750470664) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 11409391658) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167751181) (lf 17046986878) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 918844280247222318) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 882802288551657484) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 8781587028970692018232) (lf 7852679219) (lf 7852679219))) (node (node (lf 12819095703) (lf 1080987068958376032) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 8855365009061525962828) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 104463134605326) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912811079) (lf 950362886608748582) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 97867541135396) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 7527172388865490616350) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 7674701293364533772296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856929839) (lf 103365904662576) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1006739465) (lf 105564055535662) (lf 1006739465) (lf 1006739465)) (node (lf 135802505322675) (lf 123153624596526) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 103361341259788) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 9002947960054632546364) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274378863047984037892) (lf 100066161770526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 9372026969911710318676) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 6789140490831622602772) (lf 1810637) (lf 1810637)) (lf 140204578889919)) (node (node (lf 90068884478223274941366282) (lf 139650862661696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 1044951124375568440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 114360215797796) (lf 15638257831) (lf 15638257831)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 864783491727212584) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418185) (lf 9529573388) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 134152230699056) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 107214598537270) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 1008906380411404342) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 884748) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 130854635290686) (lf 16712130743) (lf 16712130743))) (node (node (lf 127005875298439) (lf 112161460944936) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047669808) (lf 14161084424) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305041) (lf 9002812830075578630164) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 59926403964941) (lf 116562057658446) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 15571083368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 103365233573926) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375445))) (node (node (node (lf 109960357789828) (lf 13691805772) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094058517) (lf 8265060173910305767468) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579145) (lf 91266713174028) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 127555295051826) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819742003734659206) (lf 1117002671837872200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685041835) (lf 1008911877969543232) (lf 12685041835) (lf 12685041835)) (node (lf 761931) (lf 792711606990929934) (lf 761931) (lf 761931)) (node (lf 136905641238745) (lf 15570141288) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128485) (lf 136350985551916) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 950349690858405902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 96768634470564) (lf 16107143280) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535388872717) (lf 639585921125171208) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 96768432144426) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 1144001175226794014) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 6789203534629336137736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 6936777509209513541680) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154370575) (lf 918841536971112478) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407757334) (lf 927853678659469358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 1071953475719790604) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1071957873766793272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843359) (lf 1117024662070427760) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 936826795067047950) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 101716705222793) (lf 131953610063926) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 950360688256548912) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 8781478931584518651940) (lf 16443547845) (lf 16443547845)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 3288703017) (lf 7600977379558972555294) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 114358336749576) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 7674728336952530599984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5435940873) (lf 116561319460910) (lf 5435940873) (lf 5435940873)) (node (lf 7010591510958326464662) (lf 1144050653250650158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 104460852903948) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 9003083068043453907004) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1026915284316102818) (lf 113260301500446) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325175) (lf 9372063005305799114848) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 6494019607249497178132) (lf 778271) (lf 778271)) (lf 1148555360443547838)) (node (node (lf 129204227498123) (lf 123158724870216) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035271) (lf 116011094081596) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 134151425392676) (lf 16577781927) (lf 16577781927)) (lf 3457353))) (node (node (node (lf 10134610055) (lf 1597486) (lf 10134610055) (lf 10134610055)) (node (lf 131954281685160) (lf 92367298609192) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965261) (lf 9932275724) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696983758) (lf 9002839868166017318962) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408787) (lf 954870336271843392) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 7600977398250670227520) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 7674512145478718750734) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 127556503011396) (lf 17114783927) (lf 17114783927))) (node (node (lf 1035927981061849222) (lf 136350717116456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575609) (lf 116009617113100) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 9002839851673342902292) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 33538393350157) (lf 13825441870) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 15973638254) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 127554489745446) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133))) (node (node (node (lf 109962438189188) (lf 15033172003) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852154901) (lf 9371954890327439704108) (lf 7852154901) (lf 7852154901)) (node (lf 1080978823360118984) (lf 828755793682972684) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 134152364916786) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1548437) (lf 1008918479804039244) (lf 1548437) (lf 1548437)) (node (lf 16845889707) (lf 1116998269026631744) (lf 16845889707) (lf 16845889707)) (node (lf 1007699) (lf 7674647253467540111374) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933496) (lf 16375513196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57728186064937) (lf 12885426222) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 14161133582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 6789167521225479897124) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 26941189349415) (lf 17046683772) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 6567779555349635563528) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 7674674290458467172394) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 91276186993368266130636814) (lf 819742001921966110) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300559) (lf 9002812823478508863496) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 6936804530807277813808) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 107212987924510) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669491) (lf 1008919572671741998) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 97863783038988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 1144046259834699888) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 8855446074954330406990) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 8781695092272004923406) (lf 6241820749) (lf 6241820749)) (lf 14020088509751603462204)) (node (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 14161412144) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 846766897147379748) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 4362477609) (lf 927828392979054622) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 9127690248) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 8560226095687728234544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219405) (lf 10939760686) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 13153894412) (lf 1777815) (lf 1777815)) (node (lf 8121147507) (lf 8560172060188781084734) (lf 8121147507) (lf 8121147507))) (node (node (lf 1368103) (lf 136350046027806) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 116007603634184) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 6789194534027151147028) (lf 1826975) (lf 1826975)) (lf 3195139)) (node (node (lf 33538393350187) (lf 139651399532616) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 12617244732) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 7010555472807673069606) (lf 66528037642343) (lf 66528037642343)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 133602945163411) (lf 7822320299542938452008) (lf 133602945163411) (lf 133602945163411)) (node (lf 7584096337) (lf 846766893925957644) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 8781496953679609561138) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 107215269625920) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120780456) (lf 918839885421969472) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120901705) (lf 7010510423617259749390) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 134153572876356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 22542605918217) (lf 100067101294636) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526449) (lf 116011227922444) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 7674701299961603538964) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 59927477723173) (lf 136353669906516) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 846751500762972168) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 6567833617236861780010) (lf 136904835915977) (lf 136904835915977)) (lf 3359067))) (node (node (node (lf 2885787659) (lf 16107044899) (lf 2885787659) (lf 2885787659)) (node (lf 3825508373) (lf 1144014369366392878) (lf 3825508373) (lf 3825508373)) (node (lf 696403) (lf 1044928579017981964) (lf 696403) (lf 696403)) (node (lf 132507124957392) (lf 9002857885863061717048) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302559) (lf 112163273277516) (lf 1302559) (lf 1302559)) (node (lf 137451705696426) (lf 8265060189303468556360) (lf 137451705696426) (lf 137451705696426)) (node (lf 1007643) (lf 101164599672846) (lf 1007643) (lf 1007643)) (lf 1121530463204868280)) (node (node (lf 92919941079177) (lf 14227767342) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 950367283447365652) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 6936768495413189017636) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 34637904994343) (lf 8264898036627138740254) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 9002749773083725561864) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 103365502009386) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309929))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 819741997224280094) (lf 61026184060943) (lf 61026184060943)) (node (lf 120960239378634) (lf 93467615510536) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846282987) (lf 1044928579286925354) (lf 16846282987) (lf 16846282987))) (node (node (lf 111062084075659) (lf 16644595832) (lf 111062084075659) (lf 111062084075659)) (node (lf 7852236821) (lf 1080969471201902638) (lf 7852236821) (lf 7852236821)) (node (lf 1728659) (lf 828759092217905164) (lf 1728659) (lf 1728659)) (node (lf 132506722107568) (lf 107764488110136) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10551960982613777399822) (lf 116561319788628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 9371954905720602493000) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 7674701296663068655630) (lf 2056413) (lf 2056413)) (lf 17114816755)) (node (node (lf 128104447402121) (lf 17046683694) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 116009483468836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 6936777502612443775012) (lf 7315693637) (lf 7315693637)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 9150449838557864919070) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 9002857859474782650376) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 101166881374256) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113260302033034) (lf 107213927448620) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802102669479) (lf 1144030862041055278) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 1071957873766367244) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 1400995) (lf 92369580261406) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 9371954912317672259668) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843421) (lf 134149948997646) (lf 1843421) (lf 1843421)) (lf 14093884494345342271550)) (node (node (lf 25841543503883) (lf 131954281152576) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259970569) (lf 14161428530) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 9002866882067200196644) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 106114751766697) (lf 1080950780309930014) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223439) (lf 936826793187459084) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 1098975073887158320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 918841538581725238) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 954863184882860086) (lf 8120639543) (lf 8120639543)) (node (lf 1826967) (lf 127550597431308) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 127556100358206) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 950360685572194312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 6789203541226405904404) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 59926403964965) (lf 136353133035596) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 14161674320) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 101166210285606) (lf 62129453998121) (lf 62129453998121)) (lf 3457359))) (node (node (node (lf 110512261111943) (lf 13690830883) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825623061) (lf 918828887084220460) (lf 3825623061) (lf 3825623061)) (node (lf 132505178595529) (lf 765703198936973324) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 107764085456946) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 12819341491) (lf 9150539929242110165056) (lf 12819341491) (lf 12819341491)) (node (lf 16711950553) (lf 6936768483318561112078) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 130855843250256) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31338833174537) (lf 116559775957036) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 134154579509260) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 103915728511141) (lf 15033401440) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 9126903816) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 8560081977201117233194) (lf 132506789388457) (lf 132506789388457)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 1008893184392413214) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 8560081958509419560968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 130853293113386) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121270128132100) (lf 17047249022) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 1008916274136809518) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 936845484885409804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 114361557975096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12819095695) (lf 1117015865977405536) (lf 12819095695) (lf 12819095695)) (node (lf 1581245) (lf 9150539935839179931724) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 7674728318260832927758) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 101716168319113) (lf 113261912113206) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 116009617686566) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 6936804524210208047140) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 8855337962174994251806) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 8560145008904202862600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897071) (lf 7674701315354766327856) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288457229) (lf 107215269134382) (lf 3288457229) (lf 3288457229)) (node (lf 135801968418983) (lf 1144037459110920238) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 1071960072789655564) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 114361826410556) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 95119098552453) (lf 105563719991326) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 9150666047623862812768) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 6936714443421567451156) (lf 794719) (lf 794719)) (lf 140204578824383)) (node (node (lf 10994736873683535806474) (lf 112163608428616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 116010825646136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 127554355527716) (lf 16577847527) (lf 16577847527)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 105564995944616) (lf 918826688060964904) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448841) (lf 765693303332175884) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796814) (lf 6936804531906789441586) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1144021519950659638) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 9371954895824997842998) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002143725928598) (lf 15972810764) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 134153170223166) (lf 17114783987) (lf 17114783987))) (node (node (lf 819747502366670982) (lf 113260972589096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187618913452080) (lf 14966390792) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101272273) (lf 97866467393556) (lf 15101272273) (lf 15101272273)) (lf 3178765)) (node (node (lf 33538393350181) (lf 123159127523406) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 134154579509356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 104464745218086) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391829))) (node (node (node (lf 900812293645844612) (lf 13826023502) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236851) (lf 8855355984270085161004) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353741) (lf 11140382732) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 1098976173398786098) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080595987) (lf 109964250021960) (lf 2080595987) (lf 2080595987)) (node (lf 16845873323) (lf 9371954901322555981888) (lf 16845873323) (lf 16845873323)) (node (lf 1007709) (lf 8781442890692871716878) (lf 1007709) (lf 1007709)) (node (lf 136905641238713) (lf 130857453863016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338833158153) (lf 11543740460) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 950357387439915022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 103365905588394) (lf 139654083887216) (lf 103365905588394) (lf 103365905588394)) (node (lf 59928820162573) (lf 8781289765007005958152) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 801734199408476202) (lf 136905372803241) (lf 136905372803241)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 61027123585063) (lf 7084369466302363254814) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 6936777487219280986120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 7674647272159237783600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301854223) (lf 1080953531370700830) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091763) (lf 1008918473160097838) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 1098975073886666764) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 1098979471933669432) (lf 16846348531) (lf 16846348531))) (node (node (lf 1843393) (lf 131952335093872) (lf 1843393) (lf 1843393)) (node (lf 35738356211759) (lf 1144026463994871884) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 8781587005880947834894) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 128105521225897) (lf 136351656640566) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 950367285326413872) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 9002839860469435924516) (lf 16443547813) (lf 16443547813)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 8855355976573503766558) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 1044909887589253128) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 8560172052492199690288) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5436219407) (lf 131952334995502) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925158) (lf 139646433460270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 12751192076) (lf 1827033) (lf 1827033)) (node (lf 134706416615636) (lf 130854501072956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8412490009117514285188) (lf 116558836432926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1144037459111149664) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 765693307761541140) (lf 1843423) (lf 1843423)) (lf 1148555359906676926)) (node (node (lf 1053936882281627786) (lf 131954818023496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 1098994320172548156) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 6494019617145101828134) (lf 15503777959) (lf 15503777959)) (lf 3490121))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 8264961092519480180776) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 765702099425329164) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 101167015591986) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 1008913531800387648) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 8265060184905422045248) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901717) (lf 7231862345302922264590) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 1098986069003436100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1384489) (lf 11275305000) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 116010422517772) (lf 12953575601) (lf 12953575601)) (node (lf 876647) (lf 101165002326036) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 59927477755949) (lf 139651802185806) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 639585914816921608) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1098969576329019430) (lf 136905372803303) (lf 136905372803303)) (lf 3359063))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (node (lf 4094107685) (lf 864791188308672558) (lf 4094107685) (lf 4094107685)) (node (lf 1080987069898670284) (lf 846770192460890124) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074417) (lf 7674692312553558081592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810581) (lf 1080976073842098252) (lf 1810581) (lf 1810581)) (node (lf 16845791403) (lf 9372062987713613070400) (lf 16845791403) (lf 16845791403)) (node (lf 679963) (lf 97866064740366) (lf 679963) (lf 679963)) (node (lf 1121531563521802424) (lf 134156391448686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57728185999369) (lf 13422362670) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 14966439950) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 6936741473815424745508) (lf 1597603) (lf 1597603)) (lf 3162407)) (node (node (lf 34637904994347) (lf 756691601904173086) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827885064449117683724) (lf 6789140484234552836104) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 828755797172748330) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178857)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 9371765731446508404766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 97865662087176) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623630630988) (lf 7674674293757002055728) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113810124955783) (lf 1144021518340046878) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091751) (lf 1117005965339246638) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 11945787404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 7674701321951836094524) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 136352529088632) (lf 352291) (lf 352291)) (node (lf 69823350956079) (lf 1008919574550937678) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 8560118005452542083208) (lf 112163071557696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 950362887414054962) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 8781496945983028166692) (lf 7449944167) (lf 7449944167)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 9150539910550412492830) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 130851011411976) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 936845486764720176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219401) (lf 13087244334) (lf 5436219401) (lf 5436219401)) (node (lf 9076653868811560468630) (lf 7527172402059630149686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1044949469739221004) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 107764890763326) (lf 8523817079) (lf 8523817079))) (node (node (lf 30239724216359) (lf 10604216350) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260921) (lf 122604673400840) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 6936768486617095995412) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 26941055131661) (lf 113263388508236) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 14966816828) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755017) (lf 792724801130463270) (lf 66527500755017) (lf 66527500755017)) (lf 3539277))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 9371864816135868874792) (lf 16308920467) (lf 16308920467)) (node (lf 114912858317001) (lf 936838887815544844) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 9002857882564526833714) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563207) (lf 1144019866924613667) (lf 2080563207) (lf 2080563207)) (node (lf 136352328261814) (lf 8265069192104676802624) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 91268994875406) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 1044949470007853136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241189) (lf 105564659515436) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 122608297689100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 9002866873271107174420) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 59926403915789) (lf 14228095060) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 936823494652559368) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 6789194546121779052586) (lf 136904835915945) (lf 136904835915945)) (lf 3318163))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (node (lf 7852204069) (lf 900825483422728238) (lf 7852204069) (lf 7852204069)) (node (lf 942163) (lf 93465736462348) (lf 942163) (lf 942163)) (node (lf 132507124957360) (lf 103366441533496) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 34636696870935) (lf 1144026468625399884) (lf 34636696870935) (lf 34636696870935)) (node (lf 137451571396778) (lf 8855355999663247949896) (lf 137451571396778) (lf 137451571396778)) (node (lf 104576584825608356753915930) (lf 7231970431693979353102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056315)) (node (node (lf 128104447402149) (lf 15033172014) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 1044951121959649300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 7674638258362913259556) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 26941189316623) (lf 8855193846986918133790) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 90169080578056) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 104465013653546) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a4088503d87b2144a81dc7010d4a3eda3f4c4db0fd1405e297851b0e02405a15bc83510450ad615a84cd056d404680886de9e1f3c3c08250398a0e0bea81bc47d0d46124a7d0c3351f4140d608290339f560d32818c423014d40be7d4834aa05b1754411502b8d7e3efa7dbc52f09b6146c7db4f4b89023d2a814c47d06d6123a410cfd710411f5e42087d70965409e36786d30af140967f1834c9e9312047a4502389fa3f4a810c53708e213942a847a58f4e1e923f4cf030fd21fac414901f8d4e1b8a80ec22f0699406e42387c7902e1f1a80cc6a50dc5405e3918fd90a893cf679e82fca02b13742e186e49fd314cc1948fe88a83136422b8540a02712142895011895a0eba807c6cd0ded40363808fd2a017149423785509fe3136422c85428ec71e6c3d188410fd61d8c3f48ff102091dae3d3876aa0130a146c64795904e1e52803c6151de9401636586c70af1400e29384a09f5b3eb40825001906a20cc38c4fff8f361e8c42087eb0ec61fa408284f10a893f3e18d8fcf1fa93ea67d4883e9ffb19142154fe79fce1d8a7fdc7090e0e15e27f0c4850e0e1a723b4c7691fc20d2a7fcc53b0e160cdc39d44a18902128224ec37309393fde240849c9feb1fac3f44ff3860e0d3a03ac0e70726133a039c073000e01d27dac5e31f693fc625485449fdf16ec16086fa9fdb08c41a64feb8c7a19042bc4fc3860e3f0a7f4c6330e493ef62998fbc9fcf21043f04fbd8a8a1f844208763107e3ef27e5c5331f953f9678183491fc71fa47f0c7eb0f453f7e1838fa69fbb13a42f686fa9fb71c047818fd31fb31f847ebc841107d3f5629986c506361c8a7e9c5330d8a0c9c3914fd18e463f3e41f88410f360d227e6c3210a6a3f2e28d8fa71f7e20cc25388350fc615127e4c38f07a13f1e41a88329f8b1f543f5883b0e2d3f0e38b8f1b1e051f4641387d09f8311f426984930f9e3c0a7dfc5330e023e9c3918833106a210a7dec10509621c8a7ddc70b0d923ee629d832f0e693ede38b85451e373c6c4194fb58d9214ec2eb85790e1218f43994fb38fd61da27d8c06101893ebe3f487eb10513eb61a48fab8ec63ea6420879a9f4f1c0438b412d806a04b27d2c4e10a56127a2dbc52906e6127a2dac5b70b6a133a7d1c60b0c993e863858f9f8daa1cd27cec5a7033d3e6e302821300fe06b27ccc5ad030a3d9a7cbc0a11f2b015426749f9897212ec4fc4f9380fe082c0d64f91810206da7c7c36107e20dc27c6c1290d2a09827c5c1290d3609823d7c7df0f5d3e263bb876c9f0f04a42af82609ef3065c7bc4f858b5215e27c1c35304a93dee32c8f7a9f030e4c0104f7f80fa023a7bec361091a0dba108c60504213dee30086209ef31bbc1724f778cae17da792c4e1099d207e2c785f88dfb00fc79246f58dea12ec37e47fb903e1fea3a8c82f0ea13dd63c1873f1e651cf639e80049ee70d842c5848d06e13bf60918efc9ee314442034139824604e27b7c559100220b43f741398b2604e27b6c12302713dae02c84ce870f0d8c1c34f698b4e17e2404c603023e01f41f888089ecf015c0a94f398b2e04d6091813490133ce40d647438e8620223bbc82d0eed3d9603e83f11e7206ba3bdc1230082166409c473f8e7e1dea7b1c60303553d863bb882d0f1905362bc8021029a15e401086d71ebf03ac15e4f5d8a5603ea7adc6950d611e063bc882f0f013d4e0bc81231eb604dc2ad855d1ea53d6e003800902a615940db413b824604ea7acc363008216641c14f5786c601042cc83849eab048c2c981348eff20b43bf4f5382a600440db440b897a0af2202c40b0a0a10127a8c363070e008429683dd080d3d3e00980d89e9b023c40387558fbe1d527a5c4e11e9314ac2504f478ea61eb640f87ac9e8b01f40e6808e8267048c0994f43824601042cc81369e8320143b8c81f0ee13cfe3a7808e8fe71cfc3f985589e7b020479dc60b036d3ce6311877f105a2002799c11f0096082c0a240a990821d8a053c0a7002202a2581cf331e722bfc21e8b029e7311542248afa9e6f3a3c79aceaf067e3b12799c45b089e110c5864f2f9e5e3bc276fc44d0b863b7a798c0490b460512797cef50cb23bda796c18d03e129160428512896f12dc25a8a2f8106144a500c825104e1e7a4fcc5370a9e1ccc288842a8bff17fc4fc8a310b8a28ba3dac8170f6927fe498893b0b8624f22ffc5ff1402170c4ff45ff8b8e172452245fd8bfe156c2fe4f2b848608bc4c04f298a6e120426f84ce9e2b14dc23083d908593a4629c8f1496bf182c3274b5d96ba2d7c267460d8c1a06da710ce210cd619a47484e219c4219947114f279e3e192a1e9c70f0e1a15e21e6c3d309720f32792c363093616541c34f238246166409d4f21812a3c7278fc6090c0e144a78ec92b013224d23e7c7e30bab20d43e745d38baa154c2e94f1b906a1f8a1fac3d707e93c661f084328f9314ec267872d0a251d163a287c89e27139429b84651e2614142a844ab896212ac3914f178a6e119478ac38f08613c4e1c7853708ca10b2788c70b0e6d194e29b846b0a4a1542328c6530aca1942787c7231e1b1da43f588489e1706dc3068f098c1e144a783c0e302213c162c785f49e0714bc26985170a893c064d482c3132d3bfe07081049dfb00f409d4211823e08440d54efb819a098277cc11b0259) (ReplayFast.packedGroup 6 0x1052846c09721450fd628e83f5211a123a816c48f205a1b7a898c7cb0ed6041a87fd0ff020544be2c78f05225b159c358512b8b2a0dfa894c3dd081120a641491279fea1512892c6930d61448e16386e2a2430e3c215511f89f20fe2874c61521d20fca88ecff50a8d446e363869ca2330e2c7bd51178a2e134c225836b210d42468488492a22b015c0aa511387164362888c0630b924042887cfe70a8544363648732a217096c34e51098d8a41fa883c5eb0af144161ec8432a20716641c351018f8e1f9a87fc4af082143f631890fb882a104c25790f989f6040a87bc38f08ed43761c490dca1eb169c32750f3800a16f43ed50f18c521c82877c69b1df51e9e3d38712a17f42fc42350ed881e406c39050ab88ce42aa875c3f921d313e438950e78a221022872c14b0dae16e2871c6cd0df5438601d806ca1bf1b5419c873aa1bb01841e750db809a01b286cc0970a61435e19b90d58e161cd2845c70b2115434e39a8733062a18a4084841321a31f1c3b350cf850a36c2866c6330e49432e3808720a19312c437150c789921bea862c03b0809430e27c8720a18313f4391502381523f5c77fd0231dfd20d626f8834a17f1f1c20950bd8e0242ee35f8720a1730bdc28950b7812a0ca40848f0d0e4542d62b386aea167020479d50b18eca1f14298509b864e426c7e950af8d7e1c8a856cf1f08520f92855c38f085942a61b59092a14f0f7420150a58d7e405a851c38b082142862e687d98fb21fe284fc03b070142761ed851281cb03ac072509b909242667d98108a12f139c2a850958e021c4a849c5170d463c0c3e7c7cf091d124624890918baa1f8c2a2508fa036103a846c7bb0fa5422e399841b0a25422620a901b0e49421e24885d50fc6150a3a2c745103142160718020a1070c54840c6bf20ff1c04391507d8c2a19ba83dc59507051ae61ec842a8d671ae42af86b2a0f313ec208506d8b063be2831c5170d463ffe2a187cf0925034607180d09fe316cc0aa4fc39e3e193a7e0c0050fb53e4e36a87349f1f16441c14f5f82923d7a1d5c3ab0dbd3c8e0208f22875712b41d54f7b87ae103a7b2c03f07053d8e31983250e4d3d463808fe89e6300dc01d849e9e17014c267484186fa3fda41ac5230aa103960728020905f00fc7a845318a6241b2416c5871ec9209e28d8fc28a5f14bc7ff47638a5e1d8a412c1271e15207628b8fc090130734404481b850e418a3eac4670fa9205e2978ff0825b163409640758a7a01d2406c57d1ef5202e08e8f929007161c7c747ff82d63cc23f5c11f1ec5041e29a8106828304740a045498a5e15220a2c11d0289050e08e8142835b047c0d641af823e06ba0d5c11f03550db61b0836c86df0d841b7437186c20dc2208c5310821124e23e8492891f11f424745478a5e151a391c5330e45040e29a8102821314d408447258a661c92390c5330e411ca62998728882f14c420b44158a621052207c531081d104e29884128f6f1fac3db47d9905e1f6239ec82f0e791eae41787aa8edf20bc3b747f5905e200a3ddc8170f751d7640b875c8ec3209c3b047f1904e20923dcc8350f711e4e41a87928fbb21043ee44ff908213fa3c4c8410f111e663cc880c8fbf1e643ff47b18f321ec2079c7df01e51d2e3ef874a8ab320b42ac47ef905a202a347c81d0d1d1f7640d868e8ab31fbc2ac47db8fea15623ecc7f10ab113fe3ee84fe89671f6c25947618fb212ca079c76101e541de2d18147823a051a2a0c52f0a81041629a81048a8714bc2a140cf8d2a033c14d8260893b1384294849c8e4f14cc3934fa589023e927b9c0331ee53e6e08f8f9a9f23049c7c84f67824a3d9a83ac5b316bd1836093860c9e2314ec7884f198a723c621bfc36306fd0e161b183848d3b121434e40d1890e034209bc123026d055609281548aa314dc2a84153824a054a0a8c12502a1053e092814e89471204251449f8902127a1f2c36707c90e061b1838087070d8c1c1442d8a7210b21cdc365073506de09381b6885f14e4217442b8a7210aa218c539086110ce29c84328e7714ec39d47338a761cca39bc53b0e6d098609482609df704a477d47358a761cd239cc53b0e7141ce199903e9fc31b3c7f04f99824a3e627a9c1e31ea5194e27286529e0f14f478350718012028a088c53d022141be22886151dc941b608184fb082101c601b8f4f00e141ae1ec8406a0d3208437150678b5217ea832c539071e133a831c2810512363a830c33301d20ae282fc48d17351ef641d87eb0f791e9e3d3883aa01714dc805505d8b2617e22a2c52f0a890b2e16586c30dc5416e29284610801416622b8670a0af3ea41a650558f360d2a3d9c8270f6520fe4208533107e1c8a7decfbd0952129c7874f9f8a7a0ce47cf449188fa1242829c063182540d629a90348e831b2437b4005800a1f7c3a04f3b824e3cea77fc535064e3bfa7d0c53b1f413ff60bb8bfe8fab0e3c7fe47a78fd61f523afc7a70ebd1f0642087c0a0a314cc35f86330ce21c9c827cfd7101d1276240849c8b6f12042db504d8fda1e941a74815902e2052825c6cb0bae1bca79ec6d51e7a3fe2824c79b0699411e03083d0a08b04fc14a478b902e1e2a7d6c5351f5920ce37182b7856e20ca821cfc70f393cf638583351e7a40fa787c5331e1d410681686e29fa314cc7e8503f8a7a)) (q (ReplayFast.packedGroup 6 0x1c8c928c4b1020945d66438ca5038231d273dc36306ca45d272ec4e31ca714ac24f4d9f89c6127a6cac0e9057903b607684ce9b1336246cf8d9504d639ea6cfc26504c6367a6c4cd891ca609dc72e47a791fe23c41b5890a8927147c3d38492a0fb115483e524f8a46127a926c49b0709441e2ef9106a2af139c36491568e3b08ec92647158e2a13bc38e524d8c2e19ba534c097012a29a2831c4db20c522f645e88bf0af128f604c8a3ca49704a409382fe8fff1a742bc411d823a1ffa5e9c1df17a5492629e81188e971d2c3b948098b0e2022923c603035949163188aa0964718dc59152438b660542920c057029d48fe04b8a82a47b1804311523b86420c9c53b523980a2054a4fdc051029d16b602885ad02a527de4fb85390a7a026404a89faa2c301248b05237830648d602885b302a548ce0248146a46314e429d8650a45f1db43bb8142a45b18140d6522b8b3e173a914c04b043245862d2814494a3134c8b049f78a7214f44fb809714a1489e2e792258fbe1df2911c6570ca148862d98f66a43f09e413e8da0a43b009c77c521b8b12485c90ccf410c453b3e2cf85831d9e485e0168ef8a42b0ef47ac45578aa6155c311521380fa07d40d64d47a426351c1418d84a42709b41358d2ca42318dc3924f058ace1aac782520f9ac636b413e8e8e8c87190c1ca842aa41b14a41ec846306fa1002905c3c10b2200ec1c2443f89b210fc2a151d989b24762904c4d90a91481e29680fa881f211c42487c71fea103c25285429d1300ec2c883c1070536767458e1f0cce3a226c1c2c7132535de40a87e698bb0e742fa41cf839e38b46c181db1931073e0e78da303a232ca0e7c1cf03aa31920e1c1c31af6320c0ed8dfc838731740e481c318c931766ce8d7718ee071c62e4d77839a35da6ceccad1b3a07146fd520589b611448ce5203921e170c4754fff89a63ffa900c75f0fd947fe23085509aef077c6bb51fd95920b828fdc2731add47e66c18c6503b236c28fbc18b026547d61638972a3e747cc8fa8d8b050234aa8fac27f04fa35328f9ce551a8e0a246c251f1a15a144a88ac5b3222947be229845d138947b620991eb89da150a8f4c7370e721b4c7fd51e78a32150a8f2c51908a2150a8f1c09f013a00828f0c687084619fa3ecc7d90b9d477e01e8041093d47762ae864ea3b714ac7fb518f81c21b0c26d8327231e45a68b48544a3b3146c2a144f38ece1f1c3b28535012e0e2c3b084f30821475e27c840ea3ab1ac42ca849ea3a7141c17e48218e021b8c4108720a3a316d40aa51cf846638ca2dbc4790b6e11da8e6cf070222132c073842d07c200828e5c4312393132c08845b789c216da847c63707160f5c8478728896710443e384b2a1df0bf487782f8a38f409c39c51c58e26023488f51c19c8202e46624fb98e163ee2767c5cf1a171f7c3ba4ac986aa2b246858ecf05a60b048e087e8a38703848aa8984a3831aec86a919a8d6b15b435a4ac986aa045c68591a31d9e0b4c16089df0d4a146c2a287e50fe21b8c35d90d51591342e16c8d0b13b93f6e36290169a173b3c16c82d3061e1acc4cb89f10d520d54089893d1fb627cc38591450e6a1b3c1308013003224f46858982a37f1aa440e50918a2e4242767c11705b23b3c4f251bda26e0db28ddc6e3056e1c72767c11705b20b4c4ec89930d4e044c49c830f0d660d5476789e90e16451439a86cf04c2004c00c893912fe342e05083231a1546e62118476a36f10e4842c3d708253b3e1938ece9637039c8424aa7963618d455350418d46410424751b587ca144a3cbcfb30f2d3f167e28492a367187438c4d7d9afa46dc8da8de103b631c26bed1b31afa31640e48d72a36746cc62b81d51aed46de0dd81d3039e37ea8dac1c3038e38aa8d9c1bf037a31728d8c0cb01d93d3e0038f4ea35f00f48d6c597027546ae004801901b1468e26d91a2a35300fc1c351a789de15127eccfd90a854696070893ca347135c4ec518d8b5616a42675009a31a468c8048e60a34709bc1398da2a31b36d48c68eb89d6b3ab42118eb4907f20fc2a151a18a8a1f943f89018a33f033406c4d0b812a342a834c6a50e0241a43914ac98d7e1b0c564519d8dc63ebc2a1519b8d7e1b0c4cd51998d7e1b0c56751978e16451439a86991df5465634a8efaa3270bec30682f8a32300240db518f89e213bc787518d84d639d28c5c24703e546260d98578a30f1a9c35289dea30b0e3c23383d0a30711742a35181897215428bfc7430c4545f61b58cbca2f70254686517985aa1b347ee483f907e1f828bbc6a30dc545d627485ed0791403e16a900ea2e718cc3935171846618cc338516f810200828b6c32b06bd45ae7819169a0461f828b3c3670a2545967818fb70fc61f942ea87f1092609e4371516380c603128a9c32922a5458628b8542a2bf1914215515d84660254062515b8b4e3fea8acc4cd0221455e39a87390e821bec38487070b4e163c2bc51558646454e04a8108a2a33fec399514f8c1e02140db514d8d4a450a3cac7970f2a3ecc8a5c8451dfd452635f86e2a28f1f6c3d7836ca28b1c2c17d51438e021afc38986df0cb21c8287cc09721f2104a8a0c5f30df544fe30a8ed8a27b025c081513b8a5a144a89cc61512c544de3d88774a26b17bc37a51338c92191c2bc51318e661cd431483152262) (ReplayFast.packedGroup 6 0x136c28c84530a8642a43529122a593136c28c86a50a8a448e3f287f10d86136c89152c79e9624da95dc32f1e2142a626d851908a6150c3f080a9238521ce84989868203109408090a9125a24fc26d85191262112c2a187e50f661fc43f18fc71f422504792893707ce1b6c35291c51f4e44444948303124e21cc8c552ab850636b2854c425020242a47ae92aa9a5318a43408473081a18ec3f7878d048a350c694859725653d761878f5c90e714ac7ac813110e6128a955d2ab13763c944ef52ab89b614642a287e101523e8495d844b1e4a278435f92ab12f94aee4de8881136542a64c590a913313c9626d85191e4942a626d85190896150c3f080a907ce42a44c8830f23e3120429592bb23e10406080892d127e3e844a086db11024adc49b52c58caa1a12841c6bf2031040636d908302024ade7a58fa506f221ce187832b25650406841810110e3136c28c8fa113ea114c35f85430fc202a4955898482030c3c08047d9845a3932080c6db0d660cac7d086a5073a136c28c85450fc21f8c3f28fd71f8e1fc408086bf0e023e9c44086e30dbe1c4c390887310e20b4413186130c36167c23f87d88203146426d85450fca1fc43f18fc70baa1f843e080a90d4a27842299037256e12bc25886e304f23a8438b8ead020213e4233841113ad4ade35292b704f2407c25690d913ae119c77452b78e2e3ab427e84670206025c4eb50838a320f9c95b8f4b1f4a0de4187852b0902136c2a287e11fae266436d86b1224a1a5495d82fb2106266a95bc6db23fa264495b8998a3e3266c8cd91f0a56f114c28c84db0a8a1f8c95c92b712ba0cbc961c3132583092c1af52bf86620d7a95ec4bb08154aee29d832f0e163c4436085130c7a19141f252b98d46471284ac6a30c3a425295bc99b133222063518880a55b187404683f8a3e34aac4b95165865e0d7a212c42521ef044c4d34f258d4e1f3a75ac3cf21ee0f32440c7010d7e136c28c916490ff1c0441f487d8fe21fa2212c425134d1fa636191228f9f112c1b587cf0a851096212893a8d7b165c358442593c627b495b84db0a4215143f087e31fae175418786bd01a640dc4ed86a5084a27bc84083291301109619580d70a561204441887f07ce14ec36a870b0d821ce428991f101ca3c7c1f2842508363c942678981136e126422580951a311b0629d870b148a0bf235ec52109b615143f080a907ce47bc35e89ef0d7e4ab235ec52109b6151419586d50e7218a4187914504b6220c43f87e10f820f9c8f78981012a42144e891330af63d7429084db0a8a1f843e08095210a2744352888110fa1f943f887e30baa02a436d86b313b640dc35e84fd020612c437182791d6a340a35ec52109b615143f185d5206e42a43ee86a50fda1d7c3f287f11f8e3edc38982790c260fc43f486e101861b0435e822d0fb14ade4f692af0a42136c2a287e50fe226543619018a56b01440aa51c59f8e1ee4290861d23894ace89286b104b60bea958cf5909454abe1638994a55b2604955c329012a20fc954c4fd020d0ade18386a525220adc37052a7846208e44ad5057860e0d247d6879d09fa1e267e38747860e1a9438b46e5863e415c840421d812a1154118831d20660d3425484b101c2037c3cd879f0f4202a43c487f10eba041c37290150186031407885c50b7a023404580650e8e1ddc3bf92330442087431681aea54b410c38a52a18c6a4a843a2866ea547115431a92a10e8a41f2950c63521094a7e821834aa53b001c00480a0a53713942328fc8a067025418e90330211250e11e823712854a661eb8097020643442085297a0860d3a94ac305046e0d3a88fc4ef223d4a4e06a80d700414a4635286150e294a3e0548fd7020e13f4857528d87e238d2816c4dd0a3a0dac353902c95d31a943538ae8a5170d9424184cea36b006424391b4a51306441dd8042a50f3a1c74c83f119514a1664b848d18a137966f281d9037e38026f2ce39039a3792941c3e1010d4a061c9805ea4ff0f441e58591070d407e26b901e8dc31b8425386e6a4fb1afc29086a5060e3efa93dc7272036421235ac55d0d6949e635f83211f7d43b631890eca4ef1b543678260a4eb0c1c3528832a4370da49314e2183be486a6cece211b39208635f8820a153136485450ad8a0a42b284dc0e12135209e3548826a4770ca491d5213837e484a7b1c6c51ec53ffe28b8ffea43f0a0490f5155a3462772849c0e122a91f76269909288ff11fc3ee468f88fe1a3a926c595249949ce3808fd4a3ff14948ff51f7807247da853c52d214d1f562738740825b14ec3ea411b823604b2401c02f10051a6e34c856d0ace193c34d873aa10f134c28b9086a49f137c9274fbd88e2193a2a0c70106423ef222bc54108ae1f9c40a8672a4e31b4c3678ffb1fd61cda792c4811e4949be240852b24db144c856c083215920ce35f88331f4d497e1b185730ac214ac92f48a79146229c47e8619123149ae35386a5120d3f163548fc4914b138c8ed48a39146185430e88a4914723dc30b88a2a4070c3c19791448beb17d49018eeaa4d314b42045267908649967e38712a0b70d8c1b3905aa4c7137c2918ff6a4c30dac30e8cbaa4bf1ac47fb525d89aa1374482525ba3e635541328d30a4b319342195257831604da92ac6350c62230a902c5192409480e901890ca4a7))) (q (q (ReplayFast.packedGroup 6 0x1c8c42287f110863f1c4ce84dd10be218429b92fd20d21a9416882c705821b7c38b8949131216ec131824903de1a0465882f505e249bc67a521b8f72023430e91c525720fdc34f921b134529a60468a6885370a6c267500389be400a983c4ad1ef53e061b28f80a60b3f1c38a530384720c141a750eb8f723f1c875530181a603ea3dfc75f0f7d4a66293870b0a6e120428984e50daa0cd494c873b0d820bf430583e4a543115411992a0a5ff0c8c54550478b76411a97ec52701f54bee0468ccca5f30b7c0538cfca5ef1d7406252f584864a5e1839296a5e71e244115297a52e4a42978c7c30f963f1c3b5874709fa040a977c64508d24bb64fc8550a5d71a8c81452e99fd61cca94cc52724cb11942a850f3812e0f5c2909299082213f493287c2948b29144124a618d860b24371423f8b8243ca115c22b155208fc529422b845608c453052e78a0e03ea952d2a5069140063ce84fd20014b7e19092dea5cb1b4c39d52e3a5c6264c0708101134a0c646c192dd13cd4b8e08089a513ce1484352830724f2124a970c22f20654b7e18e8aaea5bb148482b529590f220f43d29294a5b71f0420b512d8ab644b26a3cd471b1e393c1388d50a5b31a943538b2aa5af16cc0d052598ad20d942b7836724b14b561368e6ca5a7013405052d180c62542080c1170201440e0209102a59f00f47b652cd812a040a080c10113cd3c162e18f04a59746bc7ac92628db31a44358855b0db14b260a7815100b616d2963c4df200641ec92752b782a6016c15c52b5877a3cc41c152b18c3208ec0468c92a4cf09ac6cc51f18cba3a320f4c123024e07a2828c26b1b2d3876194832714f10fee094825902990fde1fb84ed07f5384e70e826d1c253e3e25d84bd05753c16119905082031a9408047f387763e3a23fc4d7206d040623f81010c2a1fcc77a4edf8e160bf274ace231d2a198c745447f822e11fc06b84890202185429083e70db63b7c78282e101ea0cac77a86db0dfa21d49598ed91d6636c42c78eed0b8617148f84f0581aa1b6c169830f1e0a0c541978f5f13d13c1677a8f8d1d6639c417d826b224a165c6d84edf8202185477a847f07ce040430a8e991f4a055c6c184890dfa3b6407a8edf1d660e748f88db1235e091c8b64edf8db60f9c32b847b136a3c1476f501189ba170c2269010a3e300d42c6836f0f5e1dcc185811a9e0b163c78286b0a3ab00f406c51a18e223bb28cbc4bb097a0ae2080c33d01fa04028a5c55d0ada1ac2891c09708214446026806a9ebf1c047af447f822e11fc19e80fd0d76185485450d99cfa0a0c6cb4fa585a2254a7aec19d256a068a23fc6db08fe1aca3f9c6db0d6511fe08b847e85570ab415584ce88ff0cf407e86bb0c2a1fcc23f8f5d1d660d7472486151ad60f9c36d826d1ce23e94854c6a51de93e967ad85950b1e3e94776847b0cd63b9284ac23312fd40b636a87389ebf499c8404f5d8fe60cf407e86bb0c2a35ac75982791d313d2e34a86bc9acb18a483e47f3867a03f435d861506260d6c724823b12d111fe19e80fd0cae040608b842502021aec49c847f127d1d961eb84390c6e103c393447f8fe60a3426d876512820b1c23f8d43864a24aa3f9c4db0a32034c496884f109a0c3c1958fa112821afc229854320c61f8c3f289371f8e1fc435286e310f20b041688929124e092c65846bb82021aec3f992c9051a1d94440d18f13e921c621c91e68fe71fcc35d4765861e0cbc8cb46bb820210943b286bb1332136c28c80d307ce0c3c229854520c61f844c880a923e11aee080876510e2109435d88810d7e0b046a14881884a1aec35f832b061e136c28c86a51aca092c2a28881202e1f9419487f10dc60b440f9812312fa215465889449acb1a9435d87010d7e136c80b8fb706520c2c4ad46bb9f42136c28c80d31aca0b0416989590d4a114c2a290630fc21f944f080a90f821fc43d9848101ae1aea6b2cfa109b6146422985450fc61a948e28d6512e11aee88886e30dc226f435d84b1095a16ec27090d913ae41948c280eb00d53596125832b061e0d7a6afc6bf1a87136c28c91a09a5306c417e4765820210944c9849313ce0cac187887710f6034c29087010d4a25fc3b28329095242bc23f884305820b442ea8fc712a640dc43c824d13b225a4658c0d701aa07bc0f981b1036604c4010814d0da23d7a3b2c7010d7e1d9243cc61d06161c5243ac5971ed911fe35f90688203040449c847f02021fce3f98424906f3d2c95847f3906e27a43f989e6906f0cbc95d864512fe029c1918f211a191fce07086c30fa31c043b2d0b712fd186e3b2914a8c270e5c219447f820211fc49c45bf8a56144a23fc1011326279c23f84939f4227a223fc6a50a4221e443a84250db61afc380830f0656475489182d112a609347ae86b313b216fc2f887d1106e098c13c8493206e357c6a18d650c36184c3e68329048a3f5c23f878f0e42167c3f94837a1523a823e8c30b011a32c22dfc2d10a421c0435f86a507ce1b6c4da902d06d616ec2df848f0f9a1f447eb883721021c8484a8fa70e260ca413b82790c2634a28eac6db09ba468c95b89b4a2471afc83490a9865225fa414c52b089747547a441018a32136c08086c321520b1c41489310896150c3f287f10dc61a9449f482989b6146441486e3203e1a7c96350a98202) (ReplayFast.packedGroup 6 0x1cd426086d3207a2d7a87cc44721f1470e26d89ed08ba15243f080a91f42470c4cc487d812e43ea11fc4db223e21f43f240df867a03f499040dd8962037c06e823f0dbd4c8635d89c4a63f0f6422f8406a63b025431a90faa63712bc20a51eb87b2117c89044118ece02a43e387e123d6104298cc5390c86404a984c511080e11b4288930901f54c5622385190a861f8405487c1262948369068ee2a02715e41e99012a62f13c42a1531587ae025c87f44038a5a0dcc20151ed8ece02a43e387e123d9457e1ec846322bd4c4e2e18456a62318dc543530f872a133a3b2c5190ec949c69388734a61b0b444a4530b82661dec06b84a2a6131024926c03f24994c160a4805ea5f303044b152f584720d2a953d2a725e32604112896aa0b31e8c7fa92088943170c82c449f893e41ec2505127a24e1e8a977c03d02654a4626d9290a5d7038418c8108a5231e6c3d18fd71fea4a42971c129024a0afa96ec0c1135d4a060a49280a57304a409382f8a54b00f443a52a1863a3fb243ec6a510f90eb61c5843707594116070832320894a6e35287e88e8b18d43a241038f961dac08152998f9a123a569cad3065229fa2e4c2d10b914a5e28d84db01fa1aec30a84510a8643ac3f14ddfa2ea07340ec8dde8e2b0c2c38a4f9580b23e528bbc4d722ed43a629090e8a52b03844cc5291a34e42ba81ac31901c240d2947c097154149f698287e2a4f31e941a5527583620bfa937c309046e0d2a932c6291a051c5630b87148ed3015c05041058ed2041290dd2ef0c8a11a42828507085613243995119886e44628ddc4db223d46ce28f847e8dc31dec20245c98b921b828cec23106951d1e27c84ed0e8d447e28d8544a193146c82bc4db233929ee18e831914f51d16338874508293eb618386a5059e0d243cf87f12192415c2788faca19312a4864441f883e133a879c61d011a447c42250dd8c8a340a2e2c2d10b89423e1c586e6a11b0c1c9485033a0d2144a53ac23714e93ec664c8c13015a33c2554c24315511b9e04b83d70dcd3d7e36884ce9e2f08bc11e8a529d5b0254194928e9d430c4407d4d038daa0cd439c43ab89ba0eaa422c521061246ca3adc0950eb5210e25881088eb7025c4bd437987ae025c422410188d220d2060c10101824b8a10ec5bb0d3e1b7a060c0c106f21d6c4f682cf043a2612411c4e524c91f1627884ef020e3c34857475b81820de429386db059e1d6c07e92ef13aa3e8405380970f891d6e1bc80c1059e27d44c28321045e02541a6928f0f351b9e08490d110890eae24787d30baa1ed441183aa86f31a941bc80c120661b9c3ad45c58b8a1b823adc6db0d660b3c07e92950eb60c4479580a7252e0c1c4e880971a051d6e3ad896a8dcf030416780c1252a1b6c81986e709ca0de43598ea106223ab478b88429d433ab44b548438db60c1c96e8bb71cfa3a8406d82df054641921eac32110850de606082cf0a4e120406090331f6214dc1ea870b0a261b9c1f386db06f203d494c9069062a3cac94b8f5ea0d31c2c360904785fa183e30783e486f3149c24085370e16144c27283e71e92493c8a5837907ca1ac4042869501f60c04188833504a63cac16f8e2687ab40cc06083d5059e4bd44f750338a4e40843735011814e34027d8cfb10dcd3d7e96e80e113293b8e1e985129d5b185423286db059e4a5c15b86b30cd63b8a752c22f059203848194811864242023dbc31112e11b9e29080c101fa1b6c37387b71362025c16786a5060e49e44de8fa125f11f1616f8cfc8f6f1a943db861d10221b6c16783070f8a25941888fa110270b7c73f47c5859e137429087c49023137429082cf24ea275c3e2c0970e2e1f1497887f121911ede352844f09ba14841678307254a46ec18e84b1095a43cc4bd46e78182149c373875b136e4bbc1ea89bc8eb7090c16792968dcf03043ad86a50486113c30a85c30ce6204c3f888190f6e20447e387b9101e02a426e85210e2a1c4c80886e709fa447c056833f020d1d6e26e85210db61d6c30e8ea512d60c44167830724ea39fc4f78fa105bd3a9635284690a4e4bbc3ad844f060e187429083e724f225c41888ead25fa1bf475283f119551d6e3ad86a5059e0c1c9528f17863a26023adc6a50eb51b9611786e48eb7149c97785210eb60b3c18392a510870c744c3475b86423d7a259c6290e710f56190927c818326ac25989a70c2a423c29389ab0966269c834908d134603044af84e50c2a1154290838f08ca0c444ba809504660f542ea930108fd0f563ad8811018a411c33940c18d46135c2728455011a08ec90d88430f861d6c40885bb0e3a18a41ea8f171342025c1fa841101820da486e508d935612cc4d38615211a423e4d08097254225d2846d0691f63119441a4f179e2e4a6c0488fb087ab0f541eb89a108ca4482834c9ab0966269c4ce85c309ba185422a85210d4a25d404a82330ce6203c408881301523f1c3f887130dbe13f4258810296e708cc4ba48438c2a115411d921b102219ca259c8430965211621e84109087149c81044b3896626aa38bc44f07ae4232259c99d089e1374293853501fa25d404a8717135a4bbc7d089a1014e26241eb838b16e61b0c07084b28e2f02544ce844f09ba14841f386bf0e020ca484787231342210c23485d52436257c38b92eb13451c5e18887010d7e)) (q (ReplayFast.packedGroup 6 0x40341958f4f235603f47b744578b8e115a439c0d30a3646fc7e989e10fc21c04906897c90af215c4fa89ed08ba32c443987e0996315242a39209094a129c27784ed1376100c87689d490e727b4240852d01521f0443989d50a720f6428986ff241a261242bcead090214b428d8eff111e27bc22e91830fc21f8c3f680a90f8243f47e3875f201e25c442b832b05aa261c04a8233263a03144eb8403137a018c6588958a01f0c2c9804eff8a361c0477f917b23061f8405487c11fae3d44807844510e5403e271852d201e25ec24d92cd87b210228bdc51b259a151c40b844722f54b3638087e1130248367eb80a9065212ac8a94effa41a460c3f080a91fae3bfa906c99522d2426c26c809722f726dc20189d0a2d73fd48c1500d93be45ac4cc4fe98d521c527e9cf03259a151a756c5c913e217244f98701241a1f847eb8fe88c8703f4996932f01a6190c8d58f4f1d5a27d44ef84d30a2e45a44cc832b1edf2614050832922f53ab607e91bf13c225f40508329012a3434626832b0e02146c80689911092426c7fa80b10a8d190e187852d2662190c4cc89f511163dbc1938097088e426c83c84ef10c71f842a34643861e4cc4296851b10c6092c0f79325024e190c7e98ead1336261c2238fe7a1263f9c2a34fd38a361c0498d91691fa6136442493331fea12742a384471361218e18793310a5a03f4431888f111a25c475686430616025c0538d04a663138c19582d50d9a403c1af86fb093619ec20248638e0214b499884d9266612744c5886310ca426c04b864313614cce380851b09c6035406b849b26663f4c4248ff50a8e10d4202533390b2262c23685ed0792429c7c053318a3645a442e88590c864c6e4c7931b12e54cb62e489f113e64cbc069932d237e2772996c9f1110a221c296932ca65f0c3c903532d8c86274c98d8982a65703348ea532985ce0af2993c0ad196532c618792b9048e32c2992c36706c6102238cc71304f61c621fdc25b07f54c8e3808718988f311c05c8ceaa6370ca498d5321890e121413052aba5563aba97ac30925e91d0636487410de617bc16d531b8e02484484c884909523fd488f5099a422212404d9098a60f1c04392500d932240344f0461387b2184a787c6c51e1d4c0630b8718a23b44744244fe9930627cc7f489ea9dff3bfc4ca89991ea225ca966c45d13b54836906845d13d54a5e1949210a47f005c00e8365014210b283cc7c10152025c0848107095e41e2906c5470a3627c28e1c439260d466e1638988a31f3a1c1d38e92a2cf02b46185165865242028a6c095247d168634f85a0a2270b2418c834ca1ff18741fc503787ba021a80cc48322cd3e9e11b80c29edf222432189d49d5b223432189d694ff025453f4ac78b62193a435cd7b1b62073463248678a363e9a3eec3d9085d1f6622e85488f8b1a9c3f446e38d4a1a9c56346bb8a2e123a347c2531739172606e847f8a7e03f408c42cb859e406210ec23706120d3a06ec53f01fa0cf406e86570d76087416589c90a7e0cf407e86bb10ce21ac35f84db0a36447c38087e10fc61f947fa8fd71f8e1fc439086a51f6e1c4c37186df061615f430082630b3e188c3478f6e8597037410e82cb0b9211fc4ef8f03206e1f8223fc21d0d7e136c28d911f0e02405c3f187e5065217543f886a51f6e1b8c13c847f12f91726187832b257214b435f84db0b920ca475690170fc2222c2a48643088e27522e4c985061e0cac95c86bf09b6447c38087e50fe221543528fb70dc60c2c16082d112b625141258cb1240d0b2e8c786bf09b6266480b832912e5087629f833d01fa037432b86bb09b608744e589c9223e1f840548fa12645087629f833d01fa037432b86bb09b614d4296839f111e22344fa911f0fc21f9405487c10fe217248cd899b01c20b2c3ee864313ae111c04b91130a6226f41c4846d093a0dcc270821d0791190e240853907b2118c321920c8597136c88f87e50fe21f8c2ea87e10d460b2a2e4c4db073e27d488f87e10a5a037418786a50f8a120487e8fb7061625c412592070d4a3edc185897106560c3c06b81f30b92261c169895910ea1f6287ec6ff21fa275c81ec539207943f6223809721f1172606b86a509b6447c3f287f1111a223c7db830b12e207cc658887512b212742e489bca1f31f0405484fd09f243fa3e2c9f509b6447c3f185d50a5a278498091b2873f3e84187832f228a3ee43678efb240d0b2e165839f0dbd1716125916481bb136c06e85c513de260404a83291d5a1f843e2854490b70e542dc440387b2117c20145c581ba136c22e85490fc21f8c3f28fd71f8e1fc442d851b0b8a1a943f491431335171628d84db08ba15243f287f10fc63f1c3f08fd7229a1a942e28959061e0cac169835f048e1c544b8485b88ba136c2a487e110b640de756898490e7025c87e485b81ba27d242bc87313351f764c8918f13c11f5e75787111dc916861b490e881bf132402f40dd8a7e0c3c385832f05fa037499080de88fb4c6c87c439f8a36136c23e90370fba1f5c01985810b420e7c2e7836d0e0b1eac3fc40dd89b6470c88f87e50fe21f8c7e387e10152146c19e853f0d4a4c947d087e9131a216c42b8615252e1c4c045808909fa1c1438180dd259a25ca992c70b065e0c3c17e93218a5a4c82991c98d212625e2990c53b0e6e) (ReplayFast.packedGroup 6 0x62437a53a18e0a174a24acefd235a1adc99a849523bd4e7e1ce806c8ecf065403944138ed6212c3b387c7012e18c4209514189d21b3416b9140a26f44dc08d539d9636133a87fc32121fd4e6e2e3875922b94e66046861d07ed10561c584430829422631b9088a55b0f5c9565201a402458a9cbc22f06954a46948834ca0b341641a653958d9a0aea9c9c6bf21854e4636490d4a71f1bcc37b910705b54e3636490d6a69b4d342a34765863e1d929c5c47f240d45de3f891768c1318241f253898952447a9c3c5910de54e162ad85a70d6e1bca9c1c4e907a14e062118650a6ff165c96782f923a61a543bd9334a6fb04a409282b4a23b160488e537b8e160cdc17e535f8b4a1814106935ea6f3051491285cc97d72fac68952e5987e3bbc1d38eda9a1f1afc3934beb97d60e9c68752a182a2490c97248738c6621cc95053778b920302935ceb71bfa08346e6502b8a3e1a8c81550ff8e020c2481790ae96730c5486a487990f202343de90fe8e8b02643a24ab195e208cc5444a5b845e2ac24a1c0c115e108d64a1895f046a08ec52d4b0f8d522c3a524d26b1671290604180a4947f290452486a9147d290635286a714814b661478f889e8f3d1c0474d73839a35ca573cae915ea1aa45734b39920a1aa448f4b29a5b22ce43548b28958f133c78f8ac6a6eb3c7c20d83e4a03f1afc80f537385ea29128d0ce7f1b46056c6e650d9a3423bc26a8ceb90dba3ac240dcd51103643626c2c2851b09393e1378e549b1f363c134827f1b0d363e6c782731c9d4dc60c68f5490fb112443e47638cea1d8a9b7c10f014d3e2601392331f123be29b6c2ef1489362e0c48d8aa6d7079c8fb5369806e065488851278b12077c90b50cd840218ea85fc637013242fc3904f7b8f823f5c7bd84ad0e4129c630e861514e1430638090cca14b136c852509da24e0d2a439c8730f353ed684e85788fbb11843ee405d80ba054a3b1cfb50e0e4432297c79b0a5e1d8c7eb84a72181032e06580d8a28f0c8443990549eeb0d848a3480b9eea202a968c6c90e71397e96889b29b4316441c24d8b83ce04d20d7c603035d3536219847484db09b472f9369050a09ac6a6426da6d609b46d082751b0d09b613682871b154dae6958d2f04de34c29b4ce5f1a9209cc6ac4e5f85120a0c1388e5ea6cf0044004806aa6cb197491e53638cb648f29b0c77d0f0e4d7e0a2800303594d76322902722a14d6e2728550a6b30c842e3822f20914d5e9ab827d04e2395a9abcd5704ca353a9aad35526ae34cc1368d8ca6af0a0c1358d4ea6ab368c6ad82711cc14d4e61483a71d4d1ba62c786e90d614d4600980190149198633086671de54d3e1f88e20a40b1a9490250c98d4a43229a6d20101854d2e19b90d51e22133485981108cc7198c722865f1c81198e33186611dc14d261ec8463080d4d1e2be85a3075219942e753458b0204741b687ab0ef14d0e0ca806aa683111c97f533f80120292828c70b0a7640ca73ed26d22b1395673e8d8b1cbe09dc72a4e7da0a236841328e7ca0a3098c828533d8a7a406299dc7c11fae104a8e1cfd70f8218dc8e18720a673139c99bc5270aa110be215842f072e028299ac6b71b3e1ac2999c03902714cc60b69216a65f012c0ff81449a5b34b413a8d96a6030cf41678f00852b1b1414a51a78a32114c2a351739ade3a7413e8db4a21f120424286b6a1870c7c8b94fed862e3fb2394c453221e424a209c415082612b48614103888e21f43f091a70205041e0848107095e12c427d84fd082e406c3944abd888e2af48f687e126011cf6385873281130d843bc87ab0e7a02241b6482d87e220b2996c0250afa0fc488ec3a706d9355688e8f629aa335446aa82851a594c7618d902f24e53f16121904d23053efe28f86a91f8a129c7df52b7856a159c36892b689570c842554fff8d523ffa98dc2c306894c5e2f485dd1ff512ae7eb80a909554c06084810709524c5a43ec7c1015221f28b1c23d22c547b63b391ed0f8e129420a41038a8e15242768102a5ff146c2a350fb812e02a43e09079062a1ce431490faa553111c7e7d0790fc23f3a8fec01500360282420c6ad09c62102885d1fd05bd1aee26986baa1171b448854f3f8a72422a416c02f1e7d150628d854089e7110c279411f823e20b2205c40b0df543c61ed8610a1a31a5435b45c7865243421c4c2410b8e03141d78091071212b48788432a4f3029c68d50c78972431a906c3d9237d48261ec8463237f14b4203473b81c21cea54fc097012a2a7a787c0e11e1d434605491bf24193f3e04b84471f9e152427884ed094a041c8689122820712a408151bf812a4aa28d3c4f10a8d040e04b810308251cee16192e088fb025c2238fcf0a8e0c543f0873b01521f04314847ca2f70c1c1a5509189a609e413d9090a1fb090c8c1830724f21fb2811d02310c543b60c282548957041c08484fd0955403622c92089fa70b341a74fcf888e151c83c87e09edf0c449034eff812a426a53ec319063a29f255ec44720f114c691d92ff15791046223809709b2205c1c587e108221f04298447f8d363bea1cfc47f0a7e03f41cf81189d5b096c8834cb18bde1bea439c0a91fae1c9439384fd24a1215e2cb86b68a5f0c843cd87a30a5e3f5c7fa91a70955190e380830705863f3a23fc47f0c864cbc42b887313ea)))) (q (q (q (ReplayFast.packedGroup 6 0x235c8f986af11aa1a8c05193f888fb10fc055809b08fa244406088f50906244c1908fac88fb10fc055809b01824fb4385809b0db647cc23e80ab0136222c4478853046e43fa23ec311001e007c06c920710d910fe04d85c901574ffc43d884f0226213c21f852b267a1bfc04d86db24be12f405584db10de007400b8447014a152408887e1062a3f5c857888e887f026c26d886f0ade15cc2b48561087e4cf437f84b30d7e11f430689070a2e1d9445e460d81361afc99e86ff09b621bc28d860d116a1d9618f8447107d183699e86ff0c1911f604d84b30ae61b6c2b086af0156235446e86a308fa22ba306c09b0d46146c35f84db0a8a42947db87e5067e45da259c43f013602ac471890b280e249499e86ff013621bc25989cb088e418c7db80d306123dbc45444b38a2e249499e86ff0136136c437878910e111f6437856f0ad218dc32a8ef6888b18dc18f8726887f02ac296843f11c623fc437809b09b621c43f287f1003a005ca038a612816233a21fc52d0136136c437843f11a6237443887011b2e1f8221fc09b0d7e21bc21f809b0a2a007400b940b09b615143f287f10f8a217221fc8f30eca22d207fd40311d102ae05584cd21ad02ae19b801d002e39ea04dc09b087e213a04dc0ab01362182055c11701fd026e055809b1f42223a055c88b0e020c8407f888701364a2c06d886f012e4264084876b109641fc39284ad0dce44ec9fa88b28137217418c80e110de026c05588c3117e49cc4248fb3012e0422055d3ef01fd026e437809b06320cf407f93ef002e15a40aa801d087e02ac07f886f0ade195419d940f1a12337492a8201041a04fc9f6891d19d2338445082490c1903fe07f887a887f03fc2224411a71a223a081d33b10c503fe8e1888710de10fc23e940101fe18a4437844702061b2486a8315157a225444e908522024d02081c62910de111c0818895113a227c380840e81ff111c2b785730ad2158407f889d0c9624948f688bc81ff12cc07f864b113d03fe28d84470c9623fc46188931f9e0c8c467917911e2136420880ff2629224e22388e3063a3f3a325c6c90e7912cea0084470e0212cc7e792ff213647b419087e10f82192c38b88af115645e4458464b888e47b445944b38e02111c44a840f0c6e224a207c51907ae103c7bd87210fc2129c2a1447d8a7e11dc00b801d014621bc223864b0d921c2ca008d150966226447b851908f912ce223906f1f9e040c18a84b2a0df225430a889c8c9714fc23b8017003a028c4378447281a192c8378d1b012e226221fc887238610fa325c9250c96246221fc43f1115503647b864b11fd10fe089886f271a146c22385470fc210fc46988e30e02365a21fc86f0a364e34a06843ea82313a41e751ed813618dc19491ed020d44ee31b913aa803025ca00513b8c6222e221fc88b087e217444787e11fae49ca241c70b0a760d9c241913aa81f18dc1928d08a81b007400b940b814a41caa04c6a31201501e48586a31249501648186a31231500e35188eea803026444953ff822a213a9fec2c906991e263c487e2a7f736c466681c51c194fe604b8d26a7ef37f471681c11d654c9692791af24c547ce26f925ea38714b4992503f867240fa73dc0a50221365e8e188ae8f9f134c3e7464b90de15bc2b486570c62192c23b8ee69a5b365c8f9826904e634b26c2ce5510ca36146c748659caa09ec6c74445822a21ea21fc43f0a8e219421a84451cf6220a9fac4e720154fce1b1836727e314b420053ef8e164fb629b852720314a2e366928aa4b71c044134d97a3e6496c13382711b2d4a2e29b84e725154cce0c993329e830c947ed450b8a1e142c26746218c0216243108f412439316e62d8c75038e32929f5c30f05f12b96572863515154fa60f38f38a7cf14942a840338afe0e9c01953e589ce1bca9f1c59721a14f861af810f25a54f7e0f19256a7bb063c43a52138c06484a9edc0af1a094cfe003933ea7b325140318976a7af3fd497f52e1a23e129c83f469b8d360982921cdcd24863ada8ebc2312791446642387c72231444e164896ca02b4b844ad4a018d860b2412190151402444a85dc38b088218c48eb90baa7ab0dac71d4cb18d9a0b5c65853d38d9a17bc16b86faa7a31b4412d82b89fa708f47e94795822e257a14ac0e10f2a0a52658c4e71961104e2248412a79f138c7a444138642104a80fc2cf203d104e3188413012e041a9e6c22f12b54f2e18f895aa79340bc39243ad815a0eb2279c4f30ec213dc89e53c78d3e4a62816c33920594f168ef91aca7871b0c9e192ea833b0494091819ca78703842794f099e120c022d6c3db0811061e0c385aca7831b2c2eb86fa8e531464394511d805244729dfc4e30df54b4636484e9262e1bea8adc6c925a2456c39a53bd806e0362822c03f07011e5e822879721254eee2339120a77325740708928a6173ce498552258b3e173c3fb8777041a0472799c5a302d6173c9128f32a76f1fbc31d522782d6168c1d380290b0e4d1408e8619244d3df60dc8132806700cc7be53b583723c8a9d9c0490b4605ac0a353b1837200e409953af837247da9d6c04f00d54eae1de806c8e9b1ec43a680648e9301943a4874d0f561f7c1b686190b9d4de62d19378a753065417252578072495a9d3c56d0d6d4e962cb81b909c604ec29591dea747) (ReplayFast.packedGroup 6 0x406e5c88b8902ba2d327ecc3bd213d3f2e5c08bcf091a2f0a7bdd11312b93cb632e860107e2188a715c1651c5507ee0fd922c9d57121424088569cab00e40c7806a9c9f064409c4e2b8b464cba6f0c58302be168c2e74ddf873a01ca3b3c39d0ecd22fe1d388be9b9319ec37d4d8f8b1e1ac26c2c50d0902140c20383809ab3012c10a8140995b14a420341bd837a32b2635c1b903823bf46274c6198c231ac63881cb191131ae0f081cd1bc131866498de9039238aa62bcddf22ea06fc6fb4b859bbe388a0ddc1bb03a207640df8d7883772bfc63081bb18fd2bfe0e081d318ad1f267ac92a51fed1d463fb87f90eee1d4483b8001011d1da61838fca8a9b156c2ae864c84db116422e8afe8107043c323936f0a720d5c1369031083a020c19d870b0e7a1304367854d0142144c04080f90ed1153608783570232043c1ab8083067609b4818873d09824dbc2a687c88107020c9b7853904da10747ec854d06ae11a41298b85062231ac07d4b858902144a2dfc4810b7d0a86087811881074dbc136810f06ae020c5c2825481070a840918083021e09b4818936f08424394698835707a604c45c282529a63005c00e80a085434dbc1368421010634c46ac82a1033e0ac4159850a9ab3043c13683570a9e0462698c26d021e4a741ab936f009a0464232806c9937135481442a185420a8c2854c6b821e191c94e80d8970b11a408c42eb8e5e144a136c35726de043c13682eb0232149c97642eb86ae043c17581188ed3098417f44b788aa117457e42eba6de09b439784290a72149c2a884b50a2509b60878357067609b408c88350a4e154425e84bb0c8e4a7406c82eb096e1da415d82e701f50bae17580fa87db0fb465e8ed107de3b62213c539097e109c28949f9833e09521f6c9f91dca0fb466649f987d60fc4662442f9bf23a1c74c811f195109b6087835702320d5c0879339106a0cec14b8647253a10bc12982550622062406c86b304d910be1ab810f0a4e154425a9339106a020c217936e8a970d347d48724885f0cec14b8647253a14e406c86b305ca062433e84290a260bac1364083821e0d5c2a5867b18d6043c9b783570a9619ec33b89f90106093c188810f26de0d5c2a5867b0cee27e42178083253a04e432380d904da206c14b82dc9037206c698921f1a5e09fc6ac442f885e1aca4fcc835023121964fc8d8f1ca910be2a5867b06ae043c63540838bde176c2f386b31166020c050842f002a0f7c43240838036020404183d30c2221969ae8579113e0cea2a5c35704a60c442a5464780260064050454b9b9203dc2a5835704aa065c1298f99021e4dbc29c86470676326c093808105ea0bc40d980a12032015415d8b851ef5191e1ab8255031a094c0f8810f010202841ab936f1b9203dc32388650a1a1f2408c4b85831a065c2c789f99c9e36123e4c05500b227e43e448658a721c2c28984c10e79191e6e480f70a960d5c12a818d032e094c9b78539021e40c421485a71166396c39786470a26492c809858f03e20bc44328d8504d62e1272dcfa303e1396628180fa9b930d5c0878dc9023134c640d921f04ee09ec6984dc98a4e0d5c75082528f931f2420e855099370d5c64d4d898b4a3e2264dc255031a07c41294c6ba67204622a5c35704a6152c79682548a9740d41ab8255031a065c0cc815704a606e47cc936f021e152c820901b08520bc46358e7904ca396a635c58918d6449c6c4876d07de1ddc6e44c6b98d62f746578ca11936169496c4d898b12449c3b687750eee1d0c6e493631b1137267558dc91cee308c72c85a5051e48ca80dc081085e0bc480d8b9f04ca2ea2820c54b26de14e420e8bbb1f09152e087808106ae4dbc282854b085e153408c454b8a06043c04080a100aa01641ab936f0a72169c7d18731099e152c08c503586ae09540c68da2a03714e42148f848f0305043c087ea9fb3043c1ab81189f9f1b34364833a9f6f1814106807d22c21e040d64f8585ea144a7bdc6d11f092aa61178aa89ec34a146464e7b812a4a3a439c32110e5365e1bf912b270d342628d84db1fb242f2670c4692671337608a88b2961f005c00e88e9022a028245cc113116522be45c88d9046622ba45cc243045e22e255ec3a706dd247633c91b88a5f0c8429748bf80524d1245ac233117d225628f88b4806b00d444a44b38a4212ca489c1d126611f3e28c87ce823f073408f43718b1a0dc20fcc1c103f123ce36493e48dd31a4437448b386ce22ca455c0eb115523a692c809a91c71434856460f80724f72042c0850c1d2106294884091af416c04d48cf845e089c4af414da6fa0532461c50520d122fe04c92a28337066c94448b589ae410208fc603023d22ce91f809a91630b3c98648ab80ce4a021b8c03506e11c86390901b082922a62ad85670d96177c9df86b6902f480440b48a1848640d41a684f122d61e8a44fc70d21152276296852b070d22562c691bd0235224e2c48ef883f307e403f924690e309c413a8db490df196c74d4863984205746cc485d8aba4e9a429d1fb1a651f168f789e308aa270a3b2c6a5161d18362c4921c896710f4956447d848a3d840a1439b873a0e6a21fc31f21810376a04891081573b8477286591dcd026e21f80ab0136045c06e887a887f02ac07e809b0db621bc2b9801d0ac2005c21f847d11ba)) (q (ReplayFast.packedGroup 6 0x287e8618fa9143d1d1622485c30e890eae35185c308b60eac1b484008ce318c4338880f0f823f5c85d50cda3120bf221cc06312b1103e21c840e902f116440b4ab1860e25ba14ac3270529296e52d8ab08b4b16948664f8982ba3e2284cc50d2131255619e8954a2ef15f48bb4aff83b22bfa55ec58115794d1e0b59346a61f1c2c9eb5113804e444a8bac3f122e9244e2c1891291c7142447146418c8218f4322809b0af10226012808890f3148443c530981024f82912c16b24494b6e2839308a48b0c449b650998a0a4dd2461c50d118512562cb849496472c8c36b9098a05f02bc5f84a35862e284a506ca0d013228d254fc70b20e649b46814a3b953e284404c8a3a89f318dc18f822f281a40bc9e4879b095a13e496d44158c6e1052308c63f036618428cec5390dae4c3a210c421099d10de1eb8436a1470d941b39244965740f47e1421f827a087a591c3d31e1215e250fc31f2339228618c88a0942b114c8114437886e428a18dca1f06360c5c50a4a71965629c44b74a55845e2952559cb2315653c1e9a88f06965b14f4596523b863e48ea908c22f12fd46de322910c965b1b345964fb58902210429483d31f69440621c9101236d446631b9119242144068808546a82f10b404d536f8c2a4dba940c525250150564b687bd138d281e18f8a0694af0b0c1668a56a8270c7c18d8a78a81f0c5c9cb540d863e4e5a817d02f0889502e11b93cc94cb2b3c532813f155d502625e84cd0de5500e16b9134a47708bc90f4b2d965a41ca503c33d063648ec50353879ec63ea49c3540188c21ae202ec4cf0b6a01729ffcfd72195207e37b881f0df5142e28582fea4eb49d40724a1f943e0c7c50351d78c660c7c38091d6a5ef18cc18f91d68f434bdc3d04a5b8486296a1a1cea3068639fa9f2d0d727ca4f729fcc52527db1184835536784924d9a9f2c6d316bd365678382608dab1b5419c8d94a7bb0cdc7885159a1ae0cdc8ac53d7866e0c029e2c2c313314efe1618992a1170d9c84553a78ace4e9a7fdcffb22194e9e2b6864ea70f08c418b834aa6df114433753678bce1a1a940c46f080d105604c84149fdb0b247f64b2d884e133a3a2c38b0e8918461ef8610963318644b74aa784664a02552c3910ca92a6e5538aa5163218cc54d4b2b94e218645954aa7954e2cb2552c6370c622a929aec56b0ae2193a9abc51105f54d162f78684a66b34f4341840707b24cd2938c5a70df53fae7f59270a67738b41ab8ea28e8b08cc3a24f0588b63c127f3c45d1fcd4cd61ed86549217242c4848020a6630c1c90f501789b61afc1949016a65f08ec9a64faf9f5e298298ac5930b2e1be2986c60b0b6219528a4c279050e4522922c4330135477e9eb883a9aab11746aa51bda39210ca73ec70b0a7a0cdc86b8e7d1e214136121904ca26f18cc11891468e4318dc39047bd89661ef44224ab7810a3e12520c52309be44bc83791bc906f20dc5928635156d20de31992448f93477c3e48875106d109e02c84bf0a26109c5204371a26e0dc2976cc291b4605cc7584d9399663acc0e68dfc9aeb2524161894692ab22c4166895498b735d46fb8c5b038a364a80cc09b0a7240628e8d1d11cae363413f8e74a3a347446cc82731d394b866658275193937fe0df81cd1c3209d47234dcf897212ec2dc4dbb9bfe373c0fb8dba9bff07d40fe8dfea5b30d941b3842b01354ab630586549c2b10ac709d0b3229e10b269fd191026d326e28e8c9a9a7b1a0c2d386869a770ca44f44c779a7631dc69e4d3b9c2631de63b827904ce385263bcd3f04c634ea630cc61037b31dc95681bf03794ab663b8dfb03aa31fa63bc1d703b2070463b4c598b26478234ec5750da2008412e869c837706ec62c4deb89b6150a6c0c1d91bb9320669a81d9189d315e6f58c8103b2382a629cc53037e07346a04c5398a207046294b8598ae2e126b9d3c51fed31666c08c5903be35ca62ccc59038e31c2852d357214a34ca951ce4903be32625cac1d9172945ce8b992a304fe0a0469952a39aae0a246cc417f82fe3d528e0d1c118694a3e11180bf0166311a0e8c22323f2074c0e88ccca16b156c85a528b88ba19ca944c04d26ce0292942c6c50e02038485b52818b8e18cc407866e9f170be47c582fc93fb294c4fe832914c9497e3b5884b1ec53e4e3858f92a4b31b2439a52559f760b82928c52909c63fda844c099211148fe29491288dbf1f943f887e30baa136435d83a70dbd48f63f091a6a45b1c2c1804d81837636046f481c51925487e1a5879b0f4648067eb8ff525c147ee8179080a3a309941348db49aeb316c0e681df1ae939f62608e7ca38f49b408851bda4c63d948015145866e45128d1c04d084645528bbc659247945d62c3802f06d9455604080a49417455418f832114154556549831d146544ee2118474a227160c0b98ef88c0b181410681aca1cb138c1c247ff824e0bc43ff50c18a5240f285ec4e3099d42be294906a8bf3164c0c685f8a15b45548d184d313c93fae38387091fd6471a852cd9904ce3632820d2a52081427e0a582bca13316d415f508589c64212845c365013634c43228432a10b41bc35686f2a0df16442c78ff6a0d31b2427387d50b1e1bea831c4df0895416e02b91d0a0831dec2cb9334a06b00f409c4dcb8416084c6e54a55847a2952814d25120fd) (ReplayFast.packedGroup 6 0x144c7c282f31bfa39843c082651b451e060dc8157031605e46148dcd1d66011c10587808097020c6828b0304a606e414688131cfe055c2938a530282139c36686fb21da06345078dcd1b46012c7534a5384a606e458180830292341414688130a4e2eec5df8a071eb2283c75890e11852067c1d482b305623abc2a78419099d283e2c88f6501f5281e12981571d4e0d7c6d1804b0f3f373487681830e8d0d7e0c5818d0e8d012e0dc811b0eda1ddc0254141859e26e2025c04b06be05020a4c28d102639fc0ab8007008a03ac0a483971b9a017c0cc818b1d62368c83b87790ede046c753827f20f63ae2107c075041e045429385310f3e27f641188c3814e288c682453186763a8c2988a1714120c94515479f960601d410781150a4e2eec5df870b0a261e7c3ccc70b0f311e7e0ff82df1cfe3c0495791f5285224ba107c1150a4e2eec5df831b0e16144c107882311862adc17f8161221a17cc479860900323e32107c52717762efc08a831b0e16144c581820f0f331cdc86a841b09761542107cb03022a0c6c19e85271776083a226d2dd12610d7e10c8eb708362bf218dc33d06763a8c10dca0714fa0c6a107c16103ff4ce47e78f3e82c30cf416f93011cfd01d60ff8161041e044c4d2821b152e0ccc089907301d22eec78b8e2d049e0d7c36685ed09d21bcc03a906522aa4dfc0f8435f92aa2c9a10dc113066626947518fa106be4f4ca01914109c644ac7538a8f063e086a1afcea31f420a341af87991c5a11344fe8e7e8f3329d411b93ca889b055c32b8197030206540c48eb11b9a30a46d185a324661df43ef87991bc20e741d48eaf0cf211cc7598eb7081a085c300863a86bf09245514347873a11ca107c161022626940ff816106be4e341078f171c5a2eec5df8a9714ae13a49648dcd14ca504c75183470f363f5c0418d05089a29e456682190e024f22226d31d155a04fc9398a62841f4e3450785ef1d621b6c32b844d041e055c5dd8bbf030206540c48dcd1852368c2d180490b0617349bc87f70eee051c18b8ea3010634141058dfd05e24dcc07b9354889b0924716879f045e2abc3218aac841f502c71641ff82c2044c10790731f4207fc5758a8515de2a743198b311d5d07fe08981ff06663a8c7d080e9051a29b40dc8aa91c5a204c73f89fd0d9a450415e847b21da060c7578eb118520ea42268b0493fb27f418f897e93fb0b3c59a4813832a06240cb81811852368c7588dcd0b06168c7c4420f82c229b40dc811303fe204c36d820f155238b44fe8a0fa77e39fa4fec157032a06240cb81811852368c7588dcd2226160c2d187750fbe17441ce83a9283d204e089820f06bf4efc409420f82262bac56b8ab9150a2a741198eaf041e2bbc3198f63108e205483e8aec841f4f748dc915883ff09541078e2c82c305840ff421b960e2c520b0c119043624e453981610bde25fc04a8d0523c2029a0b0ca970bda13a40b08d05253a029c88891848457341420e8eae84370464111824d26762a5c4bf821b1f4245e449c83292859086e49c832906462b3c7dd8ac2842b108c5af420f84562bac1208a5883ff0464536820f163105867dd8e2d02c23a8c1af82d5042905865dd8bbf062a0cac98892c91b9a07fc0b08a52841f50745368bbf0446091c1ae933b152e39fc1c7820f253a4444614921113fa059c0bb8dcd1f323ac2107c35706ba39fc111933b14da091c682927f13fa25fc107821b1bfa3adc0f18e54842b283c10d82152485283e5078e1d155d49fe7d0870b2542373410a829114f148467dc92bb0e1612ec81888e30b7e49fa590cd05015e32ca57ed4251d5d2a8e9088e2c952f01cc4a98ad918512a3e54b8a8f06d62a8a3a3d3531d6112de75387471965113657e844d096d2a7622a8ad68c6b18d43198a9c8c6b2c8431a8aaea83b11dc757941d162210f458e541d88ee3abc22a941ca5bb4b744dc5431933a018c4a4542f9262018c493514d9266113c4984a23a29a288c04c8a08a85b2c540608b3495872b0c0608aca964f0b9473f4b07964e0dac5834ad980c626d24a1c94315b150ae54080c1151150a604a82331c5a020c6825427933e03044d45425816232ca539ca731385508e4bc80c11305508691b8dcc94db29b4759541f88f63abaa0ec477161611247574afd88f62bf422d8eaea83724cc49b836b12612c0e58184751d5d4c262909322a34301cc05c8c289cab39fc6d191a102de48dc6144b31a3723ada58cccb303de07cc71680af017234146149309009a3952536ca6d16622c6458953e1938624e4539c0c113c929b69f08a730c2a29b2a0cc1b904a54f8630b861d16212a763188a9ca2130c9488453d7a7ae27b430e89c4a7af185c30c89c8a6eb1aa48c389f095e72bcc30b861915b92bce579861d15b14db630e8ccca62339fc1aa8ea29e1f0c9c7875011812e4042570cae10c6618c45414ae1a6222b82866c3d3219949ee1168e32a2db0c348b650618da2096c83051c78c6e10f404c927aa187026421b4af1a66630a256dcaf10c2a2b6a84fc615133d28d636b909e9407280c18f8a04943b14f48e3474b946a2872032c13103e5009e01380650e96444a75ac3691d691e7e1178a788e8f0fc475944178f361e743cf87c11f8e1fc43a38417094a12b416550bb847e24b27d4c98b06d62632338c5c30ce1))) (q (q (ReplayFast.packedGroup 6 0x3412064ccb3029201ec1078eaf019208d4716804b0a7e11cc9ed8039009a47840c9806e846b03241078cb300f60524030804b1b4607cc75983f11c5a076453584d90cae3abc2c3853f08e602bc806840d1a0a1f9421191e10f663adc2dd86011e5a0ebc7108801071a08b49db422b82fa48d20dec5a70379083e659807b03ff02f471641bd832641720d7c0b91c59052603d80f3837a38b203dc0c90cae01ec659804b0a7e3acc0798eaf0cf211cc75b860103fe368c0ef81af1d4e00ec83d807321b64384124824d032a05244af8e7f226a3dea0ffc18b00e506be659934f02ae01ca079c1af086a012c079867d016211642238d0515f6020c3228a8d1d462c04194831f145a044c56840f3833201ca064ccb3009614fc23d8eaf035e09b203dccb303fe3acc32b8c29009614fc05d8eaf0cf619e475b807b081a11ca03dc6011d62167c2be8c2900962ee45de820f1d4e3d646d192ed03be183471086211d9e1db43b987750a320fa48ec84d907421fbc3ef87e10fca18e431d85cd1fae1afc38091650ec213fc064807b01e5083e300859f0afa00941f883a7265a23943d487af1eea1fbc40387fd0c72187c2e785cb0d7e146c0bb86a120ad081e05d8c2883ff30a4659804b0a7e11ec10241af87de3aca0c2c3ef07e23abc03fc3bd1d4d01d675b91a31a09012e03a804b0a4e01fc8108185035e07fc71641af822e093a0c2c0750096149c03f902100e630a40d781851c5906f60c28c28835f092c293902100e6195c75981af040e37f40de8c291b464bb40b7867b1cfe4ce417242079852078c9768cb30cf6081605d8eae835f3acc293902100e630a432b81af1bfa07c40decf591966047c75341af9d6606e429390210cae078c6d18cb301f6162430687730eea1ebc3a187df035e3ac49968ea70dfa411475c88350cf23adc2cf880d0d4a17320d7ceb30cf619dc5078eaf07da4d8c75b407f80fe09447168117046901fe0d7807f03dd06be03f8e2d0a4e06bc10281bc83ff468465941bd837a07fc75142058a4e045c4118115118507fe0398c29016602fc9ec8d051d5e081489d8eb6837b2eec5df8ab71f0a208c0398c29016602fc11541af80fe07fa0c2c0b9196501fe08b8254809701d402581150a4e01fc0d78185022e230c4af84690aa212e49fb8e130d0506160d7807f0a4e408408a8bbb177e06f49b988251d46081c0c280fb039e4b2c8d541bd835e01fc71681bd279906be03f8e2d022a06bc08b82f3118506be03f8e2d0a4e04545dd8bbf035e0d0c103831b1d4638b408a852717762efc759835f0a9e11a40538d050406083c04d92b903620214289870d05ee07cc097813101ca2c8a1afccb1257220d445993671a7a1acc44f90cc840f486c10342f388d20ac665980bd1d5d06be5dd8bbf03de149c17a81b3156e40642348835267215449b38d3d09761acc3ff407f8a4e408408a8249049a01fc759895f035e09fe6fe81cd196506be4af8bbb177e20940408cb31a0a077c0d782b080ff09242939021022a01fc7598ea304fe37f417e870b141606140e381ae84ff3a8c5dd8bbf104a1b045058cb3030a077c0d7cda31eb20d7a0c2c95b063a280a03fc2490a4e408432b8bbb177e020c9b98d051bfa3acc03f81c71b46062c0c681791eb230a47588dcd26a615f4799407f80fe055c4ad81af04161e0c6e68771030a05e40c18eb11b4630a42be921c841f37f40dc87eb03d61e0c0bd8191031e1cfc6e68eb1023a30a2103c70b20650586167893c809701d408b804b1c5a01d408a852702c2208c0538d051e56288a0b0c04b1c5a22bc03a81150a4e2eec5df8b0302c207fc10392b904fe083c27386cd05ae1bdc37d858f0bbe0f4c28982fb07be3ab2103cfa1160622bc08a852717762efc18a82f309ce4ce436682d70dee1bec2c785df040e34148fe841d1dc5081e2c78bbb177e081c2898f850e1e0f4c6fe864d024a372c4564207977e0f8484c8eb7040e3acc32e8a8685e7296c1078a21141228947828a2a83ff3cac71641619606012c7168075022a149c5dd8bbf02c214c438585130f3207fc107827f941208cc512420f928608cca154161960601d408a852717762efc18d870b0a261e640b081ff8a4e07fa025c075022a149c08b804b13fa012c03a811704a606e4107828d10263e8408a852717762efc1798ea32572142c289870d0e1e1e046828d31253a436c3cf8eb104fe4d4c5698a2084ff39fc7ac907b1b4609fc75c479fa20e29048978ae71d711e06581825303720a344098e7f1f42024415888e902921e047ac8a0f21c2368c7588c29033e3acc889814b0eea19342bc87431d6e165440686f51aa22b6a3c0c2530372055c753835f1b46046c3b687771ab21e7a285c11725722c0c08a852726ae096407d850b1a0a4a7420e883501b1142e58183e106ce0a3412981b901220ac40a48a0725264112179c11704a606e414688131cfe04542938bbb177e020c68282b114a60bca158ca7f1441012e03a811704a6083c7d081150a4e012c27288230aa219440538eb71a0a0ac475183d51e390ac614681b902ae2eec5df8ab71bfa1e047cd8da30f061dc439f811b24523a9c6e683b105520acc158850a80973e8408a804b1d460f544a0892b1276475c49f404b822e094c0dc828d102639fc2938bbb177e020c682804b05e7) (ReplayFast.packedGroup 6 0x37342d181871d5e101433285991e864f7c0dc8dfd0c06202c3118d05100a01343fd806f073a173a0c3d2371b9a062c33c807b1a0a023c6fe81598c060734405408f83c6094203dc423251100966598205011e3734659807b00a2032433c804b1d6601d47588cb3004a000c1f38bbb177e4e041798dfd1e8a1d4c39f87ad023a44741048ea71d460ff41ff82ea811f01440648cb3000605e4910807a800701d475880c900a2368c00192ed02be5082001c04b00a2032475980751d6232cc01681df07ce449c3b687730eee1d5408d808f1bfa000c03c8d0501e63abc05d8c29246e013486280831b9a4d0c7519077052239fa079c679206208549c085af21ad01d675980c900a2012c33b85a71966061c07985f902b2014406481570b26074c6fe85a70cee17e41ce804b07ce00947a287530f5a45d403a40f3830e01440648e5502ae19dc0794187809601440648cb30b4e19dc75981871b46164c0c685f903a637f40de8159985205641e08404837b012c1f38025037a1d4c7a241d383c6182c69f41bd873a1eb48ba80bb1d4e0eec7574187809601440648cb30b4e19dc75983e703be00b489387730eaa046c0478dfd00f22d7c6828423215e3abc20280bb241630a20b6c19701e70d7412a40c980a2032407981b923ee3acc0a28da281e703240dc8eb71d6605b413f8c291d66014402583e71ea637340c38eb10afa05ac0798cb303a606f403d41d387fe08120dec05117762efc1a14187a6e201420b6cda31d6603240a2c1df196503ce614836d1d4d032675b8eb300a2012c1f380c91d6245dc40088050efe1eb40798145185205b46e681871bfa181403e8cb2830f062c9ef81e30b2e166475c8ea71ee64bbc6ad416d8072062c7a98dfd1f3607fa0a2c0f31d6e012c1f39177100e1d5440287ad0ff620043bb8bbb177e447475381451b9a4d1c08e8eaf24d6085c1fe83ff1f0a3a8a0a2c05100960f9c7a98dfd196601f4012808e81e703cc75b411b805a3dfa079c04b07ce45dc40287711b46444c61488070eaa1fec40087770cb218040798dcd02be3784914811b073a3414753804d21c103ce6d191131852014402583e7030627ec659802d1c42023c0b880791cfe341414c936926a9032675980c915e201446598eb700960f9c01280f3031a078c7aa40c99d663adc028804b07ce368c659802d019203ce6fe807d011e1d3c3bf8f9b248e34147cc926a8193012c0288eb3019230a46598199028a341405880f2828b0664026915523d601ca079ceaf078e01ca064cda30b123adc65980f301923732079c05102ba48743b6877722c248a410b8d0501063a8a064c0c900a338b402882b080eb1dec75340519d6605b4758857d1c5a199c03a80f300960f9c65981d900a23adc1158dcd02ca168c03b8dfd23464f6a028ceb3009603cc03a816d1966061c71681d91d62199c1f386010b3e45dc40087770efe1fbc0288dcd02ca0804715935f0b4a05146828dfd081a01148aa4051807201440be806e830f03cc716823500fd05b603a933301e505661e381bc80eb38b403a82b080ef180c0fa917f26c101d67598e2d1b46074c02583e7196607cc01680751b9a061c758866702da244c71087730c02180c3aa8eb71bfa023c03b8f3a80eb00b471681d30b1203cc02583e702b2224c3b687750efe1d0c9098074830f061c0794075815e4d9403a8dfc86db4d4c88e870502910d7e1dd8f58837b19d40de40018b06168c6f087f70ff21ddc3b7814500023be2153cd7723c9083e15384ce83ff4444682418583ea168c2e787df26c1052632c922a80f702b4682404b82923a9c03d839d19663acc02583bd00763a240c28eaf041e07fc0c5877a805701f43018d5b0c4600ac7a6420f9d623acc75786651966368c0ef81af1b9a083c0f9868714dd083e0588d05030644420d7c15f1bc2342c893404b9d6632cc61481af02923a9c659807b041e1664020889d18520e74025853f17762efc1038eaf07763ac42be93271a0a247475b8659068637f49128dcd02f21dea1a1c1e3063702044124207840e32ca107cc29035e368c0ef8c29073a012c29f82071d5e0eec75892ed015a341448e8eb70cb23b3a0a4c07b196605241078e2d1d6608d61ce81850b0e45d40ec87af017a09b405788071d5e01f468282351bf9083e759820f029201ec1ce8cb3030a0c6c75783c71d624ebc8ba87af100e161c025853f04da45dc03c8eb7123a341218dc31b0372073492b8dfd0aba3e440588d04863745d43d788070b0e09b49b1807d00f23adc6fe8d0505e7078c859420f829232cc03d820f1d6509b60178f4706d9083e6d1858d005e0e740c2917503be00d43d787b1100e1d5c047807700fa01e46fe8d05046a3abc05e8e2d041e4b4a11ac3c723463ac48bb8eb6841f055c6d181df030a4d8c75b92371caa044c6e682e504aa057c2f68eb0829332cc61481af029230a4659802f00f60e74759858707e245d43d787b10ffa1d5c10781b9039a37f47a98dcd046a09b4758816b0b4602b42e78d050cb242cc75b426d8cf60634128423586d24dc41e6420f809614fc056808f1a0a02ec03e8eaf1bfa24740418f5303c63adc7518dcd042e299a0a4ccb300f60e747598da318520fc40ef803525da05746e680c9815a3e64682407b996601ec716814901923a9c01d80af21b6)) (q (ReplayFast.packedGroup 6 0x269c181939106221c2c4ba80a704a60b9c4af91310466334c672861709e213f413a871a8c63269c188863089af0eac26b93f91342194c4ce87451351135e1d589a708de04549fc89a1125e194c509899c87ab0c0c7d08a7b263626621d5c4d7075626cc08a933908c2195c18886711016275c4a083d512e119c608a87ef13e90eae26b83ab022a4fe433889f1127a0c4438e46718ca6135c1d5811527f219c47d08a0b0d664c0416f8e9d147e28043714671937624c4181831110f90eae26b82430ca60c0c08a86710fd60eac9fc89d313aa1c544eb43ab8a4a24f449f893508c20f6441a83ab126d1fae4de89bb126226e438ac32123f519c612184490ca62044338841313e627d41888a0b0fd61c544b84671928219c449e47eb947e104c3f589f2902326f4209893089af135c40889b38a4a4ce423086c927ea139c29b83110e161cf49538253140e082c5ce8fc29023135c08a93f9141627fc237881089af045426b933927ea10d423089ed13de24ec4e8832120f21e6c9378893862225aa26bd3f91416135c18189b313a627544eb8893139926ce4d9844309ae025c181811506221c8c23792788e4727b44f7872312d5284e221809724f1135e1818115127a24fc4a0893b08de20d449b816109ad26ce3298303137a26dc9fa846f137220d408a89b312620c8481589ba941f442c48e8e9c9417149450380f50e1a418a405c3030fba202a503c537106a137c07a85bf07fa394a501cd27015e39324ffcfa10d662ca416f93011d3927f605780bd1a3520467d082df2602029c6548e8f016233f23ccc53f022a1dba28fc51f0f311ec63d889f0901b185c30e8a368f431e841a5472386421c04937879b1fae1c8c2588105102220323cfc79f0f3927ee11b8942931f013c0298f2891270c8481548338dfe0c02318c95f135a26ac49789a1106618c44494955928203044e54943a5f224a248ed19b1e01244e5708ae4864f24bc193898891cb427c4d547458e8a25d21d5c51f0755041630b823925ea23940824843908641fa472c4f12001230e0568ca29167272c8eb8978916308dc53748ad8d52326c4de42b79266058449e89ff056d1c56167871490fb090c38e86a5059e3eb41a7871506321e6c4b2895d24ca21f238ec96d13a6112438e48078d4a1c5698190430e291c7640393032602340c314871d112721f440743d587aa201e04b84490f361e7444980a921f23f1c257880722790f561ea926e9127025c3cd879d0f8243e47e3889322451f263e489ea912713b480748338c62112438e47dd86060c443ee832123ae24aa409c61526111f76121870106964f243cd879d0c6202a47eb8fc70fba24d4380902909e2403c4b247dd84860d2c3ce8fc70e024f2431487dd125214dc7f48715108a1a7c44f884d126e213c4998fb5072a50023eec24306961e6c7eb907f09621e747e380a90e024f2431481092052024427887dd201e44e49914811a5e2451c1a586290f361e740548fd71f8e41fc81484b109e2042499180910fba4f5c4b5480d81523f5c83f84b10212025c4e848058486190c1a588051319202e321824310160c84496480b8c861c049e48631131d201e278900e900b18543ce8fc726111ff6181893f0eae26123f7c93f13da104c9fc89d48fd71a9c4f047c9927603044e247b19392030449f4225908a089494f47af864220f43d2926f062225b2165c7010d7e4bcc16547ad89ae27023cfcfc710891e6629089c08f0b02dc05e8bd68f0302ec62147738a7e1dbea13892e8eaf171c3cd940c89f33c7449584f912691d5606089cb1022272226bc51f0d46135c41942a5854a345c05d8c4a854b02d40568cc2841f0a94107470580522af2360c43d08a62b7a33ac4850e0e1cd431dc53b1f0918e631d86390ce91ad601c8f6c8d430d941b394168c7718ec622467599ce02c4714463b991202dc655441d883a021231cc0bd015e340203dd02700f501fe01b807e8c4f1a4435e404b82e6012a312c1b9036d183633a860c8c4318942aa862681bf133406f461f874e4e8488e447b873a11ea306c5a70429181e0278f0a8c0b00e443a4133826a04cc2ae91908a0f141c7b845cd8a0e439a2e5c4e927063f2455245a589d201ca298c6070c99142e1008f9689ff16640208f6d049204ea206cf4d22ed0fa603e826c87c309f46c382671a5d09f6132827d1a910f7e458895513510f062d185830b9a342c90b43af9cf6284a1d0c48121790e367548d9b03be32aa1b6c45908862c2a179c60b21e90bae53889c08563137c3e4427f8d6a42d432a425180f209b211ac5a30b9908ae37684ce842f169c7d1420b8ace16bc9c2420591521bd2100c53d273907fe58d811083a716bc32a41bda1ae029a0c3c5a70b2617ea08dc3bb0709032616b90e28147039415d408f8d9a0b6a03ac0a300ea3daa03fcf4f00d501ee2dc915080eb0154051406f873a11d2028c58924321832025c3a7006900ae1ce8382804b071408d400380a2012c1f38eb300ea3ac42be8cb3000601bc0ab8025185201ec75784050cca16647a193df259e06e40158dfc80f703240288025185248dc6e6800300de055c0258eb319660f9c33c807b011e34146fe80790416073492387850eaa3d14017807f00e501be001804b00a2032475980751d6232cc2be83e7004a30a491b818b0072) (ReplayFast.packedGroup 6 0x1ebe24493748e47076439147ada56a3f623d0c1011d651e7e0808e7e8f331a848e64523a6022472158c523056109f613b827c829315f40a4470f81d64c12308c70f0c211d660748b2c8eab182c3ff47458e1e3c22391cc6b15fd1c761988f928e3714f454f469d8a324402262c5730d39109e26284268d1f05746c44671915244b2297c233251514764c28d5513e913f641b8ab31675127e190849e89e3111c56a44d583a24a8c8fc44b39062480441d44af9906077c6bd449f8f3614bc0548fd709e213bc929448f9a8238e42468e46886f049c8b7811080bb1204271805c87eb14b459543d7a34e3c6c8d384530fc61ee487943d5837e38321d5c61d1995040608b810084a70b7c48e8c5a846f0b7c9808c5a843b03044e94101875608740808253133e269c18884b312bd040624f83ab2672087411b84750202149c36484811e7d094e1d582530202127c36482372672087423a8527086a0f541eb861517a23cfa1ebc3ab0a3e26dc4ed84d506d61aa424787d30f764e6444943d5893e0eac99c821d046e11d429381010d9227141888f3f04861a3a129c253093e0eac99c821d046e10d44ef89bb13da27241b58243130a0254061831112dd094e080849f0d9208dc27383ab1b2e087408a893f283624ec89f8932846f094c18183ab0202127c2739339086a149c10e8823046e26ac07a86c90a6e0f5c729900307621a7c1d080db133e269c4d0852111ca0f521ebc6c90a3e267c4d389a11346239404b90fb0d5220c41ea871b095e13f437f913087ab025c87d83d71062434c37f871a84a704544978237846e149c41183ab093e040410e9339086a0454364830307aa029c79583f5062219c41298c9314d233b21fac9bf12f243ec18e905487ab08dc2938823043a04541d5893b126624d445a892a875b065437d42378a4e208c10e8101093e4ce421a86c90a6a27b44ea824321f61e6c1ea421d8a4e040424f80f5267210d408a86c90756486c810809b043a08dc8429003258e1aac006870b25d108de90d89ab133e24bc28f86c9133a26844d190fb0d520dac26a9298843b04042939021093e03d436483ab043a421480192c70d560034320864a843b149c810810124364ce421a8115075614741d68237043a0fd44e68717012e1f2c3b58fa125d626421fac21d0d520dac64d87cd0fa61eec080921b267210d436490fb27320c444b2421d8a4e4084080921b267210d436489b1012e43ec3ac8311043a258211bc3ab09ce045499c84350202486c2939021075a026c3648303137e21a487d87630f361bec1608b39068a08dc1888962875b24c4499941b126a24dc26a86a919360fd43e687d30f821ed41d684368a3b486c04d84350d92277c4dd893f111227244ea851d06d613543b190fb278e23ca24fc71d0a4e04041d58537090220d426f80f51052159c2b686cf0e0e1ccc289841b213200247de849e8e3b1c8c38e81011f420c4416f8f0104a6296c71347238a4e04041d5921b2042045438e8fa11352271c49e89971372274c8d28319211d1c7608a86b30e460b7c38e8ae7141d1c76359853f0e3a0b3c1d589c10d4e3a72391cfa102011c7698086b3018228fc74e44f389e6424a318cc990c623922080c117020119c69eb861512d513e68398d948967094c95842b7978a2f441f88b68843b02347d34101856e12cc10e8671020213e2338c3ab06221c72080c10109ce4ce421a8115060619c41908101022a0eac18183110e461f7440246719276090c4098615263a20e441e892d102a1e9436686731fde0d3a27cc1150ffa26aa10ec101043a12ce4fa86710f6d087699c84690a4e408421a81150e8a08744ce892f13421c5c3e187b9062212cc4af421da67211a429390210ce213e4190831112c208744b244f9a67211a408a830309f11d1649f89ab13762754190809720f20e2c3ac86e722c64a54658895687ef08f482940c3811a186406187bf07ed1c764af8af325f51c568178be68dc730cc5f383f1187919c6046936c8c630fc471d44b182be300215bc3ab056e270441a84350a46040418184b1022a267c4e589330c860c844c68631204211a465889af137e253404b823d00c61e82318c3ab133e272c321898d020204543ee89c489630eac4e442b7891204041d583031392147c99c8115133e272c21a89330d520c847ef8831107a41e43d289bf06960c4423482431161040608b8100843b0e2c38b86e70f8e12c4423907e82c31484165410182020eac3cc410182020c441d589f1138e27cc4b68701108a1ebc08a893c82030c4433883ab060618c40808161059e201c4b841618486195c293870123f60c84459821d1046045415b41018a7e04044e580c10dc5040629f8101022a1f22080c7010d7e149c29f90210202030410e8469106a0454a0d893702c2225210ec965059e0872080c2cf137e04043d646e3822a250210ec79f043919c618883ab0ce227c44f98701282919c618883ab0a7e18c433889cb07ae10f40608115140a1a9443c46718a7e0454380894313f643fc3de89328c630c441d5853f060625bc1678237069e1e6c7eb87550a6b045449f44f39f564c6a26ec38b09ba14d407086c309e642c226bc4dd012e4f0a1d5c117075626ac1d584d7267211844d084350ca626749fa81150c620e2c07a89a1125e1b2487d8831012e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20548ae852f00c216ec16889e109c60c340f986f901ae4c547b686ab00c90b4635488ad0d7613a475a42b98662092c089839f05c2260c36189c68497092c4f3824b02262112125c11304960cbc36d93e084970fd420a824b033a044c2e484db223e1f943f8832b0db60c4c09f82e1109e0b4449380650572462a20ac113065e0fd42e484db223e1f9c40a86db067a1094170893305b224aa1fac32f0db6044c9f084db223e1f9c40a85c90626067423f832f02260cf468186290fa224cc495823326dd0cbe197811307ea24e2201c89f00c90fd6198832f033a27a4195813f0f2e25fc12383291f4a3a12198cfa103390cbe197833109b6447c3f6875f0fc21f042e486db033a044c189813f06563dbc9be83f5049648248e181f303de029c0d8929308060b844988935082a24aa201c49d11564a921fac13f033a0cac9be8f6f0b921b6c08987970446091c40383f50bfa01cc2ff942f18710fd606b80d50b921b6c24e84e106e6100c6c78405247e10d47c083cf00c23c740624331833a0cbc240831308fe0cc429d813f24061c2c4408edf1ede340c24181b301ae0fd42ad83fa865f172408984db223e1f8c2ea8f6f01a60cba23fc13f0fd50cbe8d98936833b045c0ce432d939627bc4c388b513ad0676089819c85b308cc319936e833b067416c8992861b14ac75042d9833a0b64496883b12e50b660ce832f133506760ce89e702260b64380819d12fe3bfc49c42d9833a0cbc4f4419d82260b640ce893e85b3146c0ce832f061a0c4c09f847f05b2092c960832d062a3f6c49584d9013224c43ee893488ff0cbc0ce811312810b6628d811305b1067623f832f061a0e7c0ce89c912ae26144fa84530a321ca412391ed0a3a13644ea87dd137506761cf847f065e0c34189851b01c204fc40984d1094e171412592c127820c5495487150bde067437d8f5d0d8e1ef43809023216e114c4bc47bd911e18444eb4715928a2564361894c8b8b1f1481187fd130d11fe197847f13ea261436285c488ff0cbc1628838865f3eec18640b39f621c5405980b9189905be6e38c0102de35c2186c113065e0c343de830d065e27c428d847e8f7b2b2c8d28b33166a1c0436288b088ff24f41cf8810861b0cbc4f2832f13e20c3428d8830865f044c23f8993065e11fc8cc89e70f9224e223fc8e509b60cbc41e87c30f7a0cbe45993e124060c34197847e916722cc472c5c9125922ce2e4823f127d22c652190b7155520f641e893e9063265c4f58831127911fe990870b0a5a3dbc81e847e8fff09e46b7425f845a0f4c01082fb04be4332032c0650ffd0ae615c889e9153472478c81fe865b04fc19692c28f2f04fc8b645c5858a1e5a186c30d0b89225644a86d482b7056c5ff42d185a2420a44acd03244241ca449cdaf1d2605bc61c45c5827e171228ec51d13d90b664a082d91255036e06d915291030c34197870b1a5121f6229851920ad21e628c8517138110962128a3690d350bc61448458b9224fa410cd3b127111d61c8839508e904fe08b813e8f7f25544f943559c6630c405c8cb6864711bc292933485a7025c26e4295a04e4352116c0190f7d04fe0898355052a0b4c09f895312fe24e4116835d1f4234ec719413f852a0b4c1ae895312fe24e409f899285c321144a0429582260a5216acccd0e22334214ac29505aa261449f839f13923e8436189f485ab0a5416a82c105c224ac49e84db0d4a3e844a086bf104243243198637127624d4904845312650b8614a82d505820e7c1708323130e260c6af897886470c8c8d387e10b8e21162e489f28647272c80b89c685c33e8414ac2e113320b84191893f05a60b044c28957052a27d241ec88113e10c8e169925485c30b847dd832312e624b44cd883b873e2634361c5c724790c8e1708fbb05a60b041aa835d0d86249c4a2928512b104fe09f8323045a02546de924119d11b0e41c892b12821b0c93d4839873e146c40984a70f2e261c50a8978902745a44e58729130d1f4621289c485c30b4c1704295827e0a52361cd4312590b6649d8d5512590b4e08b811305b21b0c3e8893d05b2279416982d9073e27c428d881193e6265c50a89c68fa30b4c36187d112720b6416986c310221f462e4919913ce264c3e4c9e901c21f423dec23f11011b0e1698ac905b20c3419792b90d86422c7f592030a5643542af8efb0f911b0e16c8813127a204c49c8ac905a61c2c186832f24060b043de893f127624b4361893290270cbc12382d305b2204c41c8b2f15962aac19191ce90730b6416989f113d6265c28d88319fce260a409c5c90e160cbc1698ac9061a030490189c30f7b1ef49c546c38d864812408c93f217624f2405cd3111d10ae695c8131025e3d2c313912524ea0ae2403c25b256d201613088648fff4ae40f781f3036206cc097857901ca28d23fecfe713dd1eee3dd88128fdf0764714438980c60e223eec4670fb91fae12592be8fbb17b434347c3928224b47a0892a8c2318443e147d388ba4cba120c2410fa5040e19992b88133026408147d3846629323e6cbe7195205dc66447c989761b3c22547c3826215e2071d2b901c62c6c3dfc1b11f151ef624090c08d373c1c34d4103888e18dc08147bb88a2477a148ce8f05223b123dbc65712250f060af83c08003057c00047b580764eaa102c5df0409) (ReplayFast.packedGroup 6 0x15cc35788af049a240c84689c0849b428c69884db25b210d42a187e11fae0d8c3518edd1dea093447b843f27ba23fa126d0a301224b6421a81df87e24d3209fd1c301ba1044482891f11f2134c0ef891523ca08c43f087e71fae205421f936f124218a49ee813e83bf0374208890509a6470c47c891f01360d9c88f87e11fae077c9dd88ed14921f3a0efc411013618a432289210e020c7c39240ff8a2e146c48340dda3861044480890f01ba15cc2b086af11ea03fc0db809b06c63b741f5836b1dd2119c47541b7882215cc2b086af1de903fe47a8411121e037448885730ac21abc803890c80db01b407f8411121e03742b985610d5e026c2b481b709424fcc22f85f4836f01b407f8411121e0374032823f0ae6158435788f5011a332a07fc91100ca08fc30b861d121a128447a406d80ca01b424191c301fd04de2089405122903fe4518573082215843578a491de901b624185730ac215dc0368641257501b6032823f0ae610442b086af0136003c2b7801d00da119c0db84a10b861b2c47c89c1049a1a8c09b81de80db128407f8065047e01b42088363120a1c5447c406d80ca003c208925d0a3608fc2b985610d5e005c22c85430fc63f1c1d589c111fe1a8c38086bf10ce1b7c38981e100da2f921d5c065047e104452491c481ff019411f85730822158435788ed01fe1284473808d0755120e24189070822247c04d84a111fa170c2338f2511dd170e1b183ec8943026c23188b88907120c49289070822247c032823f01362464250845d14a21f9c40a871927e6117c47785c322e22152241c065047e120c250c08d238623f2241c9070906246403285170822247c11f809b0476117452887e7102a1c649f9845f11de128431490a301221f4a38cc065114e3332241c71f00ca08fc04d836306ce120c09688fd11de02348be4715811a49822a3ca0319a1120e04d836522be2492208c411109e026c2418ce110f6151c447920910da1b0c42a45478906422c208c09b0906338443d84110a8e218442a85891115120e38a854710c2220c121888b022a21ec22e92ff0fce205438c888f0d92120c7fc8d6510d91c66430887b08ba4bfc3f08fd7087e215238ac54710c2220c427888b0e2a21b430a8119060e1e8238ac8d7073e21ea2ffc3a3185d151e38a8fbb061e019400785610bfe04dc2a345ff822617fa38ac0650ade00740db86cb80ca08fc0078561027606ea2ffc24d10151626183923a8a8f15bc00e81b70385109e63081ef83de08fa20ac6a90f9d07c643c8546838707c40e1823f882a14fc11f830f0232162411f896f061e257c181841512da46ec16787ed0f4a109c1a74589a71a17fa11fc58912e21b2c4288f3d0d9610544b7823f0d3e1c544af895d0d8e4e344b646c789b63ebc8dd4427919e256a11fc85112de1c544af86cb082a08fc4b384d31e061f943f886c712da1a8c5308f3d12b908fe20a896f0a361c544af86cb0a7a14ac11f896d0d92138c183871901d20ce41d081110e16109a38cc95f082a25743a082c31f8a25aa11fc96f082a1c6411f895c8e33214479e86ca8e2b044c365c4150d96172449446cb92da17fc363c0031f762ac44af45ff8b1225c22e2c2df034116262c48929082a0e7c4b186c312b5168624f83488b13044c4af841512b60c7c467933112dd13b6848834c882b25a43ca84ed082a0c844b793cd12b60254259451d860e39fa20ac41512d113b64b884ed12be25a47d0811512ba24a49dc82c3202913b608b896889670c1c1a5879b01523f5c421449d9b220a14741447f9a4e1c4469144578a3621fa212cf0d020d0266223831f013213bc2769089095a42fa20ac1151251094e43c8544846f0e7c8d389c0846b08dc129416982d208d2207c1272311057661c815d1ba9100e2c4868e87eb196432d8ee087132e2c5e68173169d0cc63318e4b1dde19ac773432f8aca46741f2432d97162f4c5b5432b87b6101a189c1e11c91089e113933a861b1c0420742e1839a37b2168cf231ae50ae626482bc83bf36d477a81df19a109f625393fe8497146c38084b30e25091e6a3827d04f2098c69542218d9649c20cecc1504d62fda09fcd31214504f6098812f07f5036e92f909280cb045c0328113127e04fc0ce831301b60cac96040db80ca044c49c80650662036c089893b128224cc495863305b2203c40c8fd71fea432c25391e481b70674089893b128224ac319870108ba213c296851b062604fc97f80990fc21f943f689351fae1ecc3af83d9263e432c498832b1ede129c1c48409124e4934123840280cb036c03289e681b70ae438f819d04961b340328113027e0cac96189e3212a25fc7a88633012a208442388490f163ecc110813d01b60af215cc065033a1c744f4424b80ca092c4f2406580ca0ae41cf89850d86272215cc065033a1c744fa4065833a0ae4366813f06564b0c0328701073e146c8f792ff0fc21f8c2e38fc712f2260430a87130e321a7c354897d09c60c3445286f901ae1fcc7454065833a0cac15c813f25860e7c36683310a360194111824712b247bc4f7832d130e272c97f86150fc61fb43f384570f723f1c3af8815137a457429784e9071e01842dd86f90b420f3a032c331033a044c19582b9027e4b0c405839f0d9a0c4c8f789ef130e272c97f86150fc61fb43f385d50ebe)) (q (ReplayFast.packedGroup 6 0x15440d88651df61c3426380cd01b216fc8a781c280ab003c40d8865019a3bec38680d90a56131c2df84bd23b601940e182f101c601541fe85510231097e61a88c319f50156007801b1036219477d855f0ace1c3426380cd01b216fc0e182f104be013c02d81f300ca12f48ed8383010a01543f9846713f10156007881b10ca3bec2af870d098e033406c85bf0386021425e91db0706006c2b382f104be013c07181f30a56019402a84cb07a23a4433b8e5b0232455c291836706ca1dcc1838a7b0e950b166ba82c5059a26221b3cca11cee02c467c4055801e131c2618055145e00821b2c49d04f609dc6d34363801e133c100810b010d0d2601a8edc82df2e5c82f8b7a82cf1ebc4ee415b82de218c0b3815a828b05146d18c6503c236c20a2c349028a3aca1a4c1dd03b63332188cdab03b63302106c80d04190c0e1818c57027e12346404303838207347b042cb85960c0c13387231a690c0e6c08c728597314c0e081cd04ce3212132cb85048e099c11c42638ada452c72e86b6846f08dc1318e5104ea3a5a131c2370502099c73742479c3232740df8dee8473314c69b42379ad2352c1348d52846b019411f835b037508365238619147107ae10681eb087a111c588420d8892115422e8b0a83d72c742298b0c83d336dc0ec8c66827f379463d41379b7e38e445f8e42820b37e474c81cd1951040e007938f003704b409f801a8137146c26d82ca803722240818303026e006c082809b062a2234321903b10b2213444280e9048d026e09b888902060c0c091812903d2129c0f587010ed2026c7e841eb820a22320f4c51b0606048c09485450fda1e941a482c121490416132801b9112040c18181370aea048c2b1812900361adc69682c1020a07a418a8127025248b20f4cfe506921e8c7fa8236820b048c09481e9020a22320f4c12702520c5419089091066209a00dc1e90642006a0f4c129024604dc44481030606041400dc01b1119041624f8fcd0692026e34f82c11a59006e385853b0b7e04a4093922d066a040c188823f0e16041409b809b0ae2048c00d839f07ca46dc11a413f81ea040e09b8103027e4ae418a8127024607a444d85750ae215ac2b1839f11f61b0c45e4103826e04fc92586ff25720c542ba8571024e048c2b58563020607a446588bd05863f5442587a5203907a618381e8827f04fc44641e9a43e088c06e4105826e07ac18381e9041a08e4082831d06422302082c307020a08fc1888002820b146c08242398a36049c094813f245a0c4418a823f020b041411c84a9213908360f48127025222dc106922d066a1cec4ca420d916e0c7409b81eb060e246c13185a083d304dc0f58307041a225c45b923b03d1083609b81eb060e146c0938129041a224498788c104c63f12106c3070ae2049c092856b04ca19349358311047e185c7068dd9041a3bca132c12702524c3c426426383d60c1c09b812302520b0416182cf23a21a7c7e68265109907ae09b81eb1136245c2ba85710ad6158c09488bd06c60c0c09f89230c9a21cc31982631ce50d8e0938129226e248c916833511960d4e16188a083d7245c2ba8571024e048c2b5856302524c3c0f588bd0c9a0c7c3198e731b663b341358333270e232a132c1250252221442c80e92729093682687d8848f1b3497141eb824e04a4987892283d3049c094930f123504de09b8876836f0b5c12a413f8e16492a09bc101024e048c0e1412d8136217a084c87110a503fe12383e08153049c09181e9015103760f580a88137026c032823f024e048c0dd409b86b6049c094809b05f102a66be823e8137019411f809b0616222204dc065047e049c09181291b4639846be826506a639fa036c55b23b9007e3cd87a301523fd49c48108803b003c093916e802f0c4411f400f9116003c20891f310f6007c007852b267a1bfc00b851b003a1e248dd401d803a218200fc00f082247cc08c801d803a003c20891f310f5007600b81130b92213a00bc411110d003e007801727de2c3a00bc00f013611a466e400f8822026c1b3806d01ba470c00788dd11b6235446986a30f9e234400b812d277618a4126401780da003c46e841111b6235435191c311a615cc2b086af200e2362007c8552386026c1b1836706ca04dc007890711fa08bc00b84330d4242ac33c93d511dd005e20880dd001e241c78187e30baa470c47e8453045e03fc048934d1492037435d83f1036d003e09b813f2386037400789c10d46136c04d911f0d8e1f844638fd707d6437447f400f826e037409f84db01fe104404d836707564b649dd84350a861f847eb83eb001e292406e80ff09b64b6421a85430fca1fc453080170f9e340c46440179a062312007c0dd001e007c00e80171216501c3e788f087d70c7c84043ab826e04fc06e809b0c521914126940708a63422126d1c301ba10442b985610d5e026c1b18edd049a3ba468484670f4d093622980dc826f222c2b78569049a193431484110ac2470c06e813f0ae61abc04d83630b920eac09b88f711323b7477a83eb1dd2108c8ac42a7854e4dba1d5c23109b6447c3f687e70f4a20547f6936f1f42231a126c0dd027e136c07f92d9214610d42a187e10fda3f5c3d2824d12324e4c4928d31205a3fb4466424d882201b406e80ff027e136c96c84350a861f8c7e385612386) (ReplayFast.packedGroup 6 0x1a2636585c3097e1ca22bac76317d112e616786e4834b069425c8469266d0696234842d0a0a06942a84549825e07ca0d2c469085a141484b8f15022a486c1ea81a50aea0c7c2a445758a7e1efa2a4cec51a1a02c465b43d58a7e087ea11892a834b11a4218842d05e20cf408a921b06760c5478a8505212e18a429f81a50f7e1ec411787010e4a152c42382c10f16087c7c742cb8a921d52103c2071d5d099666081d7191d091e0cc8254800b184412382cb27c6215c2b6800505821b1c004826485974e9416543518aea4a3c61a42cb800a0b2c187852285974ed430886b31ca61af47a580050582465c1a8810120c20462132c62504c9091e12382578d8e00243d34247800a18442cb82cb0c221a549da81a68353327c1338c54800b1b1c00493b50c22165c13186250c224ed40d386950009069e42b8e5d0d79047608e877d0fbe168c2c083a7117e4ac42e74137811a04da063d22718dd022659e8b3f0a2500161ea81a7048e0b849da81a71bca0d8409086ff0f5e06440bd86c70072008c30882391bd230446df8e43018e01f41d380490b46160434480050112095c08e81a90fb50f563d981d907a91ece64181c119991ebe3638009170a1e9e9da86110b2e098c312479796b22e545d74785a71a04622bad28f0f0904fe0e081e9027e31e463e857517b11a2637f81570d8e00e49da81a7182238e46df8e43009241dc2c083a7011104f62d3813c834f1b1c01c8bdb0c22314401180090dfe4ed464683611926161c3d3856d0d121a54642812104ce031c643819102f6324463487970092168c3128c710c06069c7e047a7892a14ac42b47a1831e4ec23cbc60f276a2f6c9138c8c8f2b106c30447899f4226223c0cfa1142d1dce16d85ef05bd1dc60748333057d1da637884990d651d8e05b80b117b5152605a85488eab311c05f87808ea736bc6b382891de11d3e5b98112804b00b4012441f8a72107a012c07d004a1d4c3a787710efe3be42aa81ac8e3703d4084c1091b1a39d41448d4e8dbf111c4df46bb88a611544f145d58412489a106caf30baa083234dd3290575175607e833d020204622d0d3b5081115269478c47015a323a28ace311b7e08246f444f396d207545ce448f8ce635dc2a4436798ae391c0e68c96848f377412381cd19090c0e181848e867315841d042eb8bb64b5a113cc9f18aa09d466841df9a8a386c13a8e4c82270d9c4c081130a4e278c29589db09a601944d3852d138a14544f6875505d624ec3e28f2b044e4bfc18b87e3132a175483986a909e602440ef86ba82270ce408989e286730bac08a893a8227044c4f783390b420d9c03289a713da0bac49d8755022627bc3858337002e2604a0783170f462ec47fa903d2682274219cc9c506ce01944d38755234e1fb43d28339132a503c4c0433985d624ec08989ef0e360bac49d811313de0ce40748111138a114c1b3853f0eaa143c86f91b9002e2eca1b3c2eb127643dc08989ef05d624ec36f83370202278c4f6853b07ae27142968367248a130c26081110c823fe21b3c11313de1b7c08089e313da0f5c4e2852d05d624ec19b870b245a1d8c1b3869a8ec7044c7d089ee8dbf0bac49d811313de1b7c9bd475585d624ec3aa89ed061243da3aac9ed00ca0c1c4d344f39e061aa493e42eb85d6278c08b8981134e3cac08989ef13da0c1c27985a19f422652175c9ed05d6269c1838981003f0c7404a801f272d0bae08989ef1f7617244f542279e564272089c11313c616844f689a7060e045449d87571301044e4f682eb00ca044c185893b061e2604194822685d727b44d38307247626020dcc1b905d50c6e0dc831a847f06e4985400f801e08fa207c40f047d0b460dc82d08ae315c411f422d845a08fa3a5cd29047d0196032823e826706e40994741837229c239dd367047d1ca60dc8e148e4706e4992417f837205fa38ec1b925dd1c660dc8f54892b06e424a471583724dc237fc1b91e711b7e0dc934a8d9706e48a746c7837246b2361c1b923251abe7b7823e8d433a8411f464d83722912320c1b9216518760dc8f3a8c2306e48d745f583723bf2097c12f047d04ee0dc813a83cf079c11f41e583ca08fa0f1c1e3047d06ce0d9823e836b06d411f4135837204d2127c1b9049d0926124823e83e707cc11f41ed83da08fa098c131047d170e0dc8824836306c411f4225861208922d0c11713c513ce18b84f28af30c5c9fe44ed8e020c1c7df44ad8fda42743d284ec887b10f48e384ad211115de2b086f88aeb07f4913413d8c160e0a007c00f0279103e007840e8ae7003c4544571801e18422b7c00f23c50a560078294886f003c21b407b801e01ea285c00f0a1515ae00791e88147003c0514201801e08020ffc00f03fd15a60078ffa8ac3003c8024545801e1d52257c00f1fd512a600792d08943003c8ad449f801e2c6a24ec00f0ec5120e00793168893003c8094411801e4c621fdc00f07f50fae007929281cb003c07243e1801e441a1e9c00f22ad0eae0079132873f003c813414d801e05321c6c00f07a50e0e00785788043003c01041c7a7f621ac0e384ae86cf4c8481e4311871a0c440ee81e118bd05c6449836702e205cc61043679ffa36621b2c2851d39015640d8055000e46c40858145047e019401b84cd097a1bdc29180e3995233f40568c2080ab))) (q (q (ReplayFast.packedGroup 6 0x4041f08fe105e20372081c48311e6123436484e70e1644347b48fbb1f4215742af810282db1f54479848d02d9120e3ea88f3003612342f485f309423e0c36488f30bd2177400d8483094215a42a28101084d12362939339020e486c080853b00361274479870b27223e84325863d0cf246d47c682ff156e3aac0e7448596e22dbc1358b6c851f0ebc1838a2283cf041c089419b8c1619fa044c17f09023d5c04484810a1a140c20482b713810226240848723aa3964147819b011212040bf8f57090a121c26084c303ce0bb4173826117260af40e6817916c22d4437f848d16cd0a3e0cd848102fe3d5c39393e31f95066e5e8850f033605e47a98b9305fe079c38e93e9039a1d820cdc65301ea143c34d86530982130c04482bb0a1a140c240817f1eae10240cd84b50baa1844147867503c209a45db4675890205fc7ab8b610cea2b141b58ac08d37078c17f46538a06194c2868503090205fc7ab84090d36079c72c469b8112130426182bb090205fc7ab87150d362eac5ac8b470d8e2eb234dc69b0e9a1c845ab474d84ce0a3c5bc4721890205fc7ab8ba1168a2e8c363c3f1074e26ba34dc48102fe3d5c34d86c704ce3ea45d046c7890205fc7ab8b7d16fe2d041f883a7157d1a6e240817f1eae3ea45b045d596b207845d444b5973e07845ab419b971a07845aa4089831212040bf8f570336079c9f4936b0e3a1c64363869b0a1e14342428487097e13042618503096a2d843b0808916c60bb4173826105322e4c5ae85d516a91b1e240817f1eae12142438bc30eaa2d2c7e58bc904c20a641d38b8f02d6297234dc19b0312079c7be80091b1615740e68625172505fe0bf848122061a6c9da850d0a06101c1de81e70e411a6e0bf80410902440c24380d9240d19d65ad871116cd05fe33a872702fe00e43a686c70f421e5c3c4877d16a20a045b343cb810e00820cdc7271cb105fe25a84bf079e164c1e587270cea1304261850301f61d3409d871902fe066c2f9830f0f2e1a6c29147898f2e2e041408bce8efb07643cb8b7b05022e6a3b0cb5116ce09d45ab475597022f3c13a8ba48e9b140c35087278902121c8ea472196d22e7405c8b4c8ceb120424391d5097e12d433a83cf079619ec367c715031a019412a46758a06194e9b580fa8c37063437d45a1903603344324167a30e059a2bbcb5f20ea3e7229ace79039a3282299c3a7223a00a43a644f78d96168227ac60700d513765da8b6503b62e1a0e5c1cb1949135e0e58ccc826b3df409a800b1f0d0c4e7168313193112e633d81ce896705cc5c444a5a3763f8c2bc41c5822a28c2012c1c500490836187820c884b006c2bb42638aba098a197c50d065d030e11d80c285a7110c1694235846a070a09ec12702790f560dd81ec868304a434a8382830b006c4174077838201da0b2c1650309030e22a80c2847b1b3c33a421f86823902039c073043e14d2039c21f022a041c29f87b1047a01cc10f8cb1133108f6190821f0a4e041c070823d09a212942a8846913921b9c4ea423d843e0454083853f0f62038411e821f0a4e408467089bb0716275211ec23d09ee13d4787423d8a661b143b0861a80e7087c4ab823d084a0c842939021022a041c29f807300c611346709097136210d483c82cd209101ce11e84250642149c81080731862304c0418bf1012a025c1ea897a884b149c8108073022a041c493914d126250bc1fb8c350cf211a461f89350c6e24aa10fc527043e425c2738ce1022a041c053842512f224cc117831f067a02549ac8d0d19e20b047e78dc8884b04542128321063e24aa212c527043e408421284e719c21c0408a833d014e1c7c3ad8d0d06764f4c0398bf100c64f6488c894e843f0454083853f043e045449e84b31305087e25c821e839f073c0f944b3860e1d5a237c0852171111619d90ee87ab338407e810707a9109608a81070202109467084e7088a0c1c3218a1927a601cc434444586421c044d880972136262c9e9894b047a12ca212c53f08990bae17586548653074c2674107822a041a191c25905bd041e08383d92501041e19183af014e14942378329020e2a848108d1b08862a42194c4d70a4a11bc59290211a36110c5844107820e0c8c1d793f5022e28a457a8ae30d7e0ca431b84250e4d041e9fa84d7064627d44f883af13aa261435f831f0c6e11144248fb3020e24fa1d7c4dd075d0c8e05393f502020c8c3298a3b022e341418489a88ca7194c26b877d0eb6045c4d689751342267438086bf0e410c8e26b832304921d523bec46f0ca620d405381010eaa1df43ad87a689bb39ec51e44d788de20d42929021020204543c4878b09ba1494810921b0202029c3ad87a7127e26ec4ea84d71f4226623d3c3091a091d6e790875b12551e2e26e846f106a1494810921b27ea04043aa89d3137227c422181150efa24f4184901089bb402c25d93f509ba3ee44d447898efa1d5226ec5252042486c08b8115134226744978097088613743c4477d880a09247ab81f28ec7040440d924f0d651d5680584e509be12ec08b93f508de04049049281240e14441ed8405007e49347ab8da1070a070c33e855b0caa3e8439a82e305e22192392c6910d6115d66148c410e2230f21a8c04d00390b2e1658c3506a215d20d2c469034a02042938115020203ec05088351e9d) (ReplayFast.packedGroup 6 0x1dfc3fd878d02d20b3c12241ed9dba0a046b0407781f2389c6fc81bf03da3a6401c93331d26199c03b8f6d0ef6156c743880903ea48e46e340779d3215f4333860302ae05f46e385a302ca01dc1ce83e71eb24a1a170c18f05c90b760c786b484af03e4063c0c71c920b8464c40f981f2005a0f2c6cd081504761748eef1dda197472240f9823a095c36582ef05da0cb42df885d0c4a46ac16e80f90c99077e00284d4823b0c3c08e41378a5a13da08ec0f506260bb40f2811d026e077c044810101f24924922435b8d0e1a0c39d813c86270bb438d42958c160a52138cc9f18ca09c462a4303899215842ca941085d3198472486590cce392a16ecba7171209c45c1427597ce30fc6008bff187230f432c83c084d300f472742399ad635b432c8d66846f17ac2cd422985ae0b720cdc19b084d089e00c85c2841b031c18942039d3a0a1c6ab41fd831a4e8a0fbcccd0cce33220f4ced90cce3b520ecc0ad1a35075e0eb8c351d760e9c76041d783ae30ac1d48ebc83af0e942ff41d183aa2f820e5c1d703c22f6a09dc6250aba04ea0e0c6ab279d06e629c8420836b1aac35683eb036a0e0a0bdc02d081905ae2c0816a82df1b0456b41638c86264a09fd1a7139104d691d897c8267330465f8659198504864a682cd133d031e11181d1026e1ecc666812103ae333c659864105d200146268cb7276a33440998135040632f409d859305da332464f826919521e840bd80c717cd04de0ec81d51d66088c0028ef5037e38341768e7104d23a643d080b9187904860e882230f66333432e860103ae32cc00293b519a232f42c283610266055c09a813b0b260bb46648c9f0b3e0484134868d195242842ac818f0d4e1ea43828be6826b00f408e41338e3a04761768226806700cc0b684d480670c3c9da816d000a03d407c84a300660bb4113816d01ea001407c93b5094600cc177811d03b200149da84a309ee08340dc853d02de193208ec16d01ea001407c93b5094600cc17682e9046e1e840998135046e055c0c8817b027e04dc61d8eeb1bae3b5c08e8ec8827f02e45f9413784ea39947358dc31cc6306c08ec1fd023904d67238d4104ea3862019d3b5000a04ac09f836702c604d411c80331bfe0a041738e230f4208a4608851506b604da09ad3b51bca001409f8367060607344018d350f5209d414087771bba2e1417387a10452378c60181e903821c6409a8de7051a4eca0e0c7a118064ed46f2858b02ae06446f3811d276605ac18b8ae882c7001409f8367276a0c0c6498c7118a232343a08275050232145c282e70f4208a46458bdb18d2082445f835b192104fe9da8005039604fc62981c125c232ec66582e7050232d45c281f70f422f841148c6d02c60474663835b83221c62114c29902f604d209fc00503964ed463f8c57189e09d41408c73170a0b9c3d082290e3204d414c813e845306440bd813e839706fc0ec822882db0d6ca0c416b874e168c0b685d08067382c6bc93b51c02162c0198d3704521c746fd816b04f6072a114ce0b006603d469b416ba76a38043d08229180900ce9da8e010b160a0413a8df71bde1e8460282290e3204d4703828d053200cc6dc87a90b4605ac3bb92328453055c0c8817b0312381c6dc8de9074e168c08e816d0452173a1e9c33b232a0bea1d6c01b0d561ab419c839907050eae38884fc84e709cc5fc8bfd04de2fd2139c273183a0a1460b427384d609cc6134371a08e144a1a2d43100e60bce21c89bc82bf3324632815f18dd0b7636684e70df50a3e16e823e85174b9c17d423f8b42201207fcf8d01fd08f674c81e11951072e11e81cb1bee078463a41cb8392072a11ec5351be5088633d86f4837b36bc6b8816b17fd023e379808f0de906de295823e82db1fe43d5808d2239045e0c481970b35040e2af882881bb3bd436e8eec80f7045c03d80dd0036123436484e70202149c99c822123fe208c0b690690df60f4c88780830206192420d863b0bf2070a0b6c4e70d9201ec2468221036e0b6c0f7852726720454080873d0d9240c412a816d05ae3cfc9908485037a02b45a48b4304d62d12110c0dd091a0884325823d0c961234036423da74e1ada110c64b09ce14ec080848d0036037429386c900f609540f782f3044242142b285b10672033c16081572832045499c903109021224111869f07561c2c92c8315047a2adc069849b07ce0eb4511828f068a1e743c9828b06e23a9a1d6c3ad19fe335c1358cf2875b0dc466d43ab89ce040424686c900f609540f781c285e72d7c0e1423d8a761cbc17f86af156d03fe07f8d4683df062430d41bd96b62d4c1358b5682db06641d6407b8a4e040403d81ce82074434288801b091a1b2427390690df612a42b485ab1a9901ee273855101ba006c24686c90202165c08186fb02da44342b485110e0e1c2435b904102f601ec23a84090936481a0b6c0dd09ce165c2a8801b020205b41d5841b047a109a0b6c0dd09ce1b2408186fb0c1e06f4059410381ba165c08184e70aa2006c2468101094205b42ef8569084e0bcc20d863a82db03742cb801b0dde139c2a8848d0d92040482086ff03de159c2b4881f05e618347894103973a045c2468f2b091a1d3a06ec7d511e6006c080816d020606442ef85eb0ad2120c30580dc8907006c47981030bd612843ea819102da)) (q (ReplayFast.packedGroup 6 0xb441438d3281db46d4076416f805205bc22984f083eb00a416282db03e9135e014807b0f0912e60148118896f00a44d244b580522672254c19b0ac1128e01482c48943090c18f8633069a152c3d184ef22d50d7628d90fc86af00a416d4321863a0c8455a85c925bd0a662798298852b4f7419b829507dd0bf68d580fa85c3020c21641cf8f9e0a1c88b406596be070a014c065005203e20dbc16503ee19641704049999a348c0568c3c805300a402481b700c900a60e782fd1ea601941ae93af00061c549da80290093073c03293af00064ed402442fd89420d5c17e932b06cd12861ab93ea800b001425b419b800a066a24ec0050a3908fe002823e892b00142d04273800a09ca1b8c00506e103fe00280fe840f0014103428f800a0a3a246c00525f90a2e002828a87a700141e94485800a12e2241c0050a9111f60028574888b00142224475800a1d1a17ec00505f90c46002831080ab001402a40a9800a02a20f9c00503e508b6002822c88e700143a5442f800a4142213c00526ad10860028c76881b00148a2440b800a4b6a1f7c00526f50f060029354873300143614367800a4b9a1acc00525550cf600287d6865b001495c4313800a492a187c00525650c0e00290ee860300148e942ff800a402217dc00520710be60028f3485df001479b42ed800a3a9a174c0051a010b9e0028cae85c3001475b42d1800a368a0e1c00503850b1e0028e9e857700146ad4299800a2eea07dc00501f50a0600282fa84e300146124267800a38a2132c0051955095e0028bdc848b0014611423d800a322211ac0051811083600282fe8413001417c41fb800a32ca0fcc0051d5d07de0028eb083eb001473f41ed800a30a20f4c0051d71077e0028d0483bb001471641d5800a3a8a0e7c005041a01920e6c1cb182107260e48005039a1fbc65541cd83c209920e4c1651c7e075466040f5800a03d46c941c1800a2c8471641bf8da20e0a0ddc63513c506b61ee851282870e64267805b0b710236878838280630014903402980ca08f401487cd03c2050c61e402980ca00a40f086ff006101260328157031a05e401481e1187a3b647768dd9009202342994029997a33346648be718de161c1d380290092168c3a441ab800a109a0d4c0050c71000e0028002834f0cdc0ff41778cf24e020bac0050b6608540e1416d800a073a0b5c39d249905a62c7834082cb00147594159800a0cf416f851c828b35fc1358e16823f006c1c14105800a13740ee81e116a5040601f8da081f300140a240f581ea38340f08c8281eb072426b40e3800a083206ec01b10ba01fc1814033874e382200bc0b91c990016002801701f203d469c8c55039a35aa018cc3d1db23bb46668dd901ba05aa002c0170066077c00280330d661b6c0698017061e03e4127815702b24ed49f187150312038c080811f0cae00c41d385d30ff204143d5826703524cb47384031806230841338c1e823f05b400b41019d0e099c73340e39d26099c7364033802e095c07c81c7276a034c18780330cae093c0c4842f050207b47088ef5023e3342002c0d3002e03e4295800509464ed40e340058a56034c00b80f9000a070424a81c6800b005c295830f006203e40808159036e125416880051e96189c0bc81890d2612f415d81190602148c08780e282bf32a461080b91c4d050e0bb8eec80ef456488a93dc8063050c018807701f2320c654815926d600e49998c9904ae332466681f702be31bc0be88750dea0f7a0afc60302ea07d42d182450355056607c81c7002d050e07c823500ca4dac12b403180621e8400b403181f2071c03b80f504e23154632828919a200c40ac814302ca0b9c65b8c6501f2320c16d8f79051a0a646648c6f02be168c8368209245d059607c83d482b303e403283590f4206ea0a1c0f9032a063c1ea4077802e01dc07c81c680ef050c01c887526d6095c032933300ee1694047407782864dac12b806505c20f7c03b4143a6d603e40c78077028637b40578ce3009a03d469c828104ce38446f881590f6a02f470241598d2a03d40d34143a6d6063c03b817d02ae095c999814302d239146e08e490b46180c174857d02b2059467886230e864d8410482ed1c6505a632b817d26d6050c6e093331c8a168c03e81570202392408e857d02b219946788e41084646e423c83e7073a0ef41368e3a82874dac99981f90286195c08e81690cce19ac772936b031e01dc08080af1a4603d42118d6b0b6e0a041338ef527c639c20b4c657037e01f40808eed242619a43bf8ee1015e347c2118479105a0ef40f4414383f207d40df807d26d6063c03b8157266604041778eed015e168c6918245035a07ec2aa8ef302d20f9c18983ed084611cc1ce85cf0fee1f7c3bb8791028509163c1877f0e7e1e340a1c143058609120b4c5a3065a091423e878f058e1fec0b4432d859e0b0c3a8816886274ccc9b5810107ce485434386bb1dc90bbe0fc81f5037e4dac0c7807702fa055c99982e924261e0c3c3877f0e7e1d0c3c682450586050c2a981650aad07e60df807d26d6063c03b817d266603e46ea8dd90cce15f430182e902ca188c400877f248e07e46dd8cdf05db019408082a082cb180c0e683e707de3d6490a839d1dc2374c0b28e4085d34ccc0e6815702fa047c71d8ed51ba215f490981f50f06) (ReplayFast.packedGroup 6 0x302a1d2c3cd003e38f460783a51c6d072e0e5800289bb3b841d38ed088cb3bb40e8cc3d074e3b62099c0ad026504160448104839b0c1400141cb839a072c0e842dd99722f7c65f83cd0b090976232801e81471b4401c801904ba0b74051440d860e13f2144c4dd09e20a2213cc27704f234ca154d3dd22b2103486b864526a249da14fc2f1021105460a8829f0552474228bcc37074a3b4a0ebc1d706b90b8e074940905c513dea08801e8923145c248446d97e234441d38d1e87bf13dc60043cf85ca0f7c8c78c2084cb38d41d38e3c84af0f3c00f424588da007a120c243048104ee0408007027508f63bd816c846b4d4406c40bf846a02fc13380bb047902fe05f80b904c908d611a8245017a095a2cbc4c50c2a14522c5c07b094d16161d3801e80cf019c00f4579860e000a2bac48704010e3e1c7801e882f185c20b44e589ca007a234d35b003d0fee0d981b107f506960dd90871535049609280070022015c0ff4187822a4fe4053412199c204840d281070a7e045413f41218386149c08a818708d220d4323929d01b21232014c029024109060148240851f00a414743d380520f4a123c029048d15a60148780864700a4191455d80521dca1efc02907bd11160148444864f00a419345238052148a2abc0290f6d0a8601482a08aab00a4579455380523f3a2a5c0292751152601488e08a8b00a446f424f8052093a12ac02904a914d60148a828a3b00a44d0450b8052268a277c02915c513b60148adc898b00a44cf44b5805226a2256c0291311129e01489ac892b00a44a442e580520b92245c02915f111360148a80886300a45424429805229da208c02912e90f960148a26868b00a4504433d805228aa19dc029125d0b8e01482e285e700a419d42df80522bda16dc02915750ac60148a8a830f061c23482b10d0d016e014804f00b61712158c469020e408416d82f303c6092415882df0d410bce23482db020e40847ac80890a6e1c8c246864d05bf4cac10642db8a224604216418788d2425c81082db030e064c0c682ca830f164c2fd81870b5610c216dc46905b6041c471863f0b26048c20842db85b6020423485370d12078c34142db8356063481a80fa84ff00a43b741e583ca2fea139c6b30989075601482de823309d413f811906e60ddc018816d0492067601480d900e20b9424a4119805209d413f81070062482401f816d038646fc6c28385049214241ee849707d604640738295033a09cc17881ff00b2142c19c81d320ce19f20cec02927b250c4179819d063e255c17f830705e20752162c33d1dd109fe13f924d006109fe162837324120b6c33e85cb04fd0b6e2f686b2858b14b4162924d01f50b161b984d70d6509d69da80f884e3126c35b417f89d24392080c48102fe3d5a06ec9df130a279c2a489f480e300a426b80d300fe03740388101011e139c13a8271241211f44c289f51356279c04c89d484eb00a472f82f327b250c40ce831f09da255a138d0450dc600a44e08c3318821aa42458add162e2a642568b12820301fc06e8071020240d42428405040e0fb44a6819d17fe0a14620419d80c6007a06ec4e90bda023a03fd2a51e9e135c36d816d00fe0f942ad858f02a603742939097204219e40ce827483cb30641358270833b00a41a240dd9e9e4a940e183e50ab6054c2ca858f0abe01fc06e8efb05e2079437880f70052070c17b86db0cae04643ac8bcb169a406c15b861f178903760148f4f07ca156c0a985950b1e01fc952869f01a60b6c36686eb01ba07d4162819d231e007a1f2c07f254a217434f8f4f2356034c35b90d10ace054c07b801b0ac20b6c29b810719c20f9422442db805204643b882db03ea0b147ee819d1cbe50c440e830715b2298a20bc30902c90d761e6801e82df0cfc0b74353a7ca0fba164c3d92242007a0e2c22f0af105060148a88803f07140a084a7003e14fc4de811300f6041c226401f803e12d429a84d71371007e25a89b5038a129c5198b09060e007c54941c5894e071419b89bc838b129c0e2870b1379071608a84a7096a26f429a9259137105060a084b5038a25dc18b8115136a0d744dd41c59262071425a8141059226d403d89b91d4a25da164c14106a612d20a0c98b0282071625389bc828310a44d884b51376071416486db1a06090c04b81410c52105c7f94429838a0b242e489b50a4e03f436d93ed08990b264dd84b50592071627781c5085224c20e2c07b038913be277807b137113be4dd89b5096a25dc183801e885326ec4da845d096a090c81f865725fe1f9c40a8d030c520c1c9b7851d135e108c21491be894f25dc25a84a700e61512253c4b5094e0454498913709de12d2253c4b5136a129c277c307137501ce0398112894f0c7c50f92f70462129c277909c85c312fc2868bc105c22e622a4c517095915164da89bb060e48ec4bb44ad863e134c781822f095914ee18f822f252114d64dd85350591129611784a48a6b17244da421f843e3b12299c0292831147608a847903f10b26014851d023214744da82c9013626f2164c2c913161c2c7cf42c980520b2414686db05be127228ec1151261145601489aa857700a4172889485130a2415d44f189e21372144c28903d113de6ea83a71ba113ce1358e688407080c13d87fe811f00a404744f1850a0a0c6b744dd9b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x11606a80d7090203dc088853d008a03d40a5c5f50636071a07ac0f701aa035c00b80f482770d1c0de844f06d903d629e8111022a006c022856f090208f40408351003a02140d9837100b211243868339225a476c27080f5068e05ca022c481008a051c88880f51fee178435681c3079e007402c825681eb138c1e784e0808b0c6c07a4017803603dc088814b002e21041be9129080a0fac122804d008a0f3c0a380f9027603d20a3c249026205b2022c5930909005e0a580d50222006c06b856f090203dc29e84af047a005c04085c3003a126c24b81b31f2a074c02285a9071a0e0c34c8280808b19fc33e81e307fa42e417f401781ae052c08880d5003608f425783e70ade120407b853d029a061445291db09c217348948409080a0fac1ed804500ae01342e18281002e12140b68249079d005e11e86571eda0d0c0ab815f0ace16742ed8efb08ea0f7c14681470ef21fd4232862104be0b5400b847c84bf1c44310415f803619541c1867f113e0644291815e847b06ac07a81c304923db20c2c01b090203dc088853d093206120a6c01b09761324182414b81aa044400d80d70ade03dc08a853d0296053411e825f099209c4182cff70e4a16b419c42718ca2044c1b9845b073a3b9c20681f884bf035400d80d70ade08f4240853d099e3e541f5912906e60e74072839a847b044c00d84e3092e138422d839d01ca429c62e83eb009a06f20a6c0d50036035c2b7853d06fa053411e84e1073a101211ec37d003612040c2cf9522520faa0a6c37d003612ec264906f225210141f5839d009a095a0a5c0d50222006c06b856f090203dc0a584dd0ad61cdc1be85cc82970354088801b01ae15bc24080f7022a14f42ad86d30ad62b1c270839d01cb159c2ad80e50d6e14a4202849b01f5039620280e50296169c2d586b90ace08f400d856507c216a42d0814d0226156c296816d032e06640c281c3237e03ec22d81b10a1a142401f838507d6125c7ca870f0a46097a0c2c003060a110418840e58296169c2b3823d003615941f085a1029a044c2ad93b5074606340c8812f05ce0e148df8523006214241ee849701ca46320a5c14b276a08f409783a30ab614b4283840720d600c41ee81850b5e16c41388497070a036499583bf06b64d44165435b83c60832138c01b27ce096610084b8830b052c11e83a30a5a101c28483dd0062053400d85ed02f2373c0c281130aca156c00d85610b5e1b5c0ea8523047f3a644378e8e840f15d4010417f89ca137c1c2414b847a052c296814d0ace156c00d8289040e3bec36b8fa1080e41ac0bf850d0a1219446e781848297159c0a585b30bda060411f423d829a095411e4185807e156c2dc8143030905362b38d3d029a175c89685db049e1b8414482ff051e15942ad801b080a070c08c803f0a960d6a0a6c14d0cf906161c883eb070905fe202801100320f746568184829b34f420284ff038609d412485670aca156c00d820703620bc40bf912d051e0a2412c8119007e152c0a642078ace156c1e0827105fd05fe69e840509fe156c1d2817f09c6431401f90d109e2081a1d2c20b20960e941b9423d847a10121d2c16b00610b9e74a83a523e2387a152cd171a26196468a40bd8242044a05bc65704a901460318050816b090c11985348163044c05a860d017a02dc05882a50cb6197c663824719250a9605880b705ce325412a818b032a318c13b8ca6817b044c05a860d054a312c05e8cef04aa066468e86651a410a96089865b1a4502d60898435017602d4152865b18911836089860d0cb6186c0588be08c37044c32d8bec8c1b2f8c0588bee8c070e142ffc391003d17f632b853289df116c0de430586160c1427745fb8226095c22d847b037917e608e867f022517ce119844c8be316dc08945ed86621a0408945018a0203ea206c40d0aad17ae2d28112885b377c1c7911100d610b428686068bd3141407d45bd84ba16f22f2c52708d611a22f0c77b1ca64a948ed45dd87b212422ecd2090225174608985a50ba117561d382568ba716541c245038a0603ea2e8c467071e0f222e5c2490225171627485bd871e007a156c2ad0d320982248c38f08590fee29090ea86b70bc41fd4267862a0a020b9c24906b505165f5835c81d70514133405b81d6016a013c173004d03fe07f917285ab0b540fd434381120d0a17dc2fb0e8911e62698490835b14b40d64227890e089a1d1c503074501de7d08076873b0e7423c44eb873a13aa1bfc39d06fd0e161ce838487030e741c043d1873a17f200fc3d1003d0f261e4801e88bf117c00f446788ce007a1ddc3bb003d0ef61de801e86e70dcc00f437786ee007a1dbc3b7003d0ece1d9801e87630ec400f45b78be2007a2d2c5ed003d01a6034801e8b43178400f459b8bb2007a1bac375003d0dee1bd801e8ae3179400f43c38786007a1dac3b5003d0f1e1e3801e87730ee400f43c5878a007a1dfc3bf003d1386270801e87270e4c00f43918722007a274c4e9003d13769188fc28963048c2b843ab9b6a36cc1d58db0837b137461a415d837a05740b984b08b0b16f4317866c88e317cc00f446b88e2007a200c46b003d0f3665b91671a190ea661a8dc51bea3a347db8ca2874b19a432d8e2485370a7414d43a38a1a04042004265879a007c1d283a304ca30321d1c3a30752) (ReplayFast.packedGroup 6 0xfc01b805502be472a02ac129022a016401b80b3007e02d48ac80f70236007407484cb097a04ec8de9105084e17ec8ca8255032e015209dc41b042e10242fd40b580b203dc09481270236007407380e90a7a04ec059815b007a02d20adc7990cf215ca05ac4c30012035c2e18249016a05b402a824906ad053e16882ed000a00d209dc037273e119c3cc4129803a03a4181411b803a03a4181807f803a039c8aa811500e2021400e80e701d2133426584c3097a14f407b851305ee01fc08d8129079a05dc0f18249029e04ec33b84850e7205cc1f6855d02b6251c527832514bd05ce37e855d23a104ee26584bd02761bf40b94177849e03e40c693b5027704ec12b4129806e01ac124818b01f1046e03f812703d611dc6628d1b015a30d401b8177040101fe09380b3006e066c1004071803a039c07484c30a7a01fc0949195022a042c08d849f07d600fc01e803709f20c0c2b3852d07ce14f406980b322b2170c956840500e206740014071848a09242428071079d067612a83ab073a055c01a81391db5046e0d682f7206d01fe00e810b023640dc03f819b81c606c2057ccf71c3602bc64f407f803a042c03f811b206e05de29981b082370cb424f803f0b9a0a0203fc01d065a042c29680e7098614f408d8177093e0fac01e803701660bfc359807f0b86071a03fc24900fd05de29691288237007425e832d0216039c26684cb098614f401f82750402046c0d69037048a102c9cf80b303c6092433d817385c647420b7c2330486104208dc50705010166085801c80970c1c06e402d8b4a119c2e2401d800600b407b8111003a00f401b8e7d007e01642878b8916d22d345e2828103b602ec05c858d26422f1c5ce828d02ee0adc5ea804b0d1e2f2c7cc8b9080b3044408a80f7003a002401e8037005a00fc00380170a7a046c02c816f02e6107428990b90e1a0e6417f86b70d66051c038417382960a140c286b30b8605ca0c2ccd1188202ec774417380e209249a2416f803a044407b8009007a00b400380170a7a238c50e861d21721c3405282ff08461acc35b873b00e1057e10b804480b3029429e815f05021c3417f80f90366044c196816d0d66095402c83e10de21bac0dc804482bf03e40d9811321721074022815f02d242d4376832f2329057e0a58113008a05b412a819700ad052e6328bff017636b208dc01d007a070a082c27b1b31015e13b8364808b13bc1ae402d803a00fc004800701ee044420483d90149007607b81110a7a000c016801d0636041414c401d822203dc00e802d0236052c022906b26a20d4c1a88651199e30fc05d8ee6808b052c08d8111022a005c00e802d0006057c0229351019a117c2118e730ba609bc77b404582be0cb42b7843706a20d4c1ce805727020eec76680451de630fc6ed8eef233e078c2be85a31ce636cc1498f8882bf17348cf828082ab00d476d414b822203dc00b801d269208d208dc111022a03dc00b801d005a06cc19680d30c523c4402281e302361014835836926a20d4409c867d0b22046209cca9b08f206ea08dc017233e045400b801d005a046c314804503c60a042e6859505fd046e21a86291e22034c8cf82810b9a0da41c2845f048a0692022c16d0bf24cac2c982810a0e046c2e6402d802e467c104401d803a04440168139008a15ba09cc1230385011600e80cd04110076088802d013e005c07b81150a7a00742438227019a0bec73e82810e1a011488183430272052c81a8f6d0a9a17e20a5c113024e04c42078395029617e49c085b30b5e133c15f814d040a13a40c784ee829b07542918d9c82970f842d084eb231904e68f08c590272176c2074045822200b404f801d019a14f407b8487050239f417d8227002e0454022816d04aa067405ac0710d6501160b6870d013e007406684270122088c1248113016a0184123934303064e7c15a838f029614c41028044829710ac21a80c50eba1f9c0f884b7277e03d674c8e930cb23a6a05ac2490226027c00e80cd090e01640cb804505fe1bf43b486eb0bf606e4277838e80b3049c02283e1040a1bd40cf90c70dfa05548cb85fa808b1acc17f402d82224d4406c801781ee045408880910a7a120406a80d7003615bc00b804508ee07ac66280591b5a0c44016814b1dce02d41ea8351238102d6762811304aa055c05a80f482972874385865081eb18a42b5855705de065c1fa8ee4816b07e42bd806d1df23b9c3b6877f0422381423784f280b307ac23b8113016a0164299813104a9016623b8f6d00b206340c5813b06b902d60fc8e412382087c05a82332666113421886630d3901667b684770226120424d84970056016407a8e89032206340018355238205bc17340f5866206240c5817903fa08fc00f82b90a45016629e8a1d158e1cac3284045802e0354088801b01ae15bc24080f70a7a011424d849700b212bc01580f50ef613fc2db819b029605340af8339099e075436b81be82bf0e441d892c4829b16dc17581a10d0a16d482d83b11ebe0e0a0a5c7ad07660ca434240f5803615bc29e82ff08de08f202cc599038611bc17f4045802e0354088801b01ae15bc07b853d008a01642ad855f0bc6163c83785e70b2612ec7b382e5057a0a3a02cc01b0902052c11e8081003a02140d9837100b242e4224870d0672176c358903505fd)) (q (ReplayFast.packedGroup 6 0x19e406880490002054c0a881248003008c6378ccf189a08640004023835e3b3c6ed40098056119c122865701be0eec1de8017070e05b40038009004619e412480a500be034483687750fbe378402785830b9e167c779404f8afa173c0a4859d02a6376a013c53d00560ef4013847707fe0ff4080803100e2043c05140278a7a00ac1dd83b1077a0ee400b845f004e46a41c38105009e001c006813b0216133c14486910d6d04ee0b68255038610cc83982951fe23e8c0cf820b03a9034666d8bff015a3192023c47d05aa02b423f402780560eec1de80170ac60dec068848717962d345c4856f16ea011c01340d180560dec2ca83bd07760ec41dc801701a204ec8ac854c8277005c01583b9077a0ec41dd859506f603442b18573038604ce17882fe81a3158c2af84230ade02742fc820104aa03441448efb05fd0346099819f05660abc0684133853a0a8c068c05501a10486295813901f5047e05280b2823b3b1c76686591d95041628291a901f5037e01583bb077a005c0ae801700560ee41de83b10776037a080c0170385037e0ab81710712037c5e584b31699037e10792c8819b023c172404f890246a4281402b819a013c015801701b20dfc2ca80de81b314ac06c86a081bf0e0401f8288819b013c00b80cd0a560e041bf81c3007e165414f40cd802e070c07d82f102d60bfa027c04f0056005c1ff83fd03e6121412480cd0106377c00b81c3010e037c7c240ed97ce2ffc61e817b187d037e1c489f716ed033606c80fa809f00ac00b839d08f60ffc0f9801703861a8401f804f019a036602a84b8819b0f6429c80830147021c7c2404f8362049c1ec8539273e013402784b90c2604440d382f50a9a16fc1c2408796d22d340568b7480bf332468f80ad187100ae293802b02d61a82015c527002e00ac350803f01b2033417f402b802e00ac1fe805e80df0bdc2df405f8a6e16fc0e182f705fd00ae00b84df1e9200fc015855f00b6017c3f981c300de137c7a480d500361204293853703620fac1cb82ff0226098414d90b90f2a06dc79780570209017e26f84810a4e14dc00b81070242092433d808f05ca474423781c280b7005c0b6404183ee199c0ee401d803a044a00bc0a3024601042cc889d002e440c08e802b09c21dec080805b09fe078c0c6817900be021c0769283071e008406f825881db044c23b81eb0bfe30d426e8132810f13840438477014e007c265814d01f5021e08e856f0971017e3bd805b031a028c00b91030b32010401584e1022a017c2de80a680bf005c0208599113a048c3bd91030056028c02d81e3031206340bc84ff023a017c07d86fd022a14dc270808707c6109404383e30a224a0c00b80410b32227400880fb0dfa440c08e802b09c21dec0ab810108e6083415680ed09960e441d88ac7023e02c444f8523075103b615580ec823b035407d405f822a14dc27080210726007c12e80a70e1e037c35084450e161ccc30485be80b7028c00b91030b32010401584e1113a1dec08081ab02760e4c0b98113028604540be82cb06be097408e907500be016c03d865082fb005c8818599008200ac270889d014e09742a84143828612e404f80b282e716dc00f846b08ce050e04280fb016a12e47c28054827706ac051801722061664020889d024603ec0b983ea8147005c8818599008200ac44e877b0246062c03381ab01f606c41f54017802e1aba00ec6510239005e0518f4f06e6125c00e80110b32010444e8101024602d40a18115093e005c087817d07fa0e7428983970c2604ec267417d803a044c0518f4f06e6116c24b8599008222743bd8101024646fc1ec83db01ca05f43038c35059613740c6813282fb044c1cf85611dca3c9c62e83f51dcd050e0518f4f092e1664020889d0972154425c80b501463d3c24b801d02261664020889d0ef6040409183fd08c2144c0a1818b0326263c08e813b8d2e04ea0a1c12302b606340bc818701be1c2c3288143071900760188107003a05de09c84b8803b1dec1249209014606ac08380110b32010444e8101003a064c05a84b900e23e141fe8686803b041c2cc8041113a040409182cb07fa02d425c849f1f0a007209cc10b0299028e0208599113a048c07d80a3070a125c1f58101273e04e426384cb099a05dc1ee812303c640dc1b18187097105de09181768273048c0208599113a03ec051838507d604e409180410b32227407d80a3070a05de1f581ab02e70204059413983c640dc0c3814d0971028e0208599113a048c07d80d302020da41b9932b019605dc08980a308020ee41fe83bb0762117c05a84b90a26133c00e80030d2e1cb442b813b1e5e04e41378e72829b043c00e40b58a7a02d2051c0410b32227409180fb06e6032c0bb811301b20bf43bd8101237e03940b9906b0a0e14241ed819b0316064c0be83b3014605342b083bf099d066e08980d9033606342388e4f035609cc5af852305cd066e08993a726a202c461a813382660a920bbc77b049209142db868682e7039420383db023d057e233811282b7029c059413b9e3e16bc1c14129820e095208dc255016503de2358112816b14dc25c40558252049c00e84cd0996130c25e80b500aa00f410081b10a66038a02ac129024e007426684cb098612f402a820101f206c202ac0b5022601648ac81290236) (ReplayFast.packedGroup 6 0x5c0328051001a05fc301411982fe154208bc2070141042600682750809040672681dd0e22392205dc1390061016600689fc80a3014402c808d83ce12e202cc0510bb2006c02c8051011a040405d800d04ea04ea080c0bb04ea172c06fc275002e00340848ddf020d02ee0068404811b00342c8840480b314b4028805900a2046406f808d00360e32046c0510be2046406f800d062602ec127808d0ada04040f1840506e6482c083410180a217c400686e103850236207808c8177003401a40598232037c29e800d00b202a414a92ad0caa0f541d18f1e80a3014405d800d0a5a41ac08040518176014422d800d059202c405381390d5d02ee028811708b600342028373241617f411d800d03960b2c05d86411926196c64a411783861c540d5405180a217f400681c880a3003409d81170a5a03ec8358051198a076461a412b88e204a61c9825680cb195c03241018cae0402013c657004d049632b86ce8247195c23d41138bca044a016c02d0225046e32b84768163195c05841198ae2044a08bc657048d041e08c811281eb12a408940ed8cae05d2069c221022501b632b806c8197195c9ae40c78962044a05ac65706a502be32b82148147195c2aa408f8cae1532044ccb10225021e32b938080ff195c7d1407d8cae2d7a03cc67b0225016633b8112809f17bc089403d8cae193a01ac6830225009633e8112803b43640fb4015840607a2006c0c7005600742008025001a005401a83db24d1005600e840108c200946ef81070226031c098806d02da1d9c0cc81b701ea005413b8db2802b005432c82771b61005613b8dae801b0054006939e806b00742a78025003a10046ef8035032a06640c5852d018e00ac01e80371e62028c3b1403d804a0074200939f0a6e031c015803124d2143408285610e4a476c7a74035804a00742308115020e044c200803502de1d6c6784035809a41c49cf4025803a045423080a7004900ce1ab84a31842018c21c849512ae190c4a34025803a0094083811a804b00cc00e8107022604542308401018e00ac0538025006a00f493481c307b6016432880d1009e012402f819700ae09ac13b912d02d2395a02fd2e50cb2017a02ccfa10e7a07542bb403d818e00cc01a803d0036009400e8461022a029c083802b24d20f6c02c839f0ca2013c02384fd075e349202cc0a7022e034402b804e807b00742308115014e041c0898401018e00ac39286e900da4b9402f865908c900d600d8033018e1abc00e8115005649a41ed80350aa615843668427232a08da01ac0c70056173400e8025022a153c3578035032e00742308115014e00cc068804f0eb609dc67e403580f608a41e986f2806700c400e854f08c210040838537018e00ac01292690b9a0f6c0198035007a4a94047403d824604c42b081ee806b007401280c7005617340f18129026208349958f5b24c500ce044818d07a2164c134803d0246158437b92a50ce20f841a086ab01963d3c0924025803a0454230815a803b00740d58033048a006c00e8025006212e405a8055021a0a8429680350316095201ac0c700561734063802b048a044c22f83e70166021c289804907b6016402f8035066e194202cc3b5078606342c98133099d00d632c857d1c1e3b6c1f48cce804b00740128031006612e402a82a101a2031c01583e7078e36a46328d7b1b5e01f42c0826c803b031c018803308be091425c805505420cdc01a81e3003a0f1c0594035804a00cc063802b07ce36a46328cdb1b62161c12840258972031c018805502560094019845f048a00ac1f3816d04aa0cdc0ab865102a9009625c8025018e00c4069801b0066117c122852d005610d41f3853d00fe043402c825524d244a40ab850d07b600d419b8333034a0fac06b84e11fee051c1c986d904010166095816c804b04ac1ea80c7006200cc22f824500560f9c12a8157006a01446888e03197a084c0124051814e020c02c4043825e010a019c0c70a5a00ac01992cd073900ce063802b07ce195c01880af049219e433d84b91bbe01549728465021e180402f846d22ee20043bf8f9b0066078c068805101da01e45f340af8062118c0b681ab09720154154810f05e202cc0e080af1bbe04dc0c792ad0ce209bc2a3414787d60eb4928413782da377c0c985f8818f03e4063853304ea091433d93af000611940f08cc917ce0e9c65e40339c0600cc60340c7818e04dc26a41439c76304c1d38e44827b005c202410180da4e9c09e8101080904ee02d8404826715842d485f6824b15842ef83e108e2446c1cd822a82170ddc1ae41098a5a0caa082c607273d037e2cd8112819f0c9c25340a38dea1bec42e856080e30a6c06784cf0dd60752015c02b001209741de8115014e021c0048017005614dc200825d0a4e01c455b81c280e300ac004825d08d610041dd811300e213042878bd117961cd432c865117a901c608a8527085e009a027c1ed03be02b40fd4027822619440db80270aae0c1c41b4027814e3bcc69280270c2a0eba013ca0d012a025c54a4023865a15bc0ff4009802e00ac00483730a56070c25c80fb0dfa04cc02a40098972000601583bb002e009c004855f0b2a000417f875300aa0ccc77d40018056009c004859501be0ef400b80010386008c17880550511008e09c81088003156c32b816d028e))) (q (q (ReplayFast.packedGroup 6 0x12544a28099129d00d600684530dbd006600c80a70b950066053805b009e00d401f81a30032029c1ae8073012d00fe01a806d0032029c05f804f002e0b2c1ae8121009500d600c803f0b9600d40b6404b80ca027c38f804b012d00d60328019007e01b429e804f006a172c00b80690072027c38f939f012e013406e8307035100d600c803f0b96013c04f871f09d202940548017079206ac98680348153006401f80ca814b016c018403f801a027c000803f0392114c26289c9061248ec4bc403f8316071c3658311001a00042298459088e26fc1c78728803300fc00c80e3275e03e200cc5cb09060034036804f0032057c01f85cb0a7a00ac03480a50a0a000426c843510f2150c3f08fd700ca027c38f939f01ce014c026811108660c54314930701ba025a052c0fb006e3d3c9cf40698152120429584e3114a3cc408286ad01e900fe00c815f00da029c015809700e600fc034852b1b3e043402a40738002172c0368065013e1c7c16b807300420372039c121016501a600c815f00da029c04b802b0b96013c29e81a3034200fc24084e3114a1aac2da80c6807f0004032809f0e3e02f2010c64300e50066053800d00ca0d1c274804f0056008400c84bf090e120428193bd04ad00862e580a9005613a4027806d099603a412b8069093e04341164019801a0064032804f068e02ec01085cb036206aa010c00d0b9602a403283470042029403480b28033172c01f800d0b9600640368065068e02a402780bb09d214f406581310ac2133c1db811e8197172c0b640bd81ba0c1c92d8134817713a403383930256002400f40b1801a0c5404f800100da131428a850b08a6134c22b83330d8a12b2053c1cd00060c2c28a4097801a000426c8459012e131428a85430fc23f5c20a850b0a2a027c0368411221202c4256409f801a027c253851500021314229851909ae12d426d86a50a861f943f887e91f4212b204fc0a71f42027c4fa40a7813e003400089c9130a26649e291a7045e0c5c812409f801a027c05d89590002272c1eb85cb130e08bc05340bb89ae3e842918158813f003404f89cb09ae00340ab800100da271c15d898d094a25e2053c30703b9027e00091a7013b1fb43d283071fa5000603280a70002135c4f4400180ca279c25b8163001a019405389e7138612dc26b89e90e0200044e7897f063e10f2000c00d00da03a405e811100ca02ec4ec80a709ae27a436689c3096e21dc04e809f12fe0c7c065836b1d7e0e040068065138621dc05386cd00da03a405e8111013a027c065844f09ae27a425b897f063e279c38082250176000402d803b185a172c031895281970e3c274802d006200ec08b40bd866601b205dc06d01630ccc055c52b0175029e05880ab014e01b4199805502060c3c7a440b180ca02ac249800d00ca42b44f389e51386058425b40ab80ca279c032806d01560cdc05889e8815701944f280bd0a56276485680aa817b01b405dc05501f502c603289e51b0612dc372897e814f019405384e113b2279425b89e70d461acc18381e8815701944f386a3096e264c530882b0f4a07144bf40a780ca12dc05380ab12fe08bc0ee830713cd02ae0e685ca814f01944f284b7059e254c6ef82e500c6308204bc00d0a3614642764089801a4bfc09f4073a4b62642036c4b900cb01b403281150226110c05e80a7026501b6006852700ca425c08a80bd0a7e24d410e89be80cb045405e853f00da01cc0328089126a275c060807b13a502260068065017a26fa032c06500da01cc08a8089127a250449f82cf1f420562044c06500da01cc08a807b1281019607b838b00da01cc21a853f012e01941bc80c10f961dac3af92eb22c602ac03d899b01122562055c9f31f42265a032c00d00da01cc07b80ab139601947d0898c81570034036807300f6272a036c00d098a02f428e80f7022a01b438b90c3068901b600681150a7e01b42c5827e811b045419d406d822a0cec03687c7108e4a5c208406d8e021452032c00d07160b4c18c80e10dce271a02cc7cf0d521452028c4e30bc100fe0d981aa806313a42e840259bbe01ac1c983c8801b0424006803f0276101409e85cb0386049c012860b00a201942ec803101be01542ad83370ca9014601f81e7097214f40068109007e10141bb8375027604f40e180250c16049c2e585d9237e02ec083850d22b2074c02c4025807e0034028802480cb00fc04640599bbe0efc27a403f807e019403680b100b101b605d80a680cb003401f82c908b60166028800d015500fe032800d0196331401f8e4100da016201fc00d019607e401f8109027a02dc085c1951b5a09dc74740e598ca09dc65440cb801a116c03284b9006202ec02a85dd066e488a01fc0cb007e00c2065c10900a2003400b8044807f0034028803f06ba0dd403280e52446032c14a84b881cb00342ee806d817612e201fc0e5001a01b401f80bb27e20f64053403f801a00fa036c45b001a04dc01fc03f070a483403640e580a2003400180450296126c142818480cb042400693f9030e0464085845b026e005c07280648217042c08c8051001a0d741b9812e82170464028800d0216116c0c3800d27f20454099413780a200340a282dd015a30d208cc00d218a003408c840482671d6c68d4119a7f201b4292800d023104be9fc806d0212) (ReplayFast.packedGroup 6 0x43078189225a06ac05980af0bf1002e01e848d008200340b68181032a00f429b80010ed2002c00d86b3225a07541f581c3051a3e8403f804500b604a423292e500de02240f2406f87be119420192e480b70004359806f00e2106404240418362070a01ec03d06ce17a428080010b7e1aca01ec00103aa12e41998054801b0b94000c0030dde00f4000800d00821bac378805b0416020407c81c300ea01f42ca812b0056171202dc001007a1bac378805b010307bc05b405b8dde016a03ac0f90dde123403a405b822e0a0c022cdaf1b6602246d840418a5603ea006c03d032a02da000c6f10dd600f409980a50dde03e402d86ad0082065403a804523563d3c03d81150142023c024800d0002097203ac0270089016e01e805b016e00f405286ef032a0b5c022802700f6021c08a82f3079a086c067405b814a00f400d86eb0dde01040ca818105ae01148ca802700f60454179811d001a099c42d838c808302dc01ec16d01c6005c377860f00b61bc42fc8e5304164f8c1318075008200f40a1807925aa359a01ec6ef0bf21bc401e40758dde392477680531dca01d49da802a80eb1bbc307805b0bf21bc4729826308ca082c01ec257071e00f202dceab0c1e1bbc37586f1014a184403a826501a20d74029805b0a2d01d62fc8075004f048c01340758a6e4ce408a80b3035602042118074826707bc9524131831602da068c1bd06b9015e359805701a1017e04c809700bd037e76580830091017e05f904f01bd009e08d802b071e13da000c05f00010036000800d004d047608e8000808301040004125824a0002097c5850001048e00681230001046e000800d023504b6000800d0be504ae006837e824f17f40004045808a000208fc00d0b2e000208cc4a1000103b60768000822f08e40004029801a00a2089c2410001036e06d80008223123c0004109849a0002083c2a7000104163dd800082070b6400040b5816a000207fc52f0001030e061800081ef003428f40f5801a1d92074c00d04fd02de05b8000815f02bc00040a38002003405140e7954e0002070cfe70001023e047800081bf10fc00040dd88260002043c0870001035e9cd8000810b003404240d59f8a0002069d3130001032e8468000818f003493640bfa0fa000205ed171000102ee8c18000816343a400040aba286000203fc07f000102a67978000814b003437e407d80fa000204fc62b0001027631680008137170400040998486000204bc6330001024630c80008113196400040798cce0002039c617000101b630a800080d300344e14065801a270202ec00d1319016e334800080b310ec00040538cd60002028c6650001013e2288000809b1154000404b88ba000201ec03d000100fe337800080773ddc000403988b6000201ac00d098900ce00689ca806300344e4402d801a24ca012c231000100861198000803319cc0004015801a25e2009c30b02c9004620b8000801300344e34007800e0004006845508ba270a003c0010a4e10d422d84688003001c04f8001001227c425a83072476260a004c00d000e027c00484d1000201b435f801101361a94262845323ce432422b87e30582148c18a8fc7232e0154433825b002a1af413c4011813e00440004009813e000400980090d4a004628a82cf0a762612004c00d0022004c34f91db000e019400089f1096a271c183845307ae00240fc4013801a001c04f8001002627c425a89c70a363f7c78d91a68027003404f80010d7e004c28a89c9059e21f2009c00d013e1afc00084db002214ac003806d0a36026c38084c508a620fc86483150582148c02a80e927a2112a008c00d000e027c032800110f21acc85680110fc61f947e387f102ce07a400984c50a2a142c25a845322923ffa009c1671fbe277c80f89f0802300340328007215a094c000400b897e2d345e285d51795001e00c802d1bbe13a4036853d000e057c018803b00d6004c366842c800f01b400c802d0066377c0008035000e01ac0058039078200441ab80fe8023140c01c84e90a7a03a436684cf076e483c14b933f0221001e00d802d00da001c008804d03fe0ccc009c01b0022001c036802d009a07fc00980190066377c2f584e9013e00041ab80ff0ef6181402880250df202c406982ad0042295421040339bbe13a429e8055006e01ac9d6801300a63d3c2f083a10d9a0ab425183571cae499c0fa402d809e0064016803f00660fdc4ab4033807e006404f871f0066000401f802d0032027c036804b20e6043c055925b12a1012e28d8817012241ca016c059005a1474025841080b3003400c849500c60004262845300ca1454096809f0e3e01b429e80a7082a00cc61a850b01d21b340158347090214ac27183a11b3e22940dc919d072e106406b80d5036a0f2a027c00d00320004036853d044600fc22c804f05820d5c07486cd00b6131424a805900c6142c61a805d00f201440ae405b800240343f687a500b60d3c1838984809f0034000803f08b2088c00c804f00b6131428a8495082a018c2858c3509c6178403c817080b7000422c8019013e403418f87ed20b21e94166834b060e255a027c9450822018c1668c20807f006404f8001005a00fc01a804f0822261404e8088809f027c000804b0a3a16244ea404b801a027c00080990c6e13141868514807f)) (q (ReplayFast.packedGroup 6 0x33241f880110031001600680070006000405b802b00160974002800900aa0d9c00d833f050211cc9438195004e010c19180228037001c00f8eca8013001c006800f0002002c01580b7021e00240ca928720e64f12004c007001e00340058001021e0c541c7825d0006006c00e802b000a026401380df01120024160834d0f361e8c7eb8ff5234e2cdc6878b328013000c1c7800909c2000412e802700ad0076003802b016e04c40bc8189004e0024943852306664af200dc0070002000c015825d1f42006c01381d50a464a1a00dc00d000e000401582b7000a02dc00583c5032a4a1c19f93dd0036007400fccb707e23afa00ec001021a1cc420f401b800e003c006800104ba026421a8629007e004640c8ff5234e279a001c01b0022000c05b8125032e039200dc00d0022026464c401180020eec008800d000e02643184011800e004400083bb078e006c68883f10091006e003800d0002002c12e8003077616ec04c8435024202dc2388197215a006c08883f1250e0cfc0878ebe8037003c4f34011800e00041dd83c7015a1b8a005c00104ba12e2000c0070036013466280010022346c0568c3500ce002a008c00d000e013466280991c8207e400d80010922346c2f480ad186a00dc00e806a8003001c0068011009a045404c8e4103f2002c0bb810f05de062400084f08023003c008893e8037003c008893f002b003c003800d002a013404c81151c82006c19b83ef00aa078c06c89e713be13640e7920f0582042200ec1310215006e003800d001e0454026898513ea279c08c82f906664f1200ac00d000e013404c8091024e38fa008c0110027003c4c24011800e0034026831d002a004c008801b016e020c6d282c704ee3a040cb819503ad006e003800d063a013404c8e2f07aa0bc40754011801a0c740088083024a04c40eb4011800e00340268099191e001c006804d01320042009c00d000e005404c804d063a0b8404a80fd0a72006c003804d1a0e007466c82e900260a1413582831a3233d48ca8cd4803b001c0268cd9003a0ba200dc007001a02640268ceb024a04c40a24015801a001c04a831d009a03f41b480c3002e005400d82e91a0e336400ec2f304ee09ac67d829719e9006e0068007012a0da4061831d000e005c026816d01063694163828505063b0c0528d5c802b001c00780fd097214fc03d80c113e1004e003870b009a340c19a8d07018e149c25c400f8af2003600784a70026003403d84b68027001c00980a325f5004e00380130a7e469c3f388150fda1d7c027800d001e005424582b100da008407f8e49017e16ec05b802700c2060c06282191bb1005629f800d271a12e2009c007009e047c7724011800e4a3471f400d896a00442e4800c8023003407e80e8801b0234003800d0a29003e00780070a2a104425b80970042040c083827d101d003e0038411023e013408a80e70675002e05b81131c81002600f802b04ad001e0188035000e0c1c004851b01aa0b0c02e4009801201a2003c00900d200d400880130666015407d830103660d9c239800901b203dc032828b000e41cc005830701aa496c0148033001e1b5468180ed241d004e25c8009806a002403d801b00660c1c3ab8014801300d4183801300120b3c01a401b822a00b2009c00b0f3d00362bc84b7001a4ddc009801b05b63e8416f800d234e1f842e381408037004c006852101c20502009c00b0026148c24e40138036004c0068fa10642469c3f388150fc61ee43f08fd7009e14840368099007e00642cf8ab50a8212ac83f809f049613ec07880ef01261a2c2bf83f307f20d8401788bb1f81006e00691a70fda1e94012831d22f5004e2e4800d8016004c00d800d003a14840278deb0fc63f1c3f08fd709b61f943f880ab01960ac49ee80b522b201dc7d0833707de19240578dd3052210a200ec6a50035003600983450a42013c006801b80262844027852100da050405d80990fce205401f862927ba2ad418381048027004c00d84b50042013c290806d00be02ec3f38815007e18a49ee89f2803714841f2805f0176292c3f68fa10f4a286c183940e802701b402785211bd61f9c40a812f0fc63f1c0098021017e03fc08180d30c52027404d93dd01963f1c3dc852100da15242a2801b0d3e0fec058871301161c0c2ac87a906de1224359401b80da42a2009c04f0a4237ac3f388150fc63f1c3f2810301960cf43f884db253615a2006cdeb0fc63f1c065400b801a004c0068001001605948678ef48017002c000801d0002002c006801b002e040402982c5007607440c78dde80770b5400d81010076063c01e403b85aa040401d803d817211f201dc3c5019900360058001003a01e4080800d0037062405b400d8002002c00e80790202003400d80b7038601cc00e8051058a00ac03c810102ae06540a78711008e03cc054401b80e6007402882c5005601e4080808902460454066819508ea4b948188046801b0144162807300560034036801b09d20b9407a8157069236d200dc051058a153c091400da3b6498c09184e080170004005806d0036040404c812c8017000477a8165050a0a1c6d882691ad50006005858f000200340cb912d0075006e0cb80b6801b002c2c78001225a00ec0c8816c801700f4000800b106a1aca005c00d01f200ac005400d801a) (ReplayFast.packedGroup 3 0x98003022a00040918014800712e429f80010072002400e800509ce01ec00c85c701ae036c4078063000602f400885bb019100060038115000e14fc000800900160074006800500f60062003c0010236003c05381f9002e36b4003828506b23ba40528d62800f000408d8006802f005c003400f8096006c0074001814e0002003c3ed000d003606e800c803b0304003401b80b2001a007c00f163d006600789f48023003c4ab400b801e2752004c00f127d001600789f08007003c4cc4001801a001c000802b013218c4003800d001e000401580030132097421a80051daa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29386 : (runProg 6 (evenMask 217) (s29386,get4 s29386 0) p29386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h80 h87 h90 h93 h118 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1155,Z5205,Z1155,Z1155⟩,⟨(R Z1990 u118 118),(R (R Z6805 u64 64) u128 128),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u49 Z2682 49),(R Z7614 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4107 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1323 26),(R Z5543 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6969 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2889 u118 118),Z7742,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z741,Z4676,Z741,Z741⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5795,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2313 109),Z7139,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1020,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1020,Z1020⟩,⟨Z1779,(R Z6218 u118 118),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z7430 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,Z5268,Z1173,Z1173⟩,⟨Z2029,(R (R Z6847 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2756,Z7647,Z2756,Z2756⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4312,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1392,(R (R Z5570 u87 87) u126 126),Z1392,Z1392⟩,⟨Z2204,(R Z6992 u70 70),Z2204,Z2204⟩,⟨Z2947,Z7774,Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4728,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5846,Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R Z7167 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1040,(R (R Z5014 u12 12) u76 76),Z1040,Z1040⟩,⟨Z1847,Z6506,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z7459,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1220 8),(R Z5301 u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2055,(R (R Z6883 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2818,(R (R Z7677 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z376 8),(R Z4418 u87 87),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1413,(R Z5678 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R (R Z7023 u70 70) u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3007 43),Z7803,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z957,(R (R Z4936 u12 12) u76 76),Z957,Z957⟩,⟨Z1627,Z5962,Z1627,Z1627⟩,⟨(R Z2456 u64 64),(R Z7234 u118 118),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3325⟩,⟨⟨Z1099,(R (R Z5030 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1879,Z6606,Z1879,Z1879⟩,⟨Z2639,(R (R Z7511 u64 64) u128 128),Z2639,Z2639⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R (R Z4084 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1304 u90 90),Z5408,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R (R Z6942 u70 70) u118 118),Z2077,Z2077⟩,⟨Z2847,(R (R Z7704 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),Z4587,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5770,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u107 Z2270 107),Z7099,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3074 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z994,(R (R Z4957 u12 12) u76 76),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6074 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3447⟩,⟨⟨Z1115,(R (R Z5046 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R Z6727 u70 70) u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,Z7569,Z2664,Z2664⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R Z5225 u87 87),Z1159,Z1159⟩,⟨(R (R Z1994 u70 70) u118 118),Z6820,(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨(R u113 Z2719 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z251 8),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1327 26),(R Z5548 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2155,(R Z6973 u70 70),Z2155,Z2155⟩,⟨Z2893,Z7754,Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),Z4690,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1534,(R Z5816 u126 126),Z1534,Z1534⟩,⟨(R u109 Z2319 109),Z7149,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1026,(R (R Z4992 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1784,(R (R Z6346 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z7441,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1205,(R Z5275 u126 126),Z1205,Z1205⟩,⟨Z2038,(R (R Z6855 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2787,Z7654,Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4368,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1397,(R Z5577 u87 87),Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2965 26),(R Z7783 u118 118),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4922 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,Z5857,Z1592,Z1592⟩,⟨(R u109 Z2360 109),Z7190,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3237⟩,⟨⟨Z1046,(R (R Z5018 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1856,Z6534,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,(R Z5310 u126 126),Z1240,Z1240⟩,⟨(R u8 Z2059 8),(R (R Z6897 u70 70) u118 118),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2830,(R (R (R Z7684 u64 64) u118 118) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z417 1),Z4492,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1420,Z5697,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R (R (R Z7030 u64 64) u70 70) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3031 107),(R Z7813 u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z970,(R (R Z4942 u12 12) u76 76),Z970,Z970⟩,⟨(R (R Z1648 u16 16) u64 64),Z5994,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7239,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3352⟩,⟨⟨Z1103,(R (R (R Z5034 u12 12) u76 76) u126 126),Z1103,Z1103⟩,⟨Z1884,(R Z6674 u118 118),Z1884,Z1884⟩,⟨Z2648,Z7533,Z2648,Z2648⟩,Z3686⟩⟩,⟨⟨⟨Z183,(R (R Z4090 u12 12) u76 76),Z183,Z183⟩,⟨(R u26 Z1311 26),(R Z5424 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2083,(R Z6947 u70 70),Z2083,Z2083⟩,⟨Z2856,(R (R Z7722 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z557 107),Z4600,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1494 93),(R Z5777 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2276 107),Z7110,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3080,(R (R Z7842 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z998,(R (R Z4961 u12 12) u76 76),Z998,Z998⟩,⟨Z1731,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z7288 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩,⟨⟨(R Z1142 u70 70),(R (R Z5050 u12 12) u76 76),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1953,Z6736,Z1953,Z1953⟩,⟨Z2668,(R Z7574 u118 118),Z2668,Z2668⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R Z5232 u87 87),Z1163,Z1163⟩,⟨Z2018,(R Z6825 u118 118),Z2018,Z2018⟩,⟨(R Z2731 u118 118),(R (R Z7632 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z300,(R Z4198 u87 87),Z300,Z300⟩,⟨Z1365,(R (R Z5557 u87 87) u126 126),Z1365,Z1365⟩,⟨Z2177,(R Z6977 u70 70),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z7759 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4704 u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5828,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2325 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3176⟩,⟨⟨Z1030,(R (R Z4996 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u107 Z1818 107),(R (R Z6398 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z7445,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,Z5282,Z1210,Z1210⟩,⟨Z2047,(R (R Z6862 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2795,(R Z7663 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z357 8),(R Z4388 u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1403,(R Z5581 u87 87),Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R Z7007 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7790 u64 64) u128 128),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z922,(R (R Z4928 u12 12) u76 76),Z922,Z922⟩,⟨Z1605,(R Z5864 u126 126),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7200,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3255⟩,⟨⟨(R u93 Z1076 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z6570,Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4062 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5333 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2063,(R Z6905 u70 70),Z2063,Z2063⟩,⟨(R Z2837 u87 87),(R Z7693 u118 118),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z455 u77 77),Z4556,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u26 Z1428 26),Z5753,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4946 u12 12) u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1654 80),(R Z6034 u70 70),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R Z2482 u128 128),Z7248,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3373⟩,⟨⟨Z1107,(R (R Z5038 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1888,(R (R (R Z6698 u64 64) u118 118) u128 128),Z1888,Z1888⟩,⟨Z2652,(R (R Z7551 u64 64) u128 128),Z2652,Z2652⟩,Z3710⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4097 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1315 26),Z5495,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2092,(R Z6959 u70 70),Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R (R (R Z7729 u64 64) u118 118) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4620,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1503 93),Z5783,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2301 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3094,(R (R Z7848 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z1004,(R (R Z4965 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1756,Z6134,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩,⟨⟨(R (R Z1146 u70 70) u118 118),(R (R (R Z5054 u12 12) u76 76) u126 126),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1962,(R (R Z6747 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2673,(R (R Z7587 u64 64) u128 128),Z2673,Z2673⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5249,Z1167,Z1167⟩,⟨Z2023,Z6834,Z2023,Z2023⟩,⟨Z2750,(R Z7639 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z310 8),Z4240,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1388,(R (R Z5564 u87 87) u126 126),Z1388,Z1388⟩,⟨Z2197,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R (R Z7765 u64 64) u118 118) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4716 u126 126),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1578,Z5839,Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z7161,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1034,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1034,Z1034⟩,⟨(R u107 Z1830 107),Z6470,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,(R Z5290 u126 126),Z1216,Z1216⟩,⟨Z2051,(R (R Z6877 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2808,(R Z7669 u118 118),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z365 8),(R Z4408 u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1409,Z5667,Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z7016 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7796 u64 64) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4932 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1617,(R Z5869 u126 126),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7226 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1095,(R (R Z5026 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1874,(R (R Z6597 u64 64) u128 128),Z1874,Z1874⟩,⟨Z2626,(R Z7497 u118 118),Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4074 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5377,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2067 8),(R Z6934 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2841,Z7699,Z2841,Z2841⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4576,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1457,Z5764,Z1457,Z1457⟩,⟨(R u43 Z2247 43),Z7076,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3047,(R (R (R Z7829 u64 64) u118 118) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z990,(R (R Z4951 u12 12) u76 76),Z990,Z990⟩,⟨Z1662,(R Z6062 u70 70),Z1662,Z1662⟩,⟨(R u49 Z2505 49),Z7263,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3392⟩,⟨⟨Z1111,(R (R Z5042 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R Z6718 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R (R (R Z7563 u64 64) u118 118) u128 128),Z2660,Z2660⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4103 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1319 26),(R Z5527 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2100 u72 72),(R Z6963 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,(R Z7737 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4640,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5788 u126 126),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2309 45),Z7128,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3102⟩,⟨⟨Z1016,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1016,Z1016⟩,⟨Z1771,Z6178,Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R Z7419 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩,⟨⟨Z1151,Z5199,Z1151,Z1151⟩,⟨Z1967,Z6784,Z1967,Z1967⟩,⟨Z2677,(R (R Z7596 u64 64) u128 128),Z2677,Z2677⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,(R Z5208 u87 87),Z1156,Z1156⟩,⟨(R Z1991 u70 70),Z6806,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2688 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4108 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1324 26),(R Z5544 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2890 u118 118) u128 128),Z7746,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4680,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z7143,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z1021,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1021,Z1021⟩,⟨Z1780,(R (R Z6230 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨Z2032,Z6850,Z2032,Z2032⟩,⟨Z2757,(R Z7648 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R Z348 u72 72),Z4340,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1393,(R Z5572 u87 87),Z1393,Z1393⟩,⟨Z2206,(R Z6995 u70 70),Z2206,Z2206⟩,⟨Z2958,(R (R Z7775 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R Z5848 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2356 109),(R (R (R Z7169 u64 64) u118 118) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1041,(R (R Z5015 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1849,Z6514,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3882,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u8 Z1221 8),Z5304,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2056 8),(R Z6889 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,(R Z7678 u118 118),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4420 u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1414 26),Z5682,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),(R Z7024 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),Z7806,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z958,(R (R Z4937 u12 12) u76 76),Z958,Z958⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R Z2457 u16 16),Z7236,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3328⟩,⟨⟨Z1100,(R (R Z5031 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1880,(R Z6638 u118 118),Z1880,Z1880⟩,⟨Z2645,(R Z7518 u118 118),Z2645,Z2645⟩,Z3682⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4086 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1308 26),(R Z5410 u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2078,(R Z6943 u70 70),Z2078,Z2078⟩,⟨Z2850,(R Z7708 u118 118),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1464 u76 76),(R Z5772 u126 126),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2271 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3075 u64 64),(R Z7838 u118 118),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z995,(R (R Z4958 u12 12) u76 76),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6082 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩,⟨⟨Z1122,(R (R Z5047 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u109 Z1936 109),(R Z6728 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2665,Z7570,Z2665,Z2665⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5226 u87 87),Z1160,Z1160⟩,⟨(R (R Z1995 u70 70) u118 118),Z6822,(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨(R u113 Z2720 113),(R Z7628 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z260 8),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u26 Z1333 26),(R Z5550 u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2172,(R Z6974 u70 70),Z2172,Z2172⟩,⟨(R u49 Z2895 49),(R Z7755 u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z755 80),Z4692,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u26 Z1537 26),Z5818,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2320 109),Z7150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1027,(R (R Z4993 u12 12) u76 76),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R (R Z6348 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z7442,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1206,Z5276,Z1206,Z1206⟩,⟨Z2043,Z6856,Z2043,Z2043⟩,⟨Z2789,(R Z7656 u118 118),Z2789,Z2789⟩⟩,⟨⟨(R Z352 u87 87),(R Z4376 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1398,(R Z5578 u87 87),Z1398,Z1398⟩,⟨(R u43 Z2221 43),(R Z7003 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2975,Z7784,Z2975,Z2975⟩⟩,⟨⟨Z883,(R (R (R Z4923 u12 12) u76 76) u87 87),Z883,Z883⟩,⟨(R u93 Z1599 93),(R Z5858 u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7191,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3248⟩,⟨⟨(R Z1064 u29 29),(R (R (R Z5019 u12 12) u76 76) u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1858,Z6542,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z7475 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,Z5311,Z1242,Z1242⟩,⟨Z2060,(R Z6898 u70 70),Z2060,Z2060⟩,⟨Z2834,(R (R Z7686 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),(R Z4506 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,Z5699,Z1422,Z1422⟩,⟨(R u107 Z2239 107),(R (R Z7032 u70 70) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7814 u64 64) u118 118) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z971,(R (R Z4943 u12 12) u76 76),Z971,Z971⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6014 u118 118),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u80 Z2474 80),(R Z7244 u118 118),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3357⟩,⟨⟨Z1104,(R (R Z5035 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1885,(R (R Z6686 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2649,Z7536,Z2649,Z2649⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4091 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1312 26),Z5473,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2086,(R Z6950 u70 70),Z2086,Z2086⟩,⟨Z2859,(R Z7723 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),Z4604,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1496 93),Z5779,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u76 76),Z7112,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3082,(R Z7844 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z999,(R (R Z4962 u12 12) u76 76),Z999,Z999⟩,⟨Z1742,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R (R Z7289 u64 64) u118 118) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3467⟩,⟨⟨(R Z1143 u118 118),(R (R Z5051 u12 12) u76 76),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1955,Z6742,Z1955,Z1955⟩,⟨Z2669,Z7576,Z2669,Z2669⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R (R Z5233 u87 87) u126 126),Z1164,Z1164⟩,⟨Z2020,(R (R Z6828 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2742,Z7633,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z305 8),(R Z4200 u87 87),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1371,(R Z5558 u87 87),Z1371,Z1371⟩,⟨Z2178,(R (R Z6978 u70 70) u118 118),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4708,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u78 Z1559 78),(R Z5830 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7158,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1031,(R (R Z4997 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z7449 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1211 8),Z5284,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2048,(R (R Z6868 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2796,(R (R Z7666 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z359 8),(R Z4392 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1404,(R (R Z5582 u87 87) u126 126),Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R (R (R Z7008 u64 64) u70 70) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R (R Z7793 u64 64) u118 118) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4929 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1610 93),(R Z5866 u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7201 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z6578,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4064 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5335 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2064 8),(R (R Z6913 u70 70) u118 118),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2838 u87 87),Z7694,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨Z1444,Z5760,Z1444,Z1444⟩,⟨(R u43 Z2243 43),Z7041,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R Z7823 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4947 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1656,(R Z6042 u70 70),Z1656,Z1656⟩,⟨(R u49 Z2490 49),(R Z7253 u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨Z1108,(R (R Z5039 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1889,(R (R (R Z6700 u64 64) u118 118) u128 128),Z1889,Z1889⟩,⟨Z2653,(R (R Z7556 u64 64) u128 128),Z2653,Z2653⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4099 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1316 26),Z5499,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2097 u72 72),(R Z6960 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2866 u64 64),(R (R Z7731 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z4628,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R u93 Z1505 93),(R Z5784 u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2306 45),Z7121,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7850 u64 64) u118 118) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1005,Z1005⟩,⟨Z1768,(R (R Z6165 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z7411,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R (R Z5055 u12 12) u76 76),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1964,(R Z6760 u118 118),Z1964,Z1964⟩,⟨Z2674,Z7588,Z2674,Z2674⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,Z5255,Z1168,Z1168⟩,⟨Z2025,(R Z6835 u118 118),Z2025,Z2025⟩,⟨Z2751,(R (R Z7642 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z320,(R Z4246 u126 126),Z320,Z320⟩,⟨Z1389,(R Z5566 u87 87),Z1389,Z1389⟩,⟨Z2201,(R Z6983 u70 70),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4718,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,Z5842,Z1579,Z1579⟩,⟨(R u45 Z2332 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3183⟩,⟨⟨Z1035,(R (R Z5001 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1833,Z6486,Z1833,Z1833⟩,⟨(R Z2574 u118 118),Z7455,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1217 8),Z5295,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2052,(R Z6879 u118 118),Z2052,Z2052⟩,⟨Z2810,(R (R Z7672 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z366 8),(R Z4409 u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,Z5669,Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R (R Z7018 u70 70) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z7797,Z2999,Z2999⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4933 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1623 u87 87),(R Z5871 u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7227,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3263⟩,⟨⟨Z1096,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1096,Z1096⟩,⟨Z1875,(R (R Z6598 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2628,(R (R Z7500 u64 64) u128 128),Z2628,Z2628⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4075 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5378,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2068 8),(R Z6936 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,(R Z7701 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨(R (R Z1460 u76 76) u90 90),Z5765,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R (R Z7831 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z991,(R (R (R Z4952 u12 12) u76 76) u87 87),Z991,Z991⟩,⟨(R u80 Z1665 80),(R Z6066 u70 70),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2506 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3393⟩,⟨⟨Z1112,(R (R Z5043 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u109 Z1924 109),(R Z6719 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,(R (R Z7565 u64 64) u128 128),Z2661,Z2661⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4104 u12 12) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1320 26),(R (R Z5530 u87 87) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2101 u72 72),(R Z6964 u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2885,Z7738,Z2885,Z2885⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R Z4642 u126 126),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5789,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2310 45),Z7131,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1017,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1017,Z1017⟩,⟨Z1773,Z6186,Z1773,Z1773⟩,⟨Z2522,(R (R Z7422 u64 64) u128 128),Z2522,Z2522⟩,Z3501⟩,⟨⟨Z1152,Z5201,Z1152,Z1152⟩,⟨Z1969,Z6788,Z1969,Z1969⟩,⟨Z2678,(R Z7601 u118 118),Z2678,Z2678⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1157,Z5221,Z1157,Z1157⟩,⟨(R (R Z1992 u70 70) u118 118),(R Z6814 u118 118),(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨(R u49 Z2694 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4110 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1325 26),(R Z5546 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6971 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u128 128),(R (R Z7747 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4684,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1530 26),Z5807,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2315 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z1022,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1022,Z1022⟩,⟨Z1781,Z6310,Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z7434,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,Z5273,Z1203,Z1203⟩,⟨Z2034,Z6851,Z2034,Z2034⟩,⟨Z2758,Z7649,Z2758,Z2758⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4356,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1394,(R Z5573 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2212 43),(R (R Z6997 u70 70) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2959 26),Z7776,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R Z5852 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2357 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1042,(R (R Z5016 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1850,(R Z6518 u118 118),Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z7462,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1223,Z5307,Z1223,Z1223⟩,⟨Z2057,(R Z6892 u70 70),Z2057,Z2057⟩,⟨Z2821,(R (R Z7681 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4480,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1415 26),(R Z5685 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2235 107),(R (R (R Z7026 u64 64) u70 70) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R (R Z7807 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z959,(R (R (R Z4938 u12 12) u76 76) u87 87),Z959,Z959⟩,⟨(R Z1646 u16 16),Z5986,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7237 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3337⟩,⟨⟨Z1101,(R (R Z5032 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1881,(R (R Z6650 u64 64) u128 128),Z1881,Z1881⟩,⟨Z2646,Z7525,Z2646,Z2646⟩,Z3683⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4088 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1309 26),Z5411,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2080,(R (R (R Z6945 u64 64) u70 70) u128 128),Z2080,Z2080⟩,⟨Z2852,(R Z7714 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),Z4589,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5773,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),Z7107,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7839 u64 64) u118 118) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z996,(R (R Z4959 u12 12) u76 76),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6086 u70 70) u118 118),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7285,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3463⟩,⟨⟨Z1126,(R (R Z5048 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1939,(R Z6729 u70 70),Z1939,Z1939⟩,⟨Z2666,Z7571,Z2666,Z2666⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z5227 u87 87),Z1161,Z1161⟩,⟨Z1996,Z6823,Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4118 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,(R Z5551 u87 87),Z1360,Z1360⟩,⟨Z2175,(R Z6975 u70 70),Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z7756,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z756 80),Z4696,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1547 93),Z5819,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2322 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1028,(R (R Z4994 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u43 Z1792 43),Z6366,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1207 8),Z5277,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2044,Z6857,Z2044,Z2044⟩,⟨Z2791,(R (R Z7659 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨(R u8 Z354 8),(R Z4382 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1399,(R (R Z5579 u87 87) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R (R Z7005 u70 70) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,Z7785,Z2986,Z2986⟩⟩,⟨⟨Z906,(R (R Z4925 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1601 93),Z5859,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7192,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3250⟩,⟨⟨Z1065,(R (R Z5020 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1859,Z6550,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4054 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R Z5330 u87 87),Z1245,Z1245⟩,⟨Z2061,(R (R (R Z6900 u64 64) u70 70) u128 128),Z2061,Z2061⟩,⟨(R Z2835 u87 87),(R (R Z7687 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4508 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1424 26),(R Z5700 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7033 u64 64) u70 70) u118 118) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z982,(R (R Z4944 u12 12) u76 76),Z982,Z982⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u80 Z2476 80),Z7246,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3359⟩,⟨⟨Z1105,(R (R Z5036 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1886,(R (R Z6688 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2650,(R (R Z7538 u64 64) u128 128),Z2650,Z2650⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4092 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1313 26),Z5483,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2087,(R (R Z6955 u70 70) u118 118),Z2087,Z2087⟩,⟨(R Z2861 u64 64),(R (R Z7726 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4612,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5781 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z7114 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3092,(R (R (R Z7845 u64 64) u118 118) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z1002,(R (R Z4963 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1754,Z6110,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨(R (R Z1144 u70 70) u118 118),(R (R (R Z5052 u12 12) u76 76) u126 126),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1956,(R Z6744 u118 118),Z1956,Z1956⟩,⟨Z2671,(R (R Z7577 u64 64) u128 128),Z2671,Z2671⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R Z5234 u87 87),Z1165,Z1165⟩,⟨Z2021,Z6829,Z2021,Z2021⟩,⟨Z2748,Z7634,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z308 8),Z4224,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1385,(R Z5559 u87 87),Z1385,Z1385⟩,⟨Z2195,(R Z6979 u70 70),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7763 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4712,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1572,Z5831,Z1572,Z1572⟩,⟨Z2329,(R Z7159 u118 118),Z2329,Z2329⟩,(R Z3180 u64 64)⟩,⟨⟨Z1032,(R (R Z4998 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u107 Z1827 107),Z6454,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z7450,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1213 8),Z5285,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2049,(R (R Z6873 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2797,Z7667,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z360 8),(R Z4400 u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1407,(R Z5585 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R Z7012 u70 70) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u90 90),Z7794,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4930 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1611 93),Z5867,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7215,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1078,(R (R Z5024 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1869,(R Z6586 u118 118),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4068 u12 12) u76 76) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5338 u87 87) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2065 8),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2839 u87 87),Z7695,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4568,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1446,Z5761,Z1446,Z1446⟩,⟨(R u43 Z2244 43),Z7047,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4949 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1657 80),(R Z6046 u70 70),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2491 49),Z7255,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3378⟩,⟨⟨Z1109,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1109,Z1109⟩,⟨Z1890,(R (R Z6706 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2654,(R (R Z7560 u64 64) u128 128),Z2654,Z2654⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4101 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1317 26),Z5502,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2098 u72 72),(R Z6961 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(R (R Z7732 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4632,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1507 93),(R Z5786 u126 126),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2307 45),Z7122,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7851 u64 64) u118 118) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1007,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1007,Z1007⟩,⟨Z1769,(R (R Z6166 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2519 113),Z7413,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩,⟨⟨Z1149,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1149,Z1149⟩,⟨Z1965,Z6782,Z1965,Z1965⟩,⟨Z2675,Z7591,Z2675,Z2675⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1169,(R Z5256 u126 126),Z1169,Z1169⟩,⟨Z2026,Z6837,Z2026,Z2026⟩,⟨Z2754,Z7643,Z2754,Z2754⟩⟩,⟨⟨Z341,(R Z4248 u126 126),Z341,Z341⟩,⟨Z1390,(R Z5567 u87 87),Z1390,Z1390⟩,⟨Z2202,(R (R Z6988 u70 70) u118 118),Z2202,Z2202⟩,⟨Z2942,(R (R Z7768 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4720,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,Z5843,Z1580,Z1580⟩,⟨(R u45 Z2334 45),Z7164,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1037,(R (R Z5012 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1837,(R (R Z6490 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2575,(R Z7457 u118 118),Z2575,Z2575⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1218 8),(R Z5296 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2053 8),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,Z7673,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4414 u87 87) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R (R Z7021 u64 64) u70 70) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3002 43),Z7798,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z936,(R (R Z4934 u12 12) u76 76),Z936,Z936⟩,⟨Z1625,(R Z5954 u70 70),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7228,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3319⟩,⟨⟨Z1097,(R (R Z5028 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1876,(R (R Z6599 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2633,Z7504,Z2633,Z2633⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4076 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1296,Z5384,Z1296,Z1296⟩,⟨(R u8 Z2069 8),(R Z6937 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2844,Z7702,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z525 43),(R Z4584 u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1461 u90 90),(R Z5766 u126 126),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2250 43),Z7087,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,(R (R Z7832 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z992,(R (R Z4954 u12 12) u76 76),Z992,Z992⟩,⟨(R u80 Z1668 80),(R Z6070 u70 70),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2507 113),Z7266,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨Z1113,(R (R Z5044 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u109 Z1925 109),(R Z6722 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,Z7567,Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4105 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1321 26),(R Z5531 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2887 u118 118) u128 128),Z7739,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z724,(R Z4644 u126 126),Z724,Z724⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5791,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2311 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1018,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1018,Z1018⟩,⟨Z1774,Z6206,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z7425,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨Z1153,Z5203,Z1153,Z1153⟩,⟨Z1970,Z6791,Z1970,Z1970⟩,⟨Z2679,(R (R Z7604 u64 64) u128 128),Z2679,Z2679⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,(R Z5223 u87 87),Z1158,Z1158⟩,⟨(R (R Z1993 u70 70) u118 118),(R (R Z6817 u64 64) u128 128),(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨(R u113 Z2718 113),(R Z7623 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z4112 u12 12) u76 76),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1326 26),(R Z5547 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6972 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2892 u118 118) u128 128),(R (R Z7753 u64 64) u128 128),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4688 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1532 26),Z5810,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2316 109),Z7146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1025,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1025,Z1025⟩,⟨Z1782,(R Z6334 u118 118),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z7435,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1204 8),Z5274,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2035,Z6854,Z2035,Z2035⟩,⟨Z2760,(R (R Z7651 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4364 u126 126),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1395,(R Z5576 u87 87),Z1395,Z1395⟩,⟨(R u43 Z2213 43),(R Z6998 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2962 26),(R (R Z7781 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4921 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z5856,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7172 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1045,(R (R Z5017 u12 12) u76 76),Z1045,Z1045⟩,⟨Z1853,(R (R Z6530 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z7466,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1238,(R Z5308 u126 126),Z1238,Z1238⟩,⟨(R u8 Z2058 8),(R Z6895 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2827,(R Z7683 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),Z4484,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1417 26),(R Z5696 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2237 107),(R (R Z7027 u70 70) u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z960,(R (R Z4940 u12 12) u76 76),Z960,Z960⟩,⟨(R Z1647 u64 64),Z5990,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7238,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z1102,(R (R Z5033 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1882,(R (R Z6670 u64 64) u128 128),Z1882,Z1882⟩,⟨Z2647,(R (R Z7530 u64 64) u128 128),Z2647,Z2647⟩,Z3684⟩⟩,⟨⟨⟨Z177,(R (R Z4089 u12 12) u76 76),Z177,Z177⟩,⟨(R u26 Z1310 26),(R Z5423 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2081,(R Z6946 u70 70),Z2081,Z2081⟩,⟨Z2853,(R (R Z7717 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1493 93),Z5776,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2274 107),Z7109,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z997,(R (R Z4960 u12 12) u76 76),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6094 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3464⟩,⟨⟨Z1132,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1132,Z1132⟩,⟨Z1943,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1943,Z1943⟩,⟨Z2667,Z7573,Z2667,Z2667⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,(R Z5230 u87 87),Z1162,Z1162⟩,⟨Z2017,Z6824,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4120 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1362,(R Z5554 u87 87),Z1362,Z1362⟩,⟨Z2176,(R Z6976 u70 70),Z2176,Z2176⟩,⟨Z2916,(R (R Z7758 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z758 80),Z4700,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5825,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 Z2323 109),Z7152,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1029,(R (R Z4995 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R Z6386 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z7444,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1209 8),Z5281,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2046,Z6858,Z2046,Z2046⟩,⟨Z2794,Z7661,Z2794,Z2794⟩⟩,⟨⟨(R u8 Z356 8),(R Z4384 u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1401,(R Z5580 u87 87),Z1401,Z1401⟩,⟨(R u43 Z2223 43),(R Z7006 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u126 126),(R (R Z7786 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z921,(R (R Z4927 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1602 93),Z5863,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7193,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3252⟩,⟨⟨(R Z1067 u29 29),(R (R Z5021 u12 12) u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1862,(R Z6554 u118 118),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4056 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5332 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2062 8),(R Z6904 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2836 u87 87),Z7688,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1426 26),Z5701,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2241 107),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4945 u12 12) u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u80 Z2479 80),(R (R Z7247 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3372⟩,⟨⟨Z1106,(R (R Z5037 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1887,(R Z6694 u118 118),Z1887,Z1887⟩,⟨Z2651,(R (R Z7545 u64 64) u128 128),Z2651,Z2651⟩,Z3708⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4096 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1314 26),Z5484,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2089,(R (R (R Z6958 u64 64) u70 70) u128 128),Z2089,Z2089⟩,⟨(R Z2864 u64 64),(R Z7728 u118 118),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4616 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1501 93),Z5782,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2300 45),Z7115,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3093,(R (R Z7847 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1003,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1003,Z1003⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩,⟨⟨(R (R Z1145 u70 70) u118 118),(R (R Z5053 u12 12) u76 76),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1959,Z6745,Z1959,Z1959⟩,⟨Z2672,(R Z7584 u118 118),Z2672,Z2672⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1166,Z5248,Z1166,Z1166⟩,⟨Z2022,Z6830,Z2022,Z2022⟩,⟨Z2749,Z7637,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z309 8),Z4238,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1387,(R Z5561 u87 87),Z1387,Z1387⟩,⟨Z2196,(R Z6980 u70 70),Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R Z7764 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4714 u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1577,(R Z5837 u126 126),Z1577,Z1577⟩,⟨(R u45 Z2330 45),Z7160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1033,(R (R Z4999 u12 12) u76 76),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z6466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z7451,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1215 8),Z5288,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2050,(R Z6874 u118 118),Z2050,Z2050⟩,⟨Z2807,Z7668,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z363 8),(R Z4406 u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1408,(R (R Z5586 u87 87) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R (R (R Z7015 u64 64) u70 70) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7795 u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z932,(R (R Z4931 u12 12) u76 76),Z932,Z932⟩,⟨(R u93 Z1614 93),(R Z5868 u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7223 u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5025 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,Z6594,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7489,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4073 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1258 26),Z5358,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2066,(R Z6933 u70 70),Z2066,Z2066⟩,⟨Z2840,(R (R Z7696 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z503 78),Z4572,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1448,Z5763,Z1448,Z1448⟩,⟨(R u43 Z2245 43),Z7075,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),(R Z7828 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z989,(R (R (R Z4950 u12 12) u76 76) u126 126),Z989,Z989⟩,⟨(R u80 Z1659 80),(R Z6058 u70 70),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2495 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3380⟩,⟨⟨Z1110,(R (R Z5041 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u45 Z1892 45),(R Z6713 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R Z7562 u118 118),Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨Z194,(R (R Z4102 u12 12) u76 76),Z194,Z194⟩,⟨(R u26 Z1318 26),(R Z5522 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2099 u72 72),(R Z6962 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2873,Z7735,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4636,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1510 93),Z5787,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2308 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3101 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1009,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1009,Z1009⟩,⟨Z1770,(R (R Z6168 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2520 113),Z7414,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3498⟩,⟨⟨Z1150,(R Z5194 u87 87),Z1150,Z1150⟩,⟨Z1966,Z6783,Z1966,Z1966⟩,⟨Z2676,(R Z7593 u118 118),Z2676,Z2676⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1170,Z5257,Z1170,Z1170⟩,⟨Z2028,(R (R Z6838 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2755,Z7646,Z2755,Z2755⟩⟩,⟨⟨Z344,Z4252,Z344,Z344⟩,⟨Z1391,(R Z5569 u87 87),Z1391,Z1391⟩,⟨Z2203,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2203,Z2203⟩,⟨Z2946,Z7770,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4724 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,(R Z5845 u126 126),Z1581,Z1581⟩,⟨(R u45 Z2335 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z1039,(R (R Z5013 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1840,Z6498,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z7458,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1219,Z5300,Z1219,Z1219⟩,⟨Z2054,(R (R Z6882 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2816,(R Z7674 u118 118),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4416 u87 87) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1412,Z5672,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z7022 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3005 43),(R (R Z7802 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z941,(R (R (R Z4935 u12 12) u76 76) u126 126),Z941,Z941⟩,⟨Z1626,(R Z5956 u70 70),Z1626,Z1626⟩,⟨Z2435,Z7229,Z2435,Z2435⟩,Z3322⟩,⟨⟨Z1098,(R (R Z5029 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1878,(R (R Z6600 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2636,(R Z7508 u118 118),Z2636,Z2636⟩,Z3679⟩⟩,⟨⟨⟨Z139,(R (R Z4082 u12 12) u76 76),Z139,Z139⟩,⟨(R u93 Z1299 93),Z5396,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2076,(R Z6940 u70 70),Z2076,Z2076⟩,⟨Z2846,Z7703,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z530 43),Z4585,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5769,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z7094 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R Z7833 u118 118),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4956 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1673 u128 128),(R Z6072 u70 70),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2508 113),Z7270,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩,⟨⟨Z1114,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1114,Z1114⟩,⟨(R u109 Z1930 109),(R Z6725 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,Z7568,Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4106 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1322 26),(R Z5542 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6967 u70 70) u118 118),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z7740 u64 64) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z736,Z4648,Z736,Z736⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5792,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z7138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3105⟩,⟨⟨Z1019,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1019,Z1019⟩,⟨Z1778,Z6214,Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z7428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨Z1154,Z5204,Z1154,Z1154⟩,⟨Z1980,(R (R Z6792 u64 64) u128 128),Z1980,Z1980⟩,⟨Z2680,(R (R Z7611 u64 64) u128 128),Z2680,Z2680⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29386 ok29386)
