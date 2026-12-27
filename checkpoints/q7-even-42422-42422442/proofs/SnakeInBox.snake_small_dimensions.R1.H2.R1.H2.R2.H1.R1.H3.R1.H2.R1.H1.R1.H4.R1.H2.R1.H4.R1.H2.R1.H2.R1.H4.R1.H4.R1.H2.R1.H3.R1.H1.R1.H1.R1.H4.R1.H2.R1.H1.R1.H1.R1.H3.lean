import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s42327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872483031964266987576) (lf 855780696961564720) (lf 57349)) (node (lf 87421577519247) (lf 9371765723749927010320) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825655861) (lf 9371783759039157452854) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 127558314950712) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110510650499207) (lf 3383707) (lf 8560054953404329705510) (lf 110510650499207)) (node (lf 57728185999399) (lf 113260301500446) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228341815) (lf 1044957718224109576) (lf 4228341815) (lf 4228341815)) (node (lf 1663131) (lf 6567779555349635563528) (lf 1663131) (lf 1663131))) (node (node (lf 711647915559436422) (lf 3277113) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577771) (lf 138552156323916) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035941177416278150) (lf 950350790772703252) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190661) (lf 3260781) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816619602099) (lf 7379562412976084877352) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854107422429315212) (lf 950367284655325222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 8707655914397899292686) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1409359877) (lf 9372081034555501134010) (lf 129753110380600) (lf 1409359877)) (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (node (lf 94298575369917379513745432) (lf 138550948364346) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827015) (lf 950373883738456132) (lf 1827015) (lf 1827015))) (node (node (lf 7379454317793297612932) (lf 3277077) (lf 9002812842170206535722) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 98967589650476) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911309471) (lf 950352989259120652) (lf 105015911309471) (lf 105015911309471)) (node (lf 1135030266232471756) (lf 7674611221371986198536) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 44533509398537) (lf 3178821) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288686607) (lf 7084306415907579953182) (lf 3288686607) (lf 3288686607)) (node (lf 114912455598217) (lf 122606553661476) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 3825639475) (lf 9371873823335123632168) (lf 3825639475) (lf 3825639475)) (node (lf 8191291231262545068174) (lf 1004407181917274154) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017630414) (lf 738671706507608084) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 11074183301) (lf 14093884494345342271550) (lf 6272640672762163413028) (lf 11074183301)) (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 855786745484361882) (lf 116561923440716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973286937) (lf 1099008065611399276) (lf 5973286937) (lf 5973286937))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 1044931877552980016) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 116560312827956) (lf 102815948431499) (lf 102815948431499)) (node (lf 12953575601) (lf 1062965519932293132) (lf 12953575601) (lf 12953575601)) (node (lf 15101304993) (lf 8560145008904202862600) (lf 15101304993) (lf 15101304993))) (node (node (lf 114908697043081) (lf 3375445) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449403407) (lf 9371765731446508404766) (lf 7449403407) (lf 7449403407)) (node (lf 13893197963) (lf 127558315409512) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1044912086343680012) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84122774184073) (lf 94567664025616) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852171285) (lf 7084387488397454164012) (lf 7852171285) (lf 7852171285)) (node (lf 114912858317001) (lf 122607358115888) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852564565) (lf 8707800032884510294036) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13355835527) (lf 17047716032) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 127004935774343) (lf 7379562404179991855128) (lf 127004935774343) (lf 127004935774343)) (node (lf 1423172670513905708) (lf 1004393985495842824) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1007691) (lf 7674485120582419595272) (lf 1007691) (lf 1007691))) (node (node (lf 7527046280383705464964) (lf 3211569) (lf 1098976173398360114) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 112162668904506) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840311429) (lf 1004399483456716814) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 9002677717688710758412) (lf 1990887) (lf 1990887))) (node (node (lf 3422773267) (lf 3490145) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766697) (lf 6863008542915004121128) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886871749) (lf 950373881590972452) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 855771899660582926) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671579283) (lf 6715371526736136437776) (lf 10671579283) (lf 10671579283)) (node (lf 93696104703966975552176150) (lf 7084387492795500675124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 950363986925699122) (lf 1745107) (lf 1745107)) (node (lf 1135041811574325428) (lf 855775199403425830) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 155655) (lf 8523849851) (lf 1062946279820984368) (lf 155655)) (node (lf 8191210140627843104918) (lf 7600923328666862616592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 9298077847537477845046) (lf 31339772715033) (lf 31339772715033)) (node (lf 974919) (lf 130856849883192) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3293449) (lf 8707655927592038826022) (lf 84122371432581)) (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341883) (lf 1071979315988381704) (lf 8523341883) (lf 8523341883)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749))) (node (node (lf 927828394321764486) (lf 3244349) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 1004399483859370004) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8560027917512914272268) (lf 15906676901) (lf 15906676901))) (node (node (lf 810731505810817156) (lf 3482023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133603213615283) (lf 8265006128515753967656) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465414) (lf 1044957720237375526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1098956382189060110) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2483134469) (lf 14020088513050675347548) (lf 936853186835775550) (lf 2483134469)) (node (lf 1008911880453079192) (lf 102264782405656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 3959840811) (lf 8265069192104676802624) (lf 3959840811) (lf 3959840811)) (node (lf 1630359) (lf 1098994320709419076) (lf 1630359) (lf 1630359))) (node (node (lf 1006739467) (lf 3408153) (lf 1098971775351849002) (lf 1006739467)) (node (lf 128104984289445) (lf 109962706092076) (lf 128104984289445) (lf 128104984289445)) (node (lf 864796144299327646) (lf 950357387305697292) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 7010555456314998652936) (lf 778271) (lf 778271))) (node (node (lf 79724190736521) (lf 3293509) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449485351) (lf 92369580261406) (lf 7449485351) (lf 7449485351)) (node (lf 7969930299079227113608) (lf 122606956314666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 792710503989641228) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 3557187621) (lf 9298167911833444024360) (lf 3557187621) (lf 3557187621)) (node (lf 1712209) (lf 1004417077522071594) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 6567806583544469602324) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1105927) (lf 17114816703) (lf 8560036937906308562980) (lf 1105927)) (node (lf 125906229502117) (lf 9297915701458217795608) (lf 125906229502117) (lf 125906229502117)) (node (lf 1126002723126591642) (lf 138552290541646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368537) (lf 6051162634893771505672) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017446539126980612) (lf 3162407) (lf 8781505959779352690736) (lf 81000834017446539126980612)) (node (lf 102266125508746) (lf 139650057355316) (lf 102266125508746) (lf 102266125508746)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 8781587002582412951560) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 97317584773257) (lf 3539285) (lf 97317584773257) (lf 97317584773257)) (node (lf 11142328850567661928462) (lf 7600923336363444011038) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928551710733) (lf 130856850292846) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227))) (node (node (lf 119307280490633) (lf 105562780467216) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 950373882396278832) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576213) (lf 801730904363253796) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1122313) (lf 16913268928) (lf 8707664933691781955620) (lf 1122313)) (node (lf 126455112851590) (lf 7822320290746845429784) (lf 126455112851590) (lf 126455112851590)) (node (lf 1423205656265392172) (lf 1004399483054063624) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1827037) (lf 792721504474628104) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3195187) (lf 1062977062656868408) (lf 1171471)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (node (lf 1026932878649892996) (lf 950363984509779982) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315726437) (lf 792721504743063564) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3228003) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944616) (lf 7822239234749645635624) (lf 105564995944616) (lf 105564995944616)) (node (lf 130306155323589) (lf 1062972118612672548) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1071944681774759950) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 7600815242275805528080) (lf 12550627467) (lf 12550627467)) (node (lf 135802505322675) (lf 109963242962996) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327672045637) (lf 1044957721042681906) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800631) (lf 1071947981517602854) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 16980599027) (lf 936846589766008882) (lf 1138821)) (node (lf 88521357598865) (lf 109960827043856) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362543157) (lf 9298023806540972556346) (lf 4362543157) (lf 4362543157)) (node (lf 1777875) (lf 1044951124778221630) (lf 1777875) (lf 1777875))) (node (node (lf 110512261111941) (lf 3244301) (lf 792726996664057898) (lf 110512261111941)) (node (lf 31339370061833) (lf 105564391079976) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672799) (lf 950340894631034892) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 747672308692598792) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175854093) (lf 3350935) (lf 26939175854093) (lf 26939175854093)) (node (lf 792728653582860428) (lf 1835104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729259970569) (lf 950367283447365652) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 6567788564747913576460) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087049461892) (lf 3309941) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133602945163411) (lf 8265042157312772997160) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300559) (lf 1098994318696153126) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 765699907515662356) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 1098982773421408318) (lf 4630814725)) (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124557991190806554) (lf 138551351017536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 1071972723750453328) (lf 6510288981) (lf 6510288981))) (node (node (lf 10403029131) (lf 3359007) (lf 8707908131370195288106) (lf 10403029131)) (node (lf 1044931881915957412) (lf 1409068) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1144019321196298398) (lf 950363984375562252) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826975) (lf 801715504221143048) (lf 1826975) (lf 1826975))) (node (node (lf 88520417992841) (lf 3391821) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228210727) (lf 6862963501421172195358) (lf 4228210727) (lf 4228210727)) (node (lf 8560262142083443753096) (lf 14161281080) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8560081960708442816524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 3825639461) (lf 9372080988917983051816) (lf 3825639461) (lf 3825639461)) (node (lf 53331750412361) (lf 1062972119015325738) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 6567833605142233874452) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764852231) (lf 140204578824383) (lf 7010528450110397169700) (lf 4764852231)) (node (lf 1026919682362613892) (lf 7822194189957278826520) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8389140539) (lf 1004379691844468744) (lf 8389140539) (lf 8389140539)) (node (lf 1008925627771322520) (lf 630578718380752904) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112709673787531) (lf 3457321) (lf 9002947953457562779696) (lf 112709673787531)) (node (lf 128655344099466) (lf 113261912113206) (lf 128655344099466) (lf 128655344099466)) (node (lf 11953940565911115702276) (lf 122606285078542) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 876647) (lf 6493893502061884063756) (lf 876647) (lf 876647))) (node (node (lf 6493974569610265067656) (lf 3359067) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288702993) (lf 9371900839435329765406) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 950352990869733412) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 8781713105571002810380) (lf 8255266859) (lf 8255266859))) (node (node (lf 972865490711134356) (lf 1179664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098977826827436180) (lf 7600977387255553949740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556881) (lf 1062965522348212272) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 936838893184614436) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 1098968476816965668) (lf 40134926082057)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244511) (lf 950363984107126792) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 936836692550746120) (lf 1810587) (lf 1810587))) (node (node (lf 5301854223) (lf 3326259) (lf 8707908142365311565886) (lf 5301854223)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (node (lf 5302198343) (lf 1044951121556996110) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 882793497290637324) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446778294416) (lf 7084387486198430908456) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306155323533) (lf 1004396186532397094) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845393964) (lf 7674593210272011567118) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10551960982613777399830) (lf 9371702673355143708688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 1098994319501459506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 855777398426681386) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204363) (lf 17114816747) (lf 104464342564920) (lf 1204363)) (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 35737953443865) (lf 113262180548666) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 1071972722542493758) (lf 1777815) (lf 1777815))) (node (node (lf 110512261243017) (lf 3375377) (lf 8560081977201117233194) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 123156577386536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117051) (lf 950349690724188172) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980386013) (lf 8707610875103090622472) (lf 16980386013) (lf 16980386013))) (node (node (lf 44533509398543) (lf 3473729) (lf 44533509398543) (lf 44533509398543)) (node (lf 1062944631225090188) (lf 2080894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 1062972117538930708) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 765688906225369100) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691192343) (lf 3424633) (lf 3691192343) (lf 3691192343)) (node (lf 1089971177462849682) (lf 9371864816135868874792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 113813078204559) (lf 1004400584847409194) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 1044923084413141012) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 1062977066146562152) (lf 13221568645)) (node (lf 10773348927599102173188) (lf 6198817661073102192664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 1062977070374420584) (lf 6510288969) (lf 6510288969))) (node (node (lf 11476787339) (lf 3490079) (lf 8707664940288851722288) (lf 11476787339)) (node (lf 1044931881915941000) (lf 105565196386356) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 35738356228145) (lf 950373879980359692) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 936823494652919816) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114909770817679) (lf 3457359) (lf 114909770817679) (lf 114909770817679)) (node (lf 7449600043) (lf 98966650126366) (lf 7449600043) (lf 7449600043)) (node (lf 13893214411) (lf 116011631378500) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 801717703244398604) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330573028832560988180) (lf 3539327) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 1099000916034355242) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 801722101290909716) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 17114833089) (lf 792723698129174564) (lf 11208302727)) (node (lf 6912663591) (lf 6863008534118911098904) (lf 6912663591) (lf 6912663591)) (node (lf 4362510381) (lf 116009215262728) (lf 4362510381) (lf 4362510381)) (node (lf 761883) (lf 720654014831771656) (lf 761883) (lf 761883))) (node (node (lf 112711552868493) (lf 3326251) (lf 9003074054247129382960) (lf 112711552868493)) (node (lf 26941055131661) (lf 138550679928886) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377215173) (lf 1004393985898496014) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055115281) (lf 7822194198753371848744) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947084) (lf 116009483042852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 738678309348737038) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 6346391609265000529936) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 8265069181109560524844) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322158224) (lf 1098994319367241776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1135041812513980596) (lf 1098968479770247204) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 8707908128071660404772) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 94568603549726) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956087) (lf 950373879711924232) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 1098966279136378888) (lf 1728715) (lf 1728715))) (node (node (lf 113809185431687) (lf 3522871) (lf 8707908152260916215888) (lf 113809185431687)) (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 1071979316391034894) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1071944681640542220) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182981059645284720644) (lf 3342697) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11289668611578937106450) (lf 8264979106917989695528) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8707854109071898132676) (lf 116009617260582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 792711603501269006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88521357615247) (lf 7600833256674315042832) (lf 88521357615247) (lf 88521357615247)) (node (lf 1107986125593821334) (lf 7527109351664846848054) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406084) (lf 116011630624824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597305) (lf 1062942981286101034) (lf 7852597305) (lf 7852597305)))))) (node (node (node (node (node (lf 90117) (lf 1693418338057388088) (lf 882802294725836848) (lf 90117)) (node (lf 105014032031887) (lf 7084387473004291375120) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558569) (lf 105565330604086) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 129756532932664) (lf 729159) (lf 729159))) (node (node (lf 92919001325703) (lf 3178761) (lf 792724797640802342) (lf 92919001325703)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 1062965519663857672) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 738665109437841416) (lf 2056347) (lf 2056347))) (node (node (lf 7600770206283894702214) (lf 3391803) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 139651667968076) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 950352989795991572) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 738667308461096972) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235077) (lf 3309933) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617462112403) (lf 7527136365566029725736) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898083468) (lf 950373881725190182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 8781442890692871716878) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 2483101701) (lf 2072701) (lf 130852622024760) (lf 2483101701)) (node (lf 123708011454609) (lf 94568200896536) (lf 123708011454609) (lf 123708011454609)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 1044951125180874820) (lf 2023647) (lf 2023647))) (node (node (lf 7379454317793767399558) (lf 3293461) (lf 855777391849963562) (lf 7379454317793767399558)) (node (lf 128104984289447) (lf 100067101294636) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866551) (lf 1004396184787566604) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 8560054936911655288840) (lf 794719) (lf 794719))) (node (node (lf 10035244958226898321416) (lf 3195205) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449485355) (lf 7527028273677414498334) (lf 7449485355) (lf 7449485355)) (node (lf 128106595131529) (lf 116009618112550) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579237) (lf 9298113868637915480104) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297806) (lf 950367284923760682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 7010501419716539875348) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 99517145063557) (lf 7822176175558769311768) (lf 99517145063557) (lf 99517145063557)) (node (lf 1126004372998078634) (lf 9298113888429124780108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 729113) (lf 1099008066416705644) (lf 729113) (lf 729113))) (node (node (lf 1155085) (lf 3260709) (lf 1062946276330897456) (lf 1155085)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953575585) (lf 1062972117002059788) (lf 12953575585) (lf 12953575585)) (node (lf 15101272273) (lf 7674728314962298044424) (lf 15101272273) (lf 15101272273))) (node (node (lf 97317584773261) (lf 3391829) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449600015) (lf 7084387480700872769566) (lf 7449600015) (lf 7449600015)) (node (lf 15772246155) (lf 129756533358700) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 1062926485121597452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520954929289) (lf 98965710602256) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573325) (lf 1004407182319927344) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852433461) (lf 747687708834709540) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11208417415) (lf 139654889996480) (lf 9002803831672416895012) (lf 11208417415)) (node (lf 127005875298439) (lf 7822284261949826400280) (lf 127005875298439) (lf 127005875298439)) (node (lf 11658900736126495391788) (lf 950352988990685192) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 614427) (lf 7674512142180183867400) (lf 614427) (lf 614427))) (node (node (lf 918828891648401546) (lf 3244337) (lf 936853181466918968) (lf 918828891648401546)) (node (lf 3020251149) (lf 123157785346106) (lf 3020251149) (lf 3020251149)) (node (lf 125908377182341) (lf 950357387439915022) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 738678309214519308) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 7084369471799921393704) (lf 97318390276241) (lf 97318390276241)) (node (lf 112713566560397) (lf 1044951123033391140) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 936836692953399310) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579275) (lf 6862945479326081286160) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407757334) (lf 102266661453876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 950367285460631602) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 882796797167697958) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 8389615675) (lf 1071953479075741744) (lf 155659)) (node (lf 8191210140627843104910) (lf 105562780467216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825655849) (lf 9371873831031705026614) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 134154579509304) (lf 581655) (lf 581655))) (node (node (lf 92918464454789) (lf 3326217) (lf 855775192826708006) (lf 92918464454789)) (node (lf 31338833158153) (lf 98967321215016) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705567) (lf 1098994316682887176) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 8707601867903835865096) (lf 6510321741) (lf 6510321741))) (node (node (lf 927828394254614662) (lf 3277117) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304007577765) (lf 1736788) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 950357387842568212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845))) (node (node (lf 954846693886673028) (lf 3195253) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133602810945683) (lf 105564391079976) (lf 133602810945683) (lf 133602810945683)) (node (lf 100948774286038799349235726) (lf 1062965521677123622) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 8781505941087655018510) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 4630618117) (lf 16980599029) (lf 1044939577892864062) (lf 4630618117)) (node (lf 1008911880453079184) (lf 105563317338136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8254873651) (lf 113262583201856) (lf 8254873651) (lf 8254873651)) (node (lf 2023575) (lf 1044951125986181200) (lf 2023575) (lf 2023575))) (node (node (lf 2885787659) (lf 3424537) (lf 8560145027595900534826) (lf 2885787659)) (node (lf 128104447385737) (lf 112161729380396) (lf 128104447385737) (lf 128104447385737)) (node (lf 1144019871287689398) (lf 1004400582834143244) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843423) (lf 7674638242969750470664) (lf 1843423) (lf 1843423))) (node (node (lf 88520417992845) (lf 3342661) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228259855) (lf 9297915704756752678942) (lf 4228259855) (lf 4228259855)) (node (lf 8560226109437932765320) (lf 116010289201200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 7010555458514021908492) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (node (lf 3557187605) (lf 9371954888128416448552) (lf 3557187605) (lf 3557187605)) (node (lf 44535523156041) (lf 1044951123436044330) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255332403) (lf 765693304271880212) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1006706695) (lf 17114783983) (lf 8707610890496253411364) (lf 1006706695)) (node (lf 810742502202318980) (lf 9371702677753190219800) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 6124949611188743929864) (lf 15101272265) (lf 15101272265))) (node (node (lf 9887797121270128132100) (lf 3211559) (lf 9002866888664269963312) (lf 9887797121270128132100)) (node (lf 128655344107691) (lf 102266795671606) (lf 128655344107691) (lf 128655344107691)) (node (lf 46734412161093) (lf 1099000914021089292) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877))) (node (node (lf 114909770817673) (lf 3359063) (lf 114909770817673) (lf 114909770817673)) (node (lf 1450033) (lf 9371810767442782191646) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 134154579869812) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307817394313) (lf 109960827043856) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517749035156) (lf 7600959372857044434988) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085573265) (lf 1004417077924724784) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664576181) (lf 90170691354660) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 22541666230281) (lf 3162371) (lf 9002812838871671652388) (lf 22541666230281)) (node (lf 1035927981128999046) (lf 112160387203096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1564735) (lf 950357387037261832) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 87970057486344) (lf 1810643) (lf 1810643))) (node (node (lf 2080514063) (lf 3227955) (lf 1071984262045827128) (lf 2080514063)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276696404100) (lf 1004407180038225934) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852597349) (lf 801728703997820940) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 8264961092519480180776) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912724033677) (lf 1071972720797663268) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1098966279539032078) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 837756402512576650) (lf 8264898028930557345808) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100617327796375) (lf 9298077846437966217268) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1062965522482430002) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 792727003643379754) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 16980599019) (lf 1062947379332612146) (lf 1204357)) (node (lf 106113677910169) (lf 112159850332176) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339638497305) (lf 9371810782835944980538) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 1044957721847988286) (lf 1827033) (lf 1827033))) (node (node (lf 92919001391241) (lf 3260685) (lf 7010555475006696325162) (lf 92919001391241)) (node (lf 57728186064937) (lf 112161460944936) (lf 57728186064937) (lf 57728186064937)) (node (lf 8523341855) (lf 1004384090159480844) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 7010510420318724866056) (lf 8389369933) (lf 8389369933))) (node (node (lf 44531361898509) (lf 3375425) (lf 44531361898509) (lf 44531361898509)) (node (lf 1062946280693907620) (lf 138553498501216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729796874249) (lf 950373880517230612) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 747674507715854348) (lf 1892455) (lf 1892455))) (node (node (lf 954862087250813060) (lf 3252619) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 133603213598867) (lf 109962437656616) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967751) (lf 950356289807319082) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 801728704534691860) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 9463472261) (lf 16980549853) (lf 1062957274937262148) (lf 9463472261)) (node (lf 10773132750418941878276) (lf 1245208) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 105015911276715) (lf 9372081002112122585152) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1071979320820219984) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476770955) (lf 3408159) (lf 9003074050948594499626) (lf 11476770955)) (node (lf 8560081976655523119240) (lf 139649520484396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581121) (lf 1004407179904008204) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7674647250169005228040) (lf 1843297) (lf 1843297))) (node (node (lf 97316511015049) (lf 3440973) (lf 97316511015049) (lf 97316511015049)) (node (lf 2886000655) (lf 7600833264370896437278) (lf 2886000655) (lf 2886000655)) (node (lf 1663051) (lf 14966587448) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3441023) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639445) (lf 6862999537914772619308) (lf 3825639445) (lf 3825639445)) (node (lf 44535523123217) (lf 1071972721200316458) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 792714902036152340) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 140204310388927) (lf 7674611236765148987428) (lf 4765048839)) (node (lf 1026919682631049348) (lf 94568200896536) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 3959857197) (lf 950337595827666952) (lf 3959857197) (lf 3959857197)) (node (lf 761939) (lf 7674476113383164837896) (lf 761939) (lf 761939))) (node (node (lf 112711552835723) (lf 3162411) (lf 8707908134668730171440) (lf 112711552835723)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 950349690858405902) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 7674485122781442850828) (lf 942183) (lf 942183))) (node (node (lf 7674566190327676371080) (lf 3391835) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362477609) (lf 123155906297886) (lf 4362477609) (lf 4362477609)) (node (lf 59929625468941) (lf 1004396186398179364) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 9003074034455920082956) (lf 7181262891) (lf 7181262891))) (node (node (lf 972861642219094152) (lf 138548129792016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566636692) (lf 7822338316140471222316) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709085524113) (lf 1062972119417978928) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664330421) (lf 1044925284241702948) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 8560145024297365651492) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 9298113859841822457880) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956091) (lf 1004407179635572744) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 1044923083607834632) (lf 1827019) (lf 1827019))) (node (node (lf 87420906365067) (lf 3359031) (lf 9003083069142965534782) (lf 87420906365067)) (node (lf 59926672416781) (lf 123158724870216) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736546106405347334) (lf 1044957718626762766) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693637) (lf 936836692819181580) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182836929063844724740) (lf 3211625) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 7527109343968265453608) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 950356289538883622) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 7231889366900686536718) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10551960982613777399822) (lf 6862963493724590800912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855784546461073558) (lf 139650057355316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771141) (lf 104459175182392) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 882798996190953514) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 80273610948740) (lf 17114816699) (lf 107762877497400) (lf 80273610948740)) (node (lf 123708011454623) (lf 138548129792016) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543145) (lf 123157785346106) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 1071979319612260414) (lf 1728711) (lf 1728711))) (node (node (lf 6198790635083801870468) (lf 3522833) (lf 8707655929791062081578) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 1376296) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372703) (lf 1004392886252634124) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 6494019600652427411464) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175837705) (lf 3506497) (lf 26939175837705) (lf 26939175837705)) (node (lf 1062946280693858444) (lf 139654889193596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614601) (lf 1071972719723921428) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 7010528436916257636364) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3449251) (lf 3691241495) (lf 3691241495)) (node (lf 1089973376486105234) (lf 8265069178910537269288) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405532717199) (lf 116009885696042) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017663206) (lf 1062937482922655764) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 1071984265401319528) (lf 10000375941)) (node (lf 10773348927599370608644) (lf 8264852997332330070040) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 138001528610987) (lf 138551887888456) (lf 138001528610987) (lf 138001528610987)) (node (lf 794713) (lf 1071984268823871592) (lf 794713) (lf 794713))) (node (node (lf 13624270987) (lf 3522847) (lf 9002812845468741419056) (lf 13624270987)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 4362543153) (lf 1004417075508805644) (lf 4362543153) (lf 4362543153)) (node (lf 1585320401457315920) (lf 1044909887320424456) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 114910844559503) (lf 3539279) (lf 114910844559503) (lf 114910844559503)) (node (lf 7449436175) (lf 6863008537417445982238) (lf 7449436175) (lf 7449436175)) (node (lf 15772262603) (lf 116012436684880) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 8707664920497642422284) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573028832560988168) (lf 83572547584016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 64325255864341) (lf 6863008545114027376684) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 950357389721616432) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679253) (lf 7010564470111323176980) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13355786375) (lf 17114603713) (lf 7010555471708161441828) (lf 13355786375)) (node (lf 10847144912192706764806) (lf 7084369463003828371480) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8389140533) (lf 122606285029384) (lf 8389140533) (lf 8389140533)) (node (lf 680011) (lf 6272532570977943535624) (lf 680011) (lf 680011))) (node (node (lf 112711552835717) (lf 3359023) (lf 9003083061446384140336) (lf 112711552835717)) (node (lf 59926672416811) (lf 139650191573046) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111478853765) (lf 950352989393338382) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 6567707499954620760076) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 94569274638376) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 122606552809508) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 747685508603494414) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080595987) (lf 6715326490739862650896) (lf 2080595987) (lf 2080595987)) (node (lf 34638441930791) (lf 138550008840236) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229187940496) (lf 1099000916437008432) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513849524) (lf 765703206855852070) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 8781695104366632828964) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 98966650126366) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592287) (lf 936823495659749384) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403))) (node (node (lf 113810124972175) (lf 3178809) (lf 9003056057440805912656) (lf 113810124972175)) (node (lf 7315234829) (lf 116561923440716) (lf 7315234829) (lf 7315234829)) (node (lf 15503843527) (lf 1098994317085540366) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 1098966279404814348) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 11289920815357227335731) (lf 102265856147496) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8117504253868195217548) (lf 122606687027238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 7010555459613533536270) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 105014166282395) (lf 8264916043329066860560) (lf 105014166282395) (lf 105014166282395)) (node (lf 1107989974220062870) (lf 7822257256844736544822) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8117540287063797563540) (lf 116012436029496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862825560) (lf 1071950180540858410) (lf 1693418338862825560) (lf 1693418338862825560)))))) (node (node (node (node (node (lf 155653) (lf 1693417238545760312) (lf 936845490254381104) (lf 155653)) (node (lf 105014031999119) (lf 7527109330774125920272) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558553) (lf 9298023804341949300790) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 129757338239032) (lf 974937) (lf 974937))) (node (node (lf 110511187370119) (lf 3211529) (lf 7010555472807673069606) (lf 110511187370119)) (node (lf 31339370061861) (lf 1294366) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705591) (lf 1062972116733624328) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 7010501413119470108680) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 927820697673220230) (lf 3178813) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 130303739125925) (lf 1687630) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 1004396185324437524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 7010501415318493364236) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (node (lf 133602945179827) (lf 7600923341861002149928) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 1004417077253636134) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 9002803819577788989454) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 4630585349) (lf 8389566573) (lf 134151156957240) (lf 4630585349)) (node (lf 864779649745617040) (lf 98966247473176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341811) (lf 7600977398250670227520) (lf 4228341811) (lf 4228341811)) (node (lf 1826967) (lf 1062965523690389572) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793767399556) (lf 3326229) (lf 1044928579018096682) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 102266124582956) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 950356287794053132) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 8707628889501600137224) (lf 778319) (lf 778319))) (node (node (lf 10035389090457605750796) (lf 3227973) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228259879) (lf 7600815249972386922526) (lf 4228259879) (lf 4228259879)) (node (lf 128107132035209) (lf 122606687879206) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579221) (lf 9371900844932887904296) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125265038) (lf 1004410480452206634) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 9002749779680795328532) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221798021) (lf 17114816759) (lf 6567788577942053109796) (lf 13221798021)) (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 1126004372998078618) (lf 123158993305676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 5239505895649074839560) (lf 15101272277) (lf 15101272277))) (node (node (lf 42334217707533) (lf 3309861) (lf 1098975073886732336) (lf 42334217707533)) (node (lf 129204227498123) (lf 1474612) (lf 129204227498123) (lf 129204227498123)) (node (lf 12953460897) (lf 1071972719187050508) (lf 12953460897) (lf 12953460897)) (node (lf 15101272225) (lf 8560226073697495678984) (lf 15101272225) (lf 15101272225))) (node (node (lf 114909770817677) (lf 3473749) (lf 114909770817677) (lf 114909770817677)) (node (lf 11142328842870677880846) (lf 8264979101420431556638) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1053955576194228362) (lf 129757338665068) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 128108541313192) (lf 1098955282677432332) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 88520954912905) (lf 100065222246416) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322573477) (lf 105564659515436) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858316945) (lf 950367285326413872) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329169461) (lf 765702107344224292) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13356032135) (lf 139654889996480) (lf 801730897383931940) (lf 13356032135)) (node (lf 100066833784966) (lf 105563317338136) (lf 100066833784966) (lf 100066833784966)) (node (lf 1423205656265441324) (lf 1004396184519131144) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 1007643) (lf 738678308946083848) (lf 1007643) (lf 1007643))) (node (node (lf 918828891447050372) (lf 3260721) (lf 1044939574134423608) (lf 918828891447050372)) (node (lf 7315234859) (lf 1523770) (lf 7315234859) (lf 7315234859)) (node (lf 1026937276964864197) (lf 116008006647822) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 133056612319460) (lf 747685508469276684) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 7527091329569755938856) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 1044957720103157796) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1044923084010487822) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550660251) (lf 7379454313390888255504) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841255) (lf 9297996781644673400884) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 950373882530496562) (lf 1728659) (lf 1728659)) (node (lf 1040503) (lf 1044926383753330726) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1161938600137375748) (lf 8523833403) (lf 97867272749106) (lf 1161938600137375748)) (node (lf 8191210140627843072142) (lf 9298023783451228373008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3825655833) (lf 7527136375461634375738) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 950367286265937982) (lf 974871) (lf 974871))) (node (node (lf 92919001325701) (lf 3178765) (lf 1044926379994841126) (lf 92919001325701)) (node (lf 57728185999397) (lf 100066832859176) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309023) (lf 950337596096102412) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 6494001586253917896712) (lf 8389402717) (lf 8389402717))) (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 138552693194836) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 116008409301012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087250813074) (lf 3228021) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816619585683) (lf 9298023796645367906344) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465358) (lf 1071972720931880998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 8781587005880947834894) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2483200005) (lf 16980599021) (lf 1062953976402378814) (lf 2483200005)) (node (lf 1008911880453030032) (lf 112160387203096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 3959775259) (lf 9298086860234290741312) (lf 3959775259) (lf 3959775259)) (node (lf 9076798002143725928598) (lf 1044957723055947856) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885804043) (lf 3490073) (lf 8707718980185845383210) (lf 2885804043)) (node (lf 128104984289417) (lf 116559775957036) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019871287689374) (lf 116007872430092) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827023) (lf 8560081958509419560968) (lf 1827023) (lf 1827023))) (node (node (lf 97316511015053) (lf 3293511) (lf 97316511015053) (lf 97316511015053)) (node (lf 7449600049) (lf 9371702681051725103134) (lf 7449600049) (lf 7449600049)) (node (lf 8560262138234951729288) (lf 122607358967856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 7231916387398939181068) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (node (lf 7852171315) (lf 138549740404776) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412365) (lf 1044957720505810986) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 8707628896098669903892) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617319431) (lf 17114783935) (lf 6494019616045590200356) (lf 2617319431)) (node (lf 1026919682631073957) (lf 6641602569237720039448) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362559541) (lf 14160748600) (lf 4362559541) (lf 4362559541)) (node (lf 15101272217) (lf 6272523563778688778248) (lf 15101272217) (lf 15101272217))) (node (node (lf 9887797121270329483268) (lf 3227943) (lf 8707746005082144538672) (lf 9887797121270329483268)) (node (lf 128654404575370) (lf 105565330604086) (lf 128654404575370) (lf 128654404575370)) (node (lf 11953940561512800755716) (lf 950340894765252622) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645))) (node (node (lf 114910844559497) (lf 3424599) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288703017) (lf 109961766567966) (lf 3288703017) (lf 3288703017)) (node (lf 44535388872717) (lf 950350791846445092) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 9002947933666353479692) (lf 7315742763) (lf 7315742763))) (node (node (lf 720660063086346376) (lf 113259361976336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134152566751396) (lf 8265042159511796252716) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085556937) (lf 1044951123838697520) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 855774099891798052) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 1044925280483213348) (lf 40133852274697)) (node (lf 126456052375686) (lf 8265069170114444247064) (lf 126456052375686) (lf 126456052375686)) (node (lf 35738356244535) (lf 116007603994632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 855771899257929736) (lf 1810635) (lf 1810635))) (node (node (lf 43432789811215) (lf 3277107) (lf 1099005860212703288) (lf 43432789811215)) (node (lf 59926672416805) (lf 1572928) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964839556) (lf 950367283044712462) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258181) (lf 87970325921804) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 9297978760649094119464) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306960662733) (lf 1071979317867429924) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590572) (lf 8560027918612425900046) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1302559) (lf 92368640737296) (lf 1302559) (lf 1302559)) (node (lf 135801968418983) (lf 113261777895476) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1071972721737187378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 801734202898137130) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138823) (lf 16980598971) (lf 1071954578587369522) (lf 1138823)) (node (lf 123705863954585) (lf 113259361976336) (lf 123705863954585) (lf 123705863954585)) (node (lf 3825639465) (lf 109963645616186) (lf 3825639465) (lf 3825639465)) (node (lf 1777863) (lf 1062965523287736382) (lf 1777863) (lf 1777863))) (node (node (lf 110511187435657) (lf 3293453) (lf 7231916403891613597738) (lf 110511187435657)) (node (lf 57727649128457) (lf 113260972589096) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405495) (lf 116009215295500) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854089) (lf 3408193) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707655931444491223180) (lf 139653010145376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135164195684672269221896) (lf 1044951121959649300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 8560036924712169029644) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 837769598330101906) (lf 112161460944936) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 131405666967695) (lf 1004399485335765034) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 87970862792724) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 10000343173) (lf 16980484317) (lf 1098986071956291652) (lf 10000343173)) (node (lf 10773348927599370633253) (lf 138548666662936) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 105015911276699) (lf 112163608428616) (lf 105015911276699) (lf 105015911276699)) (node (lf 729173) (lf 1098994321514725456) (lf 729173) (lf 729173))) (node (node (lf 13624254603) (lf 3440927) (lf 9003083058147849257002) (lf 13624254603)) (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362592313) (lf 950367282910494732) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 8707664918298619166728) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697059465) (lf 3359055) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449436199) (lf 8264916051025648255006) (lf 7449436199) (lf 7449436199)) (node (lf 5302231115) (lf 116011228725310) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 8781442889593360089100) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330428896601853558792) (lf 3473791) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852204085) (lf 7084360466799689891884) (lf 7852204085) (lf 7852204085)) (node (lf 53331750412305) (lf 1071979318270083114) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 8707655917696434176020) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9597689991) (lf 9408965512754617893054) (lf 8560054952304818077732) (lf 9597689991)) (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 8389091381) (lf 1004380791356112904) (lf 8389091381) (lf 8389091381)) (node (lf 761931) (lf 8559919828922833928200) (lf 761931) (lf 761931))) (node (node (lf 95117487743109) (lf 3244331) (lf 9003056039848619868208) (lf 95117487743109)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 1004392886386851854) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 720657313635139596) (lf 942187) (lf 942187))) (node (node (lf 7674638247921714299016) (lf 3440987) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288670225) (lf 9371954882630858309662) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114947140) (lf 950356289404665892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6272559595874242691086) (lf 16040960235) (lf 16040960235))) (node (node (lf 972865490711134344) (lf 139647641436176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 1071972721602969648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134705544077493) (lf 1062939682751217700) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 8707718976887310499876) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 950367282642059272) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415))) (node (node (lf 113809185431691) (lf 3424567) (lf 8707800059272789360708) (lf 113809185431691)) (node (lf 3020201997) (lf 1638472) (lf 3020201997) (lf 3020201997)) (node (lf 13893181639) (lf 1062972117136277518) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 1044923083876270092) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3228009) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439284441139) (lf 7600896320263237877800) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 1004399485067329574) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944442740780) (lf 7674611224670521081870) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10551960982613777367054) (lf 7084324422609508073488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1107989974220161190) (lf 7084387493895012302902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771093) (lf 116011227922488) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280365750) (lf 936842191719497770) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1089541) (lf 16846315707) (lf 114359947362360) (lf 1089541)) (node (lf 106113677861009) (lf 139647641436176) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362543129) (lf 9298167921729048674362) (lf 4362543129) (lf 4362543129)) (node (lf 2023635) (lf 1098994320306765886) (lf 2023635) (lf 2023635))) (node (node (lf 7379382255801213173892) (lf 3178773) (lf 9002803834970951778346) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200686117047) (lf 950350790235832332) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 765686707202113544) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361882121) (lf 3522881) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288686631) (lf 6715371534432717832222) (lf 3288686631) (lf 3288686631)) (node (lf 128106595147913) (lf 1098994317488193556) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 7231889365801174908940) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893331) (lf 3473785) (lf 10268893331) (lf 10268893331)) (node (lf 1089973376620322962) (lf 113260972589096) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405532684431) (lf 122606955462698) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407344877774) (lf 1098966279941685268) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 11074117765) (lf 14093884496544902398014) (lf 1071986464424575084) (lf 11074117765)) (node (lf 99517413531813) (lf 6715371531134182948888) (lf 99517413531813) (lf 99517413531813)) (node (lf 102816351084699) (lf 139651399532616) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 1071984269629177960) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476885643) (lf 3178789) (lf 855780690384846896) (lf 11476885643)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 1441187619047669808) (lf 1044951121422778380) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305041) (lf 1062924286098341896) (lf 15101305041) (lf 15101305041))) (node (node (lf 88520417976457) (lf 3211601) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228177935) (lf 7084369466302363254814) (lf 4228177935) (lf 4228177935)) (node (lf 13758980235) (lf 122609506451536) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 9002812825677532119052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10330573028832560971784) (lf 86871082516496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3557072917) (lf 7084369473998944649260) (lf 3557072917) (lf 3557072917)) (node (lf 53331750363153) (lf 1004400585250062384) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566549) (lf 9002812830075578630164) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10134610055) (lf 16980385985) (lf 7674638258362913259556) (lf 10134610055)) (node (lf 100616656707719) (lf 9297978751853001097240) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389140525) (lf 1004392885984198664) (lf 8389140525) (lf 8389140525)) (node (lf 1007699) (lf 6493893499862860808200) (lf 1007699) (lf 1007699))) (node (node (lf 774698310208405636) (lf 3440943) (lf 855781789896474674) (lf 774698310208405636)) (node (lf 3020251173) (lf 105565599039546) (lf 3020251173) (lf 3020251173)) (node (lf 125908377247941) (lf 1004396184921784334) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 666609714423037964) (lf 1990885) (lf 1990885))) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (node (lf 35737416572945) (lf 7379508369780556333096) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323595) (lf 950363985986175012) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 792721504877281294) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080595979) (lf 7084261372214724771856) (lf 2080595979) (lf 2080595979)) (node (lf 34638307680295) (lf 6863008549512073887796) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 116010422566962) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 792724804620124198) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 9003056033251550101540) (lf 84122371432583)) (node (lf 57727649128487) (lf 100066161770526) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523358271) (lf 1004417075240370184) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 6272631650169745866760) (lf 1728667) (lf 1728667))) (node (node (lf 113810124955787) (lf 3211577) (lf 9003074071839315427408) (lf 113810124955787)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165191) (lf 116009215361044) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 6125057699778824273932) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 3195245) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920813158069854226) (lf 9297996775047603634216) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8707800064226900869260) (lf 950363986120392742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 7231916388498450808846) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521357582479) (lf 6715425569931664982032) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 122609505796152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825528) (lf 1098971778305130538) (lf 1693418338862825528) (lf 1693418338862825528)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 1044931881311469616) (lf 90119)) (node (lf 8191075032088930599054) (lf 7527136352371890192400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543159) (lf 9371810780636921724982) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 130856044576824) (lf 729111) (lf 729111))) (node (node (lf 110512261111943) (lf 3227913) (lf 8560081975002093977638) (lf 110512261111943)) (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228341791) (lf 1071972718918615048) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525))) (node (node (lf 927828394321764490) (lf 3195197) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 950356288330924052) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 7674584201973245181964) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816485367955) (lf 7822284270745919422504) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028331806735) (lf 1044951123167608870) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598572) (lf 855761998687174670) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 1409392645) (lf 8389566557) (lf 882809991307231294) (lf 1409392645)) (node (lf 1008894837821472912) (lf 100065759117336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341803) (lf 9298077853035035983936) (lf 4228341803) (lf 4228341803)) (node (lf 2023623) (lf 1062972120760156228) (lf 2023623) (lf 2023623))) (node (node (lf 1138699) (lf 3375385) (lf 1062942977796014122) (lf 1138699)) (node (lf 97318121808009) (lf 105564659515436) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833759) (lf 1004399483322499084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 792708304966385672) (lf 1040479) (lf 1040479))) (node (node (lf 10035389090457605750792) (lf 3260741) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288653839) (lf 8264898036627138740254) (lf 3288653839) (lf 3288653839)) (node (lf 8560262142083443769540) (lf 116009886548010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 6567833600744187363340) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 64325255864371) (lf 123156577386536) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092016033906830) (lf 950373881993625642) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 6494019607249497178132) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7231862348606289805445) (lf 17114816751) (lf 747687701855387684) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 92369177608216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004372998013082) (lf 123159127523406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 720652915320127496) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 8707718983484380266544) (lf 9887652990688889487364)) (node (lf 129205167022219) (lf 138550545711156) (lf 129205167022219) (lf 129205167022219)) (node (lf 106115624206496) (lf 1071979316256817164) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101206689) (lf 8707800026287440527368) (lf 15101206689) (lf 15101206689))) (node (node (lf 114910844559501) (lf 3490133) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142328850567661961230) (lf 9371783745845017919518) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1679437) (lf 130856044986478) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 8707718963693170966540) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 119307817394325) (lf 102264245534736) (lf 119307817394325) (lf 119307817394325)) (node (lf 134702322573461) (lf 9371810775139363586092) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573321) (lf 1004410480854859824) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434676543674628493180980) (lf 792723705108496420) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7305658333200028598407) (lf 17047486656) (lf 7010564478907416199204) (lf 7305658333200028598407)) (node (lf 126456052383911) (lf 9298023787849274884120) (lf 126456052383911) (lf 126456052383911)) (node (lf 1423205655862738988) (lf 950356287525617672) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 104576584825608356753915930) (lf 765699906710355976) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891648401540) (lf 3162419) (lf 1098982770468175928) (lf 918828891648401540)) (node (lf 59926403964941) (lf 138550948364346) (lf 59926403964941) (lf 59926403964941)) (node (lf 954875284611965060) (lf 122605076414478) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1876069) (lf 765699906978791436) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 7600878305864728363048) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301381) (lf 1062965521542905892) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 1062937482520002574) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550627475) (lf 7527028265980833103888) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841239) (lf 105565196386356) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 1044951123972915250) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 1062940782262845478) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1106053) (lf 17114833147) (lf 855781796473192498) (lf 1106053)) (node (lf 8191210140077751713934) (lf 8265042144118633463824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953542169) (lf 7822284280641524072506) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 950373883335802942) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110511187370117) (lf 3195149) (lf 8707908129171172032550) (lf 110511187370117)) (node (lf 57727112224777) (lf 102265856147496) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341879) (lf 1004380791624548364) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 6567788562548890320904) (lf 6241820749) (lf 6241820749))) (node (node (lf 9346855575561) (lf 3326269) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 950363984912433172) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 6494001588452941152268) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230218758660702340) (lf 3277173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213631667) (lf 7527172394363048755240) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 1071979318001647654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 738678309751390228) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630683653) (lf 139105067245805) (lf 1071961175657136190) (lf 4630683653)) (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 8254873643) (lf 123158187999296) (lf 8254873643) (lf 8254873643)) (node (lf 1777753) (lf 1062965524495695952) (lf 1777753) (lf 1777753))) (node (node (lf 9597722763) (lf 3522841) (lf 9002866885365735079978) (lf 9597722763)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1144019871287656606) (lf 122604942196748) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 8707655911099364409352) (lf 2089183) (lf 2089183))) (node (node (lf 114908697059469) (lf 3424585) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449485327) (lf 6715389548831227346974) (lf 7449485327) (lf 7449485327)) (node (lf 8560262142083443769480) (lf 116010423418930) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987412501) (lf 139649252048936) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523155985) (lf 1062965521945559082) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 9002776801278559600660) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2617368583) (lf 17114718399) (lf 765702100364902436) (lf 2617368583)) (node (lf 1026915284316102788) (lf 6715389545532692463640) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362559533) (lf 950336496316022792) (lf 4362559533) (lf 4362559533)) (node (lf 14564270233) (lf 6493884492663606050824) (lf 14564270233) (lf 14564270233))) (node (node (lf 95117487743115) (lf 3309863) (lf 8707800048277673082928) (lf 95117487743115)) (node (lf 1053944578930204810) (lf 112162400469046) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 11953940565910847266820) (lf 116009215311886) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 942181) (lf 720654015100207116) (lf 942181) (lf 942181))) (node (node (lf 114910844690577) (lf 3490135) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362477613) (lf 9298113863140357341214) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162573) (lf 1004393987374891044) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 8707908114877520871436) (lf 7449960491) (lf 7449960491))) (node (node (lf 7969714099905612644488) (lf 123154966773776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 134152566751380) (lf 109962706092076) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912724066449) (lf 1044957720908464176) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 882795697656070180) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 40134926016521) (lf 3195139) (lf 1062939679261130788) (lf 40134926016521)) (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 122604673761288) (lf 4362592315) (lf 4362592315)) (node (lf 2056413) (lf 882793497022201864) (lf 2056413) (lf 2056413))) (node (node (lf 5301739535) (lf 3309875) (lf 8781587032269226901566) (lf 5301739535)) (node (lf 3288702989) (lf 138551351017536) (lf 3288702989) (lf 3288702989)) (node (lf 1630279) (lf 1004417075643023374) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 855771899526365196) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (node (lf 105564995911824) (lf 9371765736944066543656) (lf 105564995911824) (lf 105564995911824)) (node (lf 121510062301325) (lf 950352991003951142) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429720636300764741676) (lf 9002749776382260445198) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10551960965571011592206) (lf 9297915697060171284496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1071979318806954034) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 93469226237994) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204359) (lf 17114816755) (lf 1098976176351641650) (lf 1204359)) (node (lf 106113677910161) (lf 116557896908816) (lf 106113677910161) (lf 106113677910161)) (node (lf 3825639449) (lf 112162668904506) (lf 3825639449) (lf 3825639449)) (node (lf 2023641) (lf 1062972120357503038) (lf 2023641) (lf 2023641))) (node (node (lf 110512261177481) (lf 3326221) (lf 7674638261661448142890) (lf 110512261177481)) (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691405471) (lf 122606285062156) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 8560036922513145774088) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898505) (lf 3440961) (lf 44531361898505) (lf 44531361898505)) (node (lf 1062946280693907596) (lf 2064508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99135754527527676485877768) (lf 1062965520469164052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 6494019602851450667020) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 1089973376620331187) (lf 9298077839840896450600) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405532717255) (lf 950357389318963242) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 855771900063236116) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074084997) (lf 1139548161054703836) (lf 1062963872007028816) (lf 11074084997)) (node (lf 10773348923201055662084) (lf 139648178307096) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 138001528610995) (lf 113263120072776) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 1062977069569114216) (lf 5973385241) (lf 5973385241))) (node (node (lf 10403045515) (lf 3473695) (lf 801737494453698608) (lf 10403045515)) (node (lf 1044931881915957384) (lf 102266661453876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4362592305) (lf 1004410478438940684) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457348696) (lf 855758700152291336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97317584773263) (lf 3440975) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228210703) (lf 9371720695450234617886) (lf 4228210703) (lf 4228210703)) (node (lf 7181279307) (lf 122608298491966) (lf 7181279307) (lf 7181279307)) (node (lf 13282128667113555558440) (lf 9002803818478277361676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573011789929414664) (lf 3506559) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 1098994318964588586) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 9002803822876323872788) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10134560903) (lf 17114833121) (lf 8707628904894762926116) (lf 10134560903)) (node (lf 3691323431) (lf 7084360455804573614104) (lf 3691323431) (lf 3691323431)) (node (lf 8389091373) (lf 950340894362599432) (lf 8389091373) (lf 8389091373)) (node (lf 1007709) (lf 8707493781512778776584) (lf 1007709) (lf 1007709))) (node (node (lf 112709673787525) (lf 3260715) (lf 8781713125362212110384) (lf 112709673787525)) (node (lf 3288703019) (lf 1490998) (lf 3288703019) (lf 3288703019)) (node (lf 112713432342661) (lf 950350790370050062) (lf 112713432342661) (lf 112713432342661)) (node (lf 1594336947366314084) (lf 6272559594774731063308) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4362477585) (lf 7527046293573482151976) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 1004399484933111844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 6493920524759159963662) (lf 16846266603) (lf 16846266603))) (node (node (lf 972865490711117960) (lf 6198817656675055681552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638441930803) (lf 112161729380396) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322190992) (lf 1071979318672736304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1135041812513980628) (lf 1071946882005975076) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 79791760605869319544422404) (lf 3260675) (lf 8707800041680603316260) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211743) (lf 936823494854443016) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1071944681372106760) (lf 1826971) (lf 1826971))) (node (node (lf 87420906365063) (lf 3506487) (lf 9002947964452679057476) (lf 87420906365063)) (node (lf 7315234853) (lf 138551887888456) (lf 7315234853) (lf 7315234853)) (node (lf 15503794375) (lf 1071972719321268238) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1062937482385784844) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182981059645083369476) (lf 3309929) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 63225878470707) (lf 7822257249148155150376) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306960629901) (lf 950357389050527782) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 9002776797980024717326) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86441664369572064459407374) (lf 7379472327789397770256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107989974220161174) (lf 7379535399074901999670) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470204565) (lf 122608297689144) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 1044928582776586282) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 872488965) (lf 16846250171) (lf 127554087092280) (lf 872488965)) (node (lf 123705863905425) (lf 86871619387416) (lf 123705863905425) (lf 123705863905425)) (node (lf 3825541145) (lf 9371954898024021098554) (lf 3825541145) (lf 3825541145)) (node (lf 1728663) (lf 1099000917376532542) (lf 1728663) (lf 1728663))) (node (node (lf 7379454313395251101828) (lf 3227925) (lf 801734195918815274) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117023) (lf 1004393985764278284) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 7010528434717234380808) (lf 16980353229) (lf 16980353229))) (node (node (lf 44533509398541) (lf 3547567) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228259883) (lf 6862945487022662680606) (lf 4228259883) (lf 4228259883)) (node (lf 128107132035269) (lf 116009483894820) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118569510) (lf 7674611223571009454092) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 9298086847040151207976) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 950363986388828202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017663182) (lf 6567779561946705330196) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 13221601413) (lf 14093884496544365527102) (lf 1099008062188847212) (lf 13221601413)) (node (lf 95119098552453) (lf 6862945483724127797272) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001260109995) (lf 113263388508236) (lf 138001260109995) (lf 138001260109995)) (node (lf 729161) (lf 1099005866588143720) (lf 729161) (lf 729161))) (node (node (lf 13624500363) (lf 3195173) (lf 936845484885475376) (lf 13624500363)) (node (lf 10994736881380184383498) (lf 113261777895476) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 106115691323553) (lf 1044957718492545036) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 7674701293364533772296) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 97316510998665) (lf 3244369) (lf 97316510998665) (lf 97316510998665)) (node (lf 7449600039) (lf 7600878300367170224158) (lf 7449600039) (lf 7449600039)) (node (lf 15772278987) (lf 127557510103144) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 855760899175546892) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 88520954929301) (lf 92368640737296) (lf 88520954929301) (lf 88520954929301)) (node (lf 7852171301) (lf 9371765739143089799212) (lf 7852171301) (lf 7852171301)) (node (lf 12396576851988690042896) (lf 116010288349232) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566517) (lf 1098959680723943444) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11208351879) (lf 17047716064) (lf 8560081973902582349860) (lf 11208351879)) (node (lf 127005875314855) (lf 7084387477402337886232) (lf 127005875314855) (lf 127005875314855)) (node (lf 8389042221) (lf 950350789967396872) (lf 8389042221) (lf 8389042221)) (node (lf 679963) (lf 7010402333927667777544) (lf 679963) (lf 679963))) (node (node (lf 918813498284261508) (lf 3457327) (lf 1062947375842525234) (lf 918813498284261508)) (node (lf 24741897609229) (lf 109963645616186) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 950356287928270862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 8707529812508821061644) (lf 1925351) (lf 1925351))) (node (node (lf 3422740499) (lf 3473761) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132547092496) (lf 98967321215016) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724082829) (lf 1004407181514620964) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 87970460139534) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959676955) (lf 9371657637358869921808) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855638) (lf 7084369478396991160372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 122607492333618) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 91270202982438) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 765703199876530214) (lf 92918464454791)) (node (lf 31338833174537) (lf 102265185058846) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956063) (lf 1044951121154342920) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 6493992579054663139336) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955783) (lf 3227961) (lf 8781713156148537688168) (lf 113810124955783)) (node (lf 97318390292621) (lf 1671244) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 950349691261059092) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (node (lf 11289920815357093109778) (lf 9371783751342576058408) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8707854109071898132620) (lf 1004407181648838694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 7674638246268285353998) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014166282383) (lf 7084360451406527102992) (lf 105014166282383) (lf 105014166282383)) (node (lf 31339772813337) (lf 9297996782744185028662) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 127557509644344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338862694456) (lf 96767761121328) (lf 1693418338862694456) (lf 1693418338862694456)))))))
set_option maxRecDepth 524288 in
private def p42327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe475c51cb808a1c3c27451c7909e219a8d8c0450e1e13aa8d4c4330f41228e74a8eb92352228a8d3d1bd1ce1228e75c91b1234d21ee43d88a2a36310b48d18703049e00f48d891c39ca6470c76151b1885a468c76188811cc617ac38191b11d660934127803d1ca6004437b87b918f2471c75080ab05c646bc2a387890eaa0cd476451c99346234a8e3c75b0f0e0b3c41a83810c022b4a8e2c75b0f11470e76391c1885e154417d8aaaa3632204731842d1d7205743d383d906fa239c43689212362468c76186f7005e17ac8dfc4cf0ff2140c3a28ec4a37b04dc1b64881885a01044408ec70e12093c12983c923623b2a8ddc7870eaa1d6c76483351d4146e646591b7934a23a2440c041085a3ae444083c91d9646c48d9c24f0e06469a8d8d1a91d7122064408e53008210b4125829b1d2a46c475091b301ba46d60a18e70a36702bc8c551b1885a441c4408e53112b02cc1664881808210b444a888096af1c0c3868ecb234e3ae244ac8951d4201042168eb907923b2c17d8b572352468a5abcecb01861da42168eb91d8610bc2a88b57049e46a615491a78ff23b125abc42d1d721b6436d8703048a3b145ab82811d2a31ee1348c77802a0b3244ac0ab05ce46c4020842d11033ae412987030e1a160e44a8ec48afb18641fd442f8b0619b42be442d85a60c2c18482fd1d8e394c750874d0156469c8d48ec30e1e10b4128829b05520d8c1b08e951d723b142178e63110206442fb88958ff23b2a440c15b02ce3acc21483d9057e23544c983a111d60de2217cec50dd23ae472982d302de009c1d9842f0a8e13a427686470a5e18a48a28333066239c47308ebf0a9307fc112442f81561d34065888d112a21b443d88d313060afc3b98451157110b68d48ec30e1e0c2c76383091ca60bf475091a701561d34169839f2362398c8d98eb3078a3b2c3788ecb104a3ae4731802701561d341698c7b18ee31e48da886d11a60afc217842d0a921dcc06589830aa7255c44a45498a8e154c2a484e909da199c32389510bfa220434e869512b21ae458951b5804e223444e8905019611a42a384ed0bce10740bc51b3804e02ac214815d057e234c436888d113a032c0bb85470bce13b28d8c39f0e9a0f0c1e48eb91d663b2c21488250f4e0afc46988d510da21d448288eb08c6101c1bd51a98612394c17e8ea101560c2c763874d05a61bcc2a8802b235246bc7598429057e234c436888d019546be01583c3078a398c76585eb019613448d6c8912357264c49251a98612394c015830b1d8e154437982fd1d42469c055874d05a646a412886dd0e1a3b2c412877312f625fc436887511a6249415f84d1084610a42f58eb3231a398a8d4c3091ca60c2c76385510de60bf4750874d05a60a6c15483631d2a3ae47628719235221b44bd876ea3533b1c72985510de61324055874d11a6259c19982bf0dae398419a842308521e947648eb30736005c00c8167020a398c2cd83b30afa2af28d3c0ab0e9a0b4c009801d008a091c0208ec31cc61bcc2a880cb111a2244436887511a6249415f84d1084610a42f58eb31d9646963d8839aa3470114387824ea3430cc475f80ab1ca60c248cfc0ad1cc204b48cec36d233712fc738519992fe465e4c988c0a32b1bd4016823aa3271d9405f82cea3231c343d8839b0026094a8c7c3b51d9546360b3839aa3170ccc730496990ea25a436b51899cc23b248c3c0b9230b1d84166478f8d2a1914364478b8f161b6c3c75183935e22c28c0c721223545fe390873ca2fb1c0439e41098c1e22d44cd894c820f041c00a8108a2f71ec41e287dca2eb45ec8ba8a130b5628528bdca11186a16bc61b51798836101c20e8a3ca2ef102c20f8a5aa2eb16e42d98c3ea2e70adc15787030e793aa639e82a90dfa0c6274fc0bf0d09397e3d886ff0fad396e7548e5b1d3e0c8472f4e5b86560c7c72d4ea99d52397419b8e9aa2e302e48b7c75b05a145b639587550f452d3625e89991336245a3a3c747169945ae74a8eab063a3a828b4c6ab0c96174c36447478e6a2ca23a2c7470db21d128b3c6ab0bc21914316516584fa09c474451638d56170c29c85a0a2c3037c34b822aa26f1ab489b515f81660bfc06e515d8ec21e726e3cdc71b8a18b2658ccb1196618b28adc433073a1b8c168515988660e6c37182caa2af1d8c16651558d5e12bc6af51538892454640f881d0dc9453e890820f229b078c00d514b89ee13e413645318e32096a295c5310c2a14aa8a4c5f70e1613b23afc84d10cd1d763af875d0d09451e29f86850eba169a8a2c64f03a5450e32781d4a283256c89fc9a9128544f6390879aa27706140e951398d5a13d429c85c10b4144de27a85a4a26b13d435585c70b4144ce40a8836a2633a3475382811d591e863b082d08f3f1e8436f879ea25f06ec896c8b1135e229a895c6a903be20340f99129907a24f645c8963136d075e3b28684839b075c30c81cc8887248c4d2893c8883110c3418440a24f0d9c892c24f224700441665121834a0784107511f84821cec158511d8f2a041288dc6ff0e7944663bb877d0dc9445e571844f155d1de63bc877f0dc944560f28208a2270dd41ef51118c8610343ff510f88ee442a886c6a30c621a2435b510b833607c2884c0b1016a1a12883c6db220b0104129510382ce0e62880c03b01bd) (q (ReplayFast.packedGroup 6 0x476e02f872b0ec21e8413691db0dca0e3c40e801b2403079c22251db80be1cac13687a10ec210cc21d843907de0fc4250810102161b9400d81590b3a1edc0b6862d23b6071c0c951f7840a3aac3a18255056e47dc3b083251d7e47fe39091cea3fb0f641bd51f7840a47dc75551fb8e121e1a8fbc3291d9147d64c98908a3e707fc73851f185a6081475582ef05ae0bc47298ea11d8e02cc44651ed8ec61a128f5c99312fd262e4c589a512e5479e2ba84eca3bf1bdc2f584d096b3191c2fe49918ae615843424743840a3aac3a182d31322093c01e82ef1ca526463a182051d561c241788ec691cf268c47348af837621fe43f88ae931b213c255487b8f8e05dc43d8990930b151c8ef487588c647c447347438e863ae2436cbe90e6a2d7a3a1c86d1d961d0c43a86f71d8626148d1487598f20814755888110da3b2c4c680411cc6011476185eb0ff23b1443a88230e861c245ac827911da3a525acc041008a2d641238a8a96b32d643c5869b0c0126364c68742a3bf179c2f591c389da3b0a8dfc0610c5921d63a18875131b26148f54875840a3aac25d886d1d96220400e804500823b0c73185eb08d2242443a8925237d261618289848e8747cc72982051d5612ec4368ecb110231e463e8ec70de220948e191ed0e8601148e8831723ea151c27691cb0bce191c8fb83c31d661e9c3e3898d10ea24242318423084a479c75f8e9523be477413483f107de47e6032862ca3ef179c765882518f2398c2fe80270d3a11a454e890910ea227c20f8178a3eb081475584bb10da3b2c7638825110247d443cc98110f2242c23451f590da3b2c76388250de21dd23a1c86d1d963b1c41286f123e6394c76185510e8621e44c087748e873b0c8f98e5300563b1c2a8886d1d961bc41028eab097620948e191ed110247d4731804104a20f0c75991f7099a140c217890b08c610943fc8ebf1ce23b143a184c30e4e2e0c13c8e94a3ef21b47658ec7104a1bc4492887512fe1dd28fac5510056209437885eb08d213448d58908a38747cc8d191c2a3e700f48f58303130921be4378462a3e3268c48251ef8a8e037a8f6c881040a3aac38182491d8a0a4c5af51eb840a3aac12787031d8a0a4c5ad51e980be09a2447c88f134a2382436c985040a3aac436842323ce3a548ef8269002a017c3d08e61065e3b228f3c2051d560ca419391e59d9239848f1c0b90f41477e1028eab0dbe1cac1688ec901720cbc73051dd84ca099c00a86df05a121b64c291dd0606394c102870d060a220475591df04a20f241e28e631d723acc01384bb02ba1184482890910da21d4473889f10e210340b951e18e4e3b128efce531d8e220402282471d8610bc2a88abca3bb26143868881040a3aac126824f07920f140088e631d723acc25d91dd08c22414436918911ce3a541ec8870a3bb108c16449859d420814755916b0642261402f8e60930b3a841028eab22d60c8c134872b1d9121f643e8984a20f268c4644881a20e22028e8c0450e1e0942440d1d1073e1c3412880411102398a8acc7210e7d233643a88cc92db236436b887d12d9441e88391591d65476e2fa85f70c5a14ac8c7c0610b3a1ca4280515987423ae2883c39f040a3aac4408e630082059c8c7910704a61b7488191d3059a456405c8ebf23b30cac730518fa31e3ae28e7c84f0f35463e4408e63073e473c88187b1231d473e8e7820523a5475e3c291d58eae1d6434251d39d423aac8b5831f07ca3afa8e7c8811cc6059c1cf91cf234a47428e7c24108660b0416191cf0f6247428e7c39f239d474676583b51d71473e881816700824706372801b04c61b9400d87f3237706b41fd51b380320b041cd51af8e1a1ec4129801307312d5e3d887d891d3208c3ec488187663ae2216c31f1d7d081675c88811cc60ecc21682050536468475088e91d7e2d5c127800f04ca0f947598429085a08148d08ea1053623a475f8b57049e003c134872b1d921d3c13283e51d6600f472980ab07aa2204731887111d621d417188d5057d468614d9189049e31ee36c86db18f54626007801104d22ede36f82cc91d310b4102829b11d23b2c75c8bb7007a46ca5dbc42d040a0a6c8d188e91d963ae48e187090ff23b14476c7270e7d23a6102829b1102398c2168eb90e1a093c1268011007a0f147298eb302ba10941eb84b506f2239c436890508c20bec1718ec71d4222363ad82cc90e305741bc4205885a3a541028871111a3a82451c87911d9223675f833f067a4622438c2051d7e0cc474a486fa3922412102ce951102398c2168eb923763b1c1028ea105ca21bc00e803d008a394c761842f01561bcc2a88bb7235e032c759888d02ba0f64214886d11ce0de2437c8a31d9646ec76382051d420b943a6870d1d2a2204731842d1d72094c1e28eb302ba0f64214837911d621d446a91a1057d08164518ecb23761c3474a88811cc610b475c91c1049e094c13782a9078a3b14759815d07b2081405380b901663984729804f004e14c4465887110de0032102ce631d66057463c8c7d059a0b243b28761084610e4764837911d221c4465853106820124730801b02da18a4102859f02154706763803d008a394c8e08ec2a39b239c4d188faa3773a544518ecb0e1a10b441891ba91473a542168eb911460f6c75f91cd1d8a0aa42608368a39b) (ReplayFast.packedGroup 6 0x3a1a2a4c1771d4248e42a4918aa33708d48ed82330dea3b2c8f88ec68b3747fc427921d056a1e6c3cf84ad1d861b642cd8437086a04b43428319106a1e1434b88648a93466c2a48e70a43b47fc42782b50f3e03ec76151c381761664080805d0c59447646184631217261c485498582ce0f1c8d2488182ee3a844408e53130a3a541988ebf066a3b2488e83331cc204b48cd91c30942089473851c39ce207fc8e184aca23b05dc75089851d2a220472983351d920cc475f911d06c20d8c73883331cc207fc25791c38f2a041a88ec3311d7e39c40a184bf06dd3b0e260836e930b3ae41028e871102394c1d8830d1d8e1bd43a486df02ee3a8416989850476465411a801d0006398c1378167131e3afc25a8427057e234c4d1890508c6209476583c70311263e1f28266930b1d2416988bd1346234c4c282bf084623224c2c8c11326242475c82051d0e0ec436f82d3014e02b4730805f025a09a4136836107ca3afc25a8339084e118c7648823223a2182464c749057e109c4c28ebe91031d240bb8ea105a63ae41028e87005202ac4648ec70eaa3b241d88881117a268c46982bf0672108c19a8ebf1d2a26161f2920e91030b4c75c82051d0e08ec11986ef04e63b144408e94919305dc10280c30ed20c622a4c1370a910b1634a85fc82ef0b4c75c82051d0e0c0417f8ec71ca60ec437a8029047623044618993130e25fc450923d247e398c1628007073a0e5c00c801302b60f4c16881770db61d242f388c90ee6208c3eb48c98a8e15448e142c5840a3a1c37a80291d720ec411d88c3130e263c460899311221b7437187a50f620b447658011014e20943e389850195001e17f8e53040a3a1c16983011d8e1bd40148eb9076208ec4608993112231e463e80070022029c16291b301960f4c2a385511d861c2c27684e90dca17cc3f984f70a5e18b4393872107ce3a54764833f1d7d001e17f8e531d72081474382d306023b1c37a8029076208ec45e89a3119223044c9889118fa0b443d087631d92490441180071d7e487474a83ed10aa39c42628860800f0f541028e8700523ae41f28e9504e61c6c12d83410092001c73080c7021a47ca920c2051d0e1bd40148eb9076208ec460899312fe452291fceb9040a3a1c16983011d8e1bd417f8e5300520ec411d923d1182264c4bf923f078e3b2c41292412485456e1f2839d22b61b8400a826ca48720940b382051d0e1bd40148eb9076208ec4618987131e23044c9897f0316179c3e386d50ed949061028e870dea00440218ec30aa21dcc3a482d0a47f059c16983011d8e0bfc729923d040a3a1c37a80291d720ec411d88c3130e263c1cd91a50dc61e9476588250f8e179c0c7801105a148f61028e870dea00a475c83b1047623044c98909084610cc75f84b508c148ee05c82cca4730cc475f52378aa2134291ac00f23e747cc0805233801e0402494c957125148c610282f51d0d48be4118785245b1b648e7522b8dfa4562914d1071179489e36e86e30f11489607292238aca15dc342522182ce487e01d8188a43b0cc419f8ea10f423b2290bc2f505ba0bdc7298ea11d8e02cc3ad9216a43702cc16452198e9a1dca90bc2ff059d485627c801aa4271b8436e873ea42317ac267520f8dbe1b8c13680170739482e76483391d7d482600a801904da1b841ce51f79d563a54193916b06520c947308ec91d7e02e48d451f18e0a0814743801d006200b40148ec31cc6394c2fb91e6a3b71be41df8234a2931d2c3b64eb3815204440634be18c8e18b24fac0430bee0642440c727040a3a1c11d82330dce09bc39f474380ca09aa216c043229108164fa8ea1040a48248e98eb3085247c44fa8ea1040a3aac18f8ebf0e8610b411e888123ee476c5f051f7a41227d475082051d560c7c75f84950e8647c4216823d11022ae28f8c2051d5612ec75c442da3ee10b48f8920b1d7d25d64c98974a41347dc4fa8ea1040a482475551f193ea3a84102831f1d5510b621682051d563ae425d89f51d423acc214831f23e23afa906c7550f0d47c63a18245048647dc4fa8ea123e20814755832306423b24730872b00be48348ed8bc0a41b454c5d9c1e903ce006a216c2051d5647dc75c84bb13ea3a848f88881176a10b475984291766110424a9208885b081475589f51d4210b48fb920b93ea3a841028eab07ca482619183211d92481e730872b240b017c13651f793ea08148b551d982ce0622428c8510f352f9e4d7899493ff1b8c3cd486b90d600324faceb9040a3aac25d89ff23e208147558be71d7e47dc74a91d9002a02cc05c8e5302aa398408889f5065e3b243b0872b0596125413651d997ce3afc8fb8e9513fe47c41028eab05920b343b08ec9178a125419791d91cc1480e4468ec6a3b3017c16686df04d92f9e5f382051d5602e48ec4be7840a3aac5f38761065a3b225f3c2cd13ff3ae43a18881040a3aac181823d1ca612ec5f380b913fd2f9e1028eab1d7212ec1818e530e8608f44408be713ff39840aa811113fe0cac75f91db898639c25f3c2051d561d0c8fb8e95053e2204181823d1d7212ec11f824118f231f402f91db1d922f9c1968ebf240a1b7c136849b240548168fb8e9500be22043a1823d040a3aac75c84bb053e31f463c8241047e0c0c8ed8be71d920cb475f82d1092e480e08084c302b1))) (q (ReplayFast.packedGroup 6 0x47968a085f0a3c31aa423881df03e1474e2ef86310be246f68a0910ca36b26a44d851a78be206e4454c943135222a28cfc1f10c1a20f28cec1a303a1466e4b188b8a3171ffc8b5c96112c6267a8adc8b11d9326bc4894ec783461fc41fb4ebf833e44522a1c1e90a861a123c7c6ab0f1d3ae60f182089d5700c411b4ea18d36134c2fd4e95883a190c0dd4e8781664612738c72f0e5a18b2730c7610f351d0e39787429ca71b8c0b5839a978f1b7c5dec05904d12a9e01d80e4931f267c456c9631159263605980dc91a7239c45e48c18dfa1cfa2c1c6ff0e7d039e1bc8005047502b609680dc800f001c8fb80ad000e08140738ebf07ca483c904858305a23984750833b1d921cac13391ff0571160e02f85490572099225cc75b01660c1c16740e7800e3aac073831f1d41039e05680071d560cb419591e4815b3ae41028e87000e3aac21180ad1d7e12e41d882e911fa039a2a4c7272409039e75c82051d0e001c75582850762462a056c423000e3aac2198437086a3a8405683231d9102b675c82051d0e0ec40038eab1d420b5425d8285231623044c9890908c6208c45e89a311a631e463e80ad0e921d34763922f01ce0ee69118310815b001c75582051d0e3a8416a82bf015a45ac8e9920681cf3ae43a4874d1d8e1e1c38286fd0b05001e75c82051d0e0ec41028e870772394c014854901ce001c4c68423086648c47508233015622f446089a31326234c44882bf0e921d343a78ec71d92263c2a380c9021a46724c7d22d0f1126364c7898d1d41263e073800705920b2c00c80b90ec2456c7308ec906823a524c6c0e70982001c1b68e71026e3984199833b1d2a3b241f2920f23352326395879a910302f434243b9931e4784003898f24363a841dc812d01ce001c8ce43b991023b1c2a4898f0772462c45e89a311a6039c0038c7d1cc202b41998e9507ca232419d8ec90e5609b43ce801700ca0e742d086dd0aca1e22440c0e7110200540578bc69103001c55380e7177a2a9c4c780e7000e0ccc74a833b07ca3b24440872b04da003c070836713192a9e3a682051d0e1bd42a4898f0772462c460899312fe22f44d188d301ce001c2a387730982469c73080ad057e1144553498f8a92039c0038eb9040a3a1c21184331d420ec416e918b117a268c469898f1d8e1d348cf82be977b2ef4730454981ce3ae41028e8704e60a3474a85491d89263e63e8c7901ce10dc21a9223000e263a5e3ce6106760ccc7648e9517831cac1f2826c977b04b491a80e0931f46d407140e7931e081474382dd1d42263c9188e53000e081474380b305ee480a071c0e30022039a5dad1f51181263e8f8898f1d423afc0038e71066e46f4730498f931e3afc0038eb9040a3a1c63e843f076212d45da8381177a0f6c74a848f178e31dc764885506861cb45e04c778e561d8463b826ca3e71d6c165498f931e47c62628e7097834814730498fa3c23ae475f84b5000e2f04213898f1d41478610292171d0d398e37e872705461cfa4c7cebf000e0b2416580b90ec239841a18ec887733ae41028e87076e0ee473189851d9515261f287270546099a1f5c7230f660fa442687f4800f081474383eb1d420c0476386f50a923b241698eb907620bfc7298029047623044c9897f000e3b2c412914882ef23044c9890908cd001e3d882051d0e0b4c75c83b107d63a841808ec70dea0bfc72980290476230c4c388a102ee06c48f0898f096a3afc2198006a3c31ec41028e8705a63ae41d883eb1d420c0476386f505fe394c014823b1186261c45081770362108c003c9851cc6001c0b9815b0739263e75c83eb1d42081474382d307620c0476386f505fe394c014823b11fb23044c9890908c1166e38587d88a930fac75087611d72081474382d307620c0476386f505fe394c014823b1182264c4848c7d0a923afc25a859b1d962094234459b85a60fac75083011d8e0bfc7298eb9040a3a1c1d886f5005208ec46089931212166c21184608b371ec41f58ea105a200648d9839d078e001a2a4c7610866213c168879b0f3e02e405f87290b410fae1f58e95066a3b242a4836306c208141f58e9524720ccc73082bb18f231f4427859b0eaa0c640578e7103fe12b40808435001e45843ae4549840a0fac74a92390666398415d8c7918fa0cd476484c11d86166c096875506310fae75c82051d0e15241f5828d1d8a1c9c90e898f1cc20cdc75f43eb9d72081474383b102ee06c4169918b117e269447e83eb1103482c133805f0e5622022a4c2d306c6152439591f311033b2419d8e608a9305dc0d8826f05a63ae41028e870762462c45f89a511fa0fac45e89a311a60d84136805f1cc202b419b8ebf06763b244c68423057e1d248e743eb9d72081474383b107aa0f9421084b51d7d05de2a48e9523e2017c8f0888102ee3a841698eb9040a3a1c63c8c7d0762462c46089931212482c1b0836323e609b41f283eb07da3afc25a84270672118c76488230f3a21a42ce862d0d8a39c28f9c05f2416478475c82051d0e0ec48c588bd1346234c370825f0e563b243a783391d7e48f400c91f2a47b0e7421182bf014e47ca905c26904ca1cac1f2920aa43b1c9c15191e8a3c33ae41028e8704de0a348f08268a3e3152474a888102ee3a84730833706763afc764919b8e56473a8c5c2052336) (q (ReplayFast.packedGroup 6 0x259c36b494f92d61b5a333c9550ccd25364a88666925b254c333460f929a183a43bc94f0c1d13ce49684f2801b21dc006487390e60032966c80d03be4b329a4c19b03e31aa40f846b58d461ad29a3c43305961b8c164934580320e6a92cc6470d3649629a1c19f041121063538840a2231f9c888510f8d52443a2fcc69d0bf149ce35592729d731ac475c51df805e477a8bdc70d22f546461e29190a35f0f148d753418e5645723dbc5e30f6d05b62f2816c8d931aac36446018bc218022fdc5e10bf517fe2f085fe8b431ab42d045a38d5a168a2cfc6ad0b3d169635685a48b4f1ab42d348558d5e2152106c6b10419081e3588206a22b1ac488a42098d620822105c6b1041525863258960a58f128496352638fd6498a8d0c2fd234144863589120a67f06740e7420f8d62083a99ec4f70c594cee0f786630b154ce627a85c90a5d4cde31e88af22194cd629c857e915f22bc4b25267832e499a999d29d0ffd4cc6019809aa65f052c051532d894e48c2995c19907c517e62f087cf0bf14c060b89300a6531ab427a862ca64f123c946532583a207540be92a4a36b1ac48da51f780d2132429451eb894206ac1fb49ab8bd637624b0c6ab0d2e17343644925a3d6249248fc91f135522ae381874080e31a8c8fb896112ba258c4cd899f115601c2991c0f325ff03dc00d40718c86107c038873525fd4c860cf92888d6f1a8c35b531f8c5214ba968c19725a14c7610a81d0a63708549014ebf8d56085475f5319830a4ada98bc6a9032e07c298acec909794c4e0b7925a9027204c40886e4a62319c43418836925f266c49752ffa5fe06ea5eac5ab17a94c3e4018995135b26bc35389ad107923ae4c988eaa61b45ac401530b901a1a9c24287e9107922e6353880d0fca200c45c8994a61305142bc519f8c762034245919ea4bf1ac427a85c924bd4c1e20593058fce200a943c649250d4b1640686a725894c0e06b801a8bdf177c2f753018f86469a956c6a925594bfe3068802a5fb1cd480f48f5916a266c47a92d4979f1cd45e752fb906210ba97cc04103154b961e692e5079d4bde93783e2a5b7128c96d52758d5249d2943c7d3250d4bd622092f383d24612978c6fd0dc94bbe0cb81b88bfb178434e85fca5db07a429e8684a5d701ac0dd52e987020f32885c6a90922442a973c5df02de17c2972c041049d4a3e354928e928f18a40e7491f92c6251a44dc91f113524d64d78934a5c71c843cc52e1902a48fa0dec03301b906d60de860703694b7e24792d4a5bb23cc48952598bc24962750c5e11d414b6e1c08ec68bf313642fc4b598bc21a743e98b58a59f1fc49679260a5b323cc4ac52878bc21a7494352d7833e1ac4108820703aa074407992d6a263421c14b9130a5af05ec95252d388364b4a96ac25707c54b4e1a984bc91bf262446f52d190161f9496652b98bc24a1a4d3d2b9134d4b3e40d84a303ca4a2c96352cd891644a63539128a577190c95d52cba54e1ffa45cc9af135a4b12458c6a3092603ac45881f5135e22e44ac89630d6e26dc32b883ca593061c0bf801aa58f1ac40d581e5041d4b16244883ca58718a431383f6a5831a7441b52bf8a721a1295ec17d0035462e31d910d0f86462a946c6a30d1a202494648b1916226b40f8866510794aee0dc898f0ffd4ae64d4899687eb0dac26343f387e618ac1fa5129a25207c295bc1a3256b19240e852b38cde19c422252b18bbe1ef42f852038d62480a957c85709594ab60f8915ba2b612f2918c6710cd248c2955c4a324154aa604a9142a54f44fc4cb52a5811201f400d49039352240a951c5df099617b2950cbe707bd23ce4d788f2a53f265c3ff51e58bbe1a2488687c323c92f9e5f388f2a53b485c4ca494b935e252c307529b8fd61fbc37252998cca48122fec6490bf94a5e1d48fca923b247c48e529586ae12f2949c9b51273262449c529180da06ea947c48d2215444e3f3840122254a3641e922d0d6d4a2e8c38446a5131ac42529114a50f06142fe528587020f3a941c38107f14a062f18684a4ff1c9c3a0527da212006a938c6a70fd249c293dc703049949de3589276a4f31ac424d927900aa083293cc6b1093648d475c81e1003549de24b9114a487244c48d89af12c622c44b0924303e10b162f082c4a4eb47dc0cb896503e222ee48f88baa4e71a5c2e886c8a4e3123c41e526f933623d2936c95d24d7266c45552699226246c4d78963116225840f886590d6d3b2676489aca47348e445852678c7a1a8c0ef80a503e1205e40c88170dc9499601d818900320392931c5e3102e1eda930c6af1036129442a525f81f6168292ec5e10d3617f292dc5e10bf9496626985f8a4af171429c857aa4ab402c7f583351fb9494e37e8786a4a3406425d9000a49f01a40dd524d8bc217e2925c96312c149260b38394814b44b40dc40a38146003c0525247880a12f2922c6a901d607d2921c6070d6d49061c08440a47f0e04222523d87fe0f7a8cfc6a7233d48e64d78958a46b1ac424d9231835608228cfc6b712b226bc45889ad233d46d60f180f3040d469e31b85df234d23e648f88f8928746d44a1522f90124434902922d92b2485e4d789aca4170e041fb520783ca1ac488a8445034a06ac1cc52058d4e1fa4248883ca40712840d59114a3ef18f435b51f589ea14ba8f8c9a9134d) (ReplayFast.packedGroup 6 0x8d45da8468a92f51bc35a54958e120c3c12954938d621abc25854918d124f1aa47c199037152363e1868f278d522e26585eea6671efc41ec809266620f28b5c7ff22d61ad2a44c44522ae1102a43c3071119521632c86572251520e1b0831aa9030b0c37248f991f226e2a3fc6350f7a1a449e3547da61626cc93581b8a8f7066495d5479890a444aa3bd111253a4c2a72ccecf1cb2046c7ae5475813251ce0d19142a8e312541c092b2a48b066c922546f935a25620c9c41f00d606d20c6c19300260632a36c7bd0ffd51ae393826ca8d344b49e9546780220272a32c0eb12f1518e01e80dca8c302e400d538f89364e3a979c381103650bc3f8844125e621528fdc75b23f54bae20f92eaa8bf1ee44a89110a8bb4434a2dd39112b151661ef945791e6229aa2ac0592661514e38687d6a8a31a2435a544fa4724432a26c1971012512e3f2893ca8931f943fd54478f7a263a993c7e9264d49c64049270a88b1c8437f86e4a48b12349225443a21a120c0ef895923064d22a20c765017e0b32905c6190c2e1254905543f890e07caa1ec8f724de466c94cc9b325314b860f292e0a877124c98b52f987024b841e783cd02ca4be2a1cc03d04a550de3f287fea86b1ce439d86e4a8671c14a18c7550dc950be1c0942d903611129e8c0ed27a21632a15c0ed03dd50a64ae926b12b223cc0cc81b9037605bc03483cf056e0dcc12a83e0a84f093c0078268a84b24ac46354238f2e1e5437254218e0e13a2a0fc01b283b078c07e8206a8371404316535983364d62a0cc5ed254f4a9c3fd494d90162532a0bc877133d505630789b2a827442406e54118dfe446ca07c6e10fb1503638584e4a81714f42c05409933e492c35b54078f5e1f62a02c1a1013d500e05780dca80310043ff53ff903621529fec1a303a94fee27a859ea7f3020c0d081cea7ef00fc27353f58c5607429f9c6810afd4fc638584eaa7df13c493c53ed8d1218c42db84cb26d14fae07c801aa6db4db42f853e989d61c1c2bf53e78ff24082983c735260d4f9604981cca7c7024c0ea53e1871e1eda9efc6150c52074a9eec5390b4d4f6e38784ec9cbf0f2c72f83d2a7b318ac0ea495f9272257a9ebc19f03a94f562d69278a7a7120c0ef9348a7a3198c0f753cf89ea175a9e6c7550f114f2e02c82b0a793129c10453c7a59617c29e2c03f09d1247e48f8828a7871624949883aa783455415c53bfa4d624da9dec0af01c1145e27880ed0a2e24da454c8a90be1145e4978516a77706ac3f884a707ed4ee633f8580a76f1b1c11653b5807202729d9c7f1094e21529acc1df26b14ec604e93af802e06229d6c939116d4eae4049370a753204c34253a78ae20382973c7b925cd4e9620b81b9274718343ff53a18af200fc275539f807603729cec53b0dc94e6e3f683850f6d4e66330883aa72f199441e5395a21203829c9c09109b614a29c8d183242e4a6694c910aa71f07941c092c7088a110440f923a927b03ac24981f5127a20f29c6c1e5041d4e2e01a809ca71300640c4535f8dc21f5a895c1a726bd24de45a89372255263e9be898f22214dc6248937124094e1e40693858fca20f2989c7b926254c162069304a70713d42d05381901e219a9bfc53d0af54df60cc840d03754dee3f2928ca6f313c42c553778c32083a9bac7050f0d4dce29d8684a27706b489d5371936e466c0fa52fba4b2134c97d536f901220a2916d22d0d6d4db689f895b0d6d4dae9498588a2831a243e19140907f163c949883ea6d317bc89f895b0d694d9e0d2801aa6cb1f949b1c809107912ae10381e509554d862518860a6bf0e0c0b6535d8e1613a29add2a70bd91f8629c859e8fb71f8436e87daa53f18dc3de86910be2469c89f860d253d4d6640684832251141e3f386370bbe1ef43489111132a265c4a5913f0a0e17b29abc5350b154d56331858aa6a71a243de91418d6a45042f85351834a05b24a7c75d0f3913ce279894ea69f142c4a5534d8e0213a2454c8a9036d4d2e098808b134946ee12e91baa67702cc0725325808a1c3c12952dfa306256435d52d18c861aea93cc5350b1149a61e1829f07f1490e3998804a46f0e041f951d3a49a496c0c384e8a33f010c27451778a7216822aec55d0d0945964398890a2ab00d401c85faa29f06b48a4c05b0c59451e02085fea277069c00d4ea99d521d12895c6a52675449e32493249d5706ac93c49af8d4649a24d4c6a324852696358914e93470d94893499b83be4b424ccc1df233d264e3f492de93131a248e949878d5a451a4bec6b122a925e6245912a92df1bec755496b8dd245224b3c6f3246d258e20d917692af09ec8b249558c9244ea0f9c6a903e51aee35186ba8b171a942c545f18bbe17c22f6c5df0bd91ae635186b8907b1a9c41e41f78d5207da0f7c6a903dd07d635481f4907f1a9c41f483b8d4e20ea421c6a71085163e352858e8b131a942c4458d8d4a163243bc96310ed21ce4c98872913f264c44f48879326221a47fc99311fd248e4d28922920f269448348bf934a22fa4a9c9a512f923464c488d08e3f266c38f460f9336183a4a8c99b133124b64d4892c926326a4498494d935e253246dc9af11b5244648889789257244449544f392ae13ca444c957111124064c389009143261c45046d793461b5a435c9a310d51c7e4b7871e8daf)))) (q (q (ReplayFast.packedGroup 6 0x56c44f38c6513d2337408a8d990456051406c8d9d1b5212ec5c48b850b5a2e0a6cccdb10cea18943348613043a074c1e48db9106e20944f749e99b621ab433a86230c4a1ac43348613025602bc081805f1ae236740e983c9078636e441b8d9907f220941ec8b6c93cf08f435686b1027a279c06989e92b6a3372adbc3271ae127a635686b12b66275c07889e8ab671ab40778b9c93cf04f4a918cdd2b6636a408c89e6ab671aac35685d6ab6356c4ad98d04ab6b015408149e78d5a1aac4f589e90b5a279aad9c2d30d561ac411482270966043409e814501b204ac6328da919ba012c010835f11c6221c03a85030a1e472c6d255b1861e36c411e86ad0cea1aac35886690792089c6dc8837028a03644128da917522e7c2d68b96ab5f56b46ca8309194556b617e8303194d56ae4128a9cab4f08f464b8303061234a469683231a92569c69655a98d5a1abc3cf55a786420c746688d2521e71cac8f450db805208ca85ac6ad0d6242d2865c6ad0d620c7c1958db519f242d605c805f021542be8578e011b820a246ad50afa15e373c1468d56a15f0a141498d64a0e7370c6ca83391bad3b0685790cb213a0ce486d4e859d0a0a341458ec0966312242498b309d0b41cc14b8e84a15f42d48798323215d42d618f832d216956960e094aaab470f342fb83caab43008c11b559f80ca017c2d0559d8eb60c0491d559b8d961b443b755999256222a7dcd5991f720ef4832559987560ea47d055978c9a087c93952df81da16d496f81f2ab2b193411081d0ab271ec41cc5523806604a4a915591ab2230d42d88c3eab2316b42db8c36ab1f167c2d381350bb555ae02b81c12ad54ea634f93a8ab1b148c380803909d5562e31c85b10d6956260b280b70035561e31c86baab0b017ca8848018fce1cd440055838c9202240c181ceab030b2c16880b3063547f63d391fcaaff1d6c38483050f1155f6181803d01c920ee3f2883aaaf7102c12b908caaf30b441885577aaee41b4824827f1d1155deabb827305163a5aabbcebb04ea4232abac69d0d3e13b2ab9c14b0bad54fe2868c349d1b3a34144827d052a39ea746d53f051e09dc746553faa7e39faab8d06305ea3cda919d23301bd55beab782d705d24152ab7d05f05ba4262ab6d56d1e620ba4784556d85ea0bbc82f4bcf979e2d6aab5c035014155a600c8398aacf0f4cab2c1670739558eab182e305ea415aab1cf2305ba3c2aab0c12d028e1682aafc0110032062aaaec00f002e062aaadc1f9016e0402aacd559215a0b8c7a3555985ca0bec78d5557848a1f441e64f3fa1460b8c79f555583d61a1283ac1c50135416e82d82e905e241d282dd05b05ee431aaa9c709049d554600182beaa9f226c4b2554d84260822aa5c70d0499552677382dd1dc5437e01e824a9e730b5416d82d920ca437ca4a8f38aa8f44249cf55458ec20b2aaa1c08d2a83020c00d553f8506410aa9ec2571fbd54ee80c83a31f9954e6153824aaa6f00640c85535a21253ac06e5533a49a0642a98c709049954be01d8190aa5b1c8c3fa552b8c761adaa94c16f29e1549e4158684aa4b127c99140fd81fe03f400d5523815e037aa90c7b924b1547e05980deaa3b18f42de806d0d7649b49be551b80821802a8cc041008a17ea986d30d0d69545e37086e30f3a2152a8ac7210e7a544e36d879caa2309b43f7872b10a9543e445948592221cdaa3dc19b0fce18ec248948528b7516c35b531392a249ac9894ea18c8e496475087b902de51eaa86c441088a07a4166465b916e24e445a86a901da13c4307865b0b15542e32181b8a627190c88893130371540e32286952a021ec48819502a8f71f9ca3d55098e0a1f62a83c6450d2a53fe92694ff24b554160f28226aa071f6438585faaa03496c926816729ff010c0c454fd8cde19c422354fb901220ee3ff929d107553e64099406a9ef39c413654f5a24253d410789a50d0213f42d054f58c5206a42d08541003553ce340820ea9e3191c75054ef864e3fa2a76c6df0e7953ae01d803f0bf54dae3c984f10a6a4dac4215323a9a64c8aa74d4350e794c8e991914da9a6083410581a92299539e045807f0035525601e9494a9cb02bc08254e38c7a1ada2acc8250ab1538639b8911118d537e4069496a9bb125c0f28444a9b7079410554d98c3218a4296544fa89e4d2207cc4fd01f21682a6bc6e30fb952dea6b83ab296d535e7c983bd1f9151e698588f928f153563f4928ca9a707840d28208a6db1a249b654d1a84a13329a8c1e126a1533e24b820aa99b069493b49778e6e01d44448976a997078434254c98066037aa63c5ad297314d42c65113a22652e49e954c5902a1112a61c7b507314d9e0d493669f770ea47dd4a698c6a18fc53454c18332065c53e54bf8fce1f9456d52cb8f7a4b2aa5ec5d3012e192c29752cba59617b2889c19b222552ee2a28684a973466c47b54b787523e3a889c483222552d608585cb020152ce3f3947e9033206442a54b1a32e2242a57c31122e20c6aa56d4ad05d20b7417a8f16a95b52b478082e3209952b616b82ef1dfd52ae0b181aea9533cdc171909ca94f0104a52c70d04a5528ea50849309122ceaa50c48d0902123c5a34a6f8c7629ba052c197014a4c5aa4fc04309d95276420929d1005526e32b86b694df18d43218a6ea9331c94391862c976b) (q (ReplayFast.packedGroup 6 0x27a4223844507022db46538b231b820f6c6ba90b513c233841a18dd696471ab435786b116462c7459f8b410f26375c43289e105612c8e35686af0d62124c60580f119c22c8c6964b6d8d5e0c0417f8b6d16ea124c23d8b6f2906301a5bacb6d0d5e1ac458e8b41290611f459e4b6d8d5e1ac4247848d08ea2dd459649e9904e27a45b6830105fe1abc5c28b8917222dfc23d948318252e462498b89970a1abc3588b47163e11f4a418b42970b122435784870d622cb42378b75a9062d2a5b6c9e9194e02cc3d08dd716d30cfc6ba90b5068633824f4c6ad0d5e27a46ca83390f3e375a4f4c97d073e27a45b488c710fa2db419c82d30d5e1aac5ba8dad12d62e06411885e96eb0cfc1a18d71243a33725b6c33919460c346d84b6985a625bc1198235004600b437786f90dea2da45b9830d196e31446498b6d19952dce6428d191c86389c5b6c5f72b1927a635686af0f3e27a25b4ce39061a32fa4f4c6ad0d62331c6da833719f2278e096810692fb209c64d89e31aa62da45b6897d0c4a184c0a1813f03aa27a25b6cd530d5a1abc3588b6d06ca041c3cf8cd5067635b25b6cd5316d3355cad483231ad925f66a986ad0d5e1ac40838cd5066e357c4be8b65973212b2595c6af0d62528a51cc77b0dc927be057810293d31aac35882291a41278e4138c9b05fe355c4f190b519aa27841978d6c93c31ab435789e093c70bfc35686b113c63354083812b1a41278e6a783271aad27863b089e890cb1ab4357876125c5209e11e8827060656b4432842313c21abc3568ba10d622cb40788c8f017242d43d08c9f0652331a4f0c23d104e0c0c43284232b4e188431186af0c4a1ac430989e1091632c426184ac93c31ab435786b1164a1e4c3cf8cc690cb209c18195a7047a1ab431086af0d561ac4309886517562e6c5938b7905861e4c0788cc7191e1e8c0838721026204e465f8c510a5e32ec2898b9090cb209cad68303060a569c11e89e10cea19dc4f184450d56189435886690c2627bc24a89f1106e0f2443289ea93e31abc355886293df1abc35884c3095d278e66186750d5e1ac433483c508660e046658837196620945d88b2b09222db24f0c9e113de31443568b750d622c7c4f1813901e2323a4f1c6b10d5a278c08a8107191d27be35686b10296278c6cc8c8f017256d24f0c6ad16ea19cc3348cbb0afe2da2413c9e1104e328cad3823d0d561ac443289ef044e0d940988ca70642323a4f7c23d2b4e2784413866910ca1ab433986ab043a27bc65d89f10bae1764290858093e31ab435786ab0bae1e0c42f49ef93da1ab43558ba713cf16d45ce48658d5a1aac3588229045602540a58149195e32ec65384bb17122e142d88b80904f27844328ca71946569c11e82d3073e19dc33a86af0d6227bc6658827195e12ec4f883c3089232ac4f384290f4e2c7c5bf8463121223aca3d837a93e332bc62886250c26324c0e981b31441209e4f78ccb104e314465186770cea188c35786250d62184c65784bb13e2074c1e18185089232ac4f38a910852130c58f8b7f16ee0fdc9178b6093e332bc65186770cea188c35786250d6227c41e184491956279c2148b1f16fe28fc5b8863d0986516c1fb8b6093e319dc33a86af0d561ac464982290366130c51c8a4b148a111c4cc8a3e93df314465186770cea189430983c50792074c65784491956324c0d98429147d2196ad386af0d560c2c4f784c510c927be33a86ab0c4a1ac43348613106e0f2426289eb83a608a24f3cca30cee19d4355844916ca32aa4f0d5a7047a19dc33a86ab061e0c244f389e113de27ac4f884491b7a2d962148b7893d71ac43558b270d5a2e6c09e89eb01da338405795b493df0c3c18489e11ba6279cad3823d0d5a19d4358866916ca2dcc1e289f1106e376c09e8825165627bc0768b9e96e71ab433b8675089236f42148d9916ea278c0a280d91b962da62d68b7293e331a46e986750c4a19a430983c3078a342441b8ddb1b82074c41289f096cb0c244f095a70d5a1ac46708b238256041a4f8c1b314912786ad3823d0d5a36a45b48ba9164627c45b289e10fca25e45cc89e3028a03640958b7319de16b45ba4b998cee19d49b84b67820e33ba5b2c9f128f62c8a4f8c6ad0d5e2e844f8814501b204ac9468b9896471ab43588b2513ae051406c812b251a2c8a4f0c6ad13c22d9c0a280d902562d94946c5ad19dd2ea611e86ab15312da66d489e7047a56c45b48ba90fca25e25d4c1df0d5a1abc3558bab174216d45d489592306109c0f94ba98d5e1aac5d58ba58c761aea5b5c63128a12da611e86ad0cee19d435786ab0cd2184c5b48bab17422dfc2da8449088e0e041e183c508d62dbc92d819b251a2e925b4c30f047a19dc33a86ab0cd22da45bc844907020f145b5883703364eac5d44b69861e08f418f86ad0cee19d45b4860d0fd207d48c1895925be2dd45b393718702112296fc6050b6a1aea5b4c6ad16d22dd42da92df16fa1a34404946f0d714b7e3568b750b6a19d433488370fa62ddc31d868925be1994a4b4b698d5a19dc33a86690c2611241c083c3078a20dc92d8b69173e2db45d185b503364a363189451247207d25b4c809251a181c318937116d156c6358823d14ed36a619089e69b331ab43588b1f01da2dd24f4c72b0f45279e18795a7047a1ab435586b12b5e) (ReplayFast.packedGroup 6 0x231c43e87730a8e153c2eb8c7c98ab09bc6738cd5051a0a2c67987a918a9336664786690d5a1abc67a879f19b133e666884bf19d533666828cd919f2363c1998db499b333641a0833519b9336666c833b1ae1341617e8d051a1233641a184c11afd34261a08ce704e63352682cd8f1c1209cc6b64cf5991e19a46708dc11aea0a046e783410666375c4328d94991f19a435686b101d2041c1b28dc1190235d413f8c8e99df130c69282791a65332e311862507f532ee02f8264996f19d431186af0d624e6c3db83890961320613786ad0d623204670810723d21c9c6e78dc1052e323e63481311a5932061378c81191e33cc393826900b2339c1488c54991f0a4c6734c8184de1ab4358810723d21c9c64081311a820a4c6994c81996e323c6404cb7852a0a447004c138f561abc3588b430926304a655c7931609327e3a5876e93d3208c4f44c8f85260a546374b6d84de370c6fb827905220a4c5b68d7e98bb19dc33a923e97532ea414b828b1ac92ea6640828d18b92e6e01a809e97131c9c3724b75a15e2e6c5c48dc104e60a2c5ba4b9ba15e09bc6ab8d5b04f20a446a787a918b92e261378271050a0a1c6bd87a918dd2dd613790af1aea1ea46344b6d84ce0994393805919012da602c8264967f112425847a980b21c9c1344669904e19a43d484c30d5a1abc3cf88e31a912c96088835e91c71ab43578baf0f262e723d4c669104e1ea4061823d06c20c44ad488e3164a130c6684b25967e0cbc5c449d7809601d2471d0b501722db41574669904e1ea40618669047a0d8418884c72b522dd405c8ba88cd319d433b88e3088a0e044eb84470846209c25987a905a60e7c33484611212465c86d8d5f060a0f1470b88372b56387a58ed47b14ed2a56087804b00e5275e35889d70d5e1ac4596848d16dd275e249848f1639238e41388e3163e1ab435786b116d233ac54a95b3164a2cb44eb879306ca386c6e189e117352a560788a9496d31ab4358810701720d943d08b691c352c7e3578b1f0926121c5bf4b1f8d5e1ac45968489163d238e41386ad0d5e1ac44718365020e1e7c6478c93866e33741a18db4866f0ce419b8cf8991f1ac435681071b4233ac630c33b1c35238e3d480c3062e318464788e31b41323e35686af063e0c941968d7122da36d2630c6ad0d5e370c6ca833120e645b46ba4c0b87b22a325d8c7e926b12a563568a9497531ab435890b5055e04c4ada4ba18d5e1ac421984ac96eb2e845b4cb75065a2da25bacb751b852e8667c8e1b0656375a5cfc68d13312e6e1938d7e973352c40634b918cee19d431186af0c4a1ac422283f9095d27c633a8669106e27c25bac32f065233ac85a8d7e9697121c2448b4a96e70a8402c8b678e5609a25a3c6ad0d6204cc08348e386461ab43578e1b063a45b46bf48e18d5e1ac425647ab8d5e1ac423e847b08de2d1a3d4c7a911c61eac35686af0d6223840868115020e1e7c67c48e18d5a1abc3cf88e092fb013412d48e185a61ea447187ab073e25f40118233117e23845ba835e904f1abc35588668f57238c3d4834b104e1ab43588b6706260c445b980af0f56042c632805f063a31825b9c6ad0d5e2dcc8b68b9119ba0c7466c4b91864256da5b9cdb5064233e23d5c6ad0d621eaa5b3c8e30f522dcc1838cc718a21ab435786b122da327c1938c8f01722d9a5b9c8e30f520d2c4be882705a60e7c18d80b316e622fc47095a919122db467c8b750656386c35686b106be03ac0778b491713130c6a44b75897638225b6c6ad0d622d9e02a810a91c71ea44be82d3073e2db44718b75060e2d9c5c44b7392de08cc11a91db005a1bbc37a8b72971302cc1cf8329065e2e245c88c5519ea00cc37a874b06be08d408688c710fa47bc3b74b918d5a1ac408390b5025231825b3c307073e238c16986ad0d620ca41978b8916ce041c086835e96cf008c11988c710fa1ab43558cf50dea1d2c1af876f021a2d9c2a385d697132e2425d8ce697131ab43588107025642d46924b678d5a1ac4086812116cd2dd63d48b7516d92e16377871529c208d25bac6ad0d620c8c194832f1ae2337402f80af0215238e16988e3232e25bc1198235004600b437386ef0df21bd45b98307064636946828db90aea17dca4f4b7396e638e25b6c7a90696209c1888329065e327c85a8c8e93d31abc355885e8f53188431186af0d56189430989e90f522db417f8cb10982219a5b6c7a913d21ab43588b6519663684ad48e1b0676278c6754b6589822c8635786b116ca12ba3d4c6ad0d62329c3d48d952b52375c19d8ce1015e042c02f83351ae91eae09481068f5327a4653897d104e0b4c183839f1ba61bd411a88c5111222f44738dc30d5e1ac43d487ab16da2cfc5904b2380b2006a590c6af0d622d0c5908b75095d1eae1cf86af0d561ac425984af095a0f5421184331b7a0de400280091a5a08ac114810d027a06c40398c688f530e7c6e986f5046a22f447391071b861ab435786b1170a12cc25784ad07aa108c2198dbd06f60de436987a90f5600240af81db04b635d485a8ce1225203c45918ba0970b0e7c6e986f5046a230c4858dc30d5e1ac45c28b6d88462db25c2c39f08c12dd61ea8b2296db12b459fc4c31a592c8e059839f0c46189421184331b7a0fe41e5837904ba00ec0ad801a93d3209c33b867508d6))) (q (ReplayFast.packedGroup 6 0x18ec9a949f78d5a1aac4fb89fb17b216cc5e649fb8b6a16f45e549f78d5a1aac4fd89f90b6227da5a3c6570cca49d2590c15b16422ac25a0c3d30e0a2cbe1e587b10fad2c864b589f193d631cc059948713c527ae4f582d705d2354a4f5cd5705ba36524f1c9e305d20bdc6e949e39aae0bc46b448e1807e1c1c8f3426392d6056c5a58bc504c631cc4708d5705ba0bdc6ca8d651ba523864b5815b16962f141318c7311c20b5c1788d531aca35a2470c15b16960ba45e24263965e2d041318c2d13d5098e1e189f102b62d2c5e286770cea188c3128449164223841fb826313c636824f8c3c902b62d1c8f989f0968f188c33a83c307921edc59782450cee1abc358844513e21d6c3728b9104be12ba5a0c15b16962f144b58d2d16560b5c1788d291aca3512590c15b16962f144b586770cea112459086230c4a0fdc1318cb71b852cbe0ad8b4b178a25ac684824f007a010401b89eb165734b41778c96963f2e1c3de8b8c93c70b8c659496b82b61ab433b86750d5e2cbc4f1846b088e25ac5958ccb163e1e7c6494b1f8d5a1ac45a3810706ce2c7c5b291e9243a1b641278ba096571abc3588b2b168252842438c0096cb1ab4358800f0022042a4f1cb2f177e2d945978c61164212fc62d89e319a1316e62d82e3192d316e0ad86ad0d6233446998b47020e316c1b38b5b052e09fc6a0921d1a49318635686b119d6041c09b8d36977f368466a8b2096cb2cbc5b28da12b5231825b2cb2f16c92cde393829b0e06509a597cb4b02b60e7c33a8d75166e56743ad95a905965434166842318ba0e2400a801101662efc5978d5f19d6386c65982f5068235fc13682650db209bc3c390db10464472647ccc705ea35b2597c827166e35d4597815b2b521d6c16586752a1a0e241668011177e02cc2628c8e977f1c246bd82a9049d2cde41384c51aea056c69b8d45165e348417d8c97016600f4166915f0db60d9c1274b2f82b61abc3588bbf166e2cbc62e8b30977f056c3578493090e12345e18c5d177d2d0635786b129422cac5a04d8f890e2cda6c4c3c308892cbe35786b1166e123c5974d7b8eb6188431191a10e12330e39886e499370b24165801119e52e265c48c9b05ee330a4f1c6ad0d62278a6bac4c1104d34866a282f71a4135c616684489acb02cca434d5b8ece1b926a7c13f28a9352602c809a9a3312f476488409a131c2438689f09a0b34146848d6504e63622684c281051a353a682cd7b1c0209dc6ad4cf98e06093a67ac03d2aa533ce36d824e996f0bc416b8cb699df050c1154ce185420fea66ec70319b300f41274cb79c2e12e46d04caf855e2d6a647cc9705ea3482644c137020d3216393826699031e9c1bf4c7398e6329c1748c9a98e70bd41778d5698df221c46a4c6983be4c5a616c6ab0d6230b41154c658e0631924f5c6ab0c4a1ac430989ea98cb0aac619c037049d19a6152866897130bd45c44ba9870212ba5d0cba91742356a616c0930451301e60388c49827153c5554c07911201ca5d0cc6f051e38025ccc6df0f112e2617d8d6896db17ac5564b4b8966209a4f4c727118127860138eb290cb149404f47ab973208ea131c6af0d62098a3d2c7a51b82355c1398d748f4b1e946a782851af51e9613c82711ab519a6393833780b209aa131d4a116561eac603415b82b60cdc1a5866904de098c5b6832d064a0c7c3d28d7b1b1e35c414988651b111e9619688792195098e33483370696098c0ad86b10d5e12bc3348cef066d056e19b834b0cd2056c131cc8104de0cbc190826313c21cac6ce826905220164632426384de382413182911909056e334833702b633bc66542639c7a0a4c704415b866e19a41a98c2d07aa304c1248247066e27a433482d3073e1abc3588b89095a2c845d0842305820b0c4f08463121223ac0ad82630dca1e9465b837b0f962d2c6f7415b84de09a4393801b02b60de46ef82931bd12e2613786230c4a31741fb896b070a37dc14982911c2631cc5e38b88985b188c31283fb07f22e845904c138cd20cdc1a58b7491a70de4469823a866f0cdc4134b4b8d5a1abc6198793185925ae35786b10f562d2c60948798e56099a19bcc8f096627a433482d3073e0cdc6708b752b52375c6348dcf067636541828dd310f225aa634c3372b52375c3348b75191e338466c84b313d209bc169839f0e4e09a402c8c69067656bc054801f021e11a623480c718fb154c486433799b2323c4f4866904de0e7c35686770ce61abc1b2879f18fa32bc19b8e091ada091c1848cdd018238f414b8c8900b2099404d801b02f644aa66ec66904de1c9c124873e866f323c66c839f0cd227a463e86ad0d5e1e7c6798cdd066e33e2679c39f0cd227a466c8c7d06860cec6d08cd5897e34a2657c39f0cd227a463e86ad0d5e1e7c1178c55195e3354679828d067636b266ac6690d5a1abc3cf8caf04de1c9c134805919aa0a2c679c33b1b39335619d8c64995f09bc6578e0898fb1ab4357879f06ca09bc16982fd06020bfc63e8e091ada32be146828b1c7a32163d48c8898fb31f42628d2098fb1ab43558c7d1c0a32bc3a586f5005208ec463887d0ee6151c2a785d71bf931f613786ad0d560a341458c7d00b209a43938cbf1c7200a43a586f50476231c43e87730a8e153c2eb8e2c98fb1ab43558c51190a00a43a586f50476) (q (ReplayFast.packedGroup 6 0x1d12b16c097056d39e60d98e78ac570104ada5629847a0f4aab3d5670799589e0578100ac4b1b6c36e8820ac471fcc3f68778ac434f2c04382b8ac3f472c6a2493d832e24f2b0ec7ad0fb21b643fa561b84ca099c0318e70ac331914162935d1665585e134806307ed5856290915509d1584e05f82d0ac230ae4a1a9606ac1f0e348e0560d8fca5192b05c3ab216d582630b861907f1581e15c82af0e4e446ab02c4c12031580e2198312ac03131c24c885eabff08f4a4155f7898e127442f481fabee1c1c342881f0f094d3628f934cabfb059c22252b18c6a4ac2afdc80b123d57e62c88684abef1c1c3ac8784abeb1c2412855f38eae2152af8c75b0f0957be37e873d2bdb1b7c3c255eb8c2e18641fb554d8c32185caa683f8abd31ebc41055e789f2021c29655e5832e4aeaaf1c6db0dc61f62af0c0ed0b15577eadd9508abbb1ebc41086db280d576e02a809a9aa720246a955d1aba24082aecc30f0f15575e3f387e516dd575636d86e30fad574e386830919b13af6874906f051e3af270dc7931c3557467cd81b31ce9573e1f2839cab9b0c2c3c555c9ab920c4aae5c2b1291a0ae2ae4c6db2b01571e385803f09d95716add95ac9aa7354c9b255c3861a1e2aae0c6130d0956fe3d894d6ab7b1c143838600ab771b743718784929b1aa44a655b989f214ba279c7c109e556de2009332ab6b1c2412953eb881a066c95d40e18166038207ac0f527d556ce1608446ab6346ec00d55af8e1a094260fc493090e307a999c7e5266556b638287d6a53322d494c55ab881a1f9c4a8926f22220f7c3dc8373079d569e27e85a6a8d351a470b52cd8fca4b32ad2c1bb0a264072abec6ad09ea2f82aa6c25d003554e625884c6a7974f2c15c54978912525a2bec6170af95436616823d27974f2c04e52e3a5c642c2a7dc48b270d4dbe3de876b26dd538636c826ca74b18ec35b895d12a249ac9d253cf8a5a4f3c2954b6589ea2d92a00c7e72801537e01984c707f604fc1508059013d535e38687d8a963168c2d384f50bb5529e357881b1d3e111aa51c06d17253b2620b8ec8a93f1c14675548d80b209b2a45d4070fb20e3c2225487a42e4b12a37c80d0b6e525aa2ac6db29ad28462db8a10a8a31f0c2f8542f8c8606ec40180690e660ada70fc16f1c3d509e34594e2a7eb49b4a7153018ed21ee441b41cfa2aa073a966c19725993b26764860d26014f2600780110201490e20e86431d2a06e4034816f07960f4c1f287b924860ad29d5c64b0b8e47d28adc0eb08f6456c0fa50e3a0321b1c87150bfa17e3ffa96ec4bd25ba0f7a9b8c1970fca4dc49b4d183242e4da29c9c477032e10744c79111132a26848c1891d03ea045425e538383be11c49564fc1a1fa3f042f590f4a6031a3c980537d8fe613ec8b35371883a190c4ca88a70ffe0f045df49ad8fca11fc25e92ad122619944d6536988fe4d6e9c28665262d4d6623993151b5942fe36390bea25b11c40cb8c69225a3a529a9d183242e07cc3329384a67f190c20e8802980740642138fee934f10046014829934e20a2982d06105ba426a975c23d055d4b8e85387f921654b8657a873515354b7e06780d500354aae324817d267d450631a9140a54b230437e8b98a51b0e1c91f52519e6e17ac76c523f833a05b2917c6110c3e07428f7c61727e9479e0d08066a3b718742f1839b07f1251e30a894699cf14bc294870109d920166738ce50c5901ee0c293e480f301e4000807a8ffb1ff43028804a2834d6c402494d83be2532895c1a327c5247e31a891ea23b0f4c1e587b10739432e2e49382a15f1fc43f58398a0eb192c2e386c8a0e71a4c26592ca9d93190c0b8948c9d1b083410586190ce21b22721c6150d9138f63539217129638b632e93849c4f172c36486150c32168434082069c3f1a3ca454b8585122e12400c40b1001386e3f294fa9c2f190c975498f8c86263a709c63b2281316e3ad8c5a9c131bfc8ac4e05806a41d2700c3a723f937f632393929bef128ca174def8c864c126f4c64326f927e638589f89a9f0a846a74ddf833e55326edc0572b49375e059957c9ba700dca9c4a698c8629a26e1c0b9059137060d593c89b7b128497049678056259a6dcc7b30dc61b843ce87b510a936d6318868926d136860cf8da0966719145994db18792529a2fcc6470bf136b64068473270936a61c492629b4b068caca4b91870209141218b909b43084c93b4be18bc22f822c4c5b109e216226cec7f1255536660d1809912a9146602d85190a012cbe59783d29aff079435888150d3e1a126bdc1e5040d35d6108819f03aa35b68da92a49ad3494425a84b71ffd355e16684469aa726c48f888289a8b191434a924c923f1ef448f41c1838218b2699c7e529bd32de153824e92af3a3465b895720920a1c74b4d2d8c9e14b2694d4d92285349611782f72ac5342621c868499d756041894c938fe2324a66ac8150d09332e04a8cc78c9e14a265bce8d1d5a417c13a908699670aa49724c9785523372649c1a30c5931860d583fa98b70c043c44c2d847a0d8415c4c0184a60d841284bbf883a542a5c8c3f304ba097c5d9915108892e1e11e83cc96cb03d42a085a0923f1a4448f85f096671a542fd49f98bee13aa4ecc6ad0d6227e459980ef13b127e607880eb13f12cd635686ab0d622cd40788bd893f7) (ReplayFast.packedGroup 6 0x1134896844f23c24e0c0348aa123060d2cb5e8959284e2af25acc41d032e5b8c5728471225a113c8f0938324ce01a48c1834b02de25645ac9427221a2becb5e8aacaddf1f4c92c56bd8b9e5af2960c7d325815ba63f39307132a102cb7456ed81f22ecab75c23d2ce55ba647992d4adcf1a5432281852c3245540e652d58336123496a528f8e0e1c14926493b8f7e500247ac19b091a23d494748bb8076062a0f7c93b117607ba97ac4a31bee0e0497a93feadcb1c1c3c356e3801a2bb2b70c23d06c60c6a8bbc5c522ed306636f8786982b30542d88c18adbf5b7c4cf52b1936625443fd4943a6ca250c95856dfa4965b12b6ed1d10b015b6e26f857aa25f065c89781eeadb3173c269857aadaf1f349cd56d58d1a49d2b69c05500355b360858152ad3f193c2e7852ea8db18d4a3653078c7e4c1aa4dd49b27094a360f3928ca7d34fa42bd524388e2065c63488b512a249ac921567381260d8c0ea82b9055e0684a355663811a06040e653f78ad64fdab2ac47703364ab2ad2c35316f951fe1a98bac99e717443c7400d801a2c5a4c5c03d01660c0c67982cc8f8f1f1c4c58736a72718ecb558965123a2d2e4ac88f32306595a2acc5390b8a15fa023c6ef04750036259886908a22b94b4f839f0ab206c4023800d09662d2c430400d8f7a1a4431a85df0d521f9c203847703365984965947f132a00bc8c1894b221e00340fa4b4b8ab25a7c96d8ad6808f2c2cb4f85590c9a2d2c25985e10f1e1a540c2939310c22ccc40d856b0ab61a140e881a1008d4e4e2ac969f228306143c786950c9a2ccc92d870b2c2a0732871c2c10891265e511823d1441252641c96a48ab31564259886110fe25844a48a692d3e265c51950738df608ea4cbc1970d5241cc4cb90e30f7a27449c98ad6a1c7065c20e9655142d265e354819720e61a5c4b085472cc6265c364507392c249cc30c8af516163674b398ad6932f18646ce494992c2151c3c785d12cc628ca023c1e917664b2426f9155008d1566b528aff0ab221fe2288ae48ab328cc2ac887f0c86065c20e86930d522c2c56b87bd0fce4e4c83989d115ea192c2e98996928b017c080487f89461fc49ff87912d3e15640cb841d0d262c2c3de90e32d9a190c8b48af5099625148a09697160a25242e5887f2b49438e1c084a325652516265894527dd15663c790e30ab124cea7580de8ab316a434a8645032e10743498ad708ee4c4c45a89171266443c0fa84bd0cc65b442e589d1272604442ac56d181e22c12871c78f0b52107425190e289b7136c8aa94eb008f546402350e388f6438ab67c35315355b36b2a89d0a7df16ac9f756cb91ce21c2b64c63b08fe1f940cb9369168e5b1e4ac96af22515b1631d96aaa5631a4495856c381b210bab60c4d30c8e48540408528ad7f107405256bd81b20562721c6970b86390c3f04be388a22f8ab5dc5c30d915ae62e9878ead6f193436444dd89ba3512b58c7e703360f7c47b924b23365ac2b5ac0af02b15aceb308995133e460c92596b1a21e5abe32c86b6ad5b1f6c33f866f280e13743828578ad571a3435b516b8c7645aab54c7c30ff94a7e0b8929eacc7065c2d48aff15ea27442e1806d2cc62c129d1c6072745166e2fd859b24b55a9e2268ae4acaf1f9c2039656a52b11ec94a56a589662182b51c44d15cd5a86264852aad3f2b1422d8b1694ab101c208841d14a95a763598868ad37106c1ae84bcacaf11dc0cd9656a6af16b49ab4945928a5a5ab4cc4cb2d2d5a4e23f9692ad2f18d434785ecacf759ec34256959bf636fc08c8ce4983b1ef460e56938fca26b43038b4ca67b1fcc99e458b81da14d42c540e1860603829cac2d327295a46075849326a55a3e8aa81d2ad1b1fc425193fe89cb1c1c272568b8346074ab44d3ff1d0e111ab43c4f50b92339ab42c1a32d0702648a256818fa21f2c37254198c6a5062b1bc7e509162034b1b9385136625441da87faacff1ccc3dc87faaccf472cb3384e8acfb11fc1ab80eb097a4d4c489458b83ea4eb42c54b4d969a1ffab3dc81b294e59e622396778eca15128adc357080e066c8ad567587022e1a2c5c5af0b1559ce2839446858b191416256719bb20bc4720566f8c9613d42e38528acdb10740cb9654acd711ec1a784bcacd3142c30756678e0e0c4aa0bc417081a2f7a4cbc5df0c86265c3ff84ef282d47de38386fd0a4d265e32187ff132e267c89f88ad0bda47dc0dd5665922e12f2b31c0ed09e24efc74a5397883a190c3f2847f272d077639982b483b724b445940518b9603e2006c05103b6077400688a102e559863f384070ffd597e04b965d8dfa1cf25d4c4491752111ab2dc7ef10a959662499364acaf07d41f183270979516623b9458ac831f3c92d54598fce065cb2083c1075a5164a8556418fce065c88896412bc959561ab915aaca71f3c3bf8836a6b7460c90b935aaca3172489b564f812e14ba4a2c9391289503e36c940eac9b0ef4838564b807e1802b24c26d09f61cac2d355ed8db257b2b23d4990e795916157854905714f1e31a93c6ac87068c1fd564187564a82b1fc055020158f61fd83f30fda0e6ab1dc5210a3e0ae49edc04527b558e627384e5239600e438082b8ac6f1f94406848b261d58d636d86df0e7d58ce0208250ac6350f424883dea72f1ffc4ca9183242e4e5c98b562f8a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x569e29c95a69c3f387c611545180d65142b4bd24b23364c5ea718659262d2d1e31e819709221fa4a2d8b470cb244a2a28c40903754d5649a918301da07d40f9860b26a9505e0cb81f494b718eca284a57a82e295c2008a5a89e718ec2795301968e065c31d87e526b65b1a2aad697260215525b2c5c916c9038601e80e0ae17193ca6c81d2a84f11ec0fa4509a84e1422b84c23d07955c1e203847709795c1629e80c0ae072c243e586e50fa22c22b80cb410631514ea2983caadff1ca43ce56fd8c221794b58801aad67160421785390bb15ac6041968aa7270e3491f510f810a45125a5c5c5135f14e42d147c78f0620da329c7c32801142631d96b3080e11dcb5887a7033626bc25e93930fce1aa45a586b7221a1aec32c8653221e22d44a8926f0c1e200c1f185090dd61c5c13e87c6a8a31a24a2856fb832e2efa52cc41d14b15be634485ecadef17942f1839ca57f1ab495f44df89be17eab7ac4c505715bc62b885650b3d5b8e89c873cadab1cdc266892312e54f4607693d10c16163ab35c4872da950fe0ef943eacd314e42e093faacab14e43cb9280916f07cc1a388df116d4a063729151250150fe075943e82db0e340b652a7a54e17c2a2cc61f034249f29fac4fb0c594f663148ce7008614a29d2c61727b14b563f3840b25a94da62438bf4a4871e0c06c96e0a3cb44240724e3da4b6180432391ca9c5b1a240b887c32749387e2d88c2a89db1c1c2764bfd881a2d8a029c05315d92d660b3865d808206422f7c6f50469014e5ac80532dc619742f78d690c7e1aa45888b190d32565c32687e508fe2bfc89586c915ae172c0cd8407160a13c471e8e2d132a25041ef966117fa0eb45624bfda50e4f9470f8b0a93f34b7c0a845ef96b219742f793e502de104420386b300a65b8c5628ad7250e44ac5858615221a4fb44ac8aff2306219c96d8ae508f6077c0f980e901e245dc58245ef8cba2d64029863f0bde509c56b912b27ca19240b791e5161517be3598b590cba024c029863f2dc62b1494393e5161639ac0b7910d0d12219c4ac895b12ba460c89f89510bde1444401860d0fce478456b92db15c9199602189f88cbb490c5198bfd00a62c640cb863f0d521f9423f93690cba2654453865f0cca4fd44014bfd97fa5954a908a33158a516456b84a308f64062b2ac411083a2892a90cae5089a2b129c1c2f9201144b648d924b2b0d2ff65ac80532dc62ff41b1938325ea44b4a4dc407083a289a896d12d1ad14bd63f892f4a7070d2c9c1841d1446113c51453839466065c9c18ae497fb5b8c5ac805317fa490e20e8a3297fb2ff46b4c85716212ff65fe8d69225b28cc31f847b032e26bc25e80a502de2b5cb5996b10f720dcc1e8823d069e2ac26b4c4a31ad12ff69218bfd15ca28cc31f912d18d222d48c1895112b21aec2898def15ad490e5198d6915ca113c9219443847a2ac2716c7e511ee49bc43b89b31c5913ce4ca84f3133d505615b9269055d4fd674a93850a165052977d47b144d029605292ef0cb24fd2a04c6b310cd4d762fd935d24b52d665ac8a9aa61f1f9497e88030cae502297ec7e5261d4a3634f80d90f06156288bc04104952d6620d8b5897fb11c45fe4b5980a6140c3a292fc8cbb10740cb863f0d521f949b4847f2252265445393170cba200c74a966911692c269cd8ad1a23220da029c0532de25b8a483c17b251922ce0a881590b92042a2cbc0bb02a1014e0298b108a6f18ec29b4053adc62d640298af528e622cc48385969583066c23b81f4920f18ec3278095120e101c95481cd15a60654314816f0d1244344ac895b08f6460c89f81f50bde03c42648ad10b9214a2483c39f0c76025421181b1104604349548e6b032a2b041378079110a241c233847b135e59aa560c63b08f65b3c25e891b135e492c0cd96f891672d6457a96e328e64a1c2cb471d8c9e060c26d4597958a509c56b45379226246c279d2172496526a215c1a30fe2128c9ff86af102a178434e86490c5a2ecc39485010b2e1a121bbc7e52315014e5ac8af515822b8cb71947308e2077c04a86a915aa066c3f3840727a6444cb2a88b3116a2b0c1a5911712a249bc94396bd07be0f8c5848afd08560ddc2ef86350d1e24b430796610a6e14d438e805309e52b0657a8b592dc62b94b7a9443089a18ecb7b86890d162b0455a8abd2a425acab7bc6b712b2460c9e98ab4a887025494396f72886101c954819523c2460c4ac96f9a21a2b4aa21c1df28865be49e99655089e460c1a589592d7a443455656f988e2077c5698689135212f4227834b2d7a2a8aa21cacf28862beab7bc63b0d161adc4ac918327a62b5ab7ad47316b12ff623b8bfca8e70254a3956f385d22e125acd6e316b25bc634c916915e95bbe3e982c496b32d6458856578f924f82a94c24706212d665ac8a32a84f104431d84772d660eb4b584b5995ea2d64a134b0f959205c45875427adc6595ca719427221a1964585841d0c7611ec052952915fd5b26a118854acaf107431d895d24d64bbcb2b8ac502e22c2ab2bc63b083a065c4ae926b037601a4977816f12a21a74323925b0f721ff4399933912b2460c933c47b2da207d25accaf516b25b2458c96e32cae509c8869266acaf25644b2918311e6247423d93172cae07646fb8ad6a4cf2bfcb778b0a96b310740cb8b5915ca) (q (ReplayFast.packedGroup 6 0x1645cd57b581760412bd9cee9021e39a259dc47b08ea11bc59d56c9902e5b2286ac74521a95ec68d680ca99271abc64957af909a18b23d5c2f90dea1eaabd6c2e72099306636c8c18af5757549ba56ff8c5a1d74b7f57a98346067c2545459833a5162afcc2032bf15e9e320948eaf4b193410f912aaf4706741ce57a183c6081abcfc7e5256253eabcec49709360e72b26c43323e53e867d083c12c9941961df9064af370eb48385799855249eabcbc167220612541cd579586c230b415880592a215e4e00d95b3976656ca914c2112641322634f87832265234e0ff8c8881cf039c46a82bf0006002c46940e7a32e23ac0734237804625f49148236a99f086ca674d7b833e08546bd579183460fdab5dc6972d755e3e2499300af1b00d40c8578b8c2e5d9ab35c1df2cd55e1e0c881d2a6f718ec9bd5373a6e61b92b9ac2150c9a5e1cb9a578980ca09a2bc3d767041148b631d922d1b595e160d08085228506e60cc840d03714f0e3c993c2af0745549ae578181a6036c00d577f90361fc422391bb176556f6ade860124b615d432393c4aefb213c3cf577b8e4e47a26adc5e30cf219ec6ad5779aef23e541da8f9caef30ecc1e09024aeef1c0427557758a96143c266478985a61e222c3c5870b7d5dce1698368a32b0bdc8ca54ef884a10a47f84f698e9a0afa3a1c70311d909ae3a1826b00c618b2255c4ab095d3d6e7ad900b29de3da27adcf5b065e0d047ee4f5b9eba0ca47ad577181ba02c4103506b802a004404f4fbd860a31921d4d06b077a0efc1d48fbca0d75dc41d583c120d55dc67cf83ad1f495dbe0898ee8aedb0054008809aaac7558c17d82e51dfd5dae3d687b307a105d60ae817484731bbc11c576987b20df2ba3c273047143be87786c7205d5d060d58e270d06083aa47c405291d5ce6078819b03e94a463209290a42b193c90a801b010a14a26bac19f03aa35d409a96eb83c2081a68cc5cb1a314dfe04a864f0d36134ca7885cf0e3a14a40be921501a24dfaa02c1d1280a0732b18c7e92c615af61709218ab1305740b9530d878e440a955c0170032041259fc81b10bd22ce0b281ea82170d9410e8095228606740d0930d25be05440d19739039a042cb5e88b3002202dc05c8191098e0c4418b83c3049213b495595ed10b220b459f530d843a02540e6914303460674085864f2dd659cc11f8190a557025439f8d2891eb1f9c47a410b843a0254955810b25be06849544cd58c764c32085c10b012a08741b281590ba616a40a892ab0bc25af48a181cd2e7218940d081a3030a060cac4801b017602e4b00885f01d2131c18b88492eaa57b4342826d0d0e0adc3998ad70fce2fbc31d86b512b225748c189511006100459c9759156d2fbe5f78c4b08aa306a085c095043a0d940ac85c902a2178434e871d22860734b9c84c70c4a06840d1810b10b2562405d8cd50961553e10c9168824b553c0925599ae825d1a1bed10711ce25f4369837c80f31bb428880792b321332afad5f5062e092abb3c1d503a2015401a9588aecb00dcbb1c70304a15d862f285e103215d7e42a885e839f19240c181ceaebb1ec41cb575b81ae0562bacc1df0336120c0fb5757879258cabaad4af008257d412883170db65d1605c82d0ae875d14ba1528b83ca206c9459260aea75444ac281a9041d4ae632492b889b7191c26d47cd892a43841c0844107e60f2c1e6825f04ba4b243ea87cd058e1b92870c495172141c6838906b07624382838c3a1075241c269ecd3b1a7a1a1261bc5b5186d163649a92170b195d46321841d0ffd5d3e3ad8757088d13f62cf85a309fa0402ba6c01504d1031e01380c6ae9702a40645749a0b241b413e9046ae8f3f1c7e582931fa55d1617482f705ea3ccaba1d74305e20bec7805743a0c20bbc7855741ae820a24142901eae83401c1468ffeae7f3f647c785eb1f9d506e738941aae7b1fa41f1573b8ec60b2ab9cc19f0426450ab9bc68b0b761ae2b92c16503114eae04c93aa9c4f1fc442a458d8b1e163430493989a3303ec71382190cda19c42d08629040d19563c9847d06ae34620f7c5b50caa2564b9281eeae6b067c10a820c8dd3007c37485512e6714442665731860a56d27d0cfbf077e3e8296bd2d703c235d2b97c75b24755cb610e912aadf34f4c91c96c4a8a7514c1e7561783aa131c02c82a104d14f461f986e10fda585a9d6c1ad07ed11c60ef847103e5195649a918327a107be35c86bb0caa07ba9aac5b526aa25649d64e278432389a400c63f10014e4e0f39392ac2718c4b7c53e18fda4f82907c7652c2548261f284332412483c1685313881a4c4aa9ac5e12a69141e0cc85069d431034750465b8b66196a9b5c5ab26d5511e31a9446a92318d4a4848a98c6e22a261bc5bd186d5b96b72857aae5714ec3b35729878a1ec43ef571dad222562b2ac6af2ca957863958e60a75b03b42da971d0d76196432a860303e64eb4af05727817225120f7c60703dd5c9632c86b883df03b40f7858cae470a8c1b7572182de2622b8fc5bd2b0d5c762da86b926aa2562b8dc70d0fbd5c664ac86b8ae2f1c0c88257159b6258ac41b57138e0a1f7ab07c4c520b13dfe1c7960e9da73b4c08d8f7eae2317942f18398ae1f186c2d0570d880612f2a13c0f1284d5b1e3dc8988a62f229c935918312ba4c5a4c9c4091325) (ReplayFast.packedGroup 6 0x607ec0f9822b09f20c43c2584d8d3a493228bc1970a2d612e0a280e2b0931c1437258478fe2219a98fd1430c9e4c7ab94c70d2e5161160ff963eb0870bf465b5841b0223bd2c1fc1111c8d60f60cc840d2a1649b4a9552b5830a4ad2a6ac63d29a951ae157946b057159961369172a7df0d9c26349398d3e4afa1bac4850fd20dd49854641936a24e49f741bb833201b432084052cca06eac1dc273218120463e58810a69f1a042bc48f98022094a1bac8f906e948f60cc87e71bde4d3c6f4437583320dd491e58398fda0e3c1fb5837830a17fac1ac3b11fa13a1674290e4a9231f0c3f38401292160ce1c0923707ee5cf63f99616a5e71264979543d833650f4b9e553baa76403a9ecd6b912c219342e9809503aa4f640e6542b90121fa4247936a8cb7196c307865f28554efe07685b309e2065c9df9290a9975464a5245178c8201b428b541b83fe041a8fcd1f92835112e2f294ca83af075c2255831854a1ea2986c7b1261960be7f2828d1f85264e0cc8992996732cc1e6582d9cd62da47ef5297a52e4032c15c6e10fe60e6c1fb53b1806a4ec2b99c0252e6558b61b3962ca7c708749f15829812608aac13c49d07f56096846828921055ce62469738b03b173c2bf58198c7a51460cc945091eb077c47a575991ee466cbac581399760994007914c97ab01ac5ea512f8436480a5eac1df225d2f36aa5951b04952f265e485b117a92f265e685ad179154fe2a6953eb007080c05b97fd89fa041a9a6c56b269939be0d98e6eaff31fe477d506b8c924932435c2831fbd05d61728fef0ed20bdc7e2817510d63ff4169980919ba600a435c2d30e1a093c01e980882eb41ac7f981750a060bdc7e2876905a609bc1788feb054e0a6c7338fdb004a0134bfc886b1b620f141cf9824aff30bdc7e282f11fd60aa4c018ffca42300bc908506b85ee3f14169870f20d6399c65b97f8a0d73fbc17b8fc5008a0b4c3878253073e468c13781750a0641ac7fe8db1078a3e447f6802103660bc40ae8feb05363f6c026981caed30574bb4506b85ee3f1416991a305e23fac154980282eb0bdc7e282d320d6399cbfc97fd04de0aa414d8ff71fb63fbcc098ff30e1e01141299819073e011438784eb0bce19941e28f911fda00840d9815d02ea5da444e5813aff20bdc7e297fd05523fdc14d8fdb20d6399c0268fef04de0b4c012851130260e7c3fc8ffd1b620f14c12cf911fda06cc0ae981d80ee5da444158138ed20bdc7e297f92ffa0aa47fb8fef10d66062bfec2f71f8a1da416997fd1fee3374c0457fd85ee3f14bfc87692ffa6022c06c69b2a355ff6ae9980d1ff941ae83597f985e23faa835c2f71f8a0b4c01b8769054e602409f906aaa1f005406e506ba0d6037293fc2a324fd32060ae8c80815b02bc056486b85a6552c6d8870d294a50e4137801d008a00dca8797fd303a5e6414d97f91ff23e6cc0990392ba23f9c0558719009a01dc441910710d625f40ae83d5235e404abfcc2e71f223fcc7fb8fef1fb6144437481b3009a24ac4458076aa1f09bc1698ed52ff23bdc7788e472f320a6c3798ef51dca3bb42888719009a06cca878076b013602477382e51ded608e7e282e51fa960862f59032b03f0bdc16e8ff8aff7605cbfd9808b03b39d41738e66aff75fecc0082d30e1232dcc0dc2e31ccd32de01b8cb6aff75fecc0bc2e305ea3f12c07c6e30fbd5fee03482d305c6605c7fe8db11f220734c0781b32ff5605e17198171fdd6056c0a8afab02f0b4cc00980905c6605cc0158198ff23ff2c0bc2a9254960560628a16b02740e42889032b0230b8c7fb580f85c63fbac06c7f91fdd4f9e81f93e72071602617d82e31ff16006bff98093001602e4e187bf13a56026177980785ae3b9ac02c2d30f15600e3fc8ff6b0035ffc7f582e31dd15ffe16980e290f705743d383af10f55ff6bfe82f305ce3faabfecff905b24022bfdc9bb018a28b2bfccee91dee0b6c773570d86ba5c32bfbc21f00a5507e0cf96632f8607540e885d5010605eca0f57f5a34617fab52c2192405509641196a4a6270664989496fa84a25baa8dc0452a355fce6e0868327655fc6116822b033e4e32bf7d3670c59562e3f883fa8b1f13c42d9858e907f1e4c41f512da25a12f241ec6350f7a1f9441e539b9b7e36ec1ec8d72a73320946ec481190224e6a2c4d58b0f26256449a921727321622bf6c22900a5521ea95948712b14db63de936cafd70d94bf4c217098d5f9e404893cafcb1f4c43457e3802a037a9bcc5b326f15f8634e8684afbf07940cf821104115b9e11096e6afbb02340e957db8882111c0f39592824b049435c57d9904621a2bcac23d2f295b660cb841d135959969359664ad83135c34086710b9e53c4b6c937f02ca5c9406896c125915f5e313852889af1a0433885cf09ae035c2bd484389121e4c4068842afab14e489c84f50af604a429457d38b2a1e7abe8cb7b09122eba5abc70d08820f145ab5735833e5cd2babc70d2ead5cce3769732af9f079440d84a5088d5f36369825aaf971f94420549d88fa1e4c3f2949cacb7099c43c965aaf931bf43c257c78d36134c2bc57c5ae22440c3da8684af8702648a157c18f86105c9e357bf8702125491b8441079a5ef68d084c6a327464c3ad8881059d5eee05880deaf73178c1cd57b783460fec0ea81d11737))) (q (ReplayFast.packedGroup 6 0x21344da80e6815b234c0ff8137279212fc11586c10d8e00141128c6f015a12fc09b80bb06dd02b60568aab0a724fa205dc4bf026e07fc11586c7044a193400288d3017604047408061095e2b3c42787e0817707fc09b88d3000a12fc112822b0d8e31bc36093c9015e02ec9f48afe9d031c7c9e4963f128a5a2c15a823d032131be4298ec296a318b434280612ab526d63568679238525f62a88e2092a7167cc01859881cf04dc427980311a621242cc884f026e07fc363859f0cf2039a3cdc6d90db61e6a477c54f1c492376057894491b316f461a46338c664a8a428c4bf026e0db40ff83192e4e214245bd71d2219221e91c943e90a7193c04c91f490a312fc09b836f06da001418c984505691666356861b0b321a12420d3152f951c7e00b80190201039e073854102011b4e31383f88d9f5e6c83240e780ba018436280e68d7f1b1c2ed45918dfe1f721becfa107660ec41da8fa481cf1ab4bd74005897e04dc1b782a9055a0db446981ff044a08ac326800503a6187c02e955b020202bc05c80bb06321bf48ff9280800b5ea425f813703fe0dbc154836d2792234c00280af017202dc05d83190dfa47fc940867b30ee2ea4bb04005897e04dc0ff8225037e5ea4115864d243a234cc3d8185000a1874c3b9283095d00160ff813702020184bd484bf044a08ac32681b106de0ab41b693c911a61ab43169499000a19b435f869722c2167c67388531cc23aa2002c7e3073e0404030804908460dbc15482ad04de0db4169921d0e664f241a5846b01d21644426886107d612bc41196232aae44cc40883d530f21cf437287b910a2167c2818ce70e9207643c8854706fa210407386cf000a0de436988d5057e000c03b8883110a441c45f897d04664112369c8cd110e25f403b802320890016002800b00ee31bc15f46cf91de228c44488d72aa201da073c6d30e3e3a2c74c80e704b61b3c46591b706f51c7ec3a88cb04b639ec37a80e68da73ad47478e810dea1dcc12d88cd12fd0df636586d306fa210438f8eb51d021dcc8cc82348e3f039c1bd8e8b11e221f43b9437d908222dc36582bf06fa0d2446e89510e3e180c3fd48b78da61b2c46a88d9232e23ac43e95a106f622da1bec003001601dc441888506fa22fc4a995a1116f1dcc8344841916e0d1c46e88df12a226d44208b510c6a1feac3dc10100c2005c1b782ad06da4f2435681912ec2459c34a949930f6213443091332c4612bac3dd11b13ea59bac3cc67f0a7e1b9437f88368b231ab42c885c30b8e342406f8ea8b0ef19e430d84bf026e07fc115987911a55ea625f813703fe0894115864d06de0aa41b688d3095212b4bd498770c3619e4c3cc84f0d8e167ac3bc7f10d5a324c994949900c2597408080af01720c62940c22b0d5a61dc3bd85c30d2e167c342884909f64a04256587784561ab4360868523ae205440784aca3ff1d548ff5875a36e254c1bd86cf0ee5214635684fd0e421a143ae88509a1310ec6845775803e24fe08e80748b0f5dd428791ab127e161ac39c167031549469288f2ca85b0794a1647ab80521eaa945c4a52515549610b952480f3009403c530f8c764c3a965c69125952a5600f8a948373190c0dc584581726112c1dc1a32b155dd63799774ad7b1bd4b5e51db8bca476a268c6fb09a147ee18291fa99030ebc64057038eaa494a8cac3bd2329484637b9210a5272074949400d9046003264bc309192d33d61878cf4acef02fcb3b56bfa3d21b7c91d45558d1e1552b44c81b2d1159563ca9654ace71a7cb814b098d3e2c22ad5c1992b5554361b0950cacaf44acb39563b8c865afa953c635254d4dbe349936eac43003cb1052cb8c6a4b2a052c63d014958c60cd9630ac7358ecb1c54a783d2529a8edc61f23b5194e31a8652a5271fb4b2b44d1806213422c7d2930b1d60960199402a7c320749f057d3836601daba4c0ab2f6144c642797d2a08f41b41419046a10f0bb41798ee289bf1a6c26f4e97a10e5d24898829305223a5aba4d0871d22420c14a908ca10f421cba4827b04fa3aeaba4d0871d4e0a0c860508784f20a0413f8eaca087410cc1d974904f20a0482f5043a0866094142828d210d410e823904305264122c1dc27104ee60ea104c6b10d0a187c104580f8db6603a50ac5ad142961be00880b922993b86126824b0db600441674edd9b8661ba76dcedd1dc20e9c76d58718bfe1a82c37c20b03c60b22b1ec1ab2c7961b6c368fe906463f6ac36c329063a3feac35d2890c564982746c2190ba23a32c34c191003606848935867834619249f158658f721ef4c118a169cbf08f472f494b8fce06644a55863a49a0f242fd586187860f14300585fae862d6abf8c79308fa2102b8cd7f129b549e61c094529e6b05d480446b5898a3cd22c6c58d2e3118162d6868b0c0a182435a895f24f16176149828d1cfd491e23a9246a9ab123ca6a54cf83ca533a7c5c793091e3e2ac2dc49f1bbd414e84b82e920a5616620384bcb0af08440cf92a8b0ab193c64958538fa606225eac643083e2f52a4bc7e5101a18eca4b5741843233ca9b5c7e526d5558e5998db11a893e3625397409eeb08b41064f719eea3dc419a8f8ca0e353bc8074d259a4a558a832d07120ca0ed4838585188fa4e12c1bc6490bf54db631d936ca90f1f94a4358238c9260dabb2c2ab2ec9) (q (ReplayFast.packedGroup 6 0x23a445f83b1001235bc4888dab0e4e2ef4134972306d2318c0078049021a0b4c011828b046623144448d2700ea053c0a185031b4e3a642878da2922323a445f8d2706de1c541468149047123a60048d6f04de0a841518dab0e2a08e61d88c63004608e446389110dde08bc2f0861f0c221cdc3fc85030a2614446db8da71b464fc4a068665007e15a468181d311a60c640d98a52917f131469348bd9b3e12d430e861f1b2e0fdc21283d717e91be63638868876f140c28885131b464fdc6d3417380460ec41428233118a22240048d6f170a05cc6d990f319b505ce025811500e901ce01c85e1117d013e6db801d8ff236aa004c3b1001209cc2f0801d118a222402786fb0dea1be43778da31b5e36dc6d588e12b1a32846318029009a41a403a80730a0606cc3328d02809f00240278173000a349a0b9c273003a2314444893f1b4600c40b98ca1009e31bc631804d117a02bc0048255045e364c15782e911d22d6c693831303fe15c4919404f82e6328402783b7027a349a1dbcd2719b60edc1938d92876f013c0048173194212fc1b682d3061a36bc61e8dab055a3b0a027c01d127e368c0188cdb068236cc027800902e63284462888918c60edc08b81151b4e349c6c984bf109e2d421dbc273076e411403948e998c6368c30d86111b4e14a4287812113c922f6086812f00ea143c6d34173801208bc0618caf05ea05cc6db8d270ff236ac55884c306220524156836e82e708bc004801d118a154c49f8da3006232bc46188a105ea45846cb890b0bc617948db88bd1a060f541ce842308c2119c20284bb1046349c0b98d93001600140658cdb0a8e15441a08daf1b6657b45da48bd845e09cc004801d117a441c65788c305ea45846cb80c3121617848db88e91a4e2a8425984bb1b2600140a48cdb009e0d041b6825b1b660c643898bb58eaa473a550c22f176a208cb808ab091d3178c2f28aa107360c64211870511d2119a8dbc5e10bca00d41e38190a2c3095433e867b0bc2179430e861f06e60f641fc844922c2340c01a818b038a349a8b0c5e502de447455a49b58bc2179401a89b4995f007449f8da3006223144448553001209cc12a8c63009a41a403a8d2718c6143c6d39069018600c411785e105ea32bc0a78005142e336c265974a995f0c446575065906256b274cc6790bc219ac8324a95904a2f6a49fc8c511123a646508a950bc224fc8b08c632b1a148445f8daaa2c300a400482730bc217940269069076e01cc68181b1031541a60879068952b002413980390086318c681804d03660edc54a90698236336c69380051b2524fe74c8ca1005209cc6d3893f0072010c6318d03009a04741db493f9b4e32844638911118a222433c85e10cd624fc6d587190e6e140c832d3e909cd24fe2f0958d2eee318c281804d127d3a664638911118a222413985e1007e3a646d5958d2eee318c2818023009a01dcbe9904583623e964288d029f431fe46db4e998bc200fc38c87370a0622fe3fc93f11b6d007600e82730bc23e92004c27304aa178430e861f07f63a6400488cb117e3e847d2c6fb0dea368c6d788e119420bd486d4fa18012232c45f861d0c3e09541fd8e99003b5d1c00e8023005a318c6818eb5959e349a004c61d0c3e09541fd8e991b3e0f6c13985e10012239c45e8eb50a62096c6d586cb2e8e00c40118da31e1756346314eb584e61784000804d2e8e08e463186fb1d5336acac68da29d330e7c1d197111b2d00266cf83db0c3a187c12a83fb04e619f433d85e30bca0ec4223839d1b2e10941bc837b00125f3261ec4c504aa19f433d85e30bca187430f8c3d000a111c1fd8d9f073a12d41ed8d97084a2fd261ec3b10dea09cc11a88bd220e1da42f1866b19b630f402783411a0614c46d983d507b60f646cf8d972aca4c348998e81909e2182637c0330bca02bcb694c3d805a0ec41398233117a441c33c861b19b6013c1a085311b660f6c6cf884f0f3e301e2d08b518d8e219a567c5e10bca26d60e2818a91a70bdc16e8dae90a317842f288ba909b343c0d98c709083317c0d98d008c67341c0d98c668b7f1844ae043b784ea008c1db81b3180e5d1a221c4cd088616fa2c3c1170a96161a176d76911050b6e16d82fb05ca3c5a16dcf3305c6426a16ac2d505d60bcc16c905685ab0b6c78582d51e450b6e16d82ed1dfd02ee17582f31acd00160ff8137097e02ec25783d5000a02b6169836c800b001405641f5a3965d5c92640058bc207fc25f80bb095e12b409b88d3000a089411586c718de1b04326836d06de07d429c8861102a1e0c95f91330af2556c33296b083eb07fc25f80bb095e04dc112800511a608ac3638c6f279258640c2836d03464df42f084ad0d821934356834b08d6218440a92930ef244cc3dc87cf0dca14fc4a98b510f221f8c5628aed082221045a6863f187902b60ff84bf017604dc002822504561b040568861095a12bc326871f27922054558836f1d0244cc05c80b706162ea40c880e786fa2b12056c1ff097e02ec25784ad026e08ac112864d000a02b440a883115620dbc74080af017202dc428917b089102b60ff813711a6001425f822504561b1c63780bb08d602b43dc80e916322c2c58b868f01ce18cc57a40e79282460c90b93630c1a07d454240bb897e04dc0ff822b0d8e1b04112864d11a6) (ReplayFast.packedGroup 6 0x328400f8d9305de032c0048d511b3612ec5e2823d04922a4414982791b5623b46b740cb801235442f085e50cba17942f1867b0cfa032c2248399088e125400f8d931b3612ec68183b315710bb62f085e50c3e1844bc340cb8bc6179430e861f0736365c0658d9f084a366c1fb83a107ae2f72065c5e30bca0e6c06582ed1b36365c00f80091aa2187430f83a107f21ba46318037053a57d2176cd970012354430e861f007a21446cd83f9074222f414f97628197178c2f2839b1b2e032c2f185e50736365c3b68ca11b36214463180091aa200f400f8d930522232cbb182ec9197007c6c984bb10a200246a888bd053e35bc1ec8bdf118f130c69348bd98c600246a88dab014e2fa4449c5e10c361844296852f0ad64f6a428c01f1b2600246a8803d2eca31bc66d8d9b10a20a74432c3271add21460048d512b5e013a3b6c5e30bca0e6c6cb801f00123544061876d18c600dcafa829d1ade366c1ec83a115691db62f185e50736365c06586e980d200246a8861f0c22366c2348d0303a606cc51244698bc2179432e42ed9b5601a40048d510c3618448e88da30a5a14445ae40cb8742366a00fc0091aa2178c2f280cb18c60bb41848ca108d20a6c1b08363047a35bc6cd801f0736476c6cb88bd07420f6483489fc803f032c63180091aa211a414d8d6f009a0aa46d582ed047a09bc1848ca1003e0c2c6d7867d0cf6178c2f085e5088e1124834839907aa14c446588cf1246222437480751b46140c8d8446988d200246a882ed061636bc3b68db7104a19ac33d8837153911a60048d5105da0c2c6d7876d1b6e20946cd83b50196318c1848ca1003e0b4c33c827f052e35bc6d5921d0e4e1c0c66d8d5b021e02a493f88511b3e12d423448519d86213c865879e8edb366c0658c630012354417683091942007c169861f0c225d5c68181d3076606cc5128997078a09fc14b8d971ade36acac4921d1142336c449810f0ed90bb60658c630012354430f861110ca36c468182ed1b36074c0d9885114410bb60658c63001235444328db11a060084137829b055235bc6cd8dab009a1c641768da30a225f4c441910704b60f541ec91af1b2d0bb602680091aa236c468180210bc246c49928503073e0f14be982ed1b2d21960048d511b6e219445f82a9003a366a45fc0091aa201046db824f1b361c0c00e48659b36032c68180091aa2187c30881d310ca0aa400e48658196318c0d980091aa217848d18da30bd6290c428c27f052e35bc59b8daa819700246a88d9b10ca032c02a80091aa200dc15381330136214491780051b3e366c33e867b0c3a187c22388bf2b5e0f146cb83f707ae109456548bf819601540048d51006e0a9c099809b10a248bc0028d9f1b3612d41858daf0cfa19ec223866b1b6e20dc4128ae715de084c2438a8690a300246a880cb00aa0a9c0998e051a4d032e6cd80091aa20a9c06597571b6e2144439cc65003921460048d51054e032cbab8db71b3600dc33e867b0cf217842f2866b06120c2c06088371b5e006c1da882500b221446b78daf1942366c0048d510cf2187430f866b1b4616042a88beb07860fe46cb83d91811032e66d8d9b0012354401b82a70cfa19e42f085e50c3a187c68188bf05a60c241858ca1018236bc05480270036012402c8d6f118e56bc1e283f91b2e0f640ae8a8d10e60a044488dab019656342a88da2918f36bc33d85e10cd636dc41b8825153a2c3414085eb1d5122fe6cd80091aa2219665b8c650e1a013a428d3db236214842bf476d8152031a18ac14d02820c522a4c6fd0e81008e0118d6e876f1c843b640a78bc20eda039c5eb0aa22f4a004c0091b35008e1948db2801308bc0048d6f0762008c6c984bb05d20a140398727014e230c480854919b60cbc1958db31b3e1db418986ef1a4d1db62f186fd28611bbe2618bc48a931c9c6c984bb0a9247a41ea82a50842318c0d881b31a0621443684239821a044408a81191942318c6d3803300b20a9443240a78046364c14282e9076208cc11a80a70dea36ba039c0231b260ba4117807306262ac20b9c4c31b3d01ce05380731a4d029e2f080310052368c4708ca080e700246b7817318c601640118d93050a0ec41748dab0dde08d446285530bc2179411c803900e6148427688e10036369c2a38ca1014e047c064423982e6318c0118d9305d236ac1178da304721b461888ab0847300cc09e8acf1a0608e4281850d1b4e15c435f42398046364c14283b105d21bbc11a88c5125200246b785e32de648446d98db70e5650ca0b9cdab0046364c14282e9045e178403482b916b605cc188851111c2368a011c8bf122223a46d986790c36008c25a8d271b3e00144278c06804700246b788e91b661cac2f180230eaa1b9437e8705009d008e48880091ade08bc33c861b11a636bc5e283192ac25c8c6d589e5001235bc4748db316e6318c01183b1051608cc463887d0dea08e4368876c93cb186c33c8911045e234c5e283192ac200246b788e91b662dcc631828b2e4636ac01183b10466231c43e8daf0bc218444128db70472566c2a395c71b4614b42888c22927f1d543ce4911801235bc4748db316e6318c14580230e560ec4117867d0cf6178c2f2879f0f3a213c3aa8d9f088e234c25a82331186240445f88bd178a0e7418c83d5084206c40d98fa491d3)))) (q (q (ReplayFast.packedGroup 6 0xc8c68d409b803e0edc00482d901361bdc055867d0cf6112438185e30c3a187c1918ded08521e9c0bc87490dca1c9c1fc8d8d07b22d820bcc323057e0c8446a831d19ee25a46c6871323d1026e1db82910646321a011c7b90bd6184430f816f03a617841e7831f152e28bc01180798646381a011c5e10522213413c840918be0f94569401f801202ac1cf803718ca0aac169801f06160edc0118079013615342f5802b001202ac2f08239125648442818463018e224444f8179064606c4718932f1a8d118e1aa8a968473225c4528eb302f20c8c6a38cf702e706c4374409b805602ac04d4079805601e404dd7b123bd01e62a6962f1b91008e00f83b718ca0c2c16982ab0dee002405580230a9a01e46ea8d071b921d3c1e185251b76152421487a70e2625b415f407980120c8c1db82ab2c5e38c2011c01f076e319418582d3055600dc01584c9001202ac061839f0cf219ac03c83c3004615ec29285490e4e026c44888eb01960c8c7038ded1b1a10a48fe40cb9baa0cd46b9409b81920434051809f038a01546958111199d01e668d83231a0d008e00f83b718ca0c2c004867d0cf60f0c2248c17085236ec1918dec803f319416982ab006e030c00483170046007c2a882d30dee00acba4804f899a140c3a2401f818619ac26486790b02002433e867b0bc2187430f8d171c060f0c224801f1bd60fe46c5842907b22fec5fc84cb0a9a2fdc2928e2e804719ac06184c90cf216042f0861102de17ac0118afb0a9a38bc0a6852501461afca0240238bd600ac2a8974912cd007e15587a8803b154403c4009803e364c0048d510cfa19ec2f085e50c3e19ac30880cb009e00f404d83c9078636dc2248d9b09760074187823d1b5e20dc41281730472008c26181d50315008e02780091aa2026c01e8eb4803b00246a880cb0136366c1e48db7003a00246a8865d08c6007c6c9829f076e008a32ec0091aa2032c04d83c91b6e007c6c9867b0cd636bc41b82f11529118e0048d510196026c1e488be814f0f645dd409b803e364c45e809b08c600246a880cb0cba08f45e284571a0619f433d861f0c22366c0538dab18ca318c0e981b310ca1bc452f40a7809e007c6c984630012354432e86ef014d1bc622483c51b6d029e3998d9b1a0600246a8861f0c22318c0e988930366029c530465d8136208c23180091aa2013c065801f1b26178c2f08cf51b5e0bc44128bc51b6e09243eb409b88c6013c065801f1b2600246a8867b0cd6026c6d782f11b3612ec5e2823d049208e441b83c510a219746d582931715197670487271ab508e600f8d930bca2e341498279052236ac6b78c6300b231bc96f8cdb0472283204dc04f0012354467a84630196007c6c9861d0c3e366c25d809b078a365c32e829d1ade0fe41ec883118091976681809b08c6007c6c98d9b0976187c3088c6303a606cc4188a668137007c6c98d9b0976013c2f088e11b4600246a88cf508c6340c30f86111b6e026c2f58a6310e6074a231cd030012354402780cb0bc2187c30884b31b3619741e28db710ea026c2318da30bd61bc467a887303a629c2439c04f003e364c00486ef1aa11bc668180091aa2032c32e83c51b6e12cc6cd88750136118c6d185eb009e19ec2f0861f0cd6184441b8a7303a648bc109821d18de2d3c50b80eb19b5118e0048d5101960f146db804f073e007c6c985e30bc217949ed88e10a8e36bc17886f10eea25fc4c088ff1216118c211839d07aa108414982911e1636aa04dcdb71b3617840d98c630136368cac6801c8137349c02781b318c604f40d88db70012354401e80cb003e364c33d85e10cd617ac4398daf106e0bc45ed823d01362e8c02c82791add21ce0048d51009e06cc631830f10e521d66db8d9b009e00246a888251b5e33d443281b318c60aac00e4865809e00246a888251b5e17844708da30bd600bc41180cb073e05e4452892b23be151caec46ef98de0a744328cda8cbb032c2f185e10cba208ca29465d9a4e032c1e7867b0cfa11240048d510cba08f446381730cf619f42248d971b36007c6c9861d0c3e367c1fb83d7084a20c45dd82f11b5d19760048d511a06032c1e7870d1b2e366c259804f007a0e7c12782d30986367c1eb842510ea21c20b9cd971b36187430f8d9f07ee0f5c2128bfe809f232c377801f1b26366c027817304f21ea46b741738dde1784027958d1b46366c46580cb0012354430e861f0cba340c54b85eb1b6e0f140b98d968cbb00246a886ef006e3ad20b9d8311ade0fe4605404f803e364c6cd8dab0526232c32e80cb0012354433e867b1a4e013c1e28d9708922a3c2128172809f013c6cd48cb8dde007c6c98ca105de032c0048d51047a0a741558d9b1b56232c1e28fa0919735bc6cd861d0c3e365c1fc83d915451bbe32e84b3003e364c65082ef019600246a8867d0cf6187c3088c630236232c11e824312020f0c6cb844911a64f8c0ea89f30dde10946cf48d38bc217940c548cb9942318c00f8d9305de032c0048d5111960c5c6cd8901079236dc00e80091aa20924469490198c6007c6c98d9b0522328417780cb0012354430f86111a06074c474c1b3132d234e00f8d93245623b401148cb803e364c5ad82911b3522f625d8d9a90a3366c6cb801f1b26187430f8d6f07f21db613c83d916c51ba609895da8cbb) (q (ReplayFast.packedGroup 6 0xd7c138839f0bc617842308909232e436c6ae84330fae0f42138c27108c51afe2728239018e007c004918705a6478c211834b01860c6c1db84ed06be0e7c426827104661afc47e484d9d02357235fc2330d7e151caf646bf918a154c1ab80cc89cb007c004834b230e08e4061831b076e02e43b085e30c36184437286bf0f021c1c8ae83d10b2a46a48fb8e0f1c2254fc706435f873e0d7c6a682331186242c2308467096612dc41184e489db1cac35f83d289cb3a046be435f84de43cc276402386be008c11c834b0186213418d84e4909b0edc1e986bf0e5613b66a682891b0d008e1778239018e008c1cf8ce51d6622448cb90db1ab10d7e011832719c908e601182391bea007c00482ef15621d842f182490dca1cac1928d788473007c004876106be008c6ff85e3047208f412486e50e5635e413e8a9a84731d842f191872a8a33942198327079e35e4386823880470bbc011435f8bc61c8438186e48047008c00f80090ec2178c1af872b0dca0914124870d10f24a14aa2435f8046007c00487610bc60d7c372824504921c0c3d58b5a86bf008c00f8009073e179439087ab09da108c4268d0110a212ec013890d1216154c4728eb319ae02e48c38247003601541af811b18bd213627687210f561c4c011801f001221348c38b5b09762f148708aa3064a0c9c1ec8ce90866338a426c7ab003e00241cf85e5047a091c160801b009221d402a86110c3e074c30e8a21064a213421983f9151a0f6468581b318d521d62118851121224344668553064a096c0bc83d50866225a276c7210f56008c00f80090c3a187c8f1887508d6551411e888f09760c9c67884ed078a0fe444bca8d07b20c9c671488f8f56340466b84bb004e3acc4478b2490eb007c00491e30e42008c43a823d2a8921d63d58875064a0c9c67448758bc6179430e861f07f60e746bb8d7d07ae10945b047ab84f20a4c6c341799a1e27846744023803e00243b0834b0186139416983d3063605e435f872b0562410c3d583cb003e00241cf8423070210cc43a80231a9a35741ed8a8c90eb230c4858851897611823d5c34b003e00243b083d302f21394061831b0d7e1cac82182b105a6031c1cf85e50c3a187c8f1911d07f61eac01188c50aa63acc25d8a910986333a420cd170aa234423d5ccd3064e3532272c01f00121d841a583cb07a655141c08c7702f20bbc37841798bc6511200fc7ab02f2007c39582bb0696030c2f1885109c9007e061801f02f20aec1a587ab09ca08f418b83b7108221ce1498a9a9083361c13c8a9a8f57030c16c82bb06961b42378c2b120862d6a377c7550e0a20c43c344ed85262a443fc8e1d0986352a00fc01f02f20aec1a580c30bc613941888249062e1d54372831f0e5637d46bc913106663392272c2d91561031e014802719fd007e0bc80c30cf2178c335801f018e1d54272857b0e0e210437244e582f2007c06383b71a260b6415d80c30bc2186c30886ef0a9a344427684e5007214ba377cd13076e34541a585e10c3618445eb8311047a4f6c6868d110a4e0a4c2868b8e818f344c061866b05b20aec1a58679062e225c68b401f85b2030c33582bb069621cc18b86790afe2aac378839f0bc21bbc06383c527b6153c7158e35003e38822a7c54d11dd031e01382d9015617843d5811f0a9a153c0638d671c4a38dc448958d232e320c14382328f5717847158e2f1ac21eac2a8811b1c42563463c46ef863e0b64061866b05760d2c43983170cf215fc55586f110ea1bbc701854f1bf51bbe39986f102f21e4416c834b05260f4c5ad82b1057201645e086ef0a9e383a43ac73315561784556861b0c220f149ed852706a62aa43fc84cb1c5121ce0bc82d901862ac41db875505760d2c2f18311047a0924372872b10e60c746c34873953609f41498d788de305e443982d905760d2c06185e310ea22943aa8ab10622092437848a59bca030c33c866b1bd60c5c44bc57f182521d64398179063e3784190913119c51bc6372872b063a35da1a9ce0b0bd637e20bcc17906461bc20bcc179097601e20bcc87302f20c7c1a9842310e90d4e01382d901560aec1cf867d0cf611841a98909120a2434224838106460c848cb91c90aa633dc15f80c719761b3408d823b190e0a746b548758bc617941918ded2b9e3862439c2bb0cfa19ec1b9842908920d4c0bc84290cfa030c33d82bb06e611241a983cf05b20d2c43988418e562102439c6bf10cb0c5c5584851849250c418b435385b202ac15d834b01860e7c5528311047a2a3c1aa8353018e31f42304841863a3402378c31d1b191bbe70c8e150e561afe2f194328cbb0a745de4549913e5622231c27d1ac508e639586e480e70c84666402380520a14119401f803e13240618703001219e42f0866b06960b640118581047201cc641855108c6093c5e980410bd6315a231c0c3062d01ce061800905b20d2c18b80c30cd6132433c85810bc2093c5ad8041052234340398e028473008c004829f047a0b643dc867b0cd60c746c588371529029e18e8c5e8047002416c801f0bc2187c30883b700460a7c11e809b014e05bc2f581d314a20c7442040a780120b64191823d053e002433e867b0c3a187c68d8d8d24d20f0c2248ded0852029a04dce07066a35e2011c3b7001201e400f8009076e008c04d83c302f3) (ReplayFast.packedGroup 6 0x3fc25b6c33d1ebd2d8e80c902b0ff240c25aec1e5088d2d469018b2896872d3c5a88b432ef2004cac94b51969e5e5c98686dd2c660efa567cb4f159e0efc4c28b3a959f2b3c5a7cb5107422d3c1d883b51f925d5c80b4b51a01a4a5c1d583ad1f2a5d5c8124b4fa01a0ecc7c94b43aef256bc59d49ff8dc227fa59ec4412986111a59dcb3b1f960ef47ca4b3b87620ecc7c743bf96760efc1da8fca967740941d88fd88f8f1a7c3e34b3786c22a6a598c6810ce20c24b6e4b25964e124c5d54afb8d02079c4fa858095df18eca004ad384ce09a43f893ac87473f4480e83a320212b3e5679779234a004c4724acf80824634128c6dd04a12ab680c83a1201d2aae83894ef084e3fb2554d01907623f32551c0eb03be07cc91c8ba49543534c0d5820d2c7a60ac8f44a97952e12242408b6e952f2d842478b7e952b0c6c18887050eb6613a538c21d01120732531c1a1221d29863c1869f2d650a1e143828b0522417a143d0c1050e41b2529c3c1280129465948a8f15325be456b4a438d36502a517c64f26711a4e3498d52942f19f44599109016e05424fec00f06ce090ca3549f38d0219c406b85c501f615ec01c815293cb0d9ca3546578cae20ea4f0d5430399265e0e981cd033e08aa4c0c22319e50b7e16a906121360b7c799497d86ae11d496e41b9a4d656ac0b781b88ee71bcc46989250ee525b60c698730799259e1669441059607a4342491196762444240848d168524469b48b3c921b4424553490b8596529c16649018d3a590247fcd45233e0b12477c4a5285923961e295ae91a71bcc01584cc919b02e408248cb919645e452048cba2f22ff2463c709061632dc2b4830b2362468c154852e918b1b645cc48c38d3e15fa45fc1751dee3fe416f8fd4917b1a6c95f416d976644ec0b648a58faa496a197c323065e3fc4ba28f60913f0df48c686ce912f1914a7f4891a806003ca72488f801e4eba443c0eb17a921ee06c857e90034b545f3880090eb097c1fd485180224e22426d4d72c3d210673883fc82f3206c0bc8ae48e9718ec3df96df280105e60bc870188aa2b1237dc8872d89166e22a8ae48aa7105c0b887c31f7d153e38086ff2499139610e9472896f203c43444618c8a166a1afd1d124990caeb72878a82f3203c58b4173804221ea0aec5e52f7103262e1853927424cd2063c3b50766262205dc54f12fa38ba025cb311b1e2f0a011c1ff027208aa00fc1730046007c00485e30c3618741af875b09ca012c05d92090e6261241e940bb8bc6178483283d080970d7c1cf804b02e6031c05d80c9046623142a988c31216008c00f80090cf6187442a815d02f245c42118467284a11820aec35f073e012c0b980c70176032411988c31216008c00f800906560cb467b84b702b90a262f185e105111afe1e98831168113b62f185e10fad13961af86fd0bc61784144817307a50d7e05d834b02e60d7a0aec461084645c2064c04b153605cc0118d6b02ba007c004834b07960ac490480c882bb0d2c0b980bb02ba0d7e061823986362ac20aec173004635ac00f800902ba1c9c1948d4c81770bac0b9801f001202ec16980231ad65cbc11c4353865237b2144c8310fad08ee11d8e3684e3345c72085eb1c4908ee72087f91c0505ce02582ef28862a6a027c3d915ad012e025827900460ca4703404b85de013c02580c30cf21784335823b02e64f6c8d884630afe361c290829518bd05ce025823b1b16013c68080270046363413780c3073e19e43358d810b021bcc2a8827112fe260c8d5889f0aa6477c6c883c51d6603345558d7719ae046c123958918be05cc691423b809e012c680826f003e00242f08305234636048fd883116da3642027c04b04de17846a682eb05120a1c6c38c5f2b1a3604027854d2c5e360a027c39f1a9a340401386fb04762314494804e84e31d2c2a8876e84730cbc669415d8bc608e2064c32d1ab9012e02580c90e4e05746b182931ab1057614282891bfd0326025826f0046007c0048bbd02ba032490483ca82bb05741968d6a82bb0a1c1968c86819335741438c708097007c0048271019209bc011804b2e9a057464391e9065e314a0aec5e5006e2c8a054c8251c7d012e192826f05220a5405482ef004e0f146ee8dff02ba5dec0258ce481530d4c705404b8152012c8b28eb286a719ac33d8837018619e42f0835f08c616046fc8e0306a620942a88c4288c719e42f0866b27b646c428f857e86bf38dc4128b16864b178c3ad87090dc909c6393827105220a546ff42718e4e09c463f829318d909c600f8009006e179402c801b01721c9c1388cf105263392138c727004609c41978e3a84e3008c149832f1c0d0326011801f00120e7c2f28d1b01920c943938d15052a315c01b8059003602e41384325873e007c00480c90046346c137865d18ae0a5468a977b04e30cbc66640c984de178c2f080c719fe0bac14482871a2a315cbbd87272b1a333468880a902221bec11d88c50aa6032442082398eb64bc2011c01f001208e4011918723c60d2c061831b09da0edc21182d3018e0d7c1928239003e00241a591870186478c18d83b7018e0b4c21184ed06be09c41cf84631046119c484919721b63574219883107a1118e23184b30d7d118e27286d90472007c004834b230e030c8f1831b076e031c169842309da))) (q (q (ReplayFast.packedGroup 6 0xd9cae54bb9862a1f54b0a96069673088cb5c86450d2a2604175831506ce1e3c42e8d452c0e050454a878b2e862ac2426c85b0c8a1784355879f1eb60fbe1f783f123f10c568e5986285d7088cb5c869506ce20fc3c785cb1302217432285e10d563564550961905d62ce2023d407008d0bae11196b91302191434a883b06ce21746ac8aa12c32349c41f878f0b9617843558141109a2144b9282eb1aa20c54b3b91ed05a10bae34a885d1a4e0bac5dc484d84461e3cb5c89810c8a1a541b3885d1ab22a84b0c883f0b961784355884c96730ae4426d1cb1a9a213241fc2232d7219144c096e70f1e216c42e8d751076172c2d48bf317da2fc459c8be909e2202441f483b90b620ec58c4aa1aa324f02523d203154120ee111878f0b962c1411196b9107613c457a483b84465ae432289810f1e172c69a883b148e14d43f288090b524f0a523cc35187e18fc5238417080229acb968ad6948f1efc70d483b84461e3c2e58b0504465ae457a8d3504465ae4322878f0b96291c3df88090c7e1e4c41d4a47901216a420b8415173a291c5c98d7509e220fc5944d598d2a1914a08854f11fd20fe24980f1107d354eb3b86849aa30d9c111885d1302354434a96b91a4e1e3c2e585e10d560c4cb3b8d09098d35463c785cb0d2a1914b5c85e10d56472ca8c884d166635366a286e30f5e011a0fad51903ea56bc71e4d3590ba2c5a693c6452bbe4a3c47f496f8d2e4afa2ccc0610c361a142cc97b489a325bc2684d1ba95a0c445ad4d1588b65a8a5f1cbe3158d344e4ab8c7f16b5343e2db95869a1703e429c8cda9a071f9c66a4cff99fe0ba4ab84cffa0c60bbc7864cf78bc253ac8f24ca1a0a60b746504cf38f5a1fd2674c21d27c9339665d8b6902a1336e007801501c925de026871912ed335e30a86170e61334e76c8e4f03663ca2657cbb30891329e40a844899473cb417190949943414c16b905c990f321c16e82e91fd5321e7e382d71f8931fe63f8c8705ae0bc482b4c87a0c20b948264c7f85d20bdc9824c7d98fa3ca41788f4298fb0bec17790c2983f0e1c9004aaf95c6114c5574bd9902a5cea5e8c0b3059d2f2e40a83890f965dac3db4bc997924244174904e97930b7416b905896ab2f245ec8bd10b6e2f2a5a2cb45183e12245aa4c79a9520bbc16b8f2498e331e46388fb298f3582c638c3b307423ec2631cc63194e0b8c6ca4c6385ae0bbc65142db85b60b5c17882ef1e45314e00c801301c90e462f097e083931fb400d83910f6d07060e497610381310e00b800f032130f60ba9020968b307c5a24c238c92301a60bcaa91165304e0ba8ff885d7304c8438fd505d63bda609cfc727063ba2604c2bd18110b7e01998252ee10b5616a82de98170b246e180bd040d30262448ff0980f1a7499294cb30992ff634e8600874f0b647d88fb7074e3eca5fdc1a303a6185c1fb4bf797ee3eac85483af213d2fde5fb8faf074a42825fbc3bb074e3ea247cc2cb05921b6c47c4beba99649325f3c16b03d50be63aa913c85c30d0c7c042df85be0b8417c97ac85c33c041708f1697bf004c0b5922496c739c4a4c9042955b006400980dc89b71a7426d4aa9802254da527d345059d293638694389347187c30e83f690df00dc12543238696048408a8ed2845f1b649af404790a25c94a5d40298932011c1378029205a2f7c42c8323093208bc7e6804717be21bc80c84c706c20a6c1538db11fc239b47cb81cd0366293497983c5149e0f64807486f893208bc7e68859073e56fc5564323a06220945ed8235966e131a117c499005240b437a804704de2f7c2598423046a08bc55440478932131c24c80471f9a2f7c80c8323166e2d6a191c28d04e60a2c8158fe10f5239b2023c499005240b45ef88590966108c023901906460bf41848ff116ae3bbc05590311ed220941da886e8647011c24c8029205a2f7c42c8bdb06d62094818954b1b621c345ab83c5049e1b9c4d192b32056575426d8bce808f12642634029893200a40238fcd0616131a023c0290932011c8158323098d1b9e24c873f22b21fbc9ff4323966e398c80c82731fc1011e24c80292032131c1468b3680532f7c24c8d3510b2206c3578bdb0f16151c1918fcd16c61d6c6b289670f0e494c9ba8eef0ada15cc373902b206200a43df9029204e011c28694d096c7126442c8ff117ce5c0c377849916c52f9e24c881b2d1a40bc19a833b1fc256147b043238932216440d870923f61e1c7f887552d1a40bc19a83231fc2400414d965a97bf216424c8bdf205a2f9c8fd8be709322f7c81682d31a6a3fc45f582e31ddd2fae24c881b0d5e00f467a93ef29fa504a5f3c4991f9a2f9c16e8ff097cf12647e68bdf205a359417a8eee97bf12645ef82f71f992f7e24c817505a60bec777803d01660b3436d824f27de518a5e0c727177a2f025eec49d30752a8e2438aa297af2f5cc178fde97af2f5c80f82731fa52f5e13b82811f952f56035840930592f4e0e8819d22392d465d78b51091e2b5a5e2cef9067e3b9247ec3db15ad08d647e82349787482c0d1983296a32ebcbe8849316a12f060d191430e892b4e56983f2977748dcb46838115a71cac5694bb58fe206ac5cc83fa974719ec7134b99afe643cc1064b8f830a07325c5c055020e04140f18ddf2ed92e167388bbc94a329445d64b7f866a) (ReplayFast.packedGroup 6 0x1a542f086ab09a61c742e692fb22124852740c54502a939ce0be939292df174434a85e10a7225bc02881e70a8a5b6c5d94b8786e62e1a729c6ad0fe64fd22c6c5b50f26163271dc4df176538d63e7913293f30d8c4fc4e31835a09741fc41d7a2a2075c3724e2fa55644823aece530eb91676030859d119938ae8a893728d7316b435c94c69c43178494791d692bf388400d46b992be1ae2710c17d247d3876992914689b313642ff4e19a3aa1e1a60dcc1b0d9136ae0cf8dab033e386270dc09327ad38666c6823d283e4f5c07f87830106539446683189b47368c1e64e15870249041f995eb13460b0c73886e49c2360a4b454e0f81265a2a706c7931f05381e020831a9bdb36fcb0d90829bc3022ca354ddf806a51aa6d9c1811b6536de0d0807d03a936ce12383d29b5f1a7c92b4dab81065e8400d44d5947210bc2bf84d5273936a6bc2801a81931a5c0644da7847a2e1c6d1d2e707951f862e187e09b3f18b473897889b371a5c18c85810afe17348d84d978ba25b0a69ac1ad22762ecc87144e18d3e446427085789733068c2538c61042234d45cc4b518c9a087c5a84a398f0228e26cac2152641364e3e58da89b1f08449f24d8d83025f726bec1ab1b3935be07d94f324bd35ae1518c618fe2129c6304d618fe2129c25b4d5d9aba498225bc4b710a93576252862b271935666918d2b064e333a2afc55f0ade1a124bece872e852466370897c91bf508c0834347868e237c48c4d51a3325af2640c16f2d8d306e3388206982b05342174b4b982a306a4bec6e30f3923c607d8b4a87c703ec8bb40ffa83a03fc00d41bb86ae190c20e847503321f9c0dd84bd12fa2d34489891711e6254493583e3267e523ca2882590dd623c46404d4d8a2637a2478d48511e134d6108912b0c2a4f9404981a3236a598c0bd93232a9a006c1f28d2781ee019a68dd67f0571344e2529718986b0864944861924e51d9e26b8bb28a7f14fc3b34bf1892a0e0493c8bed8fda0fda5f4c64f012a5a1a025c73300952f0e11e95ff1773547c1894baf88164bf25cec1a103a92e56b5a815694e306045384b6f8dba1cf25afd71d2e6d2d4611e9656965b003cbf14a95a962175a525c67f0d021112517c03b2905285ea2894571325210e3dc83d28b1f210c3c980ef0b1d260624a8bc2909b126c263483f8422480a41dc08d055d1e661d983c1286d1b4e06d95288d271acc42f454581a24c0a28cc1990fce1034a17432f8ad60c6a18ac3df06e623ba175c47507bd09de30f938c83eb065ca25404b812a28ba023c2232d72191434a89810096011c18a81f4808f088cb5c804b0e8a216c3c785cb13022174023814d028e0d943c58277050a0bac5d68b95175e2e745c98b5110124daa142c28505ee0bec78442eb8e8a0bac17b8fcb052e3992175cebd052e0a3474542859e9e0bd483c42778e8a2d6c5e78e73203e0a2c7e940cf84ee3a42023c2232d721a54025898110ba1914023915529d60544067828505ab0c6c1758310850b1d143c596bf05aa2d6c5e782871d5a3aec1428e88819f1a54322804722aa088ca7596b900961d144c0885d12ae346c067831b05d74a3caf840cf8f16617a023c2232d722604b0c82eb00961d1441f885b10ba1e3c02380cf028255ac050805900b6459c67995ed06365d0c37840cf808e088cb5c89812c320bac34a804b1076216c42e86450bc21aac06787d5065e131cb0d85450f16475c54a80b11166080c28c45458d56178411196b90c8a012c4c080472c361d142a286f11a264cecba1454584462604175878f0096011c32285e10d562a54097961b0a33088c3c785cb10b61e7c7ad432f84465ae44c086950f1e172c41f804b05d6011c197961902de1ee43a2885b10ba19142f086ab098e586c235849712ae09ac18987690a322e543498bac8a33292c5b78b2d2bae4faa197c74510ba1a5432285e10d561e2c263961b1a2609aeb3b8d08819f1d1432285e10d56503cb0e826b065d011e11196b913025864175883f0d2a1e3c2e5885d0bc21aac59c8519019e578c02340cf84462ce428c85452d722604b0c82eb00961d143c785cb10ba19142f086ab02fe0f1c263849507de1e6454a812f019e4b7c89d86d300cd1e663c586f11a26165e90d97428a8b088cb5c89812c320bac0258745107e21743c786450bc21aac0a080a1002a01648a787ed0fb20f1c1f99043152a346c24a82c88a33088c3c785cb10b61b6436d879905d61f54b5c89812c32012c41f88510312005ca5a82691eb50bae34a822310b61e3c2e5898110ba1914b5c85e10d560b1492688ff00861b6c1758519109a5efcb128b39142e1a142a291090b2d2ce624d9322909b191417582230f1e172c42d89812d7223fc36c86dd00961d1442e85e10d561fd4135895715ae2e545d78bad173a50ac5c9451985d6191434a898104465ae447f86d9249a0b14021804b0e8a20fc41d8189002e09a4197c95716bd0bae111878f0b96216c34a89812d7223fc36c86db0c8a1b7492682c50086012c41f885d0d5655ac050851922ce005400b87f50a8a3aaca7f85e12f7e5894aaa404b8d2a088c42d878f0b96260432296b906ce0bac18a8b3917720b1447f80430db21b6c2a787990572050409a8be92f7e4a3c6758eab0f1e16a442d885d0f160b2c16a884d009643bc197900097d3)) (q (ReplayFast.packedGroup 6 0x4a3c107499d9f6a43342f590d891a303c4536429988164c1c39a806f133a234414c540b89024062a00c1ed2fd93efe3dc87bd1f7e2c2a9fbcc1911814fd607d83e30c52083226cc64709b14fce5198c6915c94efe1ad89d0811f068c0c0808f03a54e2622881baa413008490451d7836201ac8eb49379012203457347f7ac0e4e2232dc1c52f0516ce208969282131aa40cd87e702124f4a28bc507288d03b627885b30d4a190c0cb80ed277e145c49b87f70cb5163e3f2858e96472c8c08153efa2aa53c4785c09d00b7015c02d91668caf190c3f28f0b0f86195a9f5d24515ad1456278863f0a294f964118860a7b31efc86253b9959228dc0c6855294cb4ee453253d78c9a4ff29e2c7db26d54f0e48f880b15d14f062a2842ea773103456b53af8c9a4f5a9d6c99b14f5434658c8ecb950a2b949668a3282373d34765811b21a14e9e36d94eca2c317848b053a1958e154c51a539d891612445655065a30e536a5b2cb6520c94e4e157825f1d514e266a282b9055e147c393917ca7071744bad537388b62b12995c7e726554dae0c68ac51466154c5854ec9958a2bfc5198ec916154da63dc87bd058a2c2a831ca1f176228a2304c4ef0c12418c297501f89de192c2944e45892256da4b1c119023e391208ec11d1da1232e4b188ca90d739ac435901e86031d6c1808c7b18b61e1c9afc69f26094d3e18291a2861b15c4186534d8dfa4f3439096e3127d23263aa88c8a68b284c50c533b8eb60c143849124a67307ec1144c298b5e16ec61445abab2230e462285ab188d4cd655681eaa65f0ac415787212cbd06960d296eaa60b1d6c98291f2a6430054a33531d8eb6449298ac49505954c1640a8966a6070c3c05793a6a5fb446407147ad8f5a535a3bac00f2a1d1dc616982cc8d9b1dc43668774a5f704f4a6452f189a645f2973c0b30606518a8a4c05722914b7601b95aea5570b4c06e52a38ce24d3a455c037115614942ec809f23da569a93cd4410f3e39848c39278a247093412586db22454a5e33793b8a51f19c49f95283833e083a940c22d041549fe2ec95a70bb549e639485a0872f559c1cb52738286607a934c4bf303d0bce05582f2a4b7099c13286d9001e093a92bc6172fad2ede1328267002a2eda38dc6f50e3608de1ec8236a47f2a7412b8ad8a47b154417941c38396070c3165239ad9e2bb28dbd67704d646da919c2d3059546fe35897eea2cb459415c443b8f5e10ec7ce4d49806e3522081d13b07f10176081805d237d48ae2ec857880bb0174081522586aa2742904c1b32b1147fe8ed89d0a3fb1d5418091f312ce205440d879b0f0d47de17e8761224922563b082ff85fe2252000c001099947b602a91ec91571494455430d828e0c3407151f58a3e472a50ac05f1199284650888d98b762362509ca15142546b6384830b196d0bce01597b10999033601582f30aa2234c8d680cca3db04d404f48ab8e420aac4554a119422284a8f5c7072789477e0628afea3b70d5c57651d7937e528c510406d93a22bd40368a32a39f0f6c2984b49903659ea566c7130dea08da1b8c2d306e128265048add09022b32578caf108de11f45744a0988de11d456549dd93ba03ac0788a0893bb27740778b48a38b03ac07889cc96072c0c2658af8a3871d6c90791b791020b42578cadd09122bc23b5cab115fe1dac58b41db83be076a8d4d20f23d93bc676a8ef10bd63bea8cfcd450ad21e3a8cccda52f4656528cbc6dd0dc61e1a7cec76310413e667ca8f9d0ff23e628bbc64d22ed45e660787bd182145de0cf931ca2e30624b9295fca2cb00cc9e55161a51e38628acc86f049601040e6514789365fa289ecb751b3d438e16990e2a2631924b0b512b84620d647e3510f8c924c94a65906a94eb171429c96ed257d29ae53a876b14d543be0b3952ea1c75d0ca56928f2389436e0689127033a06842a250a9aece0832850cd09062d13762f084dc9d233a440be94f0a13f068c110864d092a0fdcb9e83f2a137125426350878a725f1a7d2d1511f493786007823f1bc141c624b97eaa0d31fb41c791ea90eb1fcc43a42eb95ae1f9c0cc82eaa0cb44ecabe50638e664cfa830c1b912b9415e3f3840710053a0629c85c501f23a02829c3811b4d4136120831a9c23192470892b6a08b22cc34250318836200a1c1c17b07064d4280bc1e3041d403e39a8c38a01b552c12586491c393f66071869b2a693f26a10831a9f7f1a6c95c4fb78a9e1cfa7d4c0111f513ece92e91ca9f631e6c0644faf8996155252cc40714b13eae3f3840716993ea629e93e89f4b52042234fa18a72394c9d44e1b892250f211bc275046d34561088e1a97c734545f14bb5894e2ed22c3c0250b0d3e5e3f898269f27127476348d38aa2234a7c7c12930490a26382828889db1bfc2764f83878a56fa7b4c03f26993d0e321923c9e4b128cbbf4f238c4a516278bc6ad2bf135d61088d749297190c4a54f0d8b925f52785c1712f81145e2d985169e03088c9ec4ebb8d562584b5d91f89cb33964bd98115307d2eee34a864506360c4c0598932912f067c95a484189462eea26ed1091265075e40e96d6834f1a5432286ab0bc2540444b93e109ba079c0d381d70fe6210275ac1bb15ad38be95f8e2e9d6705bcb0c4eab8faa1372320c7930c825fc2754c54f0e793a660c384de9d23) (ReplayFast.packedGroup 6 0x3e2c2058adaabb3206c5d98446abaf126440d9536a253202489452b18fca1ef49589364ab9f580c1e655c781d65d62889cae514662b5c1ba8b1897df2fbcae391132b9d571eae38acaaaa7216caa98b18968f2c645a38a84ab9f115456c55c78e962b9aae0c8591631444e8898a84ab7f274c22a89c6ab6f26ec96689bcab6716d458255b1848e004432286951d3224ca7bdc26f1ef551a64e88a3315ae51a454255ad93a228cc4438a84ab5720f44ea5469833651a291fc83d247d569e245848514f95546573883d15d150c6b62895d286228ca8eeca29138e2b9c565981924da5b12864cb1b15b22b1c1ba8a34a10b275424495509ef70d5412b908523ba21e465d909321920cec7bd555193a62754aa889c2ab4312042478ae8ab3716ec57f4591a4261642ac8c5a10b4613ec730558f902a1f1c34e906b0bfa44cc8ce8fc980863f2258ecb1d15313e2e5448adb25aa23cc4ca8f8aa89b2a7c4df8a77289a2a727c5d4bf28d90cbe2b4832e939b26f44e289d5139a47147c5556b93a655ac4e25571965a453aaa9ca33162e554c56b556baaa6287259ec1e91679354e35590751aa52cf600c8b3caaaf1b741cc45f18c6e17c2aaac3551431276e24989da90531f9440487bd105251b2aa9c993091e49bc4d99364aaa318ec9995543953e288453b8b4715192c7654f8b1d151954fe4d99658aa5300d48b842518c9254a41285537802a0044ad95535aa6a2a620f7cb05150a07bc4e85535951654ce546874b15394a8656a92d51505294e51b8a271c8a28d249dc7e71276123495040a595ae18ec2469697014a267c5295501944e1d2c51a54ffa4c636e421e9654a403540490094fe926724cc16a5529a3a25d5cad785fb0026564c959551f81be2ee4383914e84a319248e8906b0bfe4acc0c182512205543e0d186af0fe2367c5ee5407af76388269ac241047e3e0c3d694071a6a0fdaa85c0d9060653f471e53d1871e4f42a79cf830f625842a77d4fd0c014ae618b831b05820b0c11f86e51fbf44ec43a4fb385fa2d5a452c1850c920e04a38968b079622943e68c328dcf241c0c2864925720f4c1e7866f048e3ecc531979283af0f4c0eb83ce8b071d1437386d90b052db65b68fdea9db102c56b54e3891a2b5a2c1c6e70b061362457c63d032e22bca7154d1a88246142d3514f86220c6c16187849f670f0c7d985fe8fab0b1c22341d787865fd20bfd24105860b041c081d71c2a0f2c1e6818702fe1f548e04e15a4820b0462e8247049244ec70a4dfd8af235942bd4d99830a1924b4581a30bc21abc3f8849d17ba453c5f68e7104d219746cc83d30faa534240bc6db0dbe205a2e4c5c909ea37f45b254df8e962b5aa68c6af093a1fc46498bdd2d16453c39796c90a01532e42f86af03462f743f8972d1b3d531e2628f2ea93f57543eb917b293d2b4634f8ad0a9874cec32e913307925a2aa5dc381092a48dc92097bd1b45346e121808d1a3650baa5ac38121c2368aa54c037006a0f4a5f4d13917d1528e10e898097031acc5c052ddaeae4b740e6548f8c9225546c69540a90b206c0f286b107221a742f085992f9e18b43b287ef0fd638d2a40c3c714c550be0c0942e8b1b03bc2c6528fa51e0732a39d1b10cca0f32a33d4ad2aa60b6a103c363047a081aa2cc4a70fe20e0cad853f5a38e4fd2615c5b518552ee65dc831aa19b084c866545386aa102cb028ffea56b4ad40e6928f002e447461986dd073a514a92ad86d24a9515e007801717bd4a3e0e8864f013e004c01b911c840f51acb2282b92c0e0abc13082072cba4c42898d75723a20104a9947b39ada33cc3fa87b3079935b6370822f2acd2986109819f09363684a69963d305644c2150c213033e126c75c820d246a21340c0868103a247bc0e686150c9e0feca6f805516e60a84a06809f06d6563c01c8a6096df084c24d94d31b42067cc2b928f1ada2ce4523982b03aa073402083672bd60ae45b7839aa8a3146412a8a56a89744841cd4e358d3a1de471a86e4967b0b0459e48bd8bc222f2a22c69f07c6186c95f543d826208b27e4d1cb1f9150deb9d9545276550ce82987cd16152fb61c28beca86349acc0c542f84860f4aa16c4c5217950a69c5946aa75f13145da534b8dca205e40b8e270ec21d541895065b0d64194be7533592ba25442068def0e6650a28ebc10d23ad196e324865aa53f105c94f4657882e195a995c0b126694a3e10b928e94af10349954a5594aa295a981c12f2605342e68587749673085c59c44e38f9e138a8f5c215275d352614e8d4898474a1c611519d8aea47aa6d5cd151b552f7ec34818897ab0f545ea44e18db2138203fc07f26952d0e1cf8b4297a700645ef4afb8ce22bea5e0d19d17a5254e4a985a292ef0a0c4bb41c1806a07023aecbc119090b9e17397488d7305743ae46218d161ae22ccc6210b31231e46393da96630c2c59847738aa21dca567c39f159d118634a8460a857091c1e9803b062150960b78842a64f4c9c56b49f38a72171407c92bf03c607844f9801a811f193c04744e389c62ff2a10c1752059156629c85c50ab203e42a253438fca19020b9d50b1bd244340b950a9833e42a49a1541f8426225a4fec08b13f930962da8c24a81b041402f940ca02f370c80b82c8a8273b74851540daf160fea947c49b219b29c49914a6d829e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d2ca7986fd145e0df24e2c00f1bbd146642f8b1100d6271424f836115ae1464572845509022b14263821306be41845194519893e2b5c1b081e510363684ba98a3306be25744a8926b0a312b7e20b93d8938b2a144e28b19092620249c289b72496466c56f96c5248a2b5256fd6c5139d271656f8a85138a2c5458849c5939e2714b7c89c68dd32c2c34886e8962b5b144ac9183248a3e1a571c18517811ba611e8361161635b43de95cb0e661ba472f4adf950a01ac1b09601044e2b7c58896c512b2460c9f54adf80d60d8440d95d70932273c4e2863b2d8a1f9c3a5895d13862544bca823d1a361ccc3fd8fbf2a3e619247ad385037226ca035c06b1535221e1c09241246e4b0cb9395e10b49072e0e58c608dd305bc95346079512221c5744251938e01beadb89d480d7094403784c304422744519806b244a086c110841f0c0e210c9e486e890871314753460780d64894110841f098a42f47bc8ea7217e044c794933100b20cf4841435fad5618f4519406f80de217a0c9c49527a205fc1c08e151b462c2a037c85b06be09440378227275e31844e881cb16222c5c9128c612d8a25744a8926b070a28cc20f806b1c2e064c75393a302de352442143858e022b920e5d68d21e64b1a037c35f04a2489430389d1098a3e4c0378d99070a2c2ca4f81cb0f7a2c5a0e5cdd92a1e193c97090d480df2f747c98213093a05e40ae8e272a1e43cc30a81cb00dd181e9128bdd04264b6cb4684c521e62d9c032805913a201be03780eb150901be7bc8e5d19be1054037985515750d7e42d835e8917102c20f8a2686bf0d7c12882130916181c4e98ad915ce2a1c58993d30906077c9aa9183289e2c1c4ac8b0b2e3e5cdc3248af7160213d4a7884d30b820714294460784a2084c245860715aa2a0c571840b11e9181e54296c512b2460c56b93d315c9122e24c881b2cb657c454242518916181c59b8251098e126c24e944d144122e620f90188c0f181c245825115be2c54897849b035648c491a8eb9041a19f43408b6d0c2e1b244e88a3300d6107c3218b1915ca122445c8eb725c2171c5c54b6d8d560fec879805f23d2367c08284fb0d86167a58aca3313a201ac20f8e6b01465db4b1f89611ebe53247768113150a40742e391c495bf181c42f4acf938e26f44e989cf173e275253bcb192d222a12303c60709162ed412895ad15c9225e4e389bd13a659ac4e7460789162ed4128909b2bae5a340148a3313a201ac20f8e6b2c7e2dcc5b6448b9536122c1288ad71466181cab5448b90b6122c54c8897091609445108a9d151a535454f489789162cdcb008a51093e131a303c25717a9122e42f848b04a2181c24f8b1123ba2b5c205940a8c0f0944245946915c9122e42f8ad70932206cb2d889686bf2c5c56b89d128622c4214ccacf156d094654d82990c0e0944245835f1616122c24e8da5162e11ac50ec16f0dcf250c58c435f8532181c9eb864d0d56068c2f08da9170a13041af448bae6a2b9458b8a8510b64f5c6d2803502de29dc245894316161e3c0c286e7143929de42d8b188c0f0a643038bb510bd181e14c825114ee12742358f7b1bda11ac24e8f7b03462b7c54189cf162a077c9b280eb136e466c0fb86071f662b0c98c8b0b12864ac40b7873503a2193c5794fb3882a4cca56fcadf0df62a1256fc63b093a11ac0d189d515be4c645858943256205bc39a81d10c9e272a7bdcae915c64dec5734a7794ee217a6f6ca8713a6583458d4adf938610548424a7785322b7c53b4ba383de2c4256fcbdd0eba2b7c970902b090e2a1256fcbdd2f0a193c5b38ba32a1d29de1288ae485330a6454d4897881654f214ccad7162e094453b8adf08160a64542848104ae1304c09908a85332b7c20588971ef611aca498fb306aa095c6f682990c92193c585883d15f13ece24f8a849ef712047bd4897937a56fc4e18481098e225c24f95ab16152b7e20589c714fe0d5412b86b105322b7c32790a9098237b253bc25103da29dc59b8c2114a129de53b825115ae216c20581ed0962528480c4c21898e216c2584a7790be09443578a7703da30845718ad5139e571c9504c2193a2308458585e10c92586c56b84c12bb53086886895912ba460c4a88f870fce102c9e9946d18413e1ea1f8aca94ef4894a768ffe84a3427c2f0864904a2068c98c8e73256e426c9fe950f166e217c35586951b5244c45c28bd6943b2c644e8849301d63e1c20a8ac48dcf041c2e391ec84a3368450e8a770dce427c32485e110be1aac6d4961b06be13041288bd686bf1a543248fb320864b741af4a1d943a2a6a7d9c649030a4504ad894f1280936a634a878f0c9236a250ed09f0dce287432485e110be1aac3c786952c3613041288bd71b53484c3a2962f0a3e153c5c787d924992876263846b28a62b5c96a926f143a54fc50d46e7a13e126440d95d72cb6131c59b825117ae160c3a2817d030636a2128cfb30dce094284fd23f1302426cb01885f27ae427c6d2838d2f19580e4c0968d17ba2dcc5b395f59886073291fd23f1b422a1291fcda1161648fc59b95f51f173e2c2498b172bfb53b441e523f96163684263960108d61264326923f1535514ea298ad6a47f1aac9128f8b29da48fc6f64f8b9f162c6aafcc493163157d624c881b2cb657c656b95db8816095c246908a9f17) (q (ReplayFast.packedGroup 6 0x1cf4b2e95c880b70d7c0fb805b00d608f41b081b70a3a191434a95b12a1a3aa439187271e160aba28ec06b047a0d8428e8c2d2c4245949c58b412bfd147611e8e5f2aba50a20dbc06b047a0d8432581b70d2a56c416a89610b9a4964a7884d309864c3433142d58d2a1aac5dd940705a906de0358091847a0d840db8c2d0122572c27cc6d9045e25b459741b7847a0d8442d80df9cbe5574a3587390c961aac28e809112da062c2768cf302c618b202dc05b0986037c1af806b06c2016c0db81f70d821b1c27c8241047e1c74a81872d14961104a0794f906060c148b8857f2c3113e6ae582b92c424f2c8b286d90dc24ed427c914e81bf06dca08835f00b6086c0fb885b0d8a1b042a780df1615198e5258dfd0881153e35585e12a0e0b142a79647002e52aa27cc01300660e64525857a89232ad42488a7a836f016c261806b06c21c741af864b09f21a5455081f72a06178442d805b04361aac59e8a4b0d8e155c5d98101088a44d440e846102de52aca7b82b700d21e7c4e68a33150a1cbc32194c1036e03ac58c9353114d155e04395b889f3016c261806b06be07dc02d871d0e761ce442d821b0c961a548a88557047e540c3319201088a13e4b0e81d922ce06543978a85297e44a458c472fabf22a122abc69500d60d8432584c3167a155c499888f29e11c760fb8b0b06be216c02d821b01bd198e59e8393a2a22ecc1c9801a81bf06343ed80df0c6a154c5298a1e8aaf1cec39c915128d60244bc98bb3072711141c98fa481bf1f6c9dc89c314f62894a5f97e680b707dc1af806b06c2216c2ab8663047e037c38e85e10c8a1cb4a07961d0e5e223c02d9619056e018c75d472f813a5992396c6450bc21aaca8382c5002e058c9d894f7056d1c763ed818d0e39037e035835f03ee155c331823f04820d842638961278a037c0f384392f76541caef831681bf258432586ab0bc21e3c34a95031c42171c1359153062e503c06f80192a0d198e03583610562572ca07872d0e5e207c0c680e68aaf07dc2ab888f0f8a198ca08871daef22b12331c35f12c22cb41af89610c9601ac3998361098e11ac42d871d0ce210e436483170a3e577c6a286628f8b07dc2ab888f002e1ccc035836106be131c235885b12be5044a83837d16161f145f94a15abde2ee24afc9610e7655c22abc06b06c20d7c263849703ee155c11f82ab053e2ecc38e96650e421c947ad81072c4e040405c87e12bde0c5a40fd507058a058c8b347c594d24ac238ec06b04820d7c42d89610e72454438e87db09da3e0c34a8d5308911c761af896100d61ccc1b084c708d6198c2f086951aa62c52331cb0b277218d49584557a8d6155c9c5941101cd155e33489610122447c39c8bb9229e5f243ad95bb01be02c4ab4915283ef0d7c03583610442193432c81f7047a241cb31946b0132006c160831306225e04af795ed2b9507de035835f0442193432c83610e3a07dca0787db2b96090411f8f830aad19660418b9c8aaf2ecc8a982c112bd07de035836106be1c7442d8da10442131c50a8241047e07dc58c85570342067400d82c10cb207340c888ff2f0228ba32cc06b06be0d8442d8da104421c742638a15048208fc0fb8b190aae18a459b86ab03820b145858a85158a2b5c31a8e448aaf0d8411084c708d61934355959503aa05bcbb0808312861f120fbc46b0d5625849d580992f0a5f0c98f94d9150a2ecc0ca861f0b521af426494bf238a09ac40f831701862c649b189b1136e24c48cd81f70cb2198c2ab8afe966f0d8411084c708d6216c355862b0c3a1f8c8f793a52f8605bc04184010f8b2c2c3c786951a8a23fc0be9781233e156c850440192861a4456d8ac908021f149e34a158d560ac4ae582b90e5a1cbc0e080e68e3b01ac1b08221098e1aac50a940f0fb6578ca0884ed0dfe454434a86e512c241d4bc2871d0f6209ac6574a1586c2216c6d082210c9a285411f82ab039a07540d0819d003606441608b158f1e35147b491f5145f467c18b4a158d5608843268a1506c228bc0d0946b1bb6039a517c2210c9a1aac1b095952f86075401a808303821c94280965d2d762ee250ac62b0c3a54b4be186dd2c8d2806035823d07a60f34a54938b102e61ca4edc48f13b5277e500848d13bd273e82692b893771784324801b192602340c193de912f01ac11e83d302de52cc5858187102f01ac11e83612ace4964add8bc28f030f4c0b383cc8df71f9c4ae945f2669146658c8a8513322b9222ad1832d2250fc574438f8df62ba42498f7a86bf217c0358519071e0d7c22a849d03562fb411e88750fe246ec1b08817269633ac3c087050dfa0f4c15c8035134a548ca574455870a0d7e4e88519071e31840d587f1258e35f4be78da1142a2c441af895d12a249ac5628a33082e1efc71693a325222c2cabe8af4871f01ac28c8361071e089cafb438f96220e3c28c806b070a127476381a306c228ba1c7c06b0a3212743f891bb2bae04041b08ec7071a5a340d18d9d071e1e445428ac51746006c07587bf0f2a023411f94f31f120ec47b7438f80d614641b0838f044e26ec84d8896871f273c0358519093a0d840d18ec7071e271c22a8a2f9b322fb4585949f26da05bcb14445588aa270a1c7c49d00d6068c43a8ec70fe246ec1b08d9d2bae0e3c1c689c30036023411f82b9102e) (ReplayFast.packedGroup 6 0x8d42448361148e0a8445c8a32854306ac24d8eb9041a534c1509234865f2b5c247832f1466103480c849706bf2b94406837511ea2b12197cad7091e1f946d0819f15ca4b144db924b28a62a6cbe18af50b7a163ca4b8b6b160a1a1c585941d0c92073c0e8865925790b562e090868543503415080fe832b2a140ca8035058b21745884195806a08bc12889d1032a0a24158c7e5054b51945724289845e2c620cacb19032a5c74acd8ba4832b2c6424a87832e3a1f9431d971f174a443457a85a90b6a2c2c45884930bf2191cbe38b050bc2065469b86811f41094601a885d045e2b5c120cb1928f62c42117c859006906de46c81b683ef38f41be41c187ca368a0dbcc39036b16e462241ad8b7a2a8a0d3c41521d905a6b4c942527d904264ba87170e6d037e94e8652813b08f46b681b701be572a01ac035162d01ae20b87e50c7a122496284f3217a26cc4db879924d6492c0da81211749016e45b8b0a80af4324573403580d6016c11e836106be015c01a86450bc21aacad882d51d56027424a84c30be21e3c4b08169279644ecb23409d9d5608f434a86450bc21aac1b084c704421b1c08481a727963aa4b23825f035a027497541a7a4b2134c1e383f3258614a41528526821317841e994f12c0e4f2c04e81ad2c8d016e035836106be015c076835f10b600d434a86450bc2015c355806b06c204240d3805b09860704428822f1166090411f913b03ee4404710831723520b420fbc6ab12c25aec9d8964703ed07063c784610dc21fb40e0823f04a214742e3961884a32ccc34a86450bc21aaca7896bb25e24fbc0fbc3ef056d016e1af80350d2a191442d81a70212178402b806b06c2131c36381f710a2223c4598101045e090411f81892276059c43a83f325860fdc14e829f0fda14bc37289870b36016a117c6950c8a0b541c293b127260ae20fbc35f00d60d8426386c7006a1a54322885b034e04242f080570d56118416287ed13fe1ec43d783f325860fdc0e0823f053a0a7c89d852f221258643f0853d0afe47ec083805b04a231c41918e5a83830b1434a864505aa0e149f79606834f04241af885b006a191402b806b06c208849eb8da5034619640c1817d28ea131c3c7801b02d2090414e81a7130a1eb41fc41a78f1e1a5432285e10d56351447f85690ab65aec0698317017a1a147ce86e10fda14040e0416986be216c01a86950bc21aac035836105aa034c19783112906351421d91c282130d7c01a805700d60d8424a909b04421b1c0848851111e05a416a8241047e3f7c1c941698d2a069caf185f72d5a198ca9494f28213191423082c50dba1fb469a948b237638ec16a40ed8436213201ac0ed06be216c035823d0212015c355836102d200d436084c303b608bcaea95e919d62d04ae282891472557c8e18bed0da644ea0edc23d06c20f4c3c0955f12da22eca15916f2bfd00d603580ed047a042402b835f06c2131c01a95d519d62d04ae2955d12c24e2cb03403587a60f344b683e907ce0f9401a941482d30d7c076806b047a042402b836103b605a415841db8442131c0d1864d07e20f941e695d519d657141448eba82d30d7c03583610442131c23580571b4a05bca3a80ed02f6193432c966310b608f40848b0b142a5e04aff876912864f0a076c35f10b605a4110821b01d905a61af87db10b60424585805700d60d84263846b093605a40c693b92ef22adc9d68a2482d3216c5858a1d1b49042602b835f00d60d8424a909b0d821b1c0848381246e59d4920970904be097416081692bfe5714382866300860e4a0b4c03b22020e4c3858662821301ac1b0805706be426c110912f10b603b63ed8b0b031a4ee44048a330aa6270c0fa8a7a80b7270c53d8a25157603b455f405786be016c0fb806b047a04242f886450bc21aac1b095b105aa3aac0b481db04361e3c4b087f72a1a591c02b938a83b70d7c02d81f702121c743dc806b0d56191411e85f106c256c416a8eab02d205bc42d81db297e530495d87b3081a2b6c4cd8a7c8e3b01ac1b095b1047a17c46a29567102e1b848be950c82d3178411e83cb223a53c40b496472a1917c6322822115c5076e5139063146d042603581f7047a016c1af83611ada042410d81b72b96258472f89c50e3904260ed805b06be07dc396955f116605bc39786c100d6216c58586910bbe1aac08487b92baa57a439d94c10be222a48d3894100d230b427686850a661ecc4a68a848f671034565473b946e1cec4a1410986be016c0fb872d03b65574a55816f0e5e1b14035823d10b61ecc58586ab079a1e0450095672dee22ec61686dd0c5a57fcb2384ef0ed20424afd81f700b62b2c206889683b70d7c02d81f70e5a1aac035823d10b61ecc39786c50d822c2c1b083cb07a6447459796f70f725754a79816b02d2589431680690d0a13bc29986910bbe1f14084881f10162a1435481db18d1207e565840d2aa104262ef8a1f1452289c31a81088f8b1cec4c78adb14fa266c565473b943e28a42418a268e5f01ac1b08c208e5b01ac1b0822118411c76035823d06c22f0cadd95c52acd153e367924906f9147634a86450bc21aac23082c50dc61ebcadd91b709ba0c5a16ac6950c8a0b540088932877328942068ab4870b178435594f124b22144af195dd11660b441dc8cea83ef016c1c241b7ab96))) (q (ReplayFast.packedGroup 6 0x56e53e8b47143d024651b8a8915b62ba4048815a865f027431d817f00ae00d41b2821d02164a1c2638859161611aca5f868916320c460c9928d160a162457a419395ca2bfca378af482ff064c188849502fe02720c9c63b16161a24188910d12b644fc04e90530325027604e8ac4862302940ed907100690b0e9438ac483ef07a41608ca6813b00d41b281f7228e029404e8a332f1e2a120fbc03503ee5fac24b80a51072027488941f7814a076e56b947b150905b634e8815098648020acd2ef143d037e42c8056813b00d41b2821d098e11ac04e84970936067c8da80a515ca2b5c893938701be2c2a04ec03502160d9410e84c708d6027405281590c762a1457293872c6e26c4970913f19d25cb40b7864914b62c2a0acc09d00ae00d442c8365043a54e2094d49115ad0296ae08056813b027401a821d06ca426c02b810b073e33a40498de1014a563c324817d261a36dc5d989f917be02e465340a5806a33a40b78365043a426c6f08093073e2c2c621819128d6079c0b38ca7060605642d48e12813b00d410e836521362d0c2634091ab4e2b6c2418a8881171cac5b38bbd2be901ee34d906a80af024401a836500f6085cbf58497093e022c052849b013a015a048c091013b00d41b2807b2fd6127c0458217092e0294023849b013a11ac0fb4091806a022c0238b0b00f65fac235849b092e127c0488701103d024601a836500f6085cbf58497093e022c04880a5a2ee47ac0cf864d25ae35d40498c1b02525d52048c0a51449022e01a807b2fd6127c42f407b80f6022c01a836502da088c02384c708d602441618311065e08f40ed95d519d62d04ae2955f01b255e2197cb17006a011c5198a9b1616107c41e8b18862300d40238b0b058b36940b786e7162d0b0e048803506ca05b411184c700f612c20fbca9b2aa600d40238b0b153618d4085959725c207dc58d8ad9126e2eba0fbd4bf0d221ef4afe8b032831024601a836502da088c26380471616022c03d849503ee2a6c11e8b5113fa024427c95cb22365974ae741f79f162a120b6c85f00f7216c588807b162d056e31d81b9116a2574b57934880f718ec03d868d02b65b144ad913f02da069eb62895923062a14572848727e505b604594331081056e03d808b2d8a257456b8a33150a12340dc407b811600d41b2821d2c022c5c542803506ca0874afb810b02b605b42f0807b0c92586c52892e10e8a55ec56b416d806a0d9410e95f702162c2c3de8ad715ea1f9c374880114a1022e562808b10b6029601a8047161618d41b28223098e11ac3ed80a5031a4ee49d093330766250a052c035008e2c2c3e183650446131c23587db02162c5c05297a525c21d140d38a9a814b52fc01a810b0c6a10040b78ce925c24ac458c408b90be02940b6808b006a0d9424e84c7043a2b1c53d8ac3144a59ac55b416d90be0294045859b162d022e5628b11006a0d9424e84c7043a05e471387f103ee503caf1879d01160b0c4cf924b2d8a2c5a045c7db2a6e46ec69a85c92c0e022ca73952902d90b0ea0781791c4e578c3ce87db0f721fc456993d114663e0ca84841706361ff406a8b6525c107de58b803506ca1274263821d03ee0b141618a84858b4f840bc8e27058a54a48b8832f047e4cbc3aa82b904be1bf4a7442c5a7c20df4a85823f139e0c1479242c3ad8a25744a887bf0d1a28cc56f8417115e1ff414a8a9a83ef00d41b2849d098e08749b540a5958a2fbc0fb8ac50f7200d41b29601043a029456a8a83162628c4321841703361f9c49d83ab2bc90296a8087b9082e0b0c0528a7c85871d2c5778a87133e1234b4b41f7806a0d94b00821d10be12640fb8ac315aa2a0c5898a310f7e0ffc24690e683ef07dc01a83652c020b0c01a8365043a2b1c53d8ab5144a5b14246895912ba4c5c479895128a10b0ea6f8b1683ef217c56281f7093205e4b2d8ad51506576c54c41f7806a0d94b00821d093205e416281f7058645c400980d500820c443679103215e1b74add88550d3653fa161c37d23a20c14a7741f7893200d41b29601043a05e4b2d8a33058a0b0c197837d0b0607dc8e886870bfe18bc35b895d24d65304a998e970826493a197d17101aa381a162cb0b031a154c51942c3806a0d94b0080d906364744217814b0b9e1d1474b9534836f06dc5088a18845f3ee41d883b307423e7a0cac0eb01de2a02084c6f3247901ae4ed89de806b00d442e806a8147287c51b960d145101ae5888109045e00d40ca821310b2274451980a300d62c6457287e5290e4b143458689136e2bfc585924b0fa65c7c92c8af480d7126c42c8b1915ca2b14262806a814700d40ca82130936274451981ab0d62205496381e51b7a41a422382c3158a105c7168b0b0d3a38d42cc87f310ea2f8454d91d70146489442142a1aaaa2e9a144c64923a25464ad7906a84a311544ac4235aa3253ac18d422f96220a2401a885913a22a1453b8b5f0926256457f9355221a5c7c5d28783160a2c2c57a85a9210d042656b803510ba2c440ca8235044e2744128822f006a130c58c81092b420d7a084d51d0d46103432187e70332208c16984b308462054a6e8373091e285c98784f31be60f7c232911111ee2424375810910ed09465198235832a084c1288a84832b00d416286b313a200d40ca8289065e480c24d8ae5098e) (q (ReplayFast.packedGroup 6 0x16e24a80350d66016c9c78381248248dc04580c7044e5efc26387b90fa64684585815bae420f2a063c4950702268ca388c5d246e4904905928703462c2c73886310d1244344ad913f296a530c6d1408b892a016c1c09241006a48dc9c786b30116089cbdf84c70f7246841e5816f13122c2c3e6836a811700d402d938f003a125492092372e4e0e0496195e11496169c4528b0b1636274c58386890b19016e21d8495006a1acc02d808b018e2b140ad829b07e615f4603818d034e45ec113977882b7016c063808b0876056c0d3c4c52405056e40a8495003a00d4359822716760efc0c6888f10a217dc9cf88311066056c0808b89117e51048c283910b0210f454a953b0746566c0d340c78116125421d8815006a1acc2639505044e111c35892c701725104166839128aa4daa045c43b1b42022c01a8c23161644344ac8a7713a1022e562808b098a031a0d3c9d5092626f2063c08b092a016c0d19839087600d45588035071e2c2c886895b227e296c0b7968506fa20c4b03808d034d022e02d843b092a00d42638ac50116374c14d857d27f9022e0d1881516760efc0b787b91066262458585e10c9239cc0e781ee80b700d4558805b0d66022c11392c7158a10ec01a8815092a5414223836b2d7e031c437953124f64b9c74b8c7d082e2882063c9d115360d64118841520b1022e01a8ab1006a0dac02d843b158a205401a808b2a96092c126911727c21b642718ad11d91022e4e8912b1535016e21d80350116016c1bb8c23049654c458584c5007a2b14032c0c718f9016e6d0843b006a1acc4e08ab314f2019402d4377806a0dac0458495034660e46d0843b08aa2c2c886895906ee10045858377221a256c89f803514b605bc1be88312e86069c019914515364b841ac84150b2243021bbc9d5138626fc20a837688c300d420a87e52316583c8068b0a8877007458b43b185c6424a0adcbdb044e056c1df883117b6205434e92010f9e09bc94982270bce2cec44788510bee45c4a94803b020211841d88fcb2042406c776855109a10ec659d85f70bc210ec2818465056a50d43a483b11f9e3f543b98ee288cb0a8c12f93cf15f638aa230c9d919a110eeb5985db036e60d2197cee905d23b8a0f7c1a3092a21d401a86592c2e07ba032c32f03461a7408580351846205424a98391ce61924263806510ea10ec0e2808312022ecc00d87d50dc910ee24a84c72dea0abc754943504ba2ecc3ea801a80cb068c34e8c23102a19242f08b5b16ea3f645b18fb70de209a489e91e9170a005403283ed03a6292c2208445260a3984a6891330bee2bec9e78a9516aa2f3c1438ec482171924085438f834621d401a8c230c920e3c0e981830876069a22ac69d006a308c32481a30bc20e3c0e98183034e20c4835843b118a1fcc2ba83fb18e6367a21dc69d25fa4464871438f8d3a308c32481c522aa17f441881a683df2ecc1fd801b088e188c1638966811712540f7401d823607245c08823003a00d497987db26d607245c0838f17ba127400e803525e65a3410e84c706ce022a209ca37161e26221c7c035156207241c78035271e0c421c7c0351562007458586310d1a1acc188838f044e44344ad913f297607221c7c311006a0e3c97981c8871f068c00e8b0b0f7a0074585831110461acc4c4816f17e20e3c567440194f65a44564438f88ae0e3c53f43ff88be115c55b43f1887a51042df435fa2ae45c20d3d743131a31fa00ec0351562069c00e8035271e072622b8ae4834f00d4558801d0356126c4118035034e0fc45c087f102f23e5c9dd91bb1c4e50dc0e4914706bd07260d5849b006a131414d94d324623ae41cd91a5232e0724692803b2c950d7e01a849b035621d4358835f07fe1e2c07182da87ff1a6c45e86b90f390d7e0f181e1073646948cb81c906be00f416d43f1803a00d49678b80834f007424d8823034e2e040bc8e270356126c01a8f97275e4eec879912107361b748cb824d07cd069e00e81cb170100761c2801d10461acc0d38393806a0e4a1f4d5452e76389a1f3c59718fd0e868d1986287274bcc42f4385806a0c44558437582ea4f9a1b2c70322fd0d869928bea86bf25f463f432f806a0daa188c45f158907be01a83f482ff605caa4415b877e17d459d401d803a046e01a8ab0803b19242f088230d66532c32481a30bc200745c0849d1b321fc40bc93291c4e1e440f7401d8c92068c2f08823006a2e04357849d1b321fc46498f9317ba05e48fc84fb1fb2389c00e95452c2e1314a5682db23223874ada401d97ba17843248c9300ca1abc0d187f123f212746cc81791c4e2d9c1378593231e00d47ec84fb036260e473989bb03d222f43c58a112c2e1314ba1932529ae0a74102829f003a602c1918ed3021e531a00ec11b21fa43dc87d801d1e9905665cd83f88217060cb4740a5953a2a1c56c96e915ed027654f8a8915b65ba457c4091948a2de49668b2680af20c41e6403580ae2174588803506ca02448a38a850216029404e93011465042e052803506ca02448a3817f01bf124c2448a7e813b00d402b836510b218ec0bf821d0216131c235809d250e2c2c3448b190fca0c42048c0df065e02740bf8035297e0244bf5846b014a28cc5728ad7261610340cc947713661ee4937899307be2e1c54d40918122056c9ce930102b1) (ReplayFast.packedGroup 6 0x94612f817d18c2219a002c6492d164ff48c68005258e08aa0bec2c304a21fcc0d1825f07f221d407886490bc2394c370810b250e459c39484ff05120bf418482a727ae47ac9ef800502fa463400d843501821b1c29e91751ee206544e8428982161b6432485e10346394c078825106be1fcc8b384ff0d56526412f83f910ea1b84943869d056a0a24194918d062d0ca63f981a304be0fe443a8e7308665e0418c42898baa196c3c7425181e20db416140f185861fcc370810b0346192494380f106c60d9c12f88751c1e5e941fc918d268e3c9443340f183460b0c32485e11ca61fcc37092870d3a0a24128803510b2298442e821d003a4ff495b8133027e03c41fc979707f503c63cf8e71060e323c4718c55188e03c45a9430796b62cd462a4251a50e1a7414482c30c92178408582510bfa4d741a8883106b213fc18383291186006c7398369241e0c621acd5971926219a1a8c143027e073214cc45308b22b72128c17d250e1a7414487f30db2042c0d186490bc20d641af82992b2e0364413862d06a21ca42fb8a4304a10a6608586d906be4a1c34e82890fe6068c32485e109d241ac4158827053218b418c84ff25bd0d7e34e88310f0613a4835435986d20b0a1a8d381106d0d360298a848653034429e88c2860f05340a7894685871fcc37086df0216068c32492870bc20b0c611830707f60fe4194933d293218b437884ff069a10cc527434d8c921a742f094ad18fe467483585fb105e05f493e43298fe6068c2f08649060e0fe41fd8e530d561e9418d8b5b0de20abc3908739012627dc2ec8e331b960ca46c2431b98e6278c4f5843309710c1e3f98e7104be44f44f88b5a85871fcc37081a30c924a1c34e85e105860c1c89985fd106e463433a8e7107f10c1e01a88270216178432481a30fe618b427f82c30dbe0c1c18d83130166006c7399580860f178432481a30fe618b427f8e7129321b84943869d05120fe415b8093060e0d340be918d2f02205426e434d8346178432487f30c5a13fc99e810b0d3a17ec9ae85632f0205aca934317a2ee4aba183c6490346178473887f307f221d416186e10dbe4a1c18b843323660b42161c783006a042c0d186490d3a17841618307106241ac15e9666858720c43c180350346192434e85e10bfa41ac7e482bd904e4cf214cc6490bc2068c72996770fe64cf4316868526ba13fc05e92bc84a31b7c18c82d12d1a219a085c69d0346042a118c649072232c417a8d5e83df097cb0441a7834e0bdc17a8ef6834f3b8c17d8fd482e30b5c76b85eb1e39056e17782e31f4e17ac84a40c79dfe3c641468f208147028c572401d8876216458c801d15ca056c063843b003a521c3448b0b08a60b0c765415b806a031c53c801d154a10ec42c8ab300de26643448b0b0fca4b344bc8a2301d6619c4e040c7806a2ac4063821702b6126c0d5801d15ca274401a82bd09120d4480b84c52125031e0ad801d006a126c76e8ab118122b92037c43b10b22c64037849b003a00d40638ab1153628cc572841f057a0d34244942d2825031e24d803516de084c1fa406f803a01bc0638ecb02b7570421d406f823610ec42c801d02b601bc051928716161a2428c40a388a62b12037c15b0876216400e806f01462a7c3038a3681472a1421d8859003a4b34051415b8876216400e8ae914fe056c51480df2601056e00e8a8f0236271c1ac843b10b22ba40ad8ab7053208c4230415b803a10ec42c89c714fe4a1c58582512219031e00e8ae5150a10ec42c8b1903be10ec27292e10c76046c00e80350d46203406f87e52c6e5e7ca7d87b9136226dc481924b158a4a1c15e8b0b0862177c3448b6b06e624b40c985a9079e4b94a3985330d3e1df42bc408b8d3a1784a568c7f13d60344418882d0aca4114ade405b9e6a0b5c609401d803a022c24a80350d262054063805b0702490462e947113464c14960913321c22c2c3dc815a80b7016c0638693092a0d9c01a817103de069c55841ef80b6031c24a8367098e08745858a331c5a2b120d3d325102a1a7460397152bd618041f88831149a0b6a0b8c03515622b1402d80c70d2612541b384c7043a1acc0f782af0572097c399817116160634537910d06fa25743dc89512892104a0b8c495098e087440a80350d3a069ca20838f1d520fc4af540c7892a1a4c02d8035018e05c4a51920b248248dca3883a125f21f448c4824e82e3031c24a8693006a552ca989133224653f2063c693018e0e041e583cd02de1ee43e98989161505b60b682e905ee40220b6cfc705e23f52063c0c702da2c2c0c68ac506fa1ee44c48171146505b601a8ab10d261a742f080c7102a016c24a803506ee13140d39441071e10041af8831260a184c0b6435fa8821a7440a974313c602cc1c8843d2bd653ac1af822e88031d14545886d16ea410c1438967178e3ab41748e88871f131434e8815006a191c0b688312e86278c0a297c719ed0dde3498035158a20545a783bf1062607c6909441087a0e420f7c815027a54a4ba1883106f9069e34e8441295a31fc1c68831243e56f2063c0c71616016c10e8ac5167632041df40c78d26125402d821d098e13940d18815006a1784324869d2b0636dc9fe813f1766111ca2086850e8a031c5e78d40818f2e244188745077e21b46a0405b803a016c045c859162d)))) (q (q (ReplayFast.packedGroup 6 0x9bc3a24005a35a09bc01a8ab1018e2f5c01a8b69177a306434f800527d219cc05240c784de3c247a08cbd197e0b7413980c706023c5206fc26f006a1e2c462883511822ef468280a51e123d041398f14814b00d455882e305ea41546b1930480fb09940998095027e09bc10e8035156201f442d8745014a0a1465b86d90f362ef481d8f6506823f92052c09509c501f601a8ab104ca04fc03e821d034d01f61378265006a32dc36c8bbd0e1a468c6e99823027e1b6c27c821d098202249918133012a01f40a680a519362ecc06f885f0d42206c4858d89245d037e13780351936510458591a3156221645ec95911b1216ac22a8fc0814b09bc01a8ab12ab2029442c809d29fa44ca04ecb45003a037c04e40a584de217c14495d9006a2ac40e480a48a032ef45eb446188c20bdc17d8f0689f304fc60a44f389e60ba417b90d289e741e4178905e89c709bc970449d91824a943a284f70aea15c466542c5a1860b148694267a1a60bec7984265806a2ac4132826f043a4564538824f0e12016c133826504de00d410e915914e2093c38486db15620b3405994ed18f90b16140908884cf09941378035043a4564538824f23461c34c1184c708d61274585801d162221741624265843a131c137803515620994189974301660b3436d86df0e7e410c133849509b90996137821d006a099460c878b2b2e4fdc82195f704cd099610e8835106220b4263803509c62b1453883cd2c9a0874263826f006a2ac4a568f2325521d1482183e516d20992271c21d1062131c01a8ab1073e1b3c1be93472f2e52b491390db21dd12462488ac889bb00d41f38ab0863306240c68043309906fe1be839f09e6186402186cf22060c6426e984d037d137601a919686330df41cf854f0d9e13cc01d8307087a189427c97c506321a540df4319873e153c367837d09e600ec183843d0c4a13e4be2801122061b8c27184dd063200d4431869d0319138e1cf854f0d9e0df4279803b060e10f431284f92f8a138c34e81be89c70e7c2a7837d09e600ec18380110d9e440c40e862b08662154271803510d113e61cf866d06fa13cc0218619249a06fe0df818c89e70e7c1be86cf02ce13740c444e985ee0bec78144e3a30a0c1a26ec1bf06f91346189803524d22ac20dfc1bf077d12fe70f8c2e891344849639592890f0a2c75143af97ee0ebc1d344858c3a188c911448382f2217a215cdc51356341a104c69b2a121802100d4db0412080488a43bb9df23b9c19c8eee875f0eec1d7842a874f0e9c76d44818e5624fa23bc30923451196184829b19b1118683b82f51e95115617d8ef288a751840a8443b839a47bc0d18ce0886300d490d409181222eaa215cf39216d105e8ef89d0882b10549a285af0b6a311220acc47142616ec61f44138c2e189c29685690a5d100684c82ef1e410fd641883a886270c4c63f8ab0872b3224558438f8db2544a1bbc219094a481a132c26519ca496c02f8cdb18fe15c40ab4369843a00d41b38ce901260ddc1b4946b29c244121bbc01528ad0da615b9717055d0b7e58b845115da0af601a84571561073e24281990fce103498589b324de0f7c1b99479158a51dc3dc816f079d05ce0cc840d02e5064e01a8ab10253115c58b40ff9b4203fc5728129158903fe109819f03264aa407f41939b42084c01a819f181600740e78ab103265f0c8a1836b05be519a0c9c21301fd04a601a8453156103fe6d08035156203fc585941f014503fe07f87e51b421a241bb863b15ca2bd4242930b057a064c4d985890b7a254458289d1260e0f8c54d86151a2903fe07f81291631073e007819f1b42598c0c08a71251d04a60cf8da1003a00d442c81292cc6060453892b48253067cc2d8671039e2c2c01a8da110b2004c008801d072a2b143ed812902de0ea44f0915881ff007407f8b19033e368442c849f1d72534c562839506d219248544369806a06443ed83a913c2092a07fc19f1b42007401a8ab10d66507c5858b1910b2127cc2d8eb9229a4c8c76e94d3098e19c4340940301fe0dac2ec836913c24fa40b7878b13f6556456c848115cd0dde00e8ad686d330dc4e84317a23a093c36e87d1062d0d7e3fc90d886b331fc1a8c4c5303d0d0e24b8b5c86530ca42f58e6f20350ca673c902486330b3418342db85b6219218bc39d079d0c1e18c8d2515610b0e29d91d50af10af631d8d3285132f7442f425184422602118c08f17d1040623b970715820c9c52b40618b3202dc030810082fb216494380f10fe2068c34e86af0c92178473984a307f6529c6cf825d1375056634e9652821700142f0864903464cf441381590bc219240d18005267a19dc33a86af0d561ac427b82c30fe61b7c36c810b250e00d4600801d092a21d422383fb05fe42d43958307191e05f4592834318a905f633b86750ce608c20acc00505861fcc37081a3250e056401a84e502fa46341fc825f06d505f627280352d0a0daa0acc5e10c92068c15e800481e35484576400582b20014078836f0585056600280f105861fcc370810b034619249438251097e05f49fe81592809094600280f1058619243f984c52f6d05f625f97972809001616187f30dc2068c943825f10ea0fe400284bf2f2e4ada002c0f10586068c12892870dc221d43f9825f07f205f40028083021638448c6842b10cd) (q (ReplayFast.packedGroup 6 0x336436d86d90dba0a2c5e8805b0986217442c828500de2a6401a8ab119b21b6c5e8805b19ba00f48d1801d0122027c3ba9403152e088c0e189a529b24b820e1c01d1639027e00e80351562016c00282172a8501be01a8ab10512336436d86d90dba0a2c5e8805b19ba00f4142806f003a024492d8e96812304f43ba8aad1c0a0c5a037c06f0cfe19d433d866f006a2ac41448cd90db61b6436e828b17a2016c2618cdd007a217442c82852346024409e80e30eea2ab470285792662027c1e783170426146c0e183ed05422d14162821d85ca424a048c03515623a5c048900f0a5605143ba826881230af410e90d280df00d4558828919b21b6c36c86dd05162f4402d8cdd007a217442c828523464b045688b0b18a60394071984b000a085c09e852b2abe0c5c0378091201e0af410e899c857b0b5c17890b0851700d4558881522662b446eb805b098653f2144d311050a00d48d18ab105160a2426182bd102a4b046c482cb82e22c2a15ec0350516326c16d428985160b6c42c803523460a24020824f0db631ec16680b90f363d6a145d311050a00d48d184c509820a241e194c5006a2ac464d9808851300d45588bfd16163bc417d903f30423e6a142c035156254c486f82851dc2602426282da850b00d412580130022093436e86db2a624c4440a8285073212546ab417182e20bbc1788f491ea617ac76f4285902a00d46b842839de20b8c7f98f910bd63ff20adc15b18f105c64ce82fb24a1056e0ad817124a1022604482e504eb427484887f9213109ae1718f1284cb20541a14223a1e20b94855421d85ca42620dfc49524825ef491b419d81ae4c8a0a8c03502da2ac2064c7610dc9031e42f8047818e0d9c01a8b1902a2067402380c91a3221743a284e30ed61e2c26090f109262a12064c85d018e011c0ce815116320d9c01a876b0f161e7c3a284e3195643fa023c19d02a22c640638367008e088c002803510ba1d1427180c90f3e28cc582841f0f2643aa064ce430f364834064419d818e0d9c54d41519632031c1b380471616088c002803522d2258442e86870ed62a6c519841f10522c5a076c7351875031e11184c708d621740238b0b000a031c58c8b1714662b5c206883c818f131c24a80ed21a20016063800501bf2c5c15e8ae4800b00141b3821d018e216442e84c71622007407f84b0818f031c10e8005012601f401a80df10ba2b1442c881514e24a1ca518b0b033a5e140a88cdb0d3e29d40df4151800a0874bc280c7158a4a1c585836719d205ec0498a7110ba054407a81bfa97e2c443448af516222c642c48b04833b001467480c7158a05eca518a7101260d9c10e89e51766006c1e18ca70166114a06fc21d000a024c03e8367006a2ac406f86ab0c9a565cbd284c70cb24f8c3c5836913fa067400d8b950b961af4135805a81bf001410e83672c01031e10e800506ce037c06397a52bed037e1cf80df06d2001206fc005043a0d9c263885d092a00d400e8aae818f00141cf8368814b2d3c1df930d167500160028a9a813b0b5c9714089a1a60d7c861407d8c22187c0ea4005800a0994137821d006a01f44b58a71171e07340bd80890e8a1d7432792a92f0a187c31480df19f202941379635006a2ac4063828b04fe3bf417d82e32096027482040c784de58d401a8ab1018e0bd417d82e31d16027473e40c79c9209cc72540a584de00d455884e9018e029472840df828e151467340c784de00d455884e9014a3c0c13a8f12814b58d401a8ab105ea0b8c837904f013b4a949af92528113001410e80351562027404480a5018e0a3c7e540c79d060b7417a82f71d3a39446b28ebc814b022404e8005043a0a5c1468e648113027413284c1043a001403e81cd274a09bc01a91a3078602248668d2907e61d1c052829705023a3c74983d715ad02961f980a505063adc75883dd15ad0296a71908a813b01f4538800504ca09bc01a8ab1013a55dc12786db0e120294063827f21d20bec1728f4105fe4292063cecd05f60b9472a82ff1d45029684782fb05ca3c5417f9080813b0994260821d000a01f40e693a504de00d45588089013a2edc65d8879018e0b7405290a4818f41547b6833b20f5029616e8486813b001403e803504de099410e93a5039a13040448e85219a2e3c0d184e527ae528c1fb83c7003a13045858035013a21641f48ff7006a2ac416e8427183a41f2044c3c32f22496a03ec08900fa001410e80c709c6087400281cd09ca34a498f92a90b9e10b405240c784de00d48d19117128e34b42714089811209bc3a284e51e0258d49098265006a5e64002821d156213040e692a92206187c31280c71a4a48eca2082cb059a054c86581e9256611142e78b4917b2217a063c265006a5e649298831014b06fc562408984de1d14272864f2c6a484c13280352f32001410e8147093a0bfc26881cd2552440c314819d088214a44fa889f158901f60028265043a01f4002826f043a00d4558915901120b7417b80a505163af46b290a4814b3b346b28ea28113087401a826f22b23f4a03ec26f006a2ac48ac8ba1050a031c17182f520aa3a246b1906d060209fc824400584ca09bc10e803500fa46b40528005118a1402002c21d04ca04fc0a68095011201f40528005235a09bcacb900f17ae00745b44005a35a001406f40a5812a) (ReplayFast.packedGroup 6 0x468a18bc2d3235d0c461699156861f1de4558430b8ef62ac2184c30f15610c161858ab0847f08fc5584247848e2ac2129c2d304a50c0e1818ab086030c2455840db81b62ac217ec30515610b7e17e8ab081a7034c558424d85a60932127c2d3049d092e169824a859f0b4c1b542c985a60b22166c2d30f19039616980e485970b4c16742c18efe2ac2124c24915610a96169878684a30d8c55840d581aa2ac211ec2c11561072623c8423080e476c25e8913272204a40ddc1bb1465061e3e38ab082471e0c5584061806a2c440298187162e2bb458c81c900c2038e56284112cf9018658c81c90fca0a94585863504a228cc3268b19039207b457f868f0d32043440a82cb15ae0e048ed8a7701d659f444c89410836368c54d93db047a2ac4071836d082e3b447968ee90246018426586c700d214a457a42cb8c6a11fc086819b2722101cb188913128226b41b9969b277e2a6c6d38ab084a32c640e4810d23fe5b620e4c129150a28cc0e4821f15ca36f475a421f883a04348ff9358839304a476441879046061a0c9c1ab2679014e4e88187006a2c44029821f043228cc3218aed083a2c6454290d10d4e1f9423f939726e2065c9ad87b9158a2654453933f2df63a54375816f00425bbc9428b0b15ae177c94c8e1b0c1e142c4bb4053962200d4029819303922bb206cc0d91561072634c916916322a1457a81290fca34645198b0504a2177c0e4425195ea346458284f1083a18fc3f286a70c825274bf88aff25c226cc921860f1562066456b96a503eb113c5724193806a2c44029869922d22b145768b19150a2bd43f28d19160a04a4519819303932c2cba0864115fd064e68c8b050f26195a0c3c861006b2c440238b1910ba07d40f6812914662c5c01a8ab106222c5c01a81871366064c572938f24e22b5a0c3cb17006a2ac44a8818715ae44bc0e441878fca086c58b803515621aac20682df222251b457293691616125c0f294cf24ee53340c386450d2a4584a0181a928c2123caac41f59632217458b8809008e274454282cb03ea2b5c3f49205033626c44d9913f23e2094449e8a3284a32c5c110892f12a21a9c01a8ab104a22c2c2ef86910f7a4dbc31a860f0bda2bfc3fd850512c22bd2128c64d0d2a45040c28b8f0f1e2584b5d85fb00d216a457a8b05099214520fac85d05962c5c01a8ab103ea09440e441f5808e2c6442e8a85162e20244e881f514650b2e1c28b16857b0c4462542078cfa19dc34180b12a8e06f40e641d58f3e041c70641d1806a2ac42ff82ca81bb1dd406e8bb30166111a094c1d115da2a1401a8ab11b4203fc5728b1110ba04a20e8c4b303a22c6454280ef162e21a46ca887e81df215c15e8ac501de2b5c0ea89d124522b94103844f1561081e0778ad710ae2c4415e8ac503aa274423a985704224a1c5858689033e4b5c30a82cd0126081a166caf515ae1f9c2038a9b0e8a4b8412b8cd521ca42342d485b1109e32ec2d28b0483ab4a1c5858b11096604348868965123a47fc0ea4255a3fe12f2077c85716220af456292871616203c0cf92db094e20445cc93b315ca318412a872b221a256446d8791096627448ff846f089e0d2455880e901de1de41078b0526221f44a1142bd90ae2c44407819f09660e7c15e984702fa129c9d98b0b0f220b14886895911b6548468980e92f9e47fc15d834504aa0fea162d3b3094e067c108883f29a6083407d891907363b1a15ec39f10ae12cc56b82bd13a248a407842bd8fce1044588819f096604348c58b0b0c925a9c689948508b22ac210acb0526f22bd20eac47530b1074610a883909662a1443381d113a23464582959715fe252434c954f26862bd20e8c8390966218441c84b310ce1a6432686c90b521f9408684b303a22b9440a8d7b24063afc56b846b23fe101c25e8655122624545829217126244fcb5d90751e2e614457f8af50bc219847d78b0a83a3067c239844d1b5a2b144dc891d2d36113c54d8ab11b1a07540e8817b1b55085641c84b3150a085443342a180120b5c16e8d5485130bc47a7422393ce27b2037c035156201bc6d8870d2a961f4c8bd8c3319b20e7c418828918fa0a8401a8ab105de0bec80490b91d5e3ed426190c704464822150c28900de20c401a870d19b2552c3e9917b15620a8479d82f11e4d0a860378831006a1c3466c82892a960e7c6198db1006a2ac463e84b30516130c1508cd31c9e3b64795842507ae21c447388fb08420a5c13f82670e863c3a150c035156212cc1788e571dbe3d1c14881b3084a0f5c43891cd08410a2e77482f11ded0a260378831006a1c3466c8c332a961f4c8bd8db1156213142609809039a46841f982851dde3bac7768e471daa3b940d983d705110a161428268851309fc51e4285839a0bec81095d1205a0f5c513426985f6404a0e1c1c3013f027c17782d71c99070e13482ef05c6070a134ccd305ae3c640d98ed684470f5c21296cb1139070e84881b31f4d027e72782e31d3501be04f8035234601bc384824f00822ff40088cf515622c2c446815a813f00d48d1806f0e12093c0208bfd19ea2ac4585809f098a0a0a04fc03500de1c2498e40919f3202441948a208123122c435406f806a4c441448cd919ba1b6436d86dd00de13142608091102a2b446eb8446812300d45588bd106e901be01a8ab10512))) (q (ReplayFast.packedGroup 6 0x246407f813b109e01fc07997cf22420e6c0ce820d0422082ebe793bb1412295485190dd053207de2148ab6833b06a40cf81ab0a8a29545048f3e81e70f741f6840f11dd01fe07f884f02760eb4359807f07ba09dc34f886880ff03fc427813b01e601fc0fe8243264606743aa825503ba1e7439087290e5607dc8908137056d067607f884f03fa090c99180f326ce5f3c425813b033a26948dd8a092ab2050c10590c705ae42b2105c2f1043907f609d80ff109e03cc03f977303fa067416d91210d4e3a041c741fd86521c2412a883119ea093c34f951b008205260ad8b0a80ff00dc9b3932300fe052409e824f0e120b6a0fbd3671a4e006a09dc0ff01b207f416f83050276091c42780f326ce0674536932281e703cc0fb413b81fe07f4128830501b247442e3842f029e04ec427820a83fb0eb4b4e81fd109e03fa0fec1dd123207f409180ff101e1a7c06c886505620b4a0fec12301fe203c2528395109607f2207d2c7271a4484314839907c624621d6c0ff1ad2099213bc76107da09dc2c942d38d621e8490780150022078c342861f13490ac68f1819c83fb1c3406c80ff0d6207944778655078a45ec3949207091217840fe81390c5a17cc217426581fe213c13280f305620e1412a819d833a04ac09b82da833b03dc0ce932329a6011416d813b27810ac607f82d3008a00dc15888690e5e0c149c142d3909e4c8c158c21910d1099607f884f1d1a21a20eec5390b8a03e407f869f101e51140f181dc84ab1c243a342418de6486210fcca7088e1284ac942158dbe14ec9d441f781a2078cb8241f38a2a15e20eec6b10896076e00d8545008a15ea0eac6ed0a1a1c54b6a41cfa37a584a0e4d4550ee103fe03080e3806a007456b8b1901c62c2c0e480ff28ba2a120e4c061006a007456b8a330332038c5858689163210340ed848f03922564a9541c9803a2b5c3f488f3242e0f7c9c3938506e62b9440394dc81c72c640308035003a2b5c08d80e3158a072454286b101fe28cc0cc947908be2b9458b849703ca20541c884e3088d07260308035003a2b5c359824081c7018401a801d15ae1acc07182411509038e07181bb80c200d458b8b1901fe28cc31e801d264d038e030803501fe28cc31e801d15ae066458c840d01c62b940e7947c81c71f4c34e86b10bc2046c13286c12265018657680612812014a030c0e300c203ae2088ac480c32c6423e80e300c22c649bd8407083a2c5c56b8a33250e2c2c344910d245a25645728dbd14ed038e0308b1908fa043429b825480c32c64588806110c203ac0718ad70376038c56b840708f203ac57288150fca04a49439391033658c45628913132a0eb4b8687ff0ffa2a6c301863f0e662bd49d58e91160a162c57f40e3839204a494380e2839303ac5729293102a1f9434a86450bc21aac51981c9158a4dc454284a103ca06ac96392010722111c07487b90f9e14cc3b297510dca26549be933d126a08520e4cdbd23b6103a075c44d158a4a1c0ea406196222c6403080eb15ae07245728bb10252075610f8a3281d72c6407581d514660ac409441d5843e2b92075d3e5162e2c2c58c91db05a604a458c863501d62b143e185b281d72c643f2931b034604a4326810d0702241c53b80eb2cfa265420d8a9b1b1a07541ca944303ee1ee400d87fb04ba020c0ee41d587021a5c58c80ad03aa14e42e1888708fe20544a987910dd25f2c65389b703b2466c0f941d583aa2c12169d1db14660b4c6de840fadb22a12169ca3316162b1420786370f861f9423e8b4c840f0b4c10340dd85a603723aed70915611d2e1698bd88e8f0b4c906473f85a6437a0fbc1f715610fa616983e88e770b4c5e643e785a60f9a0acc15915611cd643d8ab087430b4c1d04235846a2ac21f8c2d307e1135626a8ab086c30b4c1b0472f9b2e2ac2396d7811561075e16981d68e3b5e4c558471785a64ef2385d6e115611c0616990648de30b4c60c46ef85a64d320dec2d303791ba616992788dcf0b4c89146d385a61dd2360c2d326091af616993148d730b4c61946a785a63362349c2d326551a46169925a8d1f0b4c5db468d85a6465a33fc2d3220919d6169910e8cc30b4c611465b85a64e7a32bc2d31fb119567d28ab08ca7366c558464194722ac2317c2d31c31188e6d98ab08c0f0b4c44645ff85a644922fec2d323c917e61698d0a8beb0b4c66d45f185a623122f6c2d31219179e16995468bab0b4cab145cb85a629322e4c2d328c5171e5988ab08b730b4c47c45af85a6259a2d2c2d31f1d166e1698c068b330b4c556459785a62f4a2c9c2d3121516461698edc8b1f0b4c8c9458d85a6494a2c4c2d32435160e16986ee86570b4c195457d85a622422add2eb1561154e169984a8a7b0b4cb97451d85a65c0a28dc2d3279914661698cb68a2b0b4c992450585a632ca280c2d32f5513c6169943889d30b4c94544e585a65cea271c2d328811346169971489970b4ca5244b385a64dd2258c2d32911127616996888927490c558448b85a64bd2243c2d32b6911ce169962a88a70b4c8f9442da5be2ac2213c2d318c910961698cdc88430b4c64d43ed85a655121eec2d3230d0e16169918486eb0b4ca01436d85a6370a1b5c2d31b610da616992e486c70b4c967435f85a649921a4c2d3154d0d161698c7686870b4c743432985a6) (q (ReplayFast.packedGroup 6 0x1dc405e84451036031a048c04107864762035c06b003a1fb4588406b823601ac1ee84c509820124070957f2342024417d8ee50236131426091a1009255fc070806b07ba024417d83e9067a3b3a048cfe707d20cf47b3406b82361314260804901c255fc8d087e907d201ac17d88fd1dc901ae7f3833f207901263f6811b09c6468426084c5009200141b3832913164cec21086e709f2160494b81bf0ce21a6c9598d8916160c5c0488011049e1c0c03540918236138c2c0869b161610bc2e784f906ce00143b886db0dbe1d04035c4c50121012608d92e700d6178434d81dd12d601243bd41dd89c61dac0ee40498bc2046c16782a7055209bc260896b04861f341348385009109a62f082c7294e16bc3a5885e809325ac211811b09c6468426084c50c0e0c443f48c1f0d0a006c21e8049050a0dac1f48bc504d20bec1eb8fe7207240fc29891b91c010fa681682fb1ddd0a161428eef0fd20a142588ad684174454c37936680d7046c26284c1059e01ac1f4820b054e073403e93a506d64ffc42f869f0e9620dc268896b0d810fa6035811b098a130416782a72466139416485b9017a25ac105807d274a0854baf420b8236131426092e7059e0a9c8d0820b08a60b243aa87e92abe0fa41f9828515ae3bbc258c3d71dd50fa6164801924661b8c36f84e5073a0f141f48b0910bd082e585811b098a130497382cf054e138c105876b031a14542c0869f25665ca4bbc8ef1144a0becae8420b82360b3c260824304160f0caaf955d176612c2105c4c102360b3c4b58b0b00d6082c26292e70552138c1f691fb0f36202cb94843f10be215430e86850ace1fca405c4c1088a206c07f479b92d6046c338867d0d0610f42d795d5079d0fb642c80fe80d7082c08d84c509820e143b083ed2b52004405e8b0b00d6216434f874b298a1e7c3cd85af22f6170412984eb1b120e4669c8cfd0bd6352a035c11b098a13049738385017a2c2cc37801107da0f7410582cf054e138c8fd83910f3e1e6c2e0825309d62e442c0929725663624b948ef105f640b47b38e75021e01aa1c8c4c1108e0e4422247f39de2115617d93e68723046c26287e91f060aa49f387f305f65fe2105c11b098a130497382cf054e0aa41c8869f0d3647ec217870f008a13ac40583dd227224643eb93e708aa0bec77d8b11104a082a405c66f101614bc313975e9017185cbaf439189c637f42bf85150eb647ec303896b105a02f42d783910b7e186c46347e58b52105489b81b68fc340847f387e10fca09cc2138fd490135cfc17a8ef085070a0c585480180de47ea3fdcff505ba3f423fbcfd305ea3bd23bcc11b10ba1de23f9c2fb1de91fb6359885b00691026535840915ad1fa63f490208fc31f8481047e985f63bb23f2d0211fce09fc73a47e19fce0a0481c47d59fa20bdc81b44a18c3e186c2f284a08f8f185430c80668f8b0bdc7b3903d06823f9a3dfd81f02351ecebff98088f5f52c454a84151a791eb616e8d1e8f4b5ffc955857701624424416862e8f331c24020824e8f2760447fb8ef505ba33d47e9478da09e0bd478c478b89c634243bd47879e320b5c794478385ae3cc23bfcf1905ba3c0a3bdc4e309ca2204164477992c26012023d77310b6011c167424d8eb6171a125c05b04960bbc17482d71f8a5254773424b9fd60b8c16e8ee9292a3f1a009c24b049a004caab4775806600ec0e647738cfe1b74881476b8c0e0044b9841fd83fa3f523aac5b90e5f114c0d347299cce0b7473244bd94f62b24a2d8ab482e7066425e8fab1226245c48d88f312a249ac92583df10065aac37581728e2b4b1ca1e9202842b1b6c10a42c5901e0b121bbc81b06ed0fc621f83f08e030e7c44f454f873e153a076c0ed17591b56ac083128da30a048e746bd812a5a7a1d0c3a106c11aae1d2920889c31b742704655800a5fda018c03120e518de35e811a8c07216c02345f3807a4c0a2e3c77102351716a5686d08b670aac45545978236219a2c5c5e50b2d08e6ba182388b0f106c54e455d801214de16b82e51ba114ce25d84fd083e28aa27ec4bb15211286033801a89170f0c239447da2121722191c3231aaa0bc46b3432385d20bdc6e8411f9b1620946c840a98cf619e4054847c822304441918ecf023e3d72191c1192edd0676271838509f9045e08b82050646067472e411d8916433a08bc1170239123e24782f105ee39fa247ceaf05d23a2a245c2f720b90cbe24582ef065d122e19782f51f8d112e7a582f11e5d0de605c84b106d9002e8e488e706f20dec00586d5057d017e057805f0035075601281d48647112c19182048913138c342447f989e3144342447d9c7238dc34244799b9a373c342444b8646258a064c7210191103e2528700875b122c1c0875c85330a6455b844f15710b4e77982f51fa10b367f683d91fdd0ac63da8820850f071411641938d62064a0cec1190226393a08bc117033904767698121023909961438265051e416214ac56d0ab909de30d85e30e621902132c295050d04468028ef302223d8a10ecc2b1415082e62485b5143507f67eb8fcf1eb239942c38fd083eb475438382cc83bb14542c0419d86463b4c0878f2e827707d457640f38e120a9203fc265027603fc427807f01e607f4be788470d3e07742688919033a0ac424380130736363c105419d83ba) (ReplayFast.packedGroup 6 0x14ac48f80ec8497012408d85c52ffe15c42ba803300764f7c1e9837d0496331c3a2965d0e4e20ea125c049023655bcb8596f510d9082e0ce811b01ea01242e2808b054227ac3ba87a5009217140ce87750fda046c07a815301160a844f5820b105a1df49ca420b8236054c10585e7221206f40e6420b8092131c424885e833b012408d80f50b8a054c04582a113d6082c263819d0bce1a0c424882d0402589421b83cd0495082e04587ed044d08060a991d50c5e1e244169222833b0f4c12541798f7a3b020a3c2212d6d022e0a383d3028e05e41e680490b8a00ec08d82a113d603d4100808b086e10d4911408b800a01242e2803b02f225b408d80f513d60a8410084c3028e180c045868d2bee559a0bcc049098e001402485c5007625b408d813d054227ac07a81790402022c0ce420182a6601441685fc82f3046c07a80490b8a054c002803b12da051c3c083cd025604f415089eb0712067441685ed0aea49642a28ad1249a1f1c393826102f1067608d80f50092601437892592cba0ae40bcd2e12add051e0a38ac482a720d42bb9804828f001402485c502270e7c367922106f903d60248312814b010c07a4049809203fa048c8d114750126024860306ce00a426084c50236216404880a52c6a0bfc2c681a6814b046c05281131aca3f4c17b903882271fdc08d40a5823602942c4872e814b21643578367000a046c40d80a5034e181c3ad959d300a00540088019017a12cc1df8269014221b40a983d3052a17840c540a59036138c09f8147025a22546b287d50b460804b4686170c56189c34780a50a5e019c2d5886d183e1512048c0490052131408d8091028e05fa048c85900920d9c01484c50236044c09f80910f7e1bc42ba88c10a5605e43fd87290a262bd20bcc7930235044e01484c504150246ae1981e809305e4356809100521304262811b2ffe1b4c29c8113016622542c482ff062206f4b3486db0dbe0124b13819d27ba15bc31486270c360b3c342843d07ee592439e82b4809316240df94db0ade0122089c0ff02f2024408d97ff0a721ab4014826d061a15dc08985a1135e185430d8583108e195c2f386bf01cd044e048811b10b21a3436985990052131405796270cb6103c089870107a60ffc563426d823600a41a84179812200a426084c5023603fc2be826d303e046c26284c1005202443f680ff10b215f413682d30d1a1bc449f832b10aa1d5c0bc84b32ace0074588432baffe18ac4228485041a1a4a169c6d30b325ffc22095d90076607c378893f27fe185c85784df168109b608d86d32ffe216405988950b120bfc6b2915f0cb60804b4686db0dbe00fc30b826d09be2c2c59794550f8a5cfa142c81501b90a0e6a182f71a3d09ae3f6885e84af25842e18e430f1e3ec2048c7ed0121082e0bf811a8123082c08d82cf00521304262825701222c4400e828304d21bc43469785013209aa141cb110122095c105811b059e00a426084c510b21a7c418828324b22c2c34486310d3e007408d817f077e181c0df955f07a612f2141c099228601f431286c102fd09ae9d2826d056a1474a1a95f310bd09a608d817f0eb6181c15284b300221c1c92c8b0b12da2022048c11b00521314048817e8227160c25985012bc65fcc964911c8123095c1058029098a046c3ad959d04d220d42b9869b0b1a12cc585826b0fee20240b78b0b0122143457b936d0f7a283c77d81131ed509ae08d820b04ae09a42b684c500520b4a134c20b0236114c1f68b3f04161d6c08d84e307da0cac2ec84b30c0e02f4260801904ae114c22288bd16222c2c08d820b0d1a00a400e839907a605bc9b68b1684af082c08d9805105a20d442c8029098a046c0bf85f109c6181cace8e61017a1eba105c11b005213140d3420190aa4ffc27241bf89c61644c3783110401031e04c84ea8093138c1b680b92ffa082c88a800f0c52167c4664029898a1304014804700920a6c08d80c705ca3f9c08d83312841031e26280290092304c08d40498092011c14d82a705520d9c13780290982131408d83ed04aa06fc06398410776606c135854704ae0b8c0268ff11fe61b442b488cf1fea2224289977484af09a412b426b85c63f6a134d7331242441c02686d116fd095e7f48ffb066240ba0dfc2550e12151c2b8803d0aea52544b587a51a76316469f8d3903aa351a063cfef05c63bb2048d01b0ff240d2024c04706ce00a426084c502360124ae6883110ba20d44168091008200f4022951b0505024608d97fb0e121e243ac851b090e25ac1dd8717272a1f9454a8d3a80d70f0c8c64049808e0d9c01484c50f66046a023c11b059e001451984c10052011c00e84c50092107c2068a8c8093046c00e869100de046c194804919ea1e64601806b01222a3a035c11b0f32300c0378cf5003a0ca4035809196ae53f4300828280d72b2c12b826b20fd012661e811a808f046c1678603162100a626084c50236138c024806b06ce0ca403784210dce011c0df8091018e0c5c21f8029222a080430c98708053046c262806b06ce108437381bf000a262c03780492afe46843f4826901fe0d9c262802915ae1234594426988121f82063c4c100d60d9c048811b08421b9c03783cf25661c342ff91f70dc61f5c037811b0742185c9ff80c68123046c002842100de0104048824f0db6))))) (q (q (q (ReplayFast.packedGroup 6 0x40e28d8730814f32d401783c10a06178c30d861105e21bcca2180a70a4e32e4064854b198a13344928c9e814f14944398cbc80e70f0400f80030cfa19ec33c861f0cd6451403983ff195a324423f8291097606ccabf8cc105e2046ca218a4080e719ec33e83c1008e0f1422480090c3e451400f86790cd60b5ca218073195232b4648847f08520a440d98a3e80e70f0400482d7048e510c08d867b0cfa011c1e284490c3e45142f2861d00e602bc02f8103014e232c08acd791bba09ec2148b7a80e70f0402386110c3614b4294861f228a0f1400482d700e6045416b811b276d0456004867b0cfa11246678c591a5e045421489c680e7510c2f2861b0c3e10b4097874300cd011e1c88073026a0ffc0048dd907820b5ca21811b1a3a187c0238c8b228a382c14881b309762902023c39100e604d41ff80091bb231bc0234391826a000c30d8611192e0c04296813f2ffd01ce09a83ff0006140c039842b1a0e3714908802f1256222c1c8855d2ffe33d4086827104de025c0978c6713ae337a1c8c67b0bc219ac1848837074e3742039c13507fe002401e83c10cf619ac03982d70612510c41b8e25104a0c8467685e518de017c63a84211b0109c62f2861b0c2214a4293842707d101ce09a83ff001200f41e0867b0cd60b5c184944307e620dc13885eb104a0e442178c6f00e510be2f28c5714360454666805f1a02108613d8bac8723179430d861107d214a40a2839087ff000c6eb43f78e62356a1f4c08108590efe664801f1bb104d609a83f2874f209458641358c22186c1d3852d0e060f04001850307ee04d400183c10c22186c1d3852d0e0614a41ff842b0552107c1f4811b05be0efa1fbc3ff0856332420f83e907ee09c220fcc5b060a0b8c00443ff86960ffa1d3c3c1074e46b41f9842b07ff0ffc00f8cc88813007c656829304f232f43348c9c87ff10ac00f8134874f0f0400183e92886046c33d866b106e17841ff8c41161a1004660801f01760e9c6e84401880215444128e288803209466443ff87820fa4281827107ee04d433d866b078220dc00182710a060fa41fb88251602510c08d801f01760e9c21543f79c52332401588d30aa2007c173842b05be00221f4c3f304e20fa417d8cc887e7178458543e984e20bec09acc910bd632d2060c67d0cf2179404081350182006a1e0c5e30bc20f0438687dc878311a41d9cac5078234741d98e0a87830ed41e08d0c877f0024084814f06dd04262818c951a8634e40558108874f05341b7417582360dba023c32119f5000e00183a70b9a17042e785030cf2186c30e866b0c220efc2c08709008e14b48d686b905e6026414e8009064a47ec398817510b21e7a023c3e90552011a1f4c70905e60024192875b0e7217fa1dfc003074e173c2b883bf084a0aa4973855c877f0e9c2b8803d0006173c2f2861b0c2214b41f4855d01660efc00d43e9854e011e0238370877f579c4c543bb85e600221d8cca5193a0c9c64642f385c60b5c65242418b9a21a2001c3a70b9a19e433580030b02048c08d88688007151c28185e50c3e1cb41208085228a046c181800906020c242f085e50c36187430f86112a5e0f0ca2183af0006371c63a82f31bf1000e3798002875f37447018c8305e70a4427e40038e9a0bcc4bd897f239246ac2668003004a0afc2148c6a85e71d343b7424186060024184811b074e17342e785470a0617842f2861b0c2208b445d81751a8634e467e8c590a5a1bcc01084cd1252260c1208823104a13b46a54175845a34e42d98d3f0dda05d417992e7060231bc0048d2b0642333a179cd390a8e19e43358581192a0bf4179800882eb05d414143a78cf2186c33586110af215ec2948527084e0c221d2c3b315890a0e2f0861b0c22325417d82e305de350c0048d2b0e12231cc21959d18b2333c087828305520dc2141cc591a72186c3088d3f0a5a14444e54175850600f4973817506ea00243848ccf05ae34ac23283331a450a0e14187ad07490a0e1418175a5ce05d46a143a59aca00221d0c77f05c61e321a8c2dd19310b4e1a8905105ea0b4a1b6c45302350cae171840085b30ebc5fb83a706560b6485d83a521890cae1d7832b1e890d4617182d2867b2b642068a3486630bbc651415382a60ec2195c3af1db60e9479e430d99460b5c78e42ff8f063c8217bc1531e550b4e78d82dd1e090ae665282e9193109b60248269823633fcab687f904d20bd4177905884d33ca41748f028497046c24b845284470cbc08d420b82360fb4c0241f3893211020cec00905ae37220c2c48703e5054e17782d71e3503d60c2983681db0a5cc2e408b81ea022c38288310092046c15085c513d66014378820101da054c88d96c10a01054e02485c501ea022c41880ed0c06046cc0289eb05421c1410080b10aea12cc3ab86f102a6160c58880ff003a578c280819d10aa185c2fd88b3078e11020cec04909861264acc95cb14a103b6024811b0b8a03d40458831300a15c4650857509661d5c37881530b060a844f585e701da140459994f10bf6217c88d86150c2e5bc442a84c3162256648b2822281db012408d85c5106260142ba8153306e1402045c04902360a842e289eb01ea1da404581530fda067410597ff0ae215d403d8b0b04961e9495586fd0efa4424ab7880709060f4c0b781c52dea) (q (ReplayFast.packedGroup 6 0xc3ca2180410c361844393852d0a4e03046a481c510e634fa03cc047078200bca21811b004e0f0c1e485e10c3a187c08c83f900f2002417e8e411ba2380c25d8b1f05260a4471b87a9190501e630e861f0782009c1e1811907f20f54023802f0492510c1e48041073e000c15d80ab0282380c1848135076e01e2055cdd91b7637443d3842906120dec65288a30156235c15f87490f09050633d867d0782009c1e182bb0892046401794430792187430f83f90236178425d81411be205346f38293163d053630e861f07f21c9c8f483f2828312ec08d85e108520e446088c0f0f7a38fc4f48e408233011c1e0802f0236009c1e183c90cfa19ec2f081410012112408c83091c8237447018deb097610a48bc4141808e0f0401794430236009c1e182fd1ba2380c6f584bb02821db46c541418c3618446428b690a5904d630d86110a5a149c06080591c0a34c208cc0030782009c1e483c3005e510c02381190576219430d8611190a14b4af683368233046c08c8141026a1eac27e41418cf619f415d84490bc236fc7058dff1bba35e4214827d16ee1ef45be41198576219408d83b7014e149408c80791b7d046609a831d0232327209ac67b0cfa0aec224812f9b764e6c2148aca823319ec33e82bb089212ec18e8d771b02040e6c184290a9a3032053c09b0236029c33d867d05761124214810309764e6c565410396e22fd49cd83d90522317a053cdbb06a635da023c3c1005e0924a21811b004e0f0c1e480410006140c33e867b0c3a187c335830105be0c140048449106e011c08183f9014e380c6f58cc11b1610a41ec8bf916c202ec13f85251905040e2f085e50c3618443938d5b16e60dbc6428529029e4ff40c540a78c3a187c1fc81030232209409a80a7195204bc64e41359bc63604097c42907b22ffa08cce29014e3322081ccad014e37e2023c61b0c22149c296814d078200bca218174805f0f0401383c30792186c3088047021214b48d6802f05f60f0401383c90786011c08181098e061412081c3c1004e0f2411d402f8782009c023802f0786187430f8ca9195a046400491a107f2013c64e4047805e009c023879901c301cc66082f11949011e30e86110782009c023861b0a5a00bc17980090082000c2f282452bce0a74a3083b100e6040c192407385de0bec6e84047878200bc1798009004e0f0c1e48041000619f433d86790bc617842f2861b0c3e19ac30884270e060324294824f2afe20dc023818b2f861be41108a9509860de2023c5e10bca174c4348005031500be01380410006186c308802f008e157407080b304e204bc0a084a10a5a0a7c21240478006186c3088c970a5a149c0a097fe805f009c30d86110f3200bc15491ad0a5900be01380030c361844017852d0a4e26d40a080e1300100be01387990006186c3088427076e0a7c294957f0be6002416b8dd51ae60d0466f40278782000c33e867b0c36187430f8611008e1c341e28073004e14b48a2802f02120ffc64b86a7001211242ae8dbf1b760a7c105863308520fe452c8a5e821300bc03980030212329417982fb001255fc6e84109805e011c01386110c3614a4296870d00060aa40848371029e325417d841f1a850426308861b004e14a429682a9005e000c08482ce82330b941718cc08213082c0a78d4305f63252017c3c12886046c023861f004e451403983c5073e19f433d802f07fe574c00484491b7e341c6dd8c670c6610a452f8a3f08060464355402f8c3e009c8a28073000600bc16f82fd1b7e37146e88ca50c661544516402f8cfa0f0408d80470c3e009c8a286110c3614a403983c50cf60024224802f060a04240a793b6805f36fc6dd8633085228a2013c0730782011c1e2839f0cfa19ec01391ad1b7e341c6e28dbb005e09eca2182fd0012112409a427b808e01cc01391ad0e1a000c30d861d0d72109c14e8d730a3637543988325066a0022013c073008e1c3401385191ba2157417d83ff1949009e03983c1008e0f141cf80030a06046ca21827b00120b7c1ff8dbf1a0e37146dd8dd1194a009c2a888d315262bac49384191142562213dc3c1008e01cca2183c5073e19f433d82bb089209ecae98dbf1a0e37141738dba826b10a409a427b8cf619f415d8449073e140c13d8ca9195a324465a82e7885200bc09ac11b026909ee33e867b0576112408d839f015609ec6888e251bf2378c013874d08520afc56e8a8f11aa10642a4427b8cfa19ec15d844902360e7c01580a71a2e380c6f58429026b2b7454784190806562408cc00b1139029e015855105ce234a039c3c1008e0f1433e867b0bca0d2c03980a70012112409a8c6f04f614dca2183e9074e14941e08009069614dc08d83c5000610842148de31bd6338c6f28ddd0a96046425d8a0688430f04004834b0a6e510c08d867b0cfa0f142248003084212ec6fc8dfb2d2a380c2a58a0488432dc41aa8a02874f0d2c13d8537074d0c8608d861b0c3a187c3088429064233c41c88804874f31bc1d3832119e10e9e1d383f38642338a1d3c11b0c36187430f861108520e441908804872312ec1498b7084f70b5c18441358cf619f41e08047078a029c2248009003e0d2c0018ca9195a0b6c21484bb04162b72053c0730782007c023870d0006186c30e83ff195a32440538cc1064a0bf47de86b9053a) (ReplayFast.packedGroup 6 0x34c462c8d3f19fa0a5c4744135800617849ed856b0b9a173c2b480e1005208b41414109800617944fa80030a2a046c2f093db0b9a173c290861f228a08b467e83a51a61040e112977d041d02a62f093db0cf2186c3358611118e0c042bf4077ad6e21a2039c2410a5d002e005810280d70124056400b80e6002c2f080030c361844463806b0a2a02ac1c0845280d7000c2f093db00e6002c33d85e30c3e046c0c3864100d6510c43a936102b901ae2f0800327b60bf433d81870236186c308806b0ad214bc47088c700e6002c022870f0cfa47441e18869077e258443080772e0a04c40548dcd0ff236fa03bc30b0bc6179430e801b23820164427827680d701cc00585e100064f6c33d85e30bca186c308958d00ee01ac1cd968b0206231c1db81190236061ca2180cd0c82042400487270a66026a08cc61b0bc2184400188c7065202ac39c8324821336fc3198a34820719ac33d8837162d01de00185e1008a4f6c33d83810a2a474408d8187019a3c9443040738016178400193db0cf6178c2f2861b0c3e1844b88839d078601ccac6914500ee046c0c3944302060424463830108c5040e2f080032886046c30f958d228a007c08188e1119632b2081c003019a17849ed94430a3e040a084cdbf0c66292452e840314cd040e33586790e6a046c4658d31044a5f3c0dd40cd86060bf4231407780165c441e1861f00061784039958d228a17942f1839d27b61c3c281867b0c3a0ca4137829f286a1ce4154874915a2013c03b80ab086603249ff826b097630c2055c5e10012157447082f280ef17846838dd91ae6319c319804d004201dc52e8a7311061f043dd82590dad013e0278dbe80e7002c03980ab162d013e2f082f1009e238470140c18c3618442e7964e81770894a5e82288157000c2f093db008a5c441e183290c3e5a0c2f285e3073a19f433d861b0c3a19ac30888372232231c470856905e614bc2ab8009053a025c21994610e62083c3748859044a0a0a039c00b2e22178400193db0cf6046c0c3944300e6161c602840b171901ce2f0800327b619ec0c386110bca178c005839d2e220f0c211839f0c36119c487887d015636fc463830100e502ae2a385e1003e32b447086cd047502a6a3f8a0d06aa2e32039c11b0bc2000c015d3db0cf219ac015400b8016178400193db0cf6061c58b400b801601cc03cc2f1004d01ce0018515079e0ca4005834b008a17849ed85e50c361844470856905e6002419287390a5e02640c5404f85de32b2013c00306520d2c02285e127b6179430e86111c0637ac2ae8073198215ac059801b1c62155c14f804f1b15002e00185e10c361844013800b0a2a01e44638109047501e6001802700160ca42f08dd91b7e374447082f300120c9439c80aa801717849ed867d0cf6046c0c380791bb236fc6dd8dd1076a0bf4004844908522f946088467288624145be8403001501e62f0861b0c22231c18084630475009e2f0800327b619ec33c866b0ed220dc0138dbf0152046c03c40a980061c3c28a82fb021214644498cac804f19ec3358769106e178400193db0e1e186c30880270a2a011c08485190a5e17340148868808f000c1948769008a17849ed85e50c3a18442ae8073194a15ac059801b1c62155c14f939b15ad009e33d866b0ed220dc33e80a9004e0b7c2248047079e2f8a023c5e1000601142f28047032102a608d867b0cd620dc001867d015236ec05d8463060600242248429182102ee6ec80ab8ff23732054c11b0cf619ac41b85e100064f6c33c807986020b7c3298868808f510c08d866b0ed2000c2f093db0cf2009c180802fb03a0dba013c11b0cf619ac41b85e100064f6c33c8dbb004e00ae120857e804f19f433d8303001211242148ae68007140c33e867b00060f041cf802707920f0c017811b2886011c0158079018202a46e28dbb27322c042a88ca506060024224842918222df4233840300162412054c50300060f0401383c9078600bca218047005601e406087690cfa19ac05580bb05260a4413c80a9023e1c9c32e8825191502ee055802b00f20f0401794430236009c1e183c9000619f433d85e101762e0c20083030012112458f8b71085237c205dc50300060f0401383c9078600bca218047005601e425d80c08157140c00183c1004e0f241e1802f2886011c01580790182046c05d830300122a7408d8293052212ec61380ab1bc6379c635854b0a4a379205dc4bb0ed2309c5c682930522033465a8e2318ea149405d40cd8a96154465c8cbd0a4a313a060c11b1b7e37e47058ddd104a02ac0048303195a15446138b9706ba0332055c11b0cfa19ec15d842908925694608402b808e00bc1e0802707860f241cf85030cf6178c2ee866b104620dc18782fd06121c4c00480ab1b7e37e47058c4d1bba32b437b87a7085200ac2338909120a23ac8d5896900160dfc26787530ea2057c0b085e90fce199c18f831d25ed02ae01783c1004e0f2433d866b106e0bf400485e3061e1c4c411804728860f0c1cf80ab1bb237146dd87a70dee10a42338909120a25a4005874f07aa4e6c43c8dd4815719ec33e83c1004e0f0c01783c90cd620dc17e844900120c24a21811b000602ac54d8293052209e462f8c9d1aee36046c385250976040a055c67b0782009c01783c90cd620dc17e83090bc6))) (q (ReplayFast.packedGroup 6 0x2e4a089c53b0225055e024803b08620c4a089c6db0d0a085434d87d6807700bc3d88049023620c43828577007612e44f5808b0542085c2cc839d0c5e12e4045821b0236160c41884c30d06389c42f403b823600ec12081e5011500ee01788310986046cba784b2805f08ec10580490236044c2f0869b005e130c0ab86b1042e06fc2e285752b7a00ec2f3924d06ea1a0c9bb41bf805e055c261823b0416044c34d811b048206fc926861904d9055e089823b0116055c0dfc11b0482082c34d85e1009215d42b08c730d0a10fc1b641578116046c12c81130476082c34d924d0c26046c045875b0bc216ba017c23b0416044c34d85e1040e012408d802f01161d6c0ab924d0c26131c13284330f6a163a0abc575065d00be105869b023600bc12581be805f1ac4105869b0bc2046c2e285650aea15c4ade924d0c32213493b9565098e1b8437187b5093e16fc017820313e6055c3d1948d1eb5044e103823b0092046c11f8223098e044c6b2808b1792126c13583b9071622ec1e94223847e0124111423f8476012408d823f0eb6359413483ed0b1909c6546840d144109b629e820e847f081c024811b0116171410b81130b3222ec11f426b892e126c1cb4265898e10cc31b8396840f08ec10580490236081c41a85770b8a1d6c109c58d04d9081e024811b040e17141098259887e1392109c23b040e01242e2875b023631cc01385ae840f08ec6b2820b0ae215d41038049023627ac04582a105863684c2d9223105a0ac2103c0050092046c338824101161714109820684831a0c33b867d0ce210f42c7423b80920c4c11d843d087e08e4059811b0646278c120803b0cb60d24002896d0d361222120c37d047f0f4c562423b809213720a6c14d0c92196210ec037090d0086010897683eb0b443d0881883a70cd47e141c58c36178c661402baaee0a3401541bb932207d20c7c23f0565060e10e8b1082c3005ca7281a482bf012437d415d8a122a120a6c18325790506630921d1f1904d620889a6825f611c1fc411fa58e512a08ed18f1ee903b60768264823308bc56241158b960b6a085c0bd1d3d042689d83fc82071d5c41040cdacf21a12065c571300903063158617037a196c0e940ab96222b5c28481288153047417882e920ed029e2878af481370cc4186408582161f7203bcc2915f901ce4e480c515d5013e11581a6808f08b40d3402f8076179c34d987280570a0414b8e7a8053026415a402785720bbc17a8d54803f107431d847502e5002e0a180ac8007002c4118003008a17849ed80270652046c01485690056007c2f085e5031619ac0e28076803f000c01585e127b6009c19485e300521904022934f11c2046c00588230cfa19ec2f2861d003e0164395801b2cd25c14434896110c204c4a0d8854803f000c01391d1005e178401488e1065219f4015934f0012046c33d861d0c3e011c22483f9025e102400f84fd1959011e30e85e100064f6c01383290bc600a4320802b0a46186c398934f0236002c411867d0cf6179430f8861109e011a015c027000600a49a780090bc24f6c19485e30c8215a401791d10236186c30f86110a5e0edc393809b0056451429980ca8057187430f83c307f2029a014c0030bc200a4ac68027065200ac1818009005e046c00588230e1e13b41d7939911da0c7408f404787f6111c1ce40298006009c194802b060617849ed85e50e5a0364017811b0e1e19f430f889318de016404291390052040c6ac402b8006009c194811b0016208c2f0802a805f000c194811b0bc24f6c33c861b0cd618444638477005d00a630d861d07ed009e0058823000617849ed861b0c22009c01482a9054e01ca014c0a9000601142f093db0cf217943358029009e02ac02382b70a42021c2bf80b30035011e001804f015600a401380a90016208c02285e127b61c3c33e85e30c3a563402380c908c659c443496690166258422b845d09422184095941b093a45e2027c0290016208c00180450bc24f6c38785e30bca510c3ef80c105da013a060c6790bca19ac29080870e5a15fa014c0a90016208c00180450bc24f6c38785e30bca00a4a21830b0fbe50d415b8099009f063c1d940298006002c41191fb0155009e00588230006046c01480ab23f6000c08d8027005202ac027861f2d06002c02285e127b6179430880e10ad602cc00d8557010e011cb3888251a2e320c0d98a32804f00a408d80030152002c41180450bc24f6c33c85e50cd602ac01382b70a42021c00d80b323f615fa013c0030a2a0f0c1b5800b023259c441280271ba102a62f0800327b6186c308829b053e0a74449852f0ad202a4070811a8153178400193db0c36184414f829d0a5e1734bec800a80f307b4094400b8016030402380a909d9011e0018515065204641e282a900f2011c6e840a98006147c2f0958d27b61c3c33e867b0bc6187430f811b019a048c05480090fba45ec1e49443089245147048d5b0e4e0fe44658c6d022a36fa060c00b000601142f093db0cfa19ec33c85e50c36187430881090a5e2c5c060811b024602a44618c6f06061cb406980090aae021447284491646232c6ee83211b7d030630d86110a5e000c2f093db0e1e19e433583290a32030405592e7106215fa084c00b0bc2000c9ed85cd0b9e148430f81090792451409a811b045a) (q (ReplayFast.packedGroup 6 0xe540a68123060e1cb440a80a70626564cbed8ca714c60e5406d80d90246046c9f892a306de074c361822b032104661ca80a70306564c08c41d382364fe40d2c4af10ae33ba0c8d4b71589060e09183070e5a0e543e487cf014e053406c83130236060c324818bad620dba0c1c0d9023608940c18b330ad61e3a0c1c8672d1a508c0b3c7911745058e59d8ac4829b20540f2821e825f4a6c25b40a78236054405381ed025e048c18380db034a04a40c540a78236058c0c18123060e04bc08d80d902c6036c189818b014e06441b7811b01b208ac069814c814f048c18380db025e062c396811b01b2058c11580d30d3e0e7c3e887cb078e5e1433281670cb2020c308954d014e460415a872b10261b94433853b019e48aa053c12304de046c18380d90456034c41180a724fe237415a911b0e2607dc211823703a63f147f78e671ff23fb438d8fda846f40f47eb90151fd2408c73b86f5046d074e0bb81d3047f00c42f7903283ef1a7c4158106814f4a8c65380a6834b046c0c1d381030d059e08d8123060e03641b78312825f04bc0b1c11b02a104be0b28167194e058c2f2801702460c1c06980d90626165c357880f042a061c49c855f034a27bc09740a7922212a47369029014e409a097c11b045604bc08d836f0456203c123823f04be1e74125818307463fd40fb9010830703ac0c1424ba0463fbc19d8f5e848f12a4a88412f825e24442548f611fe20ccc7f041a583da005c08d8105047606920c5d853031509060b18f23031508fe12f9680847b241caa0423b825208b2065c0fb2a29021e0568087015a0334360803a807f0dac065803f0b89088e4f582a10bcd085e05980b113d60a8491140cb90620dac3828d65300a12cc3a380cb13d60a842ba85770eae0b0c2f39109042e022c434421782ca0dac301959711765b04ba0878f17922184459813d2d1a581c465408b8116085c000421b825a04fc3e342078456321a0bac2cf02e905b6115816c8407117c58941d580865dda0e1c0492ee5041e38f810703d64afa067c7950a7d00ae01595770386033c74141c3851e411a0c4c5ad0c0a45aa03dc18900f606420afc01102bd06fe34f81dc837735fc11241578e0a055a00cc01909c61dec18881e70d0905e608d824d02e1057ec07877082af1d6c15241538e8a1c420a8c85700c1052605685c4828f0e741cc823d048e006a090d55b1349047608e862c81e70bc417d8e4e81230bc41728fa680eb024403a40e585ae3a92057c0af25fe0dd204ecfad05ae3ed2044c08905e2027203ac07521b1024617882d7216501d6172909c80b7425c1718f2e809b0cac17f4025807a1c243d2400187da046c04880010b1201243f696008003012408d805b0416151c04885710aea00d46438cf504de131c07282d71fea3fcc0008e6702420094287804d1fb60a7c7fb86ed03aa110c7fd8585109e45b2026c025009a0b3403a8883110a441c491825b0d961332000c26f05560a747fb8fdb0dda143438c82cd0e6e25c44b991071246000412d40e58092046c02d809119ea039414e8fdd01e616947ae40f380920ccc7f540e582360124048805b041615c480285752006131c67a854701ca0a7c079884f24a903ce17c925481cb39a41379007056e0754805884f11910246024811b0122033606682ef05c63faa066d8071dd1024608d8049010e2cac01d832f23f6046c41a86c0810f32541778d2a807700ec80482ef1ded00ee17d828a806b03940b5802f010e00f4058801b0236090434181d9041600ec24585772b7a15c42ba949519ea012458586d30bf2180c00294e701e6051c0f58435098e04ac0668091006a2c2c8868959230605240a88a7d28762b6a0a8cb0b221a18c40af4149946e287c8858a2681230124585811b10b2095453788550c2e189c29480911466443437d817915b102460488a830d522b54589851715e5051ea9280fe81e705ac1c08b3903d50396043811b005e082c01d848b0aee56f42ba870900922c2c6b280e5040203b635780fe81cb002416b842a819b033416b8f851efa17ac7ab40cd9ee63ddc2f58f54810f0fb404384c3023600bc0728329041615cc06683c3009203cc34686f123f61d5c63183bb037605ac21a979d073a07acafb83e5002a180c8cc8779276a45ca043c02f010e03b400e803481db046c07982550eae389a043c02f019a012408d80e50652011410585690ae60f0c01d80f304aa1a3437891fb0eae318c63c83bb037605ac1ce8bb301da4ffc30b925d2362298c04381c302272c2c3de8a3481db046c02483bb18c6131c42f87f5028e1b148a480ec8207054c17b40ed838628ca072c02f0416033407283c3023600ec0248b0b23f6056a072c69b30c10336105802f023600ec243980d08e6145402481490ed6046a01dc36b0f620f14418971b0a2a0822017c049023600bc01d80a98b8a08e401fc75b106212ca01dc02f0f62012408d803b007e20c4263831b1aca022c24f84972f3a040c2c5403f8092054401dc11b0076012410583130166039401f97ff027a04ac19189e30aa617d4261802f0f6202a437f80c901da5844b0387632ca21374a35843d019a0e0441987d881db58d43b8403b805e1ec4024811b00760c4c4f183230166055c21f843d02261dc2054c11b009213cc054813d091e5bd4295851301da) (ReplayFast.packedGroup 6 0x1660bf805900c102be00b8031005a002c41887810a8a018c1e9882d0efa2c8434f92e925da006c9648181035e0644b234055805a002c41883d3015e46740ea928702a208a402a40af801e00b4005883100f60f4c15680311cc620b434f806700aa04dc3e391e7249a25b2033c00f025a086c033924d048101ee005882d106200c40168b21002e1714150807b042e488c0538545015a1d14b2e94e704c20aba056c83101ae20b4053857524b202b445d86be814f2c840b280a6815b2c8490a817b014f162c1e8407d81260ad2018c0170292002c4168831005a005c34f80ad044656f435f400b86260c1c00b800b006100b601680fe80f717142b8831280c70024171835080bf0d6400b4031b03e005a016c859101e005c34f802d0b8a0c4c10b82a10eee1df494d803100be018c4188ac501ae15d4357922300fa07ac03d8a75075210d4a8b839880fb162c0b283a880c700c4016806280bf00c4016805f00c7005c42b820680bf00b42e280170626203c10b80d700621ddc3be82a10d5e488c02f84a31efe110202fc31311662f9c02f4031805a1714189801705421abc40792230ae21a7c0f08031094e4ecc562883100c60b1406b921f015e53d41d48919023d018e56285c504460df202fc3f5158900c601697cf00c60c4a016c0a700be00b400b97730062024c03e981e814f017c02a408589522444169407d805a00c402f880f0d5e035c06881cd00fa2f7c0b292228063005c02f803114aa3fbc16e8fca80c72b14418854e80bf005c0568017028600c45628135074101560bf8016806300b400b9773006201540bf4031805a017c42b8031028604dc1838229094e4484562883106320df202ccd6b00b1017e00b802d00be49cc183405f8c321854018802d00be446403180a7010a20c493140858c2a184440786af002e02140bf80d117ce488a053c857106208a49318085894e0f8c6dc405f8c3200c400b9773101e1abc370887503de128c253839b0b1605fc02cc857045100c600b9773034600b404980310546097412f8059060e4464031805f1062039a02fd1190bc60b1440786af0d3e05f45548c17052a4afc4a7899100be389c29581c707dd018e251983880bf0a5495f96cc80b35dcc02ac0d71e4a0a62018c0170fe2590c2518298805b02b400bc11b02460c1c18980d901a6036c0538017005a03fc42b880f030e0164677822d033e017c02a8e270fe205f4018945506de1e74b7e91bb024224e202ac11b158a5d74504805480bf203c08d869f00be0f2c88e96f702d638ba02fd45906dd016609183070626029c00b802d01fe215c407818703161f443e580d901b6017c2f280590d5e034c34f83cb17ce4afc10a929b02ce215202fc0db01a6036408d80630e5a02141ce805e810b09741b74063a23a44ecac5405f95562b9202cd4d300b2534c02f914c80b3318488e405580aa3e8c1d5906680ab0ef47dd40318db21b84042402d802e029c091830701b2046c016803103da03fc42b880f094e0f2c88e96f703c224e411d816080631a7c08d8123002e00b418380d301b200c42568857101e213c067822b030e1f4402c962700aa251408384a91ab6347c6a18d2318b20f545664059a7ba13ecb40403182460c1c06c8a8508d603fc4e88b0510ae4d54588402d802e029c0918313060e046c0168163255e33ba016c017014e00b407f880f094e2b140c3975d296d00b60f68123060e036408d80ff10ae08ea00bc12306260c1c00b802d00620e543e9881501b60364091811b183e110438e84470cfa1a040f281bb030652049f892a2806300b4091830701b2046c0a680a7023600c4be7917710cd00c600b8123060e00c440a8435005a0c4c08d8cef10ae2ea2018c017014e0f2a016c395002e1f4c21180a702460c1c06d854710460f2c1c383810e5a018c08c83cb034a00b47e28fd706723f32016c39f023605dc018802d04de09cc46581cd290201649f88fe28233046c0918313002e029c5e583950fa2018c08c8815088e0794183839f084603642a38823025e219c46f836f04de06940e981770059074e7ac8fcd096a2772016c2330bde00b47cd41a59f2a40847e58fef1aa24652097c8570f3d046640a81192846095c4334119ae56390c097886680c7048c053801707960e7c40a8423104610d403181191271018e09180a7002e0e7c211882300c6046667e8d1f1a8605dc8ca406382460c4cbbe869f060e03640538395002e2c845e587d107960e1c3968435073e205421180db01a6046c411855f0d0a38ac2b184ff02321b2403183eb237e01748a481fd06de09bc0bb823e80c7046c3af84ff0c5a018c398411982460c1c00b8b21102a1a7c05383cb086a1a142b18bcb072a1f44715855f062603641c3872d02320e043e980db023606940e9977d19ad074e30c8d4f00be14ac25588570ca1069600b8b21042a048c18380a717960364189811b034a50d41b741a5872a005c3e9811b032305443284119839a020c7614017814e058c09183070232079c40a811b0626111c06d8017195e0e340d28191014e5f3c8bb85968323048c18380a701b2046c0b1814d82a208b208cc123060e036408d8395029a0464112818b814e058a08cc395029a048c183872d014e0364189811b0232062c326822b10ce128c21d836e83071b1c67741198232)))) (q (q (ReplayFast.packedGroup 6 0x6f41e5822f17f61242018c7ed0236004c01780170002014c42f8441103623bc2228227017a00c4060834310a900c6009802f00a6046c0248017088208e43ad81570425004e000811b00260ca4022803119ea1724bff80b50d2e1b1c2bc4031808a046c00983290baa2c2c037803100aa0ca416d87990a02056a018c001008a088408d80130652175403791fb059e2c2c08d832900ae05c4020955f049e1b6c018405780de046c38695d5049e0044018404580260114000811b065201bc0298057002a01944008049002e217c07092b311de529c11380f50ee21b6caea836880cb014c02cc0170881015e029801300de046c01e92e70da6005caec885e80ab046c00982ce808b046c3f6873f001d00c62e382da8027005c02987ed0236004c01e828510be004c01e811b10360372009c0010092046c071885910b6004c029800f08824acc52588ef1036090c8fd8227088a307c02281e9176600c40d08955161601542d480570b0213248d88a6302de36d45884057801e06844aa811b009231f402990e10026176cb1c864f279e0a7c56b841707b60f5c78840558afe017c9ed9215036d0116024811b00b2015a018d4e70106089a00ec58127e260745318226802b003c0298013009201bc1218245078620541e2803500a9004e0298049006a0b6c21f811b001e03841e183810712217c35780130ec20d141c285af0022005434d808106521c3c2758567284600c402f89d12b662c4200ac049006a0b6c08d801310be0e14008801501c21abc3b08053087e16bc0078381068a31f400083890d420074022824f0192508cab982b6808b0f141e1805307020914381870f09b2608c0508e9704e10076024803505b6046c1c2801109c60f74007805307020d143b083c507860e2402f801d28461684122861503ad007608d838f082a16ac018824e8027005c0298049006a0b6c21f885f0236003c00083c50702007403280452b0a004c02c82fb05de0b82032c11b00ae004c1968f33104a3cda022c11b05de046c009805905f60cfc844401d90be005c0298049006a0b6c21f88550fde185c00783c507860e240e8801d0e1e1b9200ec035002e014c02482db087e217c42a8617001e0f0c1e281d1008a046c194862b18fa0e041c386db058e00743158c7d291e0cf2030c5d700c1007627596830679004e08d80130d6a0bc47a8401385f60bbc86b400f809201f4562800f0406046a007cac5001e2c2c03e811b003a0194009811b0a2a11cc24380110fb6046c0bc82d88027046c28a97290ee6056c3b58170801f003c08d807d01220af400e8053010a0b6c007843f002e000403e811b0a2a0c5c009860103a219b434d86150c2e1864324864710be21541a2836507ba0adc9c682270296017c2d085aa8123046c33f86dd2206007415e400f8236005c03e8053256619d40078041167e45c2007c3612bd6191c39d85150c02132ca07800f006e5992042c07d0236145410584730d1a082203ec053023601f400b80350ed6110203ec06f00a6046c16d807d03d24c440e49311099600dc0078671102a134416d8439087a19dc070859b09b657ac2d786df2cc901f616d8053102a046c28a807d092a11140428b590101021634e83f10b35020608d8b0b22f605c203ec053102a046c28a8017088a0c5c899869d16162d640b8407b80f60394757407b85ca0bc474d406781220272031c0f31d5d018620a805f80be0bec225405fa19e0bbc7a5402d805a0b9416b90c280b30bec17790c680af3cac1788f4680ab046c9608837161655d40b8403f845e00fc367405387da037a018d4352c5900b684882f1214d005e26180008017002c0168017005300d402b401780be002e005877d005a005c0188831105a015401485710aea035c068806300a614ac040801a80a7005c016800b0efa20c4416802900a600c434f805900c20d32031cb210bca029c100406190ce15c4be787fb00c64fd4478405990ce034406b85711642050c09582a11942080405380592f9e07ec03080639696113c25f40618ae253d202cc867045207ac96d8a75015612fa029c031021a1acc42b80528053054400b802910ce019cbe7813a803f1f9c00f4029802e1714bb9802900aa018c005882d106200c43be8777005a2c84acb9287285e01f443384eb0f020f346d7929b090212dc1f28059010a08440bf40598efa1ddc34f8d9325da1b94130801a8053005c01885cf00aa018c2e2800b105a1ddc0168b212ee6025c2958413132201640308857096e05fc99c86bd005213dcb39914a80b3002c01885cf00aa005c2e29773012e14ac2b0805909020ad2033c22902fd016642984f524be02ec0bf4055801620c4018802d002e01ec02a87212cba24fc377878107a614e427a9561014a36ba02ac07b001620b441880310eee00b400b80552cba0f3488c967300b20e241d0808530ae526c5324055802e01ec02a977280b3173c731877d1642035c068813f025a02b4250820080ab1c94005807b1cc620b44188031005a1a7c156878107a601542ba80670a8901560058831005a01ec1e687810eee1b84a1a872500c202bc02a80cf00b102be39186e1028249841ce405980161ddc370943500f61c9400b805500b202bc04240cf802e00c4016800b10621e042a280af010a018c1e9877d1642068cb2381c702fd) (q (ReplayFast.packedGroup 6 0x2c2c03f8ad708da04a4886844d146625740dc8ac480ff1fc4253807700fe027c0f181f50016005a04fc1ab094e370410791e3026e04ac2e2409b8d5e17849bf869b0c8e134cb608a331e1a3a8456b87f100ee06acb7f4057812a2a1402485cf01fe48a447781e506e6015c58585e10d364964a7886470f624c341e3922106c6064c26a4057962228cc07f910d1c5a256456288f31bee015a04ac049012a027c585409581362b9458880490b9e03fc886895912ba460c4a880a115ae020404a92db158a1044b5487c30e665a840e740a183362b04074913924cd026e050809b16150286024809fa6fe020204dcb11009244344ac918308e203a489c96d0809303fc0248a8501362b5c040809f161605f400b409f81362b5c07f804900622a145888af50c7244344ac895d2306254404e8ae523c21144226860d162e2b1404f8a9b25c240c204fc44f0925027658880ff00922a14886895d12a2020457a84a325b62b1420896a90f864b840e780930a2211ec75b409b962200c407f804902b9025eaa78006800300045044091800205b2045c001132d01ce0008072808f0004023404f8002013a043c001050d01fe000807e810b000407840818002500203ec00115e101ee00084b680ef00046b040758002344a038c001238d008e000802280df0004131406d800208aa033c0010449019613791e912ad016604f851101350146525844500a22eca015c219265a45a4003c00115da001c0158b16800f11440034049800221a4015c02b006101060009283250100ae42b8b1100562bd431f81ed0d4601042538b0b02522b5c88685df1466526c3f3819912ba183c99b89510a16415a020c001000e1134562844f0d4600ac42b81ed0d5e2bd45858129221a177c3448651146625644ad895d00e2107489f895124d62a6c7a1944315ae06ac3f88d6108de37d40b4811d09262bfa015c02b0d3a215c407800703da2bd458881291466107402487d32582113c091815915fe474c2db868b0c32340c0388ad71536129c02040498002001c21180f08057000442b8007084607b457a92e1162204a40158ad70356129c0788041901e20449608875089e0c3a015ca33083a203c3f3846d089a066456287d3258200ac1b983df11ee492c4568d4d25a100ae519841d089a2b14236863f0fce05cc1a78a3302460f3c57f816f1a1e49b4bd340078056001c6b4402b80562c5a003c0010d6621a45728041245223bc1b9803115ea0124003920300ae4b64ac34007800e01263598ae515ea00a42db804915fd001e0008ae5008248a401886b311de0dccbe78af52b0e2564479800700ae4b1c1b181cb0e2a0e3407d80f7026e5184a8a9341031d015ea4d82eb1465001e000958712ba25444ac893524521acc25288ef103618fc6b093ff1aba526c3f187eb0fde03a407d813902621ffc4018b05000e1ee4285935715a22bfa020c9d100022b943598af50b7a00c4b8f896511361294b8c80e923fe049c077806c80572b9401589d1006201046be9372808301040188d951d6a28ca015cae51046005c25288ef2f9e079440d82191a3230d4b52840f2512536cc35932329a65d4c06a81a90196457448c81472bda0ddc11c870b026600ac54d4055800248e2029cb990589012600084a503ca206ca2289390a72344c30e85e50bc612dc07e94230b2a1382022c6db0fa20b0412486230daa139c128815280830004bec403f800208b201ac033006e08e2018c00115d900be00080770b763092014caf5160a16c4588401d8002219a00ac35708f644b2007c001002a02a40078329002e1a7c418801989c6160200bc00110d1003e000800f002b0b6c41888688027000411580cc801f00044348001002a138c007826306d6004c121870d106220ac07085810d0a1dec27581e51766607400e8086802b0004419886880270004bf2400f86d6145400780130d360772009c36b0a2a003c0df815f0995003e16d88310d1a0824b8940058952000600b87ed0032000400a83ed00a6004c08d92b30882292c014800506ce0ca48fd8580800b1fb402980190002005422083ed23f61fb4029801900020054959811b0052292c007858106524384002402d9ea60bc479b402980321fb4029800107da003c1c9811b00920004105800598fa004c0028ad7081a28ca000c019023600044c580b30ee21b6c27883ed00260d9c00c87ed00a643840028b1114662b5c31d86fb2d562c5a000c029005a1fb4000885e805b00640298013023601bc1b38017088253f489983c5022900a6029803500b1000602981f3006a046c0298499003200f4aec85f51036111c00994fd0d0221640f98f830092000403a813d028a04ac0c292a307860ca4033802d053e1f1c92e8013000a046c0148112805b022408d4029805a06cc03d40198092005c01880190052014c0188019102a307c009800504724b0445d802f079500660008013007e08e40a2811b06460c4c01880b300a62c840098005023600bc9598a4b07960d242bc95a3003222ea01fc031023600fc0ab802f079900fe04580128063005c0298ac50002004c002811b005e4acc525803f0d9e08bc11c818d0bee4c241af40138236004c00b802f0062014c22094c5017a181c000803110ba014c009802f002e5314a828441017a2054a6e88590092046c11c905b0cb6) (ReplayFast.packedGroup 6 0x172017c0ff005201fc16d802f0172215c039402f8052001403f8021022e396436382db005e1a0405e8385152900be0148005004201fc08b8e590d8e176c03084f50d5a038416d8023130e0124014802100fe045c72c86c7003900a600297ff007a001403f8079007601bc02c882d0ae24aac1ba8025016200bc00180290339016601d806f00f2001403f80230aba01ac415847c80775254278873f0b961b6401d404f80b2013a03cc00525cd01ce03f823900460b6c3a5883706d6138c00282c900960734045806d03ca16fa038c427004d016657a91cb2afe0162035c023106e203c07f406380fa040a027c7092afe1e249d3804c808f0f14265403b804620dc8998813048a028a017c9390a725c3a014c055005100ae13382ef0511008e00288350d3a1a7c01593db004616a434c866f00425ffc0238af5009e012c16d864f005e109c08b9257007614a40368095003900be010804715ea5ffc2d493db009e012c327852b0a4e026427a8a9b005e106c63e404f859e0a9c154852a808f16f40da402b906a1a6434f80052ffe013c03c8046804701c4061802b106a008c0408238804700ac0118063029e01aa031c8330046024c41a845500e1008e34e869f27b601c441a802b0d32008c419805f0296030c01d40238cde19c434f869d0d3201c401588351066001406182ef00c60bec9ed802100e66054062810f08b2113c0b88abd15c240247c080231b11017e061981502e2021c01d402b906a01c4061805f08c200ac15381c280571a7434f8071018611849ed820505f643d404d852b005643e204dc07101861184049805e80e300c434f80052ffe1a6403f802106b620d402586870ce219b40308b11024a3ba4074806d296201c4941407589d201d2048c1e50121025e00297fe811b023411e409583fe167442a4081810201aa049c2a9038502060a781a680ff001403540779aca002a034c02106b600c2032c67300de0612000c00102050046384875b0596163c008806f04a5015e41a802680ab215c07f405380da00ea028c1f90025012e01f803a80931e2c2c94045a846169a01cce59004100ae2888af4804f171463980270d8100864e880058062012c5728049162200ac07f80050c7600e457f868b101e1adc4ac9183126a0084713879100a22a1404091e108e211340be860b01d22b149ea8811160a508c118844f0089014607f802b101e00140108e270f221fc4024803915fe2c44345863b0d6e2574935895b227e24c44ac893500621abc00381ab00a628cc20e8d6f160a14d42d693d5297213bc30580e917c2083c58586710aaa2efc2f581888043012401c8aff16221a2c07f863b0d6e2574935895112b223cc018804b15ca043456b850908da598482b8a850dd6001c2819857146660f46f4802114ad012e0248b1101fe001431d803100722bfc345810d00962a1400397df11de140c5198373083a1adc4ac895d11e62544935805515ae1f9c6f78199307a59846f4805107c101560248b1100962a1407f803915fe01dc963879101d203ec3108b0480970124588802b01fe001431d803100722bfc345880f0a12020435b8ad712ba389c0be92db12a21e445858ac5013a1f0c20881890ffa012c58240058062012458880ff000a12942518a850a122b5a002c085006211ac01c8aff00922c4434580ff021a00145428007094e615c2818ad71466066431e86b712b22574479895124d6295c6f78bbf1d2a5984028c6eb004100160188ae508d600e457f804916221a2c0f681df089e00144d4805124ea28ca028c46b006200e457f804916221a2c0159287161618d488692d312b62a6c89f809304a2510c0e0855a809303fc42b802b81fe2c5c0248a85000e04a451980170056553c56b8695033210343f38b0b28da00c44ca847508a223cc18a8ae4809301245198655002d012658b803126e600c423d8031162e21fc20e819701fe012456b8df703b258ec956816f075a0152024c031162e10740d880810d521f9c0248b0b0bbe0254a238507259626540348af50992252c2e9901e809300e458b80310fce03fc006887f032e117440d81b10102190c35486af0bc21a5432286c7262622d448b81f1282e509cb8381d90cbe2c141a58055064e1a14710870b14ae150411a92fb11ee23cc4568877132a5bec3048eb2807300e407f804910ae2c5c43f80308073012434b85d101fe1abc40d803916161784322896f25da014474c806515ae1fc4251838100ae44ec8fc810880cb00e458580492b2e28cc07f8697012e206c4b78b050c8a2a1498988b52e710146024805101fd010e0218ac4807303fc024803900a3215c5628b170087116c018403980fe03fc024809b15ae5a34251924100724d0491b4039ad1a128c92087611bee07a4340867d1036307c1c086970ba21abc07c879700a2156433185930a8a076cb2e91fd0072010c3ae815500ca2a6a04dc0ff00921a5c04b95971466026c8c188f3012a268448e803102022a1204dc0492b2e28cc4ca809581fe1f9c206946d10ae2c5a03fc5df0092565c51980ff0c8617443258857162e1ef494f8ac500ae2b5c888840d0fce511c4cf92cb00d21324b37852903322c1427786a510ed015e3f8968d094637dc1c092410d0207a43b384d70212567c9a040498062015c5728095150a012458880ff0136))) (q (q (ReplayFast.packedGroup 5 0xc400180eb00062c4409481ed01fe0014010806d0836101c54d8ad728ea4b6c57a81ad15c9000e00b8b1102520084001959b00122e92001cb110c760084000812300062bd400586bb221a16d458582d51609002e010800992ca247494a4003804216f400a4001801e01fc00180090472002c194870f000200d433080c6801f01fc0018009000a003a005c00300fe002416d80230032002a007c0550095002e03f8003001208e4000800b18fa00d4129806f049e109c01580e105b6001401180550096198404187f9001e20ac1b580470216006c9a88052801f017c016400b800601fc00482390e1a000c0354009801202cc0008005037900260768001000601fc18984270aba00140118089105644240de40038012000c2294009906201fc004800b009a31e403482750ff20b8c3c34003801601fc0048001000a008c40a800f043a1c2403780110026000c1dd92ed0a861e22001c1e9043a01bc3848037049e0a743ad80b9017e1a1430e861b0bc607140019321004a1764022801c804b1c2428d861b0042458c6bd8069032a337a009c00f0e12000401b824f043a0234303807f0012001402a802e802300040078709006e093c03f8009000a008402a801115ea026401f802f0a7a0442008c0550012008403f8b110b7a004402d82ef05ae3c7a008c503001e1c240008037049e08740048005004655fc00886611f520232008d3210c0d003e03f800900ad002e03f80090002008c03840099aca0004019800500fe008c04b800b0ae215d42b28065004a109c001800915ea0b5c33e867b1b8a37242868478800301540078001000a004403b97fe8023004440a8001000a01fc01183230626278c009876501221a12009c00100fe0c4c4f183230022008c40a85ae8023000403f83e7001e000400284b900165ffa007c00100fe008c0138238800303fc0008029000a01fc011880f10ae003c41b87770022004c036853d00710046384929b000e000c01d8075002100ee00380030e124a6c357802f033e193c31684f70dca1edc245808a805f00fc066400180520014010807f004600bc384957f0f12318c1dd91d50076215c000811700a26002000c03b10ae00bc014807f2afe318c1dd80230e121e248ea8759105a146c00285d7152a01240f293b31e2e000201dc03b005e00a403f957f18c60eec01187090f1247543ac882d0a36001402481e5007a175c54a8f1700c500f6017802900fe55fc01e803a809300bc014807f2afe0014009803d8d8e033201dc02f005201fcabf8c630776008c384878923aa1d6428d80050042045c05b980103f2004c03386c50cc2013c9ed925727f6) (ReplayFast.packedGroup 3 0x3c0d587f1041a3ae41ab846f08a2400458b8085001200048dd800a801f00c457280050042000c0f68129162228cc31e8ad7080a11b43f3835702e5003600181ed025228cc07f8005162200c401084a715ae0d5c00f4005800607b400281291465001607f8857162e010c0188003000a35f443f400595ae00c49c480208007000c56b8a850062456c01040038062000c58b887f00422a14006800501fe4b6c9b9400b821a0412004c10d02e9001e086803e800b0434033400380622a1401080ff10ae000cb368a3280031fc4253807b0f2e1e540d580071ade00044089681061e4c440208dc1007e0e0c04780fc8007)) (q (ReplayFast.packedGroup 1 0x1400181ed01fe04a45198007001a0004be7986b2406536c15d879115ae03a41ab8475068e491a000c00d000a000c0f681290042001c07f803115ca) (ReplayFast.packedGroup 0 0x310042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42327 : (runProg 6 (evenMask 217) (s42327,get4 s42327 0) p42327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h60 h64 h78 h87 h92 h94 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have good : Claims4 f s42327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3076 60),(R Z7335 u16 16),(R u1 Z3 1)⟩,⟨Z761,Z4848,Z761,Z761⟩,⟨(R u60 Z1417 60),Z5662,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2206,(R Z6552 u92 92),Z2206,Z2206⟩⟩,⟨⟨Z174,Z3341,Z7496,Z174⟩,⟨Z998,(R (R Z5066 u14 14) u78 78),Z998,Z998⟩,⟨(R u23 Z1583 23),Z6012,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2326 109),Z6782,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3585,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1125,(R (R Z5170 u14 14) u78 78),Z1125,Z1125⟩,⟨(R Z1833 u97 97),Z6178,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2551 113),Z6934,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z499,Z3814,Z499,Z499⟩,⟨Z1281,Z5373,Z1281,Z1281⟩,⟨Z1994,Z6374,Z1994,Z1994⟩,⟨Z2779,Z7114,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3153,(R (R Z7358 u16 16) u92 92),(R u1 Z37 1)⟩,⟨Z822,(R (R Z4905 u14 14) u78 78),Z822,Z822⟩,⟨Z1434,(R (R Z5748 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u107 Z2235 107),Z6630,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z191,Z3417,Z7586,Z191⟩,⟨Z1021,(R (R Z5089 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1610,Z6050,Z1610,Z1610⟩,⟨(R Z2381 u78 78),Z6812,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z372,Z3632,Z372,Z372⟩,⟨(R u23 Z1151 23),Z5198,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1876,(R Z6236 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z6966,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3864,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1308 30),Z5402,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2044,Z6420,Z2044,Z2044⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7192 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3236 u64 64),Z7398,(R u65 Z69 65)⟩,⟨Z922,Z4942,Z922,Z922⟩,⟨(R Z1513 u94 94),(R (R Z5824 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2251 43),Z6694,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z244,Z3491,(R Z7647 u92 92),Z244⟩,⟨Z1076,(R (R Z5121 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u128 Z1660 128),Z6086,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 Z2477 128),Z6858,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z392,Z3707,Z392,Z392⟩,⟨(R u23 Z1167 23),Z5257,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z1931 109),(R Z6276 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),(R Z6996 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z593,(R (R Z4753 u14 14) u78 78),Z593,Z593⟩,⟨(R u30 Z1326 30),Z5454,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2076,(R Z6456 u92 92),Z2076,Z2076⟩,⟨(R u60 Z2960 60),Z7279,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7430,(R u65 Z127 65)⟩,⟨Z972,Z5012,Z972,Z972⟩,⟨(R u30 (R Z1540 u14 14) 30),Z5976,(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u45 Z2309 45),Z6742,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z296,Z3546,(R Z7695 u92 92),Z296⟩,⟨Z1102,(R (R Z5140 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1776,Z6124,Z1776,Z1776⟩,⟨(R u113 Z2512 113),Z6915,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3762,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1238,Z5352,Z1238,Z1238⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7060 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4787,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1384,Z5598,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6502,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2998 u124 124),(R Z7312 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3108 45),(R Z7339 u16 16),(R u1 Z9 1)⟩,⟨Z773,Z4861,Z773,Z773⟩,⟨Z1421,Z5685,Z1421,Z1421⟩,⟨(R u43 Z2222 43),(R Z6560 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3357,Z7508,Z178⟩,⟨Z1002,(R (R Z5072 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u23 Z1587 23),Z6020,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3601,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1133,(R (R Z5178 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1843,Z6188,Z1843,Z1843⟩,⟨(R u113 Z2555 113),Z6941,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3830,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1287,Z5377,Z1287,Z1287⟩,⟨Z2017,Z6384,Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z7135 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3179 u64 64),(R Z7371 u16 16),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R (R Z4910 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1471 30),Z5769,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2239 107),Z6646,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3433,(R Z7595 u92 92),(R u1 Z195 1)⟩,⟨Z1028,(R (R Z5093 u14 14) u78 78),Z1028,Z1028⟩,⟨(R Z1619 u87 87),Z6058,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6821,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z380,Z3639,Z380,Z380⟩,⟨(R u23 Z1155 23),(R (R Z5204 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1885,(R Z6244 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z6972 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3875,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1312 30),Z5410,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2049,Z6428,Z2049,Z2049⟩,⟨(R u49 Z2908 49),Z7216,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3241 128),Z7406,Z88⟩,⟨Z927,Z4950,Z927,Z927⟩,⟨(R Z1517 u94 94),(R (R Z5848 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2272 107),Z6716,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z270,Z3498,Z7664,Z270⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5126 u14 14) u78 78),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨Z2483,Z6871,Z2483,Z2483⟩⟩,⟨⟨Z396,Z3715,Z396,Z396⟩,⟨(R u23 Z1173 23),Z5270,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1953,(R Z6284 u16 16),Z1953,Z1953⟩,⟨Z2681,Z7018,Z2681,Z2681⟩⟩,⟨⟨Z606,(R (R Z4758 u14 14) u78 78),Z606,Z606⟩,⟨Z1353,Z5473,Z1353,Z1353⟩,⟨Z2082,Z6470,Z2082,Z2082⟩,⟨Z2978,(R Z7296 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7440,Z141⟩,⟨(R (R Z985 u81 81) u87 87),Z5023,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z5984,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 Z2313 109),(R Z6767 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3555,(R Z7759 u92 92),Z300⟩,⟨(R u30 Z1106 30),(R (R Z5147 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1780 u97 97),Z6138,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2523 49),(R Z6920 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3769,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5357,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1981,Z6336,Z1981,Z1981⟩,⟨Z2734,(R Z7065 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z664 109),Z4792,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1399,(R (R Z5621 u56 56) u120 120),Z1399,Z1399⟩,⟨Z2172,Z6516,Z2172,Z2172⟩,⟨(R u43 Z3018 43),(R Z7317 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3137 109),(R Z7347 u16 16),(R u65 Z20 65)⟩,⟨Z808,(R (R Z4872 u56 56) u120 120),Z808,Z808⟩,⟨(R u60 Z1426 60),Z5715,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2226 107),Z6610,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z183,Z3375,(R Z7568 u92 92),Z183⟩,⟨Z1006,(R (R Z5078 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1591,Z6034,Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6796 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z356,Z3613,Z356,Z356⟩,⟨(R Z1142 u94 94),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,⟨Z2574,Z6948,Z2574,Z2574⟩⟩,⟨⟨(R Z510 u78 78),Z3848,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1296,Z5385,Z1296,Z1296⟩,⟨Z2026,Z6394,Z2026,Z2026⟩,⟨Z2787,(R Z7175 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),(R Z7375 u16 16),(R u1 Z45 1)⟩,⟨Z894,(R (R Z4916 u14 14) u78 78),Z894,Z894⟩,⟨Z1492,(R (R Z5784 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u43 Z2243 43),Z6662,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,Z7623,(R u65 Z225 65)⟩,⟨(R Z1037 u92 92),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1624 u87 87),Z6070,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6829 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z384,Z3672,Z384,Z384⟩,⟨(R u23 Z1159 23),Z5211,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1889,(R (R Z6254 u16 16) u92 92),Z1889,Z1889⟩,⟨Z2626,Z6977,Z2626,Z2626⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨(R u30 Z1318 30),Z5417,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2054,Z6436,Z2054,Z2054⟩,⟨(R u113 Z2928 113),Z7227,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3252,Z7415,(R u1 Z101 1)⟩,⟨(R Z933 u81 81),Z4960,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u30 Z1523 30),Z5956,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R Z2294 u124 124),(R Z6721 u92 92),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z277,Z3512,Z7676,Z277⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5131 u14 14) u78 78),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R Z1756 u33 33),(R Z6108 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2495 49),Z6889,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z400,Z3733,Z400,Z400⟩,⟨(R u23 Z1204 23),Z5302,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1962,Z6298,Z1962,Z1962⟩,⟨(R u49 Z2699 49),Z7031,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1358 u94 94),Z5481,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2090,Z6478,Z2090,Z2090⟩,⟨Z2990,(R Z7301 u16 16),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z161,Z3320,(R Z7451 u92 92),Z161⟩,⟨Z990,(R (R Z5043 u56 56) u120 120),Z990,Z990⟩,⟨Z1575,Z5998,Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R Z6773 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3561,Z7808,(R u23 Z320 23)⟩,⟨(R u30 Z1110 30),(R (R Z5156 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u43 Z1789 43),Z6150,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6925 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨(R Z1253 u120 120),Z5363,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1985,Z6352,Z1985,Z1985⟩,⟨(R Z2758 u56 56),Z7089,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z747 u16 16),Z4798,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1404,(R (R Z5648 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2178,Z6526,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R Z7324 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3145 109),(R (R Z7354 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z812,(R (R Z4894 u56 56) u120 120),Z812,Z812⟩,⟨Z1430,(R (R Z5734 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z6618,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z187,Z3392,Z7573,Z187⟩,⟨Z1014,(R (R Z5083 u14 14) u78 78),Z1014,Z1014⟩,⟨Z1602,Z6042,Z1602,Z1602⟩,⟨(R u109 Z2358 109),Z6802,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z363,Z3617,Z363,Z363⟩,⟨(R Z1146 u94 94),(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1867,Z6220,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6961 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3860,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1304 u81 81),Z5396,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2035,Z6408,Z2035,Z2035⟩,⟨(R Z2834 u120 120),(R Z7183 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R Z7388 u16 16),(R u65 Z65 65)⟩,⟨(R Z907 u17 17),Z4921,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1506,(R (R Z5807 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u43 Z2247 43),Z6676,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,Z7639,(R u65 Z232 65)⟩,⟨(R Z1041 u92 92),(R (R Z5117 u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1630,Z6078,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6842 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z388,Z3684,Z388,Z388⟩,⟨(R u23 Z1163 23),(R (R Z5243 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1918 109),(R Z6266 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,(R Z6982 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R Z588 u16 16),Z3886,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1322,(R (R Z5439 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2062,Z6444,Z2062,Z2062⟩,⟨Z2946,(R Z7238 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3294 128),(R Z7424 u92 92),(R u65 Z117 65)⟩,⟨(R u23 Z954 23),Z4991,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u30 Z1530 30),(R Z5966 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2301 45),(R Z6732 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z289,Z3525,Z7683,Z289⟩,⟨Z1098,(R (R Z5136 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1771,Z6116,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨Z1213,Z5321,Z1213,Z1213⟩,⟨Z1967,(R Z6310 u92 92),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z7053 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨Z1362,Z5489,Z1362,Z1362⟩,⟨(R Z2100 u120 120),Z6486,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2994 u124 124),(R Z7305 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z166,Z3324,Z7479,Z166⟩,⟨Z994,(R (R Z5058 u14 14) u78 78),Z994,Z994⟩,⟨Z1579,Z6006,Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R Z6777 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z333,Z3579,Z7833,Z333⟩,⟨Z1114,(R (R Z5164 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u107 Z1819 107),Z6160,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6929 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3800,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1275 u17 17),Z5368,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1990,(R Z6362 u92 92),Z1990,Z1990⟩,⟨Z2769,(R Z7108 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z752,Z4806,Z752,Z752⟩,⟨(R Z1410 u92 92),Z5655,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,(R Z6542 u92 92),Z2202,Z2202⟩,⟨(R u60 Z3067 60),(R Z7328 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u60 Z3077 60) u64 64),(R Z7336 u16 16),(R u1 Z4 1)⟩,⟨Z764,Z4849,Z764,Z764⟩,⟨Z1418,(R (R Z5668 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u43 Z2212 43),(R Z6554 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z175,Z3351,(R Z7502 u92 92),Z175⟩,⟨Z999,(R (R Z5068 u14 14) u78 78),Z999,Z999⟩,⟨Z1584,Z6014,Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z6783 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z348,Z3591,Z348,Z348⟩,⟨Z1127,(R (R Z5171 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6936 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z500,Z3816,Z500,Z500⟩,⟨Z1283,Z5374,Z1283,Z1283⟩,⟨Z1995,Z6378,Z1995,Z1995⟩,⟨Z2780,Z7115,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3158,(R (R Z7359 u16 16) u92 92),(R u1 Z38 1)⟩,⟨Z823,(R (R Z4906 u14 14) u78 78),Z823,Z823⟩,⟨Z1466,(R (R Z5757 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z6634,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z192,Z3418,(R Z7589 u92 92),Z192⟩,⟨Z1022,(R (R Z5090 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1611,Z6052,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6813,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3633,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1152 23),Z5200,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1879,(R Z6238 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3866,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1309,Z5406,Z1309,Z1309⟩,⟨Z2046,Z6422,Z2046,Z2046⟩,⟨(R Z2839 u87 87),Z7194,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,Z7399,(R u65 Z70 65)⟩,⟨Z923,Z4946,Z923,Z923⟩,⟨(R Z1514 u94 94),Z5826,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6696,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z247,Z3493,(R Z7648 u92 92),Z247⟩,⟨Z1077,(R (R Z5122 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u128 Z1661 128),Z6088,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2478 128),Z6863,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z393,Z3708,Z393,Z393⟩,⟨(R u23 Z1168 23),Z5258,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 Z1936 109),(R Z6278 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2678 u124 124),(R Z6997 u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z596,(R (R Z4755 u14 14) u78 78),Z596,Z596⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨Z2077,Z6464,Z2077,Z2077⟩,⟨(R u60 Z2962 60),(R Z7293 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R Z3313 u124 124) 128),Z7432,(R u65 Z128 65)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨(R u30 Z1541 30),Z5978,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2310 45),Z6758,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3547,(R Z7742 u92 92),(R Z297 u78 78)⟩,⟨(R u30 Z1103 30),(R (R Z5143 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1777,Z6126,Z1777,Z1777⟩,⟨(R u113 Z2515 113),(R Z6917 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1239,Z5353,Z1239,Z1239⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R Z7062 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4788,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1385,(R (R Z5604 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6506,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7313 u16 16),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3115 45),(R Z7340 u16 16),(R u1 Z12 1)⟩,⟨Z774,(R (R Z4864 u56 56) u120 120),Z774,Z774⟩,⟨(R u60 Z1422 60),Z5692,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2223 43),(R Z6562 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z179,Z3359,(R Z7523 u92 92),Z179⟩,⟨Z1003,(R (R Z5075 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1588,Z6022,Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z6789,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3602,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1134,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1847,Z6190,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6942,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3843,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1290,(R (R Z5378 u56 56) u120 120),Z1290,Z1290⟩,⟨Z2018,Z6386,Z2018,Z2018⟩,⟨(R Z2784 u120 120),Z7149,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3185 128),(R Z7372 u16 16),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),(R (R Z4911 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1473 30),(R (R Z5770 u56 56) u120 120),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2240 107),Z6654,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3434,Z7607,(R u1 Z200 1)⟩,⟨Z1031,(R (R Z5094 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z1620 u87 87),Z6060,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6823,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z381,Z3641,Z381,Z381⟩,⟨(R u23 Z1156 23),Z5206,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1886,(R Z6246 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6974,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3878,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1313 30),Z5411,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2050,Z6430,Z2050,Z2050⟩,⟨(R u49 Z2911 49),(R Z7217 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3242 128),Z7407,(R u1 Z89 1)⟩,⟨(R Z930 u81 81),Z4951,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1518,(R (R Z5864 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u107 Z2273 107),Z6717,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3500,Z7665,(R Z272 u14 14)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5127 u14 14) u78 78),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1742,Z6096,Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z397,Z3716,Z397,Z397⟩,⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z1955,(R Z6286 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z7023,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z609,(R (R Z4759 u14 14) u78 78),Z609,Z609⟩,⟨(R (R Z1354 u92 92) u94 94),Z5474,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2084,Z6472,Z2084,Z2084⟩,⟨Z2979,(R (R Z7297 u16 16) u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z158,Z3317,Z7442,Z158⟩,⟨(R Z986 u81 81),(R (R Z5032 u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1572,Z5986,Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3557,(R Z7760 u92 92),(R u23 Z308 23)⟩,⟨Z1107,(R (R Z5149 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1781 u97 97),Z6140,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2524 49),(R Z6921 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5358,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,⟨Z2754,(R Z7066 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z665 u78 78),Z4794,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1400,Z5630,Z1400,Z1400⟩,⟨Z2175,Z6518,Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7320 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3139 109),(R Z7349 u16 16),(R u65 Z21 65)⟩,⟨Z809,(R (R Z4879 u56 56) u120 120),Z809,Z809⟩,⟨Z1427,Z5716,Z1427,Z1427⟩,⟨(R u107 Z2227 107),Z6612,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z184,Z3376,Z7570,Z184⟩,⟨Z1007,(R (R Z5080 u14 14) u78 78),Z1007,Z1007⟩,⟨(R u23 Z1592 23),Z6036,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2337 45),Z6798,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z357,Z3614,Z357,Z357⟩,⟨(R Z1143 u94 94),(R (R Z5185 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1856,Z6210,Z1856,Z1856⟩,⟨Z2575,(R Z6949 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z511 u78 78),Z3854,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1299,(R (R Z5386 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2028,Z6402,Z2028,Z2028⟩,⟨(R u23 Z2807 23),(R Z7177 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3196 128),(R Z7379 u16 16),(R u65 Z62 65)⟩,⟨(R Z904 u17 17),(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1503,Z5788,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6664,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,Z7628,(R u65 Z226 65)⟩,⟨Z1038,(R (R Z5101 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1625,Z6072,Z1625,Z1625⟩,⟨Z2435,Z6833,Z2435,Z2435⟩⟩,⟨⟨Z385,Z3674,Z385,Z385⟩,⟨(R u23 Z1160 23),Z5215,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1890,(R (R Z6256 u16 16) u92 92),Z1890,Z1890⟩,⟨Z2628,Z6978,Z2628,Z2628⟩⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,⟨(R u30 Z1319 30),Z5432,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2056,Z6438,Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R Z7228 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3255,Z7417,(R u1 Z104 1)⟩,⟨(R Z934 u81 81),(R (R Z4962 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u30 Z1524 30),Z5958,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2298 45),Z6725,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z283,Z3517,Z7678,Z283⟩,⟨Z1095,(R (R Z5132 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1768,Z6110,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z6895,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z401,Z3735,Z401,Z401⟩,⟨(R u23 Z1206 23),(R (R Z5303 u56 56) u120 120),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1963,Z6300,Z1963,Z1963⟩,⟨(R u49 Z2700 49),Z7032,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4766 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5482,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2093,Z6480,Z2093,Z2093⟩,⟨Z2991,(R Z7302 u16 16),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z162,Z3321,Z7463,Z162⟩,⟨Z991,Z5045,Z991,Z991⟩,⟨Z1576,Z6000,Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R Z6774 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z328,Z3572,Z7815,Z328⟩,⟨Z1111,(R (R Z5160 u14 14) u78 78),Z1111,Z1111⟩,⟨(R Z1807 u33 33),Z6152,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2528 49),(R Z6926 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3794,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1254,Z5365,Z1254,Z1254⟩,⟨Z1986,Z6354,Z1986,Z1986⟩,⟨Z2759,Z7100,Z2759,Z2759⟩⟩,⟨⟨(R Z748 u16 16),Z4802,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z5649 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2195,(R Z6537 u92 92),Z2195,Z2195⟩,⟨(R u107 Z3045 107),(R Z7325 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 Z3147 109),(R (R Z7355 u16 16) u92 92),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z813,(R (R Z4899 u56 56) u120 120),Z813,Z813⟩,⟨(R u60 Z1431 60),(R (R Z5743 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2232 107),Z6620,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z188,Z3399,Z7574,Z188⟩,⟨Z1016,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120),Z1016,Z1016⟩,⟨Z1604,Z6044,Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z6806,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z365,Z3618,Z365,Z365⟩,⟨(R Z1147 u94 94),(R (R Z5192 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1870,Z6222,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6963,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3861,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1305 u81 81),Z5398,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2038,(R Z6410 u92 92),Z2038,Z2038⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7184 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),(R Z7389 u16 16),(R u65 Z66 65)⟩,⟨(R Z908 u17 17),Z4932,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1507,(R (R Z5812 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6678,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,Z7641,(R u65 Z233 65)⟩,⟨Z1042,(R (R Z5118 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u30 Z1636 30),Z6080,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6843 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z389,Z3688,Z389,Z389⟩,⟨(R u23 Z1164 23),Z5247,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1924 109),(R Z6270 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z6988,Z2670,Z2670⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4733 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1323,Z5443,Z1323,Z1323⟩,⟨Z2064,Z6450,Z2064,Z2064⟩,⟨(R u60 Z2949 60),Z7240,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3300 128),Z7426,(R u65 Z118 65)⟩,⟨(R Z960 u17 17),Z4992,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u30 Z1532 30),(R Z5968 u16 16),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z292,Z3536,Z7685,Z292⟩,⟨Z1099,(R (R Z5137 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1772,Z6118,Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z6906,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1215,(R (R Z5323 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1970,(R Z6312 u92 92),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z7054 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4772,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1365,(R (R Z5504 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2101 u120 120),Z6488,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2995 u124 124),(R Z7307 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z167,Z3326,Z7480,Z167⟩,⟨Z995,(R (R Z5060 u14 14) u78 78),Z995,Z995⟩,⟨(R u23 Z1580 23),Z6007,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z335,Z3581,Z7835,Z335⟩,⟨(R u30 Z1115 30),(R (R Z5166 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z1827 107),Z6162,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z6930 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨(R Z1276 u17 17),(R (R Z5369 u56 56) u120 120),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1991,(R Z6364 u92 92),Z1991,Z1991⟩,⟨Z2770,Z7110,Z2770,Z2770⟩⟩,⟨⟨Z753,Z4808,Z753,Z753⟩,⟨(R Z1411 u92 92),Z5657,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,(R Z6546 u92 92),Z2203,Z2203⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7329 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3078 60) u64 64),(R Z7337 u16 16),(R u1 Z5 1)⟩,⟨Z767,Z4851,Z767,Z767⟩,⟨Z1419,Z5670,Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R Z6556 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z176,Z3352,Z7504,Z176⟩,⟨Z1000,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),Z1000,Z1000⟩,⟨Z1585,Z6016,Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z6785,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3598,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1128,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1840,Z6184,Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z6938,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z501,Z3817,Z501,Z501⟩,⟨Z1284,Z5375,Z1284,Z1284⟩,⟨Z1996,Z6380,Z1996,Z1996⟩,⟨(R Z2781 u120 120),Z7116,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 Z3176 30),(R (R Z7360 u16 16) u92 92),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R Z4908 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1467 30),Z5761,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2237 107),Z6638,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z193,Z3420,(R Z7592 u92 92),Z193⟩,⟨Z1025,(R (R Z5091 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1614,Z6054,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6814,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3635,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1153 23),Z5201,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1882,(R Z6240 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1310,Z5407,Z1310,Z1310⟩,⟨Z2047,Z6424,Z2047,Z2047⟩,⟨Z2893,Z7200,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3238 128),Z7400,(R u65 Z71 65)⟩,⟨Z924,Z4947,Z924,Z924⟩,⟨(R Z1515 u94 94),(R (R Z5828 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z263,Z3495,(R Z7650 u92 92),Z263⟩,⟨Z1078,(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),Z1078,Z1078⟩,⟨(R u128 Z1671 128),Z6090,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2480 128),Z6869,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z394,Z3712,Z394,Z394⟩,⟨(R u23 Z1171 23),Z5263,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z1939 u97 97),(R Z6280 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6999 u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z602,(R (R Z4756 u14 14) u78 78),Z602,Z602⟩,⟨Z1342,(R (R Z5469 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2079,Z6466,Z2079,Z2079⟩,⟨Z2965,(R Z7294 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R Z3314 u120 120) 128),(R Z7434 u92 92),(R u65 Z130 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5017 u56 56) u120 120),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u30 (R Z1543 u14 14) 30),Z5980,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R u45 Z2311 45),(R Z6764 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3548,(R Z7743 u92 92),(R Z298 u78 78)⟩,⟨(R u30 Z1104 30),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1778 u97 97),(R Z6130 u92 92),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6918 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1241,Z5355,Z1241,Z1241⟩,⟨Z1979,Z6332,Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R Z7063 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4790,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1397,Z5606,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6510,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7315 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u45 Z3121 45),(R (R Z7343 u16 16) u92 92),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z775,Z4866,Z775,Z775⟩,⟨(R u60 Z1423 60),Z5709,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2224 43),Z6602,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z181,Z3372,(R Z7526 u92 92),Z181⟩,⟨Z1004,(R (R Z5076 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u23 Z1589 23),Z6030,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2332 45),Z6794,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z353,Z3603,Z353,Z353⟩,⟨Z1137,(R (R Z5181 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1849,(R Z6194 u92 92),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6944,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3845,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1292,Z5380,Z1292,Z1292⟩,⟨Z2020,Z6390,Z2020,Z2020⟩,⟨Z2785,Z7160,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3186 128),(R Z7373 u16 16),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),(R (R Z4913 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1474 30),Z5772,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2241 107),Z6656,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3437,Z7608,(R u1 Z206 1)⟩,⟨Z1034,(R (R Z5096 u14 14) u78 78),Z1034,Z1034⟩,⟨(R Z1622 u87 87),(R Z6062 u92 92),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6824,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z382,Z3649,Z382,Z382⟩,⟨(R u23 Z1157 23),Z5207,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1887,(R Z6248 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z6975,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3880,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1314 30),(R (R Z5413 u56 56) u120 120),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2051,Z6432,Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z7223,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3244 128),Z7411,(R u1 Z91 1)⟩,⟨(R Z931 u81 81),Z4953,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u30 Z1520 30),(R Z5915 u92 92),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2275 107),Z6718,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3501,Z7669,(R Z273 u14 14)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5128 u14 14) u78 78),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1754 u33 33),Z6102,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2491 49),Z6874,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z398,Z3719,Z398,Z398⟩,⟨(R u23 Z1202 23),(R (R Z5281 u56 56) u120 120),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1956,Z6294,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7025,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4761 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5476,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2086,Z6474,Z2086,Z2086⟩,⟨Z2982,(R Z7299 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z159,Z3318,(R Z7448 u92 92),Z159⟩,⟨(R (R Z988 u81 81) u87 87),Z5037,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1573,(R Z5990 u92 92),Z1573,Z1573⟩,⟨(R u109 Z2315 109),(R Z6771 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z309,Z3559,(R Z7761 u92 92),Z309⟩,⟨Z1108,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨(R Z1782 u97 97),Z6142,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2525 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,⟨(R (R Z1251 u87 87) u120 120),Z5361,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1983,Z6340,Z1983,Z1983⟩,⟨(R Z2756 u56 56),Z7077,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z724,(R (R Z4795 u56 56) u120 120),Z724,Z724⟩,⟨Z1401,(R (R Z5634 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2176,Z6522,Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R Z7321 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3141 109),(R Z7350 u16 16),(R u65 Z24 65)⟩,⟨Z810,(R (R Z4885 u56 56) u120 120),Z810,Z810⟩,⟨(R u60 Z1428 60),(R (R Z5721 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2228 107),Z6614,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z185,Z3378,Z7571,Z185⟩,⟨Z1008,(R (R Z5081 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1599,(R Z6038 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z6800,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z359,Z3615,Z359,Z359⟩,⟨Z1144,(R (R Z5186 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1859,Z6214,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6954,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R Z1301 u81 81),(R (R Z5393 u56 56) u120 120),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2032,Z6404,Z2032,Z2032⟩,⟨Z2827,(R (R Z7178 u16 16) u92 92),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3198 128),(R Z7381 u16 16),(R u65 Z63 65)⟩,⟨(R Z905 u17 17),(R (R Z4919 u14 14) u78 78),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1504,(R (R Z5792 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6666,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,Z7630,(R u65 Z227 65)⟩,⟨(R Z1039 u92 92),(R (R Z5115 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u30 Z1626 30),Z6074,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2457 u16 16),Z6835,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z386,Z3680,Z386,Z386⟩,⟨(R u23 Z1161 23),Z5217,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 Z1892 45),(R Z6262 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),Z6979,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z586 u16 16),Z3884,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1320 30),Z5433,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2058,Z6440,Z2058,Z2058⟩,⟨(R u113 Z2937 113),Z7234,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3263,Z7418,(R u65 Z115 65)⟩,⟨Z936,Z4979,Z936,Z936⟩,⟨(R u30 Z1526 30),Z5960,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z285,Z3521,Z7680,Z285⟩,⟨Z1096,(R (R Z5133 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1769,Z6112,Z1769,Z1769⟩,⟨(R u49 Z2499 49),(R Z6901 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z402,Z3737,Z402,Z402⟩,⟨(R u23 Z1207 23),Z5306,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1964,Z6302,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z7040,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4767 u14 14) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1360,Z5483,Z1360,Z1360⟩,⟨(R Z2098 u120 120),Z6482,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2992,(R Z7303 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z164,Z3322,Z7464,Z164⟩,⟨Z992,(R (R Z5052 u56 56) u120 120),Z992,Z992⟩,⟨(R u23 Z1577 23),Z6002,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z330,Z3575,Z7819,Z330⟩,⟨(R u30 Z1112 30),(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1815 107),Z6156,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z6927 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3795,Z483,Z483⟩,⟨Z1255,Z5366,Z1255,Z1255⟩,⟨Z1988,Z6356,Z1988,Z1988⟩,⟨(R Z2760 u56 56),Z7101,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z749 u16 16),Z4803,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1408 u92 92),Z5653,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2197,(R Z6538 u92 92),Z2197,Z2197⟩,⟨(R Z3047 u124 124),(R Z7326 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u109 Z3150 109),(R (R Z7356 u16 16) u92 92),Z35⟩,⟨Z820,(R (R Z4900 u56 56) u120 120),Z820,Z820⟩,⟨(R u60 Z1432 60),Z5745,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2233 107),Z6622,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z189,Z3412,Z7576,Z189⟩,⟨Z1018,(R (R Z5086 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1605,Z6046,Z1605,Z1605⟩,⟨(R u109 Z2361 109),(R Z6808 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z366,Z3619,Z366,Z366⟩,⟨(R u23 Z1149 23),Z5196,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1873,Z6226,Z1873,Z1873⟩,⟨(R u49 Z2591 49),Z6964,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3862,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1306 u81 81),(R (R Z5399 u56 56) u120 120),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2041,(R Z6412 u92 92),Z2041,Z2041⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7186 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3234 u64 64),(R Z7392 u16 16),(R u65 Z67 65)⟩,⟨Z920,Z4940,Z920,Z920⟩,⟨Z1509,(R (R Z5813 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z6680,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7644 u92 92),(R u65 Z237 65)⟩,⟨(R u23 Z1044 23),(R (R Z5119 u14 14) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6082,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u128 Z2475 128),(R Z6844 u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z390,Z3690,Z390,Z390⟩,⟨(R u23 Z1165 23),Z5248,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 Z1925 109),(R Z6272 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6990,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4751 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1324 30),Z5444,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2067,Z6452,Z2067,Z2067⟩,⟨(R u60 Z2958 60),Z7246,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3306 128),Z7428,(R u65 Z125 65)⟩,⟨Z970,Z5000,Z970,Z970⟩,⟨(R u30 Z1534 30),Z5972,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2307 45),Z6736,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3539,(R Z7689 u92 92),(R Z294 u78 78)⟩,⟨(R u30 Z1100 30),(R (R Z5138 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1774,Z6120,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6907 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1218,Z5343,Z1218,Z1218⟩,⟨Z1972,Z6318,Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z7056 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4774,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1371,Z5587,Z1371,Z1371⟩,⟨Z2102,(R Z6494 u92 92),Z2102,Z2102⟩,⟨(R Z2996 u124 124),(R Z7308 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z172,Z3328,Z7481,Z172⟩,⟨Z996,(R (R Z5061 u14 14) u78 78),Z996,Z996⟩,⟨(R u23 Z1581 23),Z6008,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2324 109),Z6780,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z341,Z3582,Z7838,Z341⟩,⟨Z1122,(R (R Z5167 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u107 Z1828 107),(R Z6170 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z6932,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z3811,Z489,Z489⟩,⟨(R Z1278 u17 17),Z5371,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1992,Z6370,Z1992,Z1992⟩,⟨Z2777,Z7111,Z2777,Z2777⟩⟩,⟨⟨Z755,Z4826,Z755,Z755⟩,⟨Z1412,(R (R Z5659 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2204,(R Z6548 u92 92),Z2204,Z2204⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7330 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,(R Z7338 u16 16),(R u1 Z8 1)⟩,⟨Z772,Z4860,Z772,Z772⟩,⟨(R u60 Z1420 60),Z5671,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2214 43),(R Z6558 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z177,Z3353,Z7507,Z177⟩,⟨Z1001,(R (R Z5071 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u23 Z1586 23),Z6018,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨Z2329,Z6787,Z2329,Z2329⟩⟩,⟨⟨(R Z350 u87 87),Z3599,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1131,(R (R Z5176 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1841,Z6186,Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z6940,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1286,Z5376,Z1286,Z1286⟩,⟨Z2006,Z6382,Z2006,Z2006⟩,⟨(R Z2782 u120 120),(R Z7129 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u30 Z3177 30),(R Z7370 u16 16),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R (R Z4909 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1468 30),Z5766,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2238 107),Z6640,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z194,Z3432,(R Z7593 u92 92),Z194⟩,⟨Z1027,(R (R Z5092 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1617,Z6056,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6819 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3637,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1154 23),Z5203,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1884,(R Z6242 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6971,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3874,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1311,(R (R Z5408 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2048,Z6426,Z2048,Z2048⟩,⟨(R u49 Z2902 49),Z7215,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3239 128),(R Z7401 u92 92),Z87⟩,⟨Z926,(R (R Z4948 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1516 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6715 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3496,Z7663,(R Z268 u14 14)⟩,⟨Z1088,(R (R Z5125 u14 14) u78 78),Z1088,Z1088⟩,⟨(R (R Z1672 u92 92) u94 94),Z6092,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u128 Z2481 128),Z6870,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z395,Z3713,Z395,Z395⟩,⟨(R u23 Z1172 23),Z5267,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1943,(R Z6282 u16 16),Z1943,Z1943⟩,⟨(R (R Z2680 u120 120) u124 124),Z7012,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z604,(R (R Z4757 u14 14) u78 78),Z604,Z604⟩,⟨Z1343,Z5472,Z1343,Z1343⟩,⟨Z2080,Z6468,Z2080,Z2080⟩,⟨Z2971,(R Z7295 u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z139,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7436,Z139⟩,⟨(R (R Z984 u81 81) u87 87),Z5019,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u30 (R Z1544 u14 14) 30),Z5982,(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u45 Z2312 45),(R Z6766 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3553,(R Z7746 u92 92),(R Z299 u78 78)⟩,⟨Z1105,(R (R Z5146 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1779 u97 97),(R Z6132 u92 92),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨Z2522,(R Z6919 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1244,Z5356,Z1244,Z1244⟩,⟨Z1980,Z6334,Z1980,Z1980⟩,⟨Z2731,(R Z7064 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z663 109),Z4791,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1398,(R (R Z5613 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2155,Z6514,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7316 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3134 109),(R Z7345 u16 16),(R u65 Z19 65)⟩,⟨Z776,Z4871,Z776,Z776⟩,⟨Z1425,Z5711,Z1425,Z1425⟩,⟨(R u43 Z2225 43),Z6606,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z182,Z3373,Z7557,Z182⟩,⟨Z1005,(R (R Z5077 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u23 Z1590 23),Z6032,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2334 45),Z6795,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z354,Z3604,Z354,Z354⟩,⟨Z1140,(R (R Z5182 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1850,Z6202,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6947,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z509,Z3847,Z509,Z509⟩,⟨Z1293,Z5382,Z1293,Z1293⟩,⟨Z2021,Z6392,Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R Z7173 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3189,(R Z7374 u16 16),(R u1 Z44 1)⟩,⟨Z883,(R (R Z4915 u14 14) u78 78),Z883,Z883⟩,⟨(R u30 Z1475 30),(R (R Z5779 u56 56) u120 120),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2242,Z6658,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z221 65),Z3439,Z7610,(R u65 Z221 65)⟩,⟨(R Z1036 u92 92),(R (R Z5097 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1623 u87 87),(R Z6064 u92 92),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6825,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z383,Z3654,Z383,Z383⟩,⟨(R u23 Z1158 23),Z5210,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1888,(R Z6250 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3881,Z559,Z559⟩,⟨Z1317,(R (R Z5414 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2053,Z6434,Z2053,Z2053⟩,⟨(R u113 Z2924 113),Z7225,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3246 128),(R Z7413 u92 92),(R u1 Z100 1)⟩,⟨(R Z932 u81 81),Z4954,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u30 Z1521 30),Z5954,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2277 107),Z6719,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z276,Z3505,Z7674,Z276⟩,⟨(R Z1093 u81 81),(R (R Z5130 u14 14) u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1755 u33 33),(R Z6106 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2492 49),(R Z6885 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z399,Z3722,Z399,Z399⟩,⟨(R u23 Z1203 23),Z5301,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1959,Z6296,Z1959,Z1959⟩,⟨(R u49 Z2694 49),Z7027,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z613,(R (R Z4763 u14 14) u78 78),Z613,Z613⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5477 u56 56) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2088,Z6476,Z2088,Z2088⟩,⟨Z2989,(R Z7300 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z160,Z3319,(R Z7449 u92 92),Z160⟩,⟨Z989,Z5042,Z989,Z989⟩,⟨(R u23 Z1574 23),(R Z5992 u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2316 109),(R Z6772 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3560,Z7805,(R u23 Z310 23)⟩,⟨(R u30 Z1109 30),(R (R Z5155 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1784,Z6148,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6924 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,⟨(R (R Z1252 u87 87) u120 120),Z5362,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨(R Z2757 u56 56),Z7080,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4797,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1403,(R (R Z5643 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R (R Z7322 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3143 109),(R Z7351 u16 16),(R u65 Z25 65)⟩,⟨Z811,(R (R Z4890 u56 56) u120 120),Z811,Z811⟩,⟨(R u60 Z1429 60),(R (R Z5728 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2229 107),Z6616,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z186,Z3380,Z7572,Z186⟩,⟨Z1009,(R (R Z5082 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1601,(R Z6040 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z360,Z3616,Z360,Z360⟩,⟨(R Z1145 u94 94),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1862,Z6218,Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z6959,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3859,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1302 u81 81),Z5395,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2034,Z6406,Z2034,Z2034⟩,⟨Z2830,(R Z7180 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3209 u94 94),(R Z7384 u16 16),(R u65 Z64 65)⟩,⟨(R Z906 u17 17),(R (R Z4920 u14 14) u78 78),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1505,(R (R Z5798 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u43 Z2246 43),Z6674,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,(R Z7633 u92 92),(R u65 Z231 65)⟩,⟨(R Z1040 u92 92),(R (R Z5116 u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u30 Z1627 30),Z6076,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6840 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z387,Z3683,Z387,Z387⟩,⟨(R u23 Z1162 23),Z5221,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 Z1898 45),(R Z6264 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2651 u56 56),Z6980,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z3885,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1321,Z5435,Z1321,Z1321⟩,⟨Z2060,Z6442,Z2060,Z2060⟩,⟨Z2942,Z7236,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3293 128),Z7419,(R u65 Z116 65)⟩,⟨(R u23 Z941 23),Z4981,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 Z1528 30),Z5962,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2300 45),Z6727,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z286,Z3522,Z7682,Z286⟩,⟨(R u30 Z1097 30),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6904,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨(R u23 Z1209 23),Z5319,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1965,Z6304,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z7041,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z617 u92 92),Z4768,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1361,(R (R Z5484 u56 56) u120 120),Z1361,Z1361⟩,⟨(R Z2099 u120 120),Z6484,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2993 u124 124),(R Z7304 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z165,Z3323,Z7475,Z165⟩,⟨Z993,(R (R Z5057 u14 14) u78 78),Z993,Z993⟩,⟨Z1578,Z6005,Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z6776 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z331,Z3578,Z7821,Z331⟩,⟨(R u30 Z1113 30),(R (R Z5163 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1818 107),Z6158,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6928 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3799,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1267,Z5367,Z1267,Z1267⟩,⟨Z1989,Z6358,Z1989,Z1989⟩,⟨Z2768,Z7105,Z2768,Z2768⟩⟩,⟨⟨Z750,Z4804,Z750,Z750⟩,⟨(R Z1409 u92 92),Z5654,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,(R Z6540 u92 92),Z2201,Z2201⟩,⟨(R u60 Z3061 60),(R Z7327 u16 16),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),(R (R Z7357 u16 16) u92 92),(R u1 Z36 1)⟩,⟨Z821,(R (R Z4904 u14 14) u78 78),Z821,Z821⟩,⟨(R u60 Z1433 60),Z5746,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2234 107),Z6624,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z190,Z3415,(R Z7578 u92 92),Z190⟩,⟨Z1019,(R (R Z5087 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1608,Z6048,Z1608,Z1608⟩,⟨(R u109 Z2363 109),Z6810,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z369,Z3620,Z369,Z369⟩,⟨(R u23 Z1150 23),Z5197,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1875,(R Z6234 u16 16),Z1875,Z1875⟩,⟨Z2600,Z6965,Z2600,Z2600⟩⟩,⟨⟨(R u107 Z545 107),Z3863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨Z2043,Z6418,Z2043,Z2043⟩,⟨(R (R Z2837 u87 87) u120 120),Z7191,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3235 u64 64),(R Z7393 u16 16),(R u65 Z68 65)⟩,⟨Z921,Z4941,Z921,Z921⟩,⟨Z1510,(R (R Z5819 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6682,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R Z7646 u92 92),(R u65 Z239 65)⟩,⟨(R Z1067 u17 17),(R (R Z5120 u14 14) u78 78),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1659,Z6084,Z1659,Z1659⟩,⟨Z2476,Z6857,Z2476,Z2476⟩⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,⟨(R u23 Z1166 23),Z5251,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z1930 109),(R Z6274 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6993 u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z592,(R (R Z4752 u14 14) u78 78),Z592,Z592⟩,⟨(R u30 Z1325 30),Z5453,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2072 u56 56),(R Z6454 u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u60 Z2959 60),(R Z7255 u92 92),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7429,(R u65 Z126 65)⟩,⟨Z971,Z5002,Z971,Z971⟩,⟨(R u30 Z1537 30),Z5974,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2308 45),Z6740,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3540,(R Z7693 u92 92),(R Z295 u78 78)⟩,⟨Z1101,(R (R Z5139 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1775,Z6122,Z1775,Z1775⟩,⟨(R u113 Z2511 113),Z6913,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3761,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1227 u56 56),(R (R Z5348 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1973,Z6320,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4783,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1383,Z5588,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6496 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R (R Z7310 u16 16) u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z173,Z3339,(R Z7491 u92 92),Z173⟩,⟨Z997,(R (R Z5062 u14 14) u78 78),Z997,Z997⟩,⟨Z1582,Z6010,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6781,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z344,Z3583,Z7843,Z344⟩,⟨Z1124,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120),Z1124,Z1124⟩,⟨(R u107 Z1830 107),Z6174,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),Z6933,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,⟨(R Z1279 u17 17),Z5372,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1993,Z6372,Z1993,Z1993⟩,⟨Z2778,Z7112,Z2778,Z2778⟩⟩,⟨⟨Z758,Z4828,Z758,Z758⟩,⟨Z1416,Z5661,Z1416,Z1416⟩,⟨Z2205,(R Z6550 u92 92),Z2205,Z2205⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7333 u16 16) u92 92),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42327 ok42327)
