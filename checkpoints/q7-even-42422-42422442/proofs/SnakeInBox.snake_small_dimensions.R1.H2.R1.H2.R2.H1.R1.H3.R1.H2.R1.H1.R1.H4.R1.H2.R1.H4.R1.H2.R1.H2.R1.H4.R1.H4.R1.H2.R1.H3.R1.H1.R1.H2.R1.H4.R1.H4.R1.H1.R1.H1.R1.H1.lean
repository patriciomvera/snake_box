import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 11408998442) (lf 155653)) (node (lf 57727649128485) (lf 1080980471888609364) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 6494019600652427411464) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900803497552822404) (lf 3195245) (lf 127556100358206) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1135009370880311354) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 8265042170506912530496) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 801717703512834060) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295441557) (lf 138549405089916) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 7822284265248361283614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 9298276029010826690656) (lf 974931) (lf 974931)) (node (lf 139104933028053) (lf 13959856148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311931) (lf 900819985864507438) (lf 68723839311931) (lf 68723839311931)) (node (lf 193520556818520) (lf 14161428530) (lf 193520556818520) (lf 193520556818520)) (node (lf 139105000128748) (lf 8560081973902582349860) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597587) (lf 3342661) (lf 828759092486406192) (lf 1597587)) (node (lf 97318121808009) (lf 837756402310529054) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9298086854736732602422) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 9127297032) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3277173) (lf 134155988795496) (lf 11476885643)) (node (lf 401449) (lf 927853683625541708) (lf 401449) (lf 401449)) (node (lf 114912858300559) (lf 9150539929242110165056) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 127552744914956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159251) (lf 1135014319085289502) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 9150512888952648220702) (lf 1515577) (lf 1515577)) (node (lf 1108004269683425430) (lf 116012436520972) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023667) (lf 93469226270762) (lf 2023667) (lf 2023667))) (node (node (lf 15100813471) (lf 954870335869190202) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405471) (lf 900825483422728238) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 116012436979780) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 936856485638996004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 1044949474571255856) (lf 11074117765)) (node (lf 1053944578863022218) (lf 1080956279747117096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 9150449853951027707962) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 765699906978791436) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603750407) (lf 3506557) (lf 25840603750407) (lf 25840603750407)) (node (lf 11289920815357227327522) (lf 1117015863091724384) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 8855392028460266979400) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 91268994875406) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6789122479188201341064) (lf 107214597963822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 6863008542915004121128) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270233) (lf 14161281084) (lf 14564270233) (lf 14564270233)) (node (lf 136904835801273) (lf 13959954492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 1080976068271767598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 8560118003799113007142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 936856486981173304) (lf 11208351879)) (node (lf 7315365937) (lf 900819991233364022) (lf 7315365937) (lf 7315365937)) (node (lf 15772278987) (lf 8855364999165921312826) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 6567806579146423091212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 149536802717708) (lf 105564056256576) (lf 149536802717708) (lf 149536802717708)) (node (lf 12416491669) (lf 7084369466302363254814) (lf 12416491669) (lf 12416491669)) (node (lf 1728659) (lf 9298239989218691383372) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 104463134605326) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 837769590141796387) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 7600959370658021179432) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 14161362986) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 6494001601647080685604) (lf 2056435) (lf 2056435))) (node (node (lf 1035920284480454790) (lf 1117002671837872200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 1135043453861691438) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8781289765007005958152) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 96768432144426) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 107763548586026) (lf 1138821)) (node (lf 31339370061833) (lf 1135023667417153620) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 936842190108573704) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294652502148) (lf 3285391) (lf 13960249412) (lf 900812294652502148)) (node (lf 91277957943850287122169870) (lf 954868684320047168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697860) (lf 7822338327135587500096) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 819744752982736926) (lf 1220741) (lf 1220741)) (node (lf 135802102669479) (lf 9298023791147809767454) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 950360685572194312) (lf 974871) (lf 974871)) (node (lf 16712114389) (lf 801730904363253796) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357582479) (lf 1135014320695902262) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 1080963973643681838) (lf 1564735) (lf 1564735)) (node (lf 15101264032) (lf 1062965522885083192) (lf 15101264032) (lf 15101264032)) (node (lf 16577847487) (lf 7010564478907416199204) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 882802288551755824) (lf 2483101701)) (node (lf 128104447385737) (lf 927828394858102814) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123534404) (lf 8855446061760190873654) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803273) (lf 8707908112678497615880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167489035) (lf 3424633) (lf 5167489035) (lf 5167489035)) (node (lf 4362477609) (lf 1117004867975446604) (lf 4362477609) (lf 4362477609)) (node (lf 113813078204559) (lf 9298167925027583557696) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 747685508603494414) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6715326495144419672198) (lf 878301994170105896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023593) (lf 8855446048566051340318) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 14161117196) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 1044928582776586282) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813465) (lf 1080971125435793466) (lf 15100813465) (lf 15100813465)) (node (lf 12953575583) (lf 1008911876090232878) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 14161576004) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9003074054247129382960) (lf 13221798021)) (node (lf 3288686605) (lf 102264782405678) (lf 3288686605) (lf 3288686605)) (node (lf 8560226109437932765320) (lf 7822320309438543102010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 114359947853836) (lf 16846266603) (lf 16846266603))) (node (node (lf 86871016292486) (lf 107212988153886) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282388627) (lf 1135043455740772472) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 9298167929425630068808) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 8707628892800135020558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 107215269134382) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 8855256902879259574312) (lf 12416524441) (lf 12416524441)) (node (lf 1007709) (lf 1728672) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 12751994942) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 1008919572671741998) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 6567671468958578475016) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 104464745218086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 1062953972912341052) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 1008906382290452534) (lf 7315169293) (lf 7315169293)) (node (lf 59928551710789) (lf 8855392020763685584954) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 936842190377009164) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 112163273506892) (lf 10134659219) (lf 10134659219)) (node (lf 101167016476820) (lf 8855256897381701435422) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762089264516544363790356) (lf 9150539936938691559502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867123) (lf 1044949472289554446) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805797005) (lf 864791188308672547) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 9150503887250951602216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 950363986791481392) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 6494019616045590200356) (lf 16846250171) (lf 16846250171))) (node (node (lf 26940786663461) (lf 954875282128011340) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042054213) (lf 7600896327959819272246) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 792721504474628104) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 8707664936990316838954) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1098992669697146922) (lf 1138823)) (node (lf 97318121824421) (lf 1135030262339436640) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 9298059833138968330294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 936845488643506184) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3441009) (lf 1062977069367787624) (lf 2885804043)) (node (lf 4362477615) (lf 1135012669415194688) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027648652) (lf 9298077853035035983936) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856700463) (lf 1062926485121630220) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080563219) (lf 900827138461597726) (lf 2080563219) (lf 2080563219)) (node (lf 105015642742935) (lf 8855337962174994251806) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 950337596096102412) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513108) (lf 1062939682751217700) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014031999119) (lf 878307492936286266) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211759) (lf 900822184887795758) (lf 35738356211759) (lf 35738356211759)) (node (lf 942183) (lf 14161674300) (lf 942183) (lf 942183)) (node (lf 16510730430) (lf 8707691955289546227748) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1071953475719888944) (lf 2483200005)) (node (lf 128105521160329) (lf 1116979579208007710) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9298239977124063477814) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 720654015100207116) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 132504104607913) (lf 1080977170468044878) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071971074416656526) (lf 7600977402648716738632) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856913457) (lf 1062937482520002574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462601) (lf 900827139132686376) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 9298275992726942973982) (lf 12416639145) (lf 12416639145)) (node (lf 15101272277) (lf 1062965520066510862) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 96767761154096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 1135014320964337722) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 927851479636181038) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 1728720) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 7010528451209908797478) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 1044932977064640562) (lf 2617368583)) (node (lf 7315218469) (lf 113259898847278) (lf 7315218469) (lf 7315218469)) (node (lf 1663051) (lf 9298059835337991585850) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 6493992581253686394892) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033030) (lf 10201096238) (lf 113260302033030) (lf 113260302033030)) (node (lf 133603213631667) (lf 837756396002197534) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670284) (lf 7822347340931912024140) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367919587536) (lf 9002803819577788989454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080595979) (lf 113262784528430) (lf 2080595979) (lf 2080595979)) (node (lf 136902151184553) (lf 7527109343968265453608) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007691) (lf 14161313828) (lf 1007691) (lf 1007691)) (node (lf 8389615731) (lf 129756332032108) (lf 8389615731) (lf 8389615731))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194036617376) (lf 1008922871206674478) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 129753513033766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3228003) (lf 127557308317756) (lf 9740205152082650513412)) (node (lf 11068532865974057385996) (lf 864793393237590074) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12249124496039062568972) (lf 9150593969139103825978) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873101) (lf 6567833600744187363340) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 151734014066692) (lf 123155503644707) (lf 151734014066692) (lf 151734014066692)) (node (lf 134152767963284) (lf 7527109338470707314718) (lf 134152767963284) (lf 134152767963284)) (node (lf 972894631594852500) (lf 8855446078252865290324) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936103172250681444) (lf 8781695092272004923406) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10738679956) (lf 900827140072210486) (lf 10738679956) (lf 10738679956)) (node (lf 102816351084699) (lf 9298113868637915480104) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 1062965522348212272) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347516) (lf 936842191987621924) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31339370061863) (lf 1117004870861127756) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 9150422830154240180278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 6493992579054663139336) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 8707691958588081111082) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 9003074050948594499626) (lf 1204363)) (node (lf 97318121824393) (lf 1135043458626453624) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 9298077847537477845046) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 8560090965708674318344) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3539313) (lf 16376266868) (lf 13624254603)) (node (lf 4362477615) (lf 1008916277895102536) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879339945998) (lf 9150512907644345892928) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13503516619794991923246) (lf 107761535320076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 1008913529518686238) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 8265060166213724373022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 950357387305697292) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 1062940782262845478) (lf 8121147447) (lf 8121147447))) (node (node (lf 855771900802154638) (lf 918841538850160698) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148511) (lf 1008908577555300398) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 134154579509308) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 11006345252) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 104465416306736) (lf 10000343173)) (node (lf 3959808043) (lf 918826693161484328) (lf 3959808043) (lf 3959808043)) (node (lf 128107132035269) (lf 7600923351756606799930) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 8707502790911056789516) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3154370575) (lf 3391869) (lf 3154370575) (lf 3154370575)) (node (lf 131954281685160) (lf 1080980469002928212) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 8855365006862502707272) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662138928) (lf 8707601871202370748430) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715631349897) (lf 1008913530189774888) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 900812289283047464) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 1062965520469164052) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 1044932980823097394) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 35738356228145) (lf 1135017065582231598) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 1099008065611399276) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 792724797909237798) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 129754318340146) (lf 10134560903)) (node (lf 4094042149) (lf 136349643374638) (lf 4094042149) (lf 4094042149)) (node (lf 99740291179273090748661770) (lf 9150503897146556252218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 8707601870102859120652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288457225) (lf 102264782405667) (lf 3288457225) (lf 3288457225)) (node (lf 16443187379) (lf 1080950779504082974) (lf 16443187379) (lf 16443187379)) (node (lf 942163) (lf 9298113888429124780108) (lf 942163) (lf 942163)) (node (lf 1085497268139327664) (lf 114358739238926) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269899) (lf 131954482479150) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 7527136365566029725736) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 1044951123167608870) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 15570567272) (lf 2072827) (lf 2072827))) (node (node (lf 127004935774343) (lf 1008916280780783688) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115221553312) (lf 1117015860944044078) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369543845) (lf 6272532570977943535624) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 7231916403891613597738) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3211625) (lf 15838576700) (lf 92919001325701)) (node (lf 26941189316623) (lf 954865385785163834) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9298276008120105762874) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 936845488911941644) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876947) (lf 131952335323248) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 9297996769550045495326) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 9298239993616737894484) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 765699907515662356) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 954870335600754742) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9298239969427482083368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 116010422599730) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 6789194542823244169252) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728185999399) (lf 1117005970372755534) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 7600923349557583544374) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 114360618287146) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 8560145027595900534826) (lf 155655)) (node (lf 31338833158153) (lf 1117009266760155220) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 9298023804341949300790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 6567806576947399835656) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812293645844612) (lf 3162479) (lf 129755123646526) (lf 900812293645844612)) (node (lf 61026049810471) (lf 900825488791502912) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 8855337980866691924032) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399416012) (lf 97865930522636) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10268876933) (lf 138551552573564) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 8265006123018195828766) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 9298276037806919712880) (lf 679959) (lf 679959)) (node (lf 16980582645) (lf 127553281785876) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777367054) (lf 1080963977066709046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389107771) (lf 918834384642424878) (lf 8389107771) (lf 8389107771)) (node (lf 123709622460577) (lf 116010825252920) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980541676) (lf 8707655926492527198244) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 936849889374437424) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 864778000074801182) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 8265096208204882935862) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 1044949471886901256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3309941) (lf 130857722298476) (lf 13624500363)) (node (lf 532529) (lf 954875281389813836) (lf 532529) (lf 532529)) (node (lf 131405666967751) (lf 9298113881832055013440) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 9003074034455920082956) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 92369915854888) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 9298086841542593069086) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 1044951121422778380) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 855777398426681386) (lf 16577880247) (lf 16577880247))) (node (node (lf 106113677910169) (lf 1008908582051905594) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 918839882200645678) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 1044951125180874820) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1044949473765949476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 1062963873080770608) (lf 13221601413)) (node (lf 1053944578863022218) (lf 1116985076766146600) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 9298023806540972556346) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 792721504743063564) (lf 7315742763) (lf 7315742763))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920813158002606098) (lf 1135030261601239136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 6494019603950962294798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969714099905612644488) (lf 102265520603182) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526441) (lf 7527091329569755938856) (lf 12953526441) (lf 12953526441)) (node (lf 16711884953) (lf 116011228725310) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 129753110380604) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11342749829) (lf 1008911880586788928) (lf 11342749829) (lf 11342749829)) (node (lf 1441187619047702576) (lf 1117004865827602478) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 720652915320127496) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 855775192826740774) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 107764488110136) (lf 13355835527)) (node (lf 7315267597) (lf 918834389742878774) (lf 7315267597) (lf 7315267597)) (node (lf 13893197963) (lf 9150512904345811009594) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 765688906493804556) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 149536802717704) (lf 107215269855296) (lf 149536802717704) (lf 149536802717704)) (node (lf 16443187365) (lf 7379517371482252951582) (lf 16443187365) (lf 16443187365)) (node (lf 1744981) (lf 9298276018015710412876) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 936856484162600974) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 8265042157312772997160) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056347) (lf 950357389721616432) (lf 2056347) (lf 2056347)) (node (lf 2056427) (lf 6567788577942053109796) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 1135017068199903304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 7084387493895012302902) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 801734196187250730) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1044949474168602666) (lf 1204357)) (node (lf 57728186064937) (lf 1080987066810892384) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 8560054936911655288840) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3342703) (lf 127556503011396) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 1008911879848591424) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936861435992506508) (lf 8265060184905422045248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929839) (lf 855760899175579660) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 878301993499017246) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 7600959365160463040542) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 116007604027400) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549861) (lf 90170691387428) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282391) (lf 864793387331960867) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244535) (lf 1116992771199516718) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101198496) (lf 1071972722139840568) (lf 15101198496) (lf 15101198496)) (node (lf 16779231470) (lf 8707664933691781955620) (lf 16779231470) (lf 16779231470)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 114361020940336) (lf 4630585349)) (node (lf 101716705222793) (lf 954849992622374942) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101460469257547055112) (lf 9150593966940080570422) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803241) (lf 127552476479496) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5167489029) (lf 3449251) (lf 5167489029) (lf 5167489029)) (node (lf 62126769446953) (lf 1135019266484961356) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532717199) (lf 9150666030031676768320) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 792721504877281294) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929301) (lf 837761900606865448) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405158271937331240) (lf 9150593953745941037086) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510288969) (lf 950356287928270862) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 1062942981286101034) (lf 2039929) (lf 2039929))) (node (node (lf 15101075617) (lf 1116994973108994106) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 1080969471201902638) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 127557510496360) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3424597) (lf 129754184122416) (lf 1105927)) (node (lf 7315267627) (lf 105563317338158) (lf 7315267627) (lf 7315267627)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1062937482385784844) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 107213659242536) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308953267) (lf 8264898036627138740254) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609906966728) (lf 9150666034429723279432) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 93468018163726) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161560200) (lf 109962102112302) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 761883) (lf 950356289404665892) (lf 761883) (lf 761883)) (node (lf 1121531562716496056) (lf 114362363936836) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 30239724216359) (lf 1116998271643877440) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691389089) (lf 1080977167783411758) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241477) (lf 6789032397843495747592) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 107763280150566) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3539297) (lf 12751192124) (lf 1122313)) (node (lf 7315365901) (lf 1080963976328511542) (lf 7315365901) (lf 7315365901)) (node (lf 59928551661581) (lf 9150539925943575281722) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 8560054939110678544396) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 113260637651022) (lf 12013707411) (lf 12013707411)) (node (lf 134152768077988) (lf 9297978755151535980574) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632852) (lf 9298113889528636407886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 1062963870799069198) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094669) (lf 864791194952532022) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276715) (lf 9298086847040151207976) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389402717) (lf 950367285326413872) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 6567806592340562624548) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 954875284275494988) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734143692805) (lf 7822257256844736544822) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257863) (lf 114359947821064) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 97867943788586) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 13960036394) (lf 1204359)) (node (lf 92919941079177) (lf 1135030264486920288) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 7822338321638029361206) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 8560081958509419560968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3457393) (lf 1071984268622545000) (lf 9597722763)) (node (lf 401455) (lf 918844285347528776) (lf 401455) (lf 401455)) (node (lf 1695823) (lf 7822347334334842257472) (lf 1695823) (lf 1695823)) (node (lf 61029808201775) (lf 9395732492) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 2080563207) (lf 918841536971112478) (lf 2080563207) (lf 2080563207)) (node (lf 135802505322663) (lf 9150485867354883948574) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 950349690724188172) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 11007164452) (lf 2023543) (lf 2023543))) (node (node (lf 720663361889681550) (lf 900822190994817082) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738356211743) (lf 918836583665713198) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 127557509644348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 137455464202430) (lf 855774093315112996) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 11811651632) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 1134993977717522462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 9298276005921082507318) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 6051171644292049518604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112159649513604) (lf 3187075) (lf 112159649513604) (lf 112159649513604)) (node (lf 12886352040) (lf 1117005967487074382) (lf 12886352040) (lf 12886352040)) (node (lf 1071971074416623758) (lf 8855355999663247949896) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722695729) (lf 10738581518) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520954912905) (lf 918841537642201128) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 819747494782418984) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 9530138638) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164280) (lf 114361021759536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 900825489529700416) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 1008916274136809518) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 1062977069569114216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 936842192121839654) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 11945869362) (lf 4764852231)) (node (lf 4093992973) (lf 116558433779758) (lf 4093992973) (lf 4093992973)) (node (lf 5302231115) (lf 7822338323837052616762) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 6567779557548658819084) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 13087473710) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 864777994169073694) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 8265096220299510841420) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959676955) (lf 116561319460910) (lf 3959676955) (lf 3959676955)) (node (lf 136902151184537) (lf 8264979106917989695528) (lf 136902151184537) (lf 136902151184537)) (node (lf 614427) (lf 950356289538883622) (lf 614427) (lf 614427)) (node (lf 8389615723) (lf 134154378543220) (lf 8389615723) (lf 8389615723))) (node (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624272048) (lf 1080980466318344238) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 720654014831771656) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 6567833617236861780010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001325703) (lf 3309923) (lf 129756331606076) (lf 92919001325703)) (node (lf 26941189349415) (lf 900822190256619578) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153036) (lf 9298167921729048674362) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 792710504258076684) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 151738241949714) (lf 123156242301024) (lf 151738241949714) (lf 151738241949714)) (node (lf 1499191) (lf 7822257243650597011486) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 9150593983432754987092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936101522781798484) (lf 127552879132686) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10738679948) (lf 918841538581725238) (lf 10738679948) (lf 10738679948)) (node (lf 138001260109995) (lf 8855446054063609479208) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1071972721602969648) (lf 794719) (lf 794719)) (node (lf 14020088513050675216444) (lf 8707628904894762926116) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 9297996782744185028662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 738665109706276872) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 101166478721066) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 129753781469226) (lf 1335435)) (node (lf 128104984289447) (lf 756691609017712670) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 7822347328837284118582) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 114358336585736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 3391859) (lf 9003074085033454960744) (lf 10403045515)) (node (lf 62126769446959) (lf 1080973871933161544) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322920488879339913230) (lf 9298086860234290741312) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 1044949472155336716) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 1080953531370700830) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 9150503881753393463326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 950360685840629772) (lf 2023623) (lf 2023623)) (node (lf 2040055) (lf 792727003643379754) (lf 2040055) (lf 2040055))) (node (node (lf 855771350710796430) (lf 927843788759089210) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576082975) (lf 1080966172666970158) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 1728572) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 8560145024297365651492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 936856486444302384) (lf 11074084997)) (node (lf 102266058326154) (lf 927833892416241704) (lf 102266058326154) (lf 102266058326154)) (node (lf 114912455598217) (lf 7822284280641524072506) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 78074720927756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 131954281685160) (lf 1117009266021957716) (lf 131954281685160) (lf 131954281685160)) (node (lf 132505178595533) (lf 9150512912042392404040) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792527921200) (lf 747675607495917582) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 119307817394313) (lf 1080971124227833896) (lf 119307817394313) (lf 119307817394313)) (node (lf 136902151184567) (lf 1008898681950552104) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 14161182740) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 11946688562) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 35738222010417) (lf 927853678659469358) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 15839420524) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 114361557811256) (lf 11208302727)) (node (lf 3288637453) (lf 138548666662958) (lf 3288637453) (lf 3288637453)) (node (lf 13893214411) (lf 9298077849736501100602) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 3288440841) (lf 102265521373242) (lf 3288440841) (lf 3288440841)) (node (lf 12013838485) (lf 1116979577059917854) (lf 12013838485) (lf 12013838485)) (node (lf 1745107) (lf 8855446073854818779212) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1062927584633257998) (lf 7852679219) (lf 7852679219))) (node (node (lf 1532059) (lf 136352529055790) (lf 1532059) (lf 1532059)) (node (lf 34638710399027) (lf 7600923341861002149928) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 1062965521677123622) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 1099008062188847212) (lf 16980599027) (lf 16980599027))) (node (node (lf 127005875298439) (lf 1080973872671359048) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 1135030259721961518) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 936845490925207594) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3260777) (lf 15972810812) (lf 110511187370117)) (node (lf 61026184060967) (lf 1008908581313708090) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 8560081960708442816524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220755) (lf 131954482806896) (lf 1220755) (lf 1220755)) (node (lf 34638307680295) (lf 7379562407478526738462) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 9298276022413756923988) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 93468420816916) (lf 16980549875) (lf 16980549875))) (node (node (lf 34636696838159) (lf 1008906378532012067) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126004372998013082) (lf 9298275998224501112872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457348696) (lf 950367285460631602) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105000128748) (lf 792723698397610020) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57727112241161) (lf 1135020368882270286) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 6567788562548890320904) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 1044928579018129450) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 104465013653546) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1117009268907638868) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 6789167505832317108232) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 1044949475913433156) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 918839887301017664) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 9150485886046581620800) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 828739301277106188) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235077) (lf 878294296917508126) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 8855301933377975222302) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 950350789967396872) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 129752305074196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572064459407374) (lf 1080971125167358006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 954863182198259758) (lf 8389140541) (lf 8389140541)) (node (lf 15101264080) (lf 950367285863284792) (lf 15101264080) (lf 15101264080)) (node (lf 16846348479) (lf 96768029491236) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 872488965) (lf 3375433) (lf 8560118009296671146032) (lf 872488965)) (node (lf 101716168319113) (lf 900806797093830686) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 8855392018564662329398) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 1062963870396416008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 134156257230956) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 1008918476918358092) (lf 7583834161) (lf 7583834161)) (node (lf 114912858267791) (lf 8855446067257749012544) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 129751768203276) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282224791) (lf 107213658374184) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 8265096195010743402526) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 1062965519932293132) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 882798996190953514) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454623) (lf 1008913531397734458) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372703) (lf 927847081589604398) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 1062965523690389572) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1062963872275464228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 13960085552) (lf 11074183301)) (node (lf 3288686629) (lf 1134999475275661352) (lf 3288686629) (lf 3288686629)) (node (lf 8560262142083443769540) (lf 7527172404258653405242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 87970325954572) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11289920815357025861650) (lf 1117024659184746608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 9298113886230101524552) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 765690006005432334) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576596) (lf 107214866432046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 7822239234749645635624) (lf 12953526425) (lf 12953526425)) (node (lf 9150593986187708924056) (lf 14161674400) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1121531563521933496) (lf 1310780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369314469) (lf 1008913531800387648) (lf 15369314469) (lf 15369314469)) (node (lf 1441187619047669808) (lf 1135019264605519918) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 6272523563778688778248) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 114360349851686) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 129754720993336) (lf 11208417415)) (node (lf 4093943821) (lf 927841588997636150) (lf 4093943821) (lf 4093943821)) (node (lf 8634004080183119200394) (lf 9298086856935755857978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 7010528436916257636364) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149536802701320) (lf 109962102767688) (lf 149536802701320) (lf 149536802701320)) (node (lf 16443187349) (lf 7527091324072197799966) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 8265096221399022469198) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 8781532962685419290638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 837769590745808950) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8855337967672552390696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 137453047988378) (lf 950360688256548912) (lf 137453047988378) (lf 137453047988378)) (node (lf 2056379) (lf 6789149506826970382372) (lf 2056379) (lf 2056379))) (node (node (lf 1035927981061849222) (lf 1135017070347386952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7379535399074901999670) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 6272559592575707807752) (lf 6912794663) (lf 6912794663)) (node (lf 3506477) (lf 7010564482205951082538) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1062963872678117418) (lf 1335429)) (node (lf 57727649128457) (lf 1080987068958376032) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 93467615510536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1006739467) (lf 3375473) (lf 129755526299716) (lf 1006739467)) (node (lf 1450033) (lf 1080969473886650432) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 8855355995265201438784) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856897103) (lf 114358605021196) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1745045) (lf 878304192522305566) (lf 1745045) (lf 1745045)) (node (lf 105015642841239) (lf 7822320294045380313118) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 1062965519663857672) (lf 1777875) (lf 1777875)) (node (lf 16980549845) (lf 855774099891798052) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 864793393975787578) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244527) (lf 1135007169977434158) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709555343520) (lf 14161477688) (lf 123709555343520) (lf 123709555343520)) (node (lf 16779231422) (lf 828752495416639524) (lf 16779231422) (lf 16779231422)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 1044931877553012784) (lf 2483134469)) (node (lf 128105521225897) (lf 1008893188150919198) (lf 128105521225897) (lf 128105521225897)) (node (lf 12101532535098123534344) (lf 9298167919530025418806) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132506789159081) (lf 129751499767816) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 630797) (lf 3473785) (lf 630797) (lf 630797)) (node (lf 7583703081) (lf 954876380901441614) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416656582) (lf 9298239982621621616704) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946281) (lf 801728704132038670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929289) (lf 878304193193394216) (lf 88520954929289) (lf 88520954929289)) (node (lf 1405189058262908968) (lf 9298167906335885885470) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8120967257) (lf 116008006680590) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393785) (lf 1098971778305130538) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1008911880453079192) (lf 1116999922454822970) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325111) (lf 1116998268757737518) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 129756533751916) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 6494019617145101828134) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 130853695766576) (lf 1006706695)) (node (lf 4093992997) (lf 109961363914798) (lf 4093992997) (lf 4093992997)) (node (lf 8560262142083443769480) (lf 8855337977568157040698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 10738565132) (lf 15906726059) (lf 15906726059))) (node (node (lf 113259295359110) (lf 10200924195) (lf 113259295359110) (lf 113259295359110)) (node (lf 12550824083) (lf 8855193846986918133790) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 9298239987019668127816) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 792711603769704462) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 109964249595950) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9297978760649094119464) (lf 16711622809) (lf 16711622809)) (node (lf 680011) (lf 116009483075620) (lf 680011) (lf 680011)) (node (lf 1121530463204868280) (lf 13154648132) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88859811120685952419553314) (lf 1116999922857476160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691323553) (lf 1117005965339246638) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241445) (lf 7010393326728413020168) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1071971071664439334) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020805) (lf 3162467) (lf 114362363183164) (lf 4899020805)) (node (lf 11068316686594471133196) (lf 1116992773347541046) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12249124504285601153092) (lf 9298113878533520130106) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630988) (lf 8707628891700623392780) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 113262785134670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 7084387480700872769566) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470204565) (lf 9150666037728258162766) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 1071971070053826574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805747853) (lf 864791188510081078) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 8265096200508301541416) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 116012436815920) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 6789167521225479897124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 22542605918217) (lf 1008918479804039244) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 8264979114614571089974) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 10738532360) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 828755793951522858) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 8707908131370195288106) (lf 1335431)) (node (lf 128104447402149) (lf 1117024662070427760) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 8265060179407863906358) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 8707655911099364409352) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3482023) (lf 15570960488) (lf 10403029131)) (node (lf 7583703087) (lf 927851484602286152) (lf 7583703087) (lf 7583703087)) (node (lf 12322920488879339946054) (lf 8265069192104676802624) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13503521126143666995278) (lf 104463000387596) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 927848736225869854) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 9298059819944828796958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 950350790235832332) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 765703206855852070) (lf 8121147507) (lf 8121147507))) (node (node (lf 855771900802187414) (lf 900827140340645946) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356146207) (lf 927843783054671918) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892581) (lf 129756532932668) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 114360215633956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 8560145030894435418160) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 92369177657384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 7379562422871689527354) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 639588116927201292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 16107577512) (lf 1135020365996589134) (lf 16107577512) (lf 16107577512)) (node (lf 1071970524325265550) (lf 9298077857433082495048) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 6272631653468280750094) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 101715631349909) (lf 954870334661230632) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622839) (lf 837761893560336424) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 950356288330924052) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466033208) (lf 1062946279820984368) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 900827140743299136) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1080973869248479278) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1099005866588143720) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 93469628776486) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 8560145031993947045938) (lf 4765048839)) (node (lf 7315365931) (lf 123155503644718) (lf 7315365931) (lf 7315365931)) (node (lf 7181295691) (lf 8265060181606887161914) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 6789140486433576091660) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739465) (lf 100066498117686) (lf 1006739465) (lf 1006739465)) (node (lf 12416606373) (lf 900806791724908574) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898653896) (lf 8855392030659290234956) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919390896) (lf 7010564466812788293646) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302683) (lf 123156241842222) (lf 1302683) (lf 1302683)) (node (lf 136901614182553) (lf 8855274917277769089064) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007643) (lf 116009617293350) (lf 1007643) (lf 1007643)) (node (lf 8389615675) (lf 1704096) (lf 8389615675) (lf 8389615675))) (node (node (lf 100616656707719) (lf 927851485340483656) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624272032) (lf 1135023662652096558) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 792726996932493354) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187370119) (lf 3342691) (lf 1703996) (lf 110511187370119)) (node (lf 26941189349391) (lf 918836588766134330) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285601103884) (lf 9150666026733141884986) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091621) (lf 7010555458514021908492) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 151738241949700) (lf 123155503644739) (lf 151738241949700) (lf 151738241949700)) (node (lf 34638441930803) (lf 8264979101420431556638) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 9298167936022699835476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936103172250566740) (lf 129751902421006) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10335977612) (lf 927848737836482614) (lf 10335977612) (lf 10335977612)) (node (lf 855786745484361882) (lf 9298167911833444024360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 1098994319367241776) (lf 778319) (lf 778319)) (node (lf 14020088513050138345532) (lf 93469494558756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727649128487) (lf 954876383787122766) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 7379562420672666271798) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 8560027915313891016712) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 855777391849996330) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 134151828045866) (lf 1597579)) (node (lf 128104447402121) (lf 86871619518494) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 8265069186607118663734) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803301) (lf 1044909887320457224) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3178869) (lf 129757942218856) (lf 11476787339)) (node (lf 7583703087) (lf 1117002668952191048) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644899552838074382) (lf 8265096213702441074752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 1062963870664851468) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282175639) (lf 1080971123556745246) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 9298077834343338311710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 116007872462860) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 801734202898137130) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829785) (lf 927848738104918074) (lf 10805829785) (lf 10805829785)) (node (lf 34638307647519) (lf 1116994970222805038) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 12751364158) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 8707718976887310499876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 8707746005082144538672) (lf 13221568645)) (node (lf 128655344099490) (lf 954855490180513832) (lf 128655344099490) (lf 128655344099490)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 81373255860236) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 1135023664531472468) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 9298086864632337252424) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 7010510423617259749390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428072601) (lf 1116999921246863400) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107875993) (lf 1080956277062221864) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272217) (lf 116009483894820) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 12349341752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466531) (lf 927848738507571264) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 954875276826345518) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1099009165123027054) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 6789203551122010554406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 1062950674377441336) (lf 13355786375)) (node (lf 7315267621) (lf 837769596450062390) (lf 7315267621) (lf 7315267621)) (node (lf 15772262603) (lf 7822347331036307374138) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 91268860657676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225005487863463944) (lf 102264782479418) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16443138213) (lf 1134993975837835294) (lf 16443138213) (lf 16443138213)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 111830139851395719213236274) (lf 1071934784022216718) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 138549404860462) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 8265006128515753967656) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 1098994318696153126) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 15839002732) (lf 16980599019) (lf 16980599019))) (node (node (lf 819747502366670982) (lf 1080973874818842696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 581699) (lf 1117024657037197358) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 936826796945555464) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 8560081977201117233194) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 16375513148) (lf 110512261243017)) (node (lf 61026184060943) (lf 1080966175351767098) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 7600959383852160712768) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 8707655913298387664908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268876933) (lf 136350381834360) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 7527136360068471586846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 9150666047623862812768) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 8707655917696434176020) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 1008906383028650038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126002723126591642) (lf 837769590141796398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 1044951123972915250) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980590836) (lf 7010555471708161441828) (lf 16980590836) (lf 16980590836))) (node (node (lf 31339370061861) (lf 1008922875703066708) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642341) (lf 8560036922513145774088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 1062942977796046890) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 1106053) (lf 3178813) (lf 936856486041649194) (lf 1106053)) (node (lf 57727112224777) (lf 1135023665269669972) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 7600959378354602573878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820840) (lf 7010528434717234380808) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900812294652502150) (lf 3244399) (lf 1062963874422947908) (lf 900812294652502150)) (node (lf 61026049777679) (lf 927847086555775040) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 9298059838636526469184) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399366860) (lf 8707691942095406694412) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14295441557) (lf 107212987285534) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 9150449838557864919070) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 950357387037261832) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 765702107344224292) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 1116999922186387510) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423205656265465914) (lf 1008906378532012078) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709555343520) (lf 1044951124375568440) (lf 123709555343520) (lf 123709555343520)) (node (lf 16846282943) (lf 801730897652367396) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 855780690384879664) (lf 1409359877)) (node (lf 128105521160357) (lf 918821195603345438) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 9298113876334496874550) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 13959757832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 925745) (lf 1080976070956417100) (lf 925745) (lf 925745)) (node (lf 131405666967695) (lf 9150593972437638709312) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 134149814779916) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 8855392005370522796062) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 1098994316951322636) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 114360619106346) (lf 2023607) (lf 2023607))) (node (node (lf 12953329817) (lf 1080966176089964602) (lf 12953329817) (lf 12953329817)) (node (lf 12953575607) (lf 954868679756480558) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1098994320709419076) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 13959987236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 127555160834096) (lf 13221666949)) (node (lf 4094042155) (lf 100065759117358) (lf 4094042155) (lf 4094042155)) (node (lf 7969930299079227113608) (lf 7600959380553625829434) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 855771899526365196) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 89620802109470) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550856883) (lf 1135039057694261360) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 9150593976835685220424) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 936842190511226894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822186296669536392) (lf 105564055535662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 8264961092519480180776) (lf 16711688377) (lf 16711688377)) (node (lf 761931) (lf 129756533358700) (lf 761931) (lf 761931)) (node (lf 1121531563521802424) (lf 1062953976402378814) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1026913085091496068) (lf 1080969474624847936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187618913452080) (lf 954876376337989678) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 6493884492663606050824) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 11140562982) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1044939574134423612) (lf 13356032135)) (node (lf 7315365925) (lf 954863186761908278) (lf 7315365925) (lf 7315365925)) (node (lf 1679437) (lf 8265096210403906191418) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 7231889365801174908940) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422724115) (lf 109964250251336) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 8264961087021922041886) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632900) (lf 8855392031758801862734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 878304194132918326) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665754) (lf 9298059825442386935848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 116010288382000) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 8560036937906308562980) (lf 16846315707) (lf 16846315707))) (node (node (lf 1384489) (lf 927853686511222860) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 7527109351664846848054) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 765699906710355976) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 8560090984400371990570) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1071971071932874794) (lf 1597573)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 9150485880549023481910) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205353373736) (lf 792708305234821128) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885787659) (lf 3408241) (lf 134153572876356) (lf 2885787659)) (node (lf 3288719401) (lf 1116998270905679936) (lf 3288719401) (lf 3288719401)) (node (lf 1062962225558880396) (lf 9150503900445091135552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897071) (lf 1044912086343712780) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 135802505322675) (lf 8265042151815214858270) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 1098994316682887176) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 114360216453156) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 864793387533336634) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 864793387331960878) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 116011630624828) (lf 843877) (lf 843877)) (node (lf 16779165886) (lf 8560118002699601379364) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 1062946276330930224) (lf 4630618117)) (node (lf 128104984289417) (lf 1080950782188978206) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101532535098123517960) (lf 9150666024534118629430) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835670185) (lf 134149546344456) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13758472331) (lf 3506553) (lf 13758472331) (lf 13758472331)) (node (lf 7583834161) (lf 1008919576429985870) (lf 7583834161) (lf 7583834161)) (node (lf 936862535504150670) (lf 9298276011418640646208) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946225) (lf 114359947870222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349911) (lf 878307491728326696) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526455) (lf 9298239963929923944478) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 950363984509779982) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 11409817642) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 1135009371618508858) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 1135012667535654958) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 130856045379694) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 765703200144965670) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 134152230699056) (lf 2617319431)) (node (lf 2885984269) (lf 112160387203118) (lf 2885984269) (lf 2885984269)) (node (lf 8560262142083443753096) (lf 9150485882748046737466) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 6272631652368769122316) (lf 16846282987) (lf 16846282987))) (node (node (lf 113260302033034) (lf 10939990062) (lf 113260302033034) (lf 113260302033034)) (node (lf 16308986035) (lf 819741997224280094) (lf 16308986035) (lf 16308986035)) (node (lf 1080978823360118984) (lf 9298276015816687157320) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132506789224625) (lf 936845489046159374) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595987) (lf 112163272884270) (lf 2080595987) (lf 2080595987)) (node (lf 106115288604825) (lf 7084387486198430908456) (lf 106115288604825) (lf 106115288604825)) (node (lf 679963) (lf 1062965521542905892) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 127557308776552) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115288670369) (lf 1135020364117164078) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 936825697433911304) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 127554489745446) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 13153894460) (lf 4899282953)) (node (lf 11068532865974057386020) (lf 1135007171857055798) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 12249052438445024641036) (lf 8855446063959214129210) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 116561320018004) (lf 1220629) (lf 1220629)) (node (lf 134152365310100) (lf 7379535385880762466334) (lf 134152365310100) (lf 134152365310100)) (node (lf 1098997070630109380) (lf 9298276019115222040654) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329300565) (lf 13959806990) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87971266199692) (lf 878307492667850806) (lf 87971266199692) (lf 87971266199692)) (node (lf 138001528610987) (lf 8855392010868080934952) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 1044951123838697520) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 765702100633337892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241189) (lf 1080976073842098252) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 8855274924974350483510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 6125057697579801018376) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 936849888971784234) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 127554758180906) (lf 1597575)) (node (lf 101716705222823) (lf 1135039060579942512) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 8855355989767643299894) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 96766150443016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3506545) (lf 15839395948) (lf 11476770955)) (node (lf 3288719401) (lf 954873082366558280) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423038629232654) (lf 8855365002464456196160) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110620845065368920025317422) (lf 936856484028383244) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 7822338308443889827870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 950356287794053132) (lf 2023635) (lf 2023635)) (node (lf 8121147495) (lf 801732003874881574) (lf 8121147495) (lf 8121147495))) (node (node (lf 855771900802187406) (lf 918836589504331834) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148527) (lf 954865381221548078) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 130856044576828) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 1062939679261163556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 8707718983484380266544) (lf 9463472261)) (node (lf 1400875) (lf 837761899868667944) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 7527136375461634375738) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 936826797213990924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080497675) (lf 3375485) (lf 2080497675) (lf 2080497675)) (node (lf 16107700401) (lf 1008922874964869204) (lf 16107700401) (lf 16107700401)) (node (lf 114912858317001) (lf 8265069196502723313736) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662171696) (lf 738668408241160206) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 119307817394325) (lf 1008898686447255592) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288719529) (lf 864783491727212584) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368537) (lf 116008409333780) (lf 14564368537) (lf 14564368537)) (node (lf 113643491687329514818043960) (lf 11812470832) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351843) (lf 918839882200645667) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 1117002666804314158) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 1071986467847127148) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 6789194543922755797030) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 104465550524466) (lf 9597689991)) (node (lf 7315218445) (lf 131951596797998) (lf 7315218445) (lf 7315218445)) (node (lf 5302214667) (lf 8855355991966666555450) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 738667308729532428) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457229) (lf 107214598766646) (lf 3288457229) (lf 3288457229)) (node (lf 12416606357) (lf 1008893184392413214) (lf 12416606357) (lf 12416606357)) (node (lf 696403) (lf 9150539935839179931724) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 7010591488410552565774) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269907) (lf 123158389325870) (lf 1269907) (lf 1269907)) (node (lf 9150449853405433495704) (lf 9297996775047603634216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 104576584825608356753915930) (lf 950367284655325222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8255332411) (lf 1099005863165591656) (lf 8255332411) (lf 8255332411))) (node (node (lf 127005875314855) (lf 954873085252239432) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624206496) (lf 1080987063388209198) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 7010555475006696325162) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 15570108476) (lf 110512261111943)) (node (lf 61026184060971) (lf 927843788020891706) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323595) (lf 9298239979323086733370) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 7231916387398939181068) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876947) (lf 123158389784672) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 9150422816960100646942) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 9150666041026793046100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 134149948997646) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10738630796) (lf 954863187500105782) (lf 10738630796) (lf 10738630796)) (node (lf 1126004372998078634) (lf 9150666016837537234984) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 14161412144) (lf 778271) (lf 778271)) (node (lf 14020088509751603462204) (lf 6567833613938326896676) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31338833174537) (lf 1008919579315667022) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 8707601867903835865096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 882798990016872490) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 8707664940288851722288) (lf 1335443)) (node (lf 101716705222821) (lf 819742003801014302) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 9150512902146787754038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 1062924286098374664) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3195253) (lf 130857453863016) (lf 13624270987)) (node (lf 4362477609) (lf 1135017067461705800) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967755) (lf 8855392024062220468288) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 13959790604) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 8265069173412979130398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 950367282910494732) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 828755800662409258) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953329823) (lf 954865386523361338) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 1135009369000722478) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 14161526846) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 104464611000356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 107763951239216) (lf 10000375941)) (node (lf 128654337392778) (lf 1008898685709058088) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107668971721) (lf 8855301948771138011194) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 738678309214519308) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 11289668611578869858322) (lf 1080987066072694880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595529) (lf 8265096218100487585864) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 936839991487938574) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007049) (lf 1135014319756378152) (lf 119309428007049) (lf 119309428007049)) (node (lf 136901614297257) (lf 1134999473395974184) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885001) (lf 116010289201200) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 104464342564924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 1008918473160097838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 16376291444) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 8560090982201348735014) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 12348522552) (lf 10134610055)) (node (lf 4094042125) (lf 864791194214334518) (lf 4094042125) (lf 4094042125)) (node (lf 13758980235) (lf 8265069188806141919290) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 6494019602851450667020) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 149534520999944) (lf 107214867202106) (lf 149534520999944) (lf 149534520999944)) (node (lf 16443138197) (lf 6863008537417445982238) (lf 16443138197) (lf 16443138197)) (node (lf 1990867) (lf 9298167931624653324364) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 9529950222) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 138551552344110) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 8855301938875533361192) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 116012436766762) (lf 2056395) (lf 2056395)) (node (lf 16980598971) (lf 16375873652) (lf 16980598971) (lf 16980598971))) (node (node (lf 1035927981128999074) (lf 1117002669690388552) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 1135039055815114798) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8559928836122088685576) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8707655929791062081578) (lf 3326247) (lf 3326247)))) (node (node (node (lf 756688309476966532) (lf 3342697) (lf 1071971073275052094) (lf 756688309476966532)) (node (lf 34637770743847) (lf 1116994972370796602) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 7822320312737077985344) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416036) (lf 96766418878476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1253525) (lf 136352529318008) (lf 1253525) (lf 1253525)) (node (lf 93696104703966975552176150) (lf 7600923336363444011038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680007) (lf 9298240000213807661152) (lf 680007) (lf 680007)) (node (lf 139104933028069) (lf 9932603412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399830) (lf 1008906378532118582) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575931) (lf 864791188308672558) (lf 4362575931) (lf 4362575931)) (node (lf 193520556818524) (lf 1062965522482430002) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980590828) (lf 936845490522554404) (lf 16980590828) (lf 16980590828))) (node (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 8855301946572114755638) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 91268592222216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 1071950177185005610) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p36208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1622401c8bb1005492626b83e709cd491e01b80b28feb23143fa524581fe490e0ad817090a72314429850aa4831c8439285b2a47f067c8ff83a9247b147c3c651b1872646c48fa523b89b6040429b84f2a473132491bc5390b0946c63e283812361483e29e8588902b205c40a486790ce0e04907523585320f12420c895108148ce3ac878ca4631c343be522f868a0502916c45b095948ae1a283d8a22f445c1bd50b9875e42e2914c52f244f17fc39c522589be1592911c5ed0c6948868538022a43f1d6c3be521d8a0a10b290dc109038d486607f8144a42f1c7c3a35215898e161230ec61d0b6619bc3ae877a8af714ac2bd51db9016204c46288690f8a219c8ed817e8f9f205c3e752138ac61df2908c665214946468c8817ea41f470c1e0520d917622e43ba520b8ebe1df2904c80b1026231443487c510ce05fc2a5857ca40f116c902c6a30959480e1d481950ac61e32900c19f23ff0ea485751cba3961f128fec7630ec216ca899c4df226547ee3e691c3078540c61429030a3f31d941d78792a3ef136c27944ef87ea13ba8fac115109147ce2b5857310be15fa8f8c813232e06028f7c5c70cfd47b6228848ea3d7136c27751e990d2219a8f3c10109e5479619a8746a3c705540cd4089882e1482043c087000e02228cfc61d233d45262f385c7229147863c991df8d121ae28eec557092e216c45d883ca3b713f42be51d98df21c1c2d951d785360f128eac75507021dca8e9c2c706f147463c591cf8d361a7c2d951cd8a8605128e5c8c510bd47262a1919ca38f42c41e091c590ce470e4348812a38314fc314874aa37f14ec8d951bd8cf21dfa8ddc85f216146e607f8170a36f04040b851b580fe112a8d9c1ab0b1146c6462880b078103de07e80f7004546be45d88b8909315dc1c7815302fd209e42488bb104d212e455884aa35b135c29284eb0c1e42c28d5c7650e3646a61d1878ca34f14ec2c451a5823205128d1c5e70f1546863b9857d21c3438445c519f8e3618442d987630d361e2a8cec11d0289466e1d682c70631466637b86ff0b65465e43487cca32b01ac071519390ce21a445751918782463e3e288c51015463608e87270631462e29984f0a3130fd4278518788c6433a2fac097222917ce2fa85f30a4146163b291838e4e1e323a6c1b90bea1d328c0c5ab0b3e016c0f0517f8b8e18ca8bec5c70d0145ee01f8022a2f302842b251778a7e14828bac64922b945ce326823ca2e3147c0a3516f8d96171c2f6821b0c6545b62a1916b8e361d228b4c5ed043621d2415c50f0a2220aa8b3c7590ef9459629f862f0e91458e04e823ea2c3001c064481f90ba207a8afc7d70fa1457623f8564a2b710542265159842e078a8abc47d0ac945562f0860a8487025c121515387920ae28a8c4170045453e1ed84e507e145363558632a29714cc29051498d7a18d23a6c06703c51d163a285110e99451e323867ea28b05940b180228f2b1e5400242c183620bdc16047978f2e00128a1c5d30cfd06460c880c8a28319542b2513f913e22d443c440b87be121c205513d87b6170c27283f2a27711ec2b247eb91661faa89cc55f0919201e40387eaa26f0f7c205513580ce1482899c7610dc944c62f38634a25f2074450c8891141201e459880690eb01840f047d791661f5a3d2c5930f4a21d2896c6492257192c2b251298b66008c0ed85b300461ca4893c1270639448610881b7224e071c2ca85972241449e003800903c2167c11f47ef8c9a08fa15fc0e7057d1e763ce87eea24b056c1bc51238fd622cc3fc47ed87be01242ec84068f830f7c02485d908111e863d087c0889f1f6445a87ec800706d40fc82f7089e000c161512183c2004411f511f88be123288ed0e702e9446e29984f2a23306dc02485d9038d21c632b80a304811e663cc88710b25445e04e91158ca608fa343c5310b0d1a0e34185970d0d444e0d980510502073a888c7b1221f23143e240d18eca30fa067c0cf00220342886c04f0bc2073a5bbcb7916ee1bb45b7510b8a1a44260ac910781461592882c6e10b921c42881c1ab06860f62880c5b30d421a02121c64d048543fe1e290fd915222ac407482b8b061e2c2af84ac8c77225441546398c76165431c50fb855e0a6452b4df583ea07a46fa50f98972116c25750f782aa064a87ac6530d5143ce32a823ea1e30df40afc7690ece16ca0aec15d0336057c011444f8bc20742224c44f0a1e1122877c3df09061764086840aa1db02e487446518ca2193c2b250eb8a82051a874ca1d017a28a2873c15702b2008a872c5410291183e430860d917621222c7c60f0b1e1832871c15f0149438645d8860a1bf114c23750dd88c612d2421c1b7037208ca3c2c5210f0a15923d3c7a71085436e29c90d9897a161286bc349020e051a86ac41308b612dc25750d3897a434620984b2a19f104c25e84aea19b1d943c750cb89861612864c75f0f01431e22d8488a18b194c12150c386820dde2a18148829708ec11f815b0caa195c2b241418296144c0a0437586ee158c1ba50c18bba191434b415d823e05740cd50bf8b9218c285ec673217719ec2d950b982c2065285bc07d089542ae1c990aaa16b147c288807d01fe42ce1a48146a16315cc29285670af942be0aa8194a15b15a42bf50ab822a05fa854c56908dd429e04a80990ac9) (ReplayFast.packedGroup 6 0x1754203524ba496139a98ac553092d4c4e2b386ed0afa183c27553118ca21aa2987c4f70fda0bc2978c7590f1d4aa63cf8854a24f075489351dba3b61cc2947c5ff085d443642d910d22e60f9437384f6a413464c2bf51db8a0a10a28b9c5ff0e754566887885f0afd4436414885b0bfe10a42828738a2031a8c877c7590f15435e2298494a15b0b6c10a831a9beb172c20148c5807200f427848bb824e22e602e8520916b048401148b388da1254455c83b10611876308861c8aeb15d497848a98c8e440244fc5732159226e2b588b8912b15cc904488b8ae6476a0a5c1bb0295222629392a89107159c8d64881834e483a43fc04121dd21ce25f928e90df06ec8b94869837245620f9c1f31be90afe0da82be902f07ec88645818a6e435a0c0c577030115fe2b98580858706d416142c5836a0b120e7c1b1039d074e0d881d2839b06c40e643ef87b60fba1f8c3db07e10fce1ed83f2892f15d424b44eb89ae13aa273c4d709cd12762b9857e830b15dc0c2417d8aee05f20c1c5770305126e2ba849c893315d424d44958aea12520e0c575093106be0d781c0900b205c402482d90d220b2417c8b5105d1e5e45a879690db22d444f481b916a206a3dec8b50f791f4e45a87d290bb22d44404837912a20da3dbc8950f6d1e8e45587a290b722ac45446dd91761b72411c8bb104520ce45d88328fc722ec3f14557918a155a400c8c510011f9e46287e6901320244454859901221fa410c80910411ebe42e87ae8ffb22243fe47bf91121efa2c9c8b30b251e56459879490af22cc44146dd91361b722c9c86d0b2521564398592905f21bc2c9455790b2155a411c85b0aad142e42b850a8f4721542854459905e1162208c823082100163d180048f371e6c002530d8bc207460d881d08af715cc2bd530b822a05fe2bb817e89df14cc277530982aa067408c8194a15715dc85552b38a864aca92ac1a924a947261a091c8a317136c8c5513d806644f28b1c1bb22c521d60dc88748beb06ec2fa53078be243d2879c1bb21e543160dd90c488070f7c201440987be1022372c4df0dc903b627080ec838f06dc0e341e38372078a0f2c1b903c908ee0dd823a83c306e40f041df8372077a0eec1b903b913de26d84f689e3136c27844f589b613d2232c3e308c910161ef8404880f0f7c203441f87c2107a11ec1bb047909060dd8240847f06ec11f42d3837a0b4a861c11d21854b5629c92d4a4db0eac93653058eb249ea981c3a724c144ce3909132848706ec1215169837245a2438c1bb10e1432e29c90caa603008c07b811702854bfe01e848aa5fb14fc3148748a5f71d8c3b0869f233e47643a252f9814e039297bc155076204940cd44f38a6a13ca97ac53f0e061d1c3a2877d0e3a188c95b44f389b6043427952f3882a1482978c17d0aa6125a279c70909e54bbe3148742a5db1c0c8b352818e064a043be92df256d4bae01b807ea5d3172438885a10c65468e39291a2a5cf1d648c152e5a5be4b843bf52e38df6473a92dc4db021a496a970c66f24814b7e33a870b0f054b762098520a5b7200c3e352d9886e148296bc4e51ae94b562618586a5a70ab435c483990d220e2968c84f11814b3e2e68634a59b04740a352cb83963f1a964c7470e961be48cf52c7904e10a2962c119217115f62b9857c917314b445c52c3864e1c6439a52c18972122245cc8b90ee54afe199925e8d6b1d0c3bd85f90cb61ad2449c80f102222ac44a88a911261ce435c87130d121e2a95ed0fd077d4aee07781448f8b13f43e252b98c0a1ce295bc75d0eb616ca95ac5630f0120a64558828a38719d495a47cd8f9a470c1de52b58cde16ca8f2c71f0e064792959c71f06821d2a8f6c65b23d91ed603787b4a5631c9c1d952af864e1c6439c52ad898a1b42955c65b0efd4aa6302806f07ce10ba948c5372521460e1d89182a54f038410480de89d3135c27452a580de0392929c57724a51f162bb83c51016203c46288ab0f8a22a40bf85090e714a8e32392408f6b4a2c071882911561ed2950c3e721154a7e3e581cb01721fa644a87e905154a7635d88a91156224293cc53524f14a6e19182ab07894a660db82eaa52f1d2c2f58520a52b1c6c3a3521b85d6486c17652938fe21e7e002885d0f3d49fe1d6927ea5231c348f3511583764452947c41324094a3628e8142909f21a442747b9902e1ee241dc8c510751fbe0dd87eea4f3136c93c44ef89b613ba8c4c4db23114a2e302852f00de4a26207842ca50f20541e35285912a224a941c5130a3e1d1a940c71d0c221d0a93fc2c7231949f63858780a4f71c6c3c651178e4e445c8fc52798e0213ca8f3c4db23cd49de40a83c4a4eb12fc8685273912a1fa28c8c57723214636199918c91731cd418bc317117147c62bb8299017247c41e15271a35e203288bc765075a058488b926ca4df492c39a526d824a49ae0b0819aa4d3116c2b2526788a215928e9c75f23a549960588174a4c7175c17443179176229a18ac3150a3e0c5a90ed21d0e6149863939232a4bf040408e85370289497626b86ed09d5496e38684f2a4b30e041e05185875a461292bc125076242ba92ac53d243304741999218a4a705fc8c7d18f0789494625380cea49f0b1c19982eca49b1ab43b7524b8c1a229a8d0c5730a5a15ac8d0511b89b6446a8ffd1ff0a26)) (q (ReplayFast.packedGroup 6 0x8faa63c56b0af915363e588410f9215dc05d840f0f46153424b54c582b605caa61c3e5085d53062318022a31314cc8c454bf807e010c27854bd82aa05ca285c4971082142aa5dd2410f2152e63aa8772a96f024c06654b5897e1a8c36b54b38ede02b49ed51a98eca46a2a58c55f091152be0b08196a95b144c28e844aa95750e498554a9822a50a452d54a7833e52960aa8170a177191c85d54a3894e1342a50c4530381047e091811ea93f14a42978a96a93b0ea43c6526f8dda49baa4dc6650eaa1dd2a4cc3e724df49bc27354978b4e1a02a4ac0c32897512c0c25493872e08e480254918ec61e4aa47c23b290d523633587749fcb0e5c11c8fe4a90f521ca47948d1faa099472f548f848a096c12c8e62a91b09341278e72a90f521c7bd8e5104a63da2a43d4871c9e097c7b7548b848a097412c8ffca9130934128902ea90f09241238e56a90b14b42948ab6a90715b42754433887e10cc29054818bd617a4290547f8ace13aaa3ed47d157614b42978a98a8fb14942938a98a8ab1724a2a547b849a09647f054798cf202ca274c3e709d151de39a91930af94e663769398a8eb0de48798374a8e7002411f50df87ce437aa38c4c10b1551be05d8edea8db14a4376856f273151ae263858a9c6314e42c44dd39c62374c06d8eaaa8d3104c25f844ca8cf0e4c08a88950781462e0ad941482170ff4085918aa8cb0f9c74c54638cf2431aa30c0cf073a02e4770545f8cf21222a2ec6ed0e69516e29f862908894bee38d878d25f61e42a2cd1af0f8d485e19d9216800b208400247fb90361feaa2bc09d004511663cc8458a8ab171c3c15453853a038aa28c66508e5164e2c98818a89f19348a1544d8d9a1612a25d36f0931511638183d3288a1e0aa24c097047d511e25d84b0a5d7016c97554458d961d12971d2e30f15474697091d0a887459c3ac877f0b9e056c1d190cd06f648cc32381bb0a2e4904a20c3e30ac950fe2eb8710866f0cdca1ec2b107a550ee03780e2a873472c8585437868e4702a1ac619256d50ce99593a6a86302e4071542fa21e4e9aa16c5e723f90b2617682f10592070ca15d413004550a61ce80b90305509e8fe878aa84b054c42f910f2615508e32b80a3047d50861cd8180a3a705848e946278c36189c2d952a3a2ce1d643bf85cf24664a8c3c7541f85b20de2a0ec6470b65506e42a881f07dd50660049412a82f0b1ca0ac76506f1504e057911ca823029c0ba53a181764e840e0540f8c5e1d2aa06c0df02fa502e053814d02e9502605d80dea80f02ec0be5405874e47f43c6517588ba122c244816922e9500e41087d4a8031a9c35285b2a7ff1e2c3c6868907124fdc24c53fd883e14829fdc3e721194c9605d933aa1bf15b486f932509cd4fe63aa8556a7ef21143e78180a7eb0f9424753a9a75205f29f9d10f0301201640288c2a7e302e476953ef88be123a9f6d0e7004602bc0b753eba3d215f29f4c34902814f9e42d8734a7cb1d943c953e3a72605d2903c4bb240d4f8628d844ca7bf104c25653dd80e6046c0a153db8aa211ca9ecc85b1052476a9d7c07302364eba9ebc6a30f154b8633a92e0a7ab144428f8142a7a7010c20253d18a3e05129e7c5610919435e20790d6a79b150c31583550e954f2e2b3852507ce4c829e4c4090ba212329e3c605255d4f168738170a6ef103c9bb53c38a860d349df50c78976431a9e0c3ad0f254876037860524394efe38d92c8a77b1d649ddc71b0f154ee624c80d90d714ede287851d028d4ed631285b2a76705f48efc0b501b2477c25a53379052216c99b53b188b612d29d7c54306aa051a9d6c5d9226d447e33c84c5015e447a882c2e9220a0bc29d5c84110c94ea62838496a73703fc9cd53a78732054c985530182364c029d2c46b0d754e8e24c81c10a0e4e862a9817ca73f104c268539d8c8e1a029cdc34d02814e6693784eaa72f1e7c2fd8854a72b1d643c053938086101a9c8d2d10edd4e3e04980b2a68f12fc9a3538d8c560d2c3a2538b899214e42c3538988e615443b7538785ca05c29c2c6e709cd4e0e0868174a703157c247537f83ae1ca42fb537d8e4e0ec43c9536d82b61d7c9b6537b8e061d129bcc05701014dde05d8574a6eb0ebc9b9c7650f194c8e0ad876526454dc63c6878b07121a240c181c126df21043e5408980be02229b6c77f0efa15942e7864b0d014dae24280b2a6d3196c0538474a6cf142439a53658a361d2a9b1c679237a4b7c2af848d0912010c20453618e460b2c372535fa14e02ca9aec53124b54d6e29885848d3b118434e84aca6b30dcc2b253578eca159285fc5c9217e16843885355885e4c6641384e68243048498c533d815e4cf29a9c09d22294d463e4883f0ae94d3e920878aa69b00dc059801101014d2e32d86b6895719442558464a69304941d8872706394d1e20984aea68b14cc92d53438d2202f4776534187ce4ca299fc71b0e954cf622f848aa677103c24b5339807a101299bc6ed266b17fc90e53338b9e19fa998c45d0ac922d609388b4a65f14ec2c2532da26e17442ea8780a657443c42f857ca653159c376860fa162183c273532788da4c9641b884ca6471e2c24f8564a64313a430688610af94b1e2b683e7258e13a23d3c7a7112d4c7e0868710823f047c011531d8cca1ada98dc06b08554c6616480eca62f) (q (ReplayFast.packedGroup 6 0x19f27bbc5350e0247aa2e5c6a1083212b21ffc45b097619dc1ff8488818f031c871443d887a172c01e84089ed7150c8f34f6383524e2a79cc5c70b9e1d0a78bc52b298d3a06295857e9ca713e4283857d239605fa39bc7190c0a1cda6fdc52f0bfe4f626fcce731ef609a481742c18db60b024a1c64d0ba61a02491c6010bfe2d8a0c3c759030e1dfa434c10109e1061e4348923254648cc01087212606510c169893d12464a8c1f192330a2e1d642b2800f0b5200742cd81870f1e1b04a7e823f07ae071c0b48e52927b16a42cd868092571d64918486992464a8c2d4801d047e1d648de8923254648cc3be865b030e1e3c3448511260a4c0c43482dd05c60dd41e991b3051a3e2c4958927135226147f28958925726044d28fe512ad21a63ac91bd12464a8c1f192330a2e15943be8017030e1c9428d8511260a4c0c495816907aa0f5c43482d906860d14a778e81127a3ce2495c923254648cc01081870e424c0c4958e52924f14b4493857e9257510c1694927a9962192491c1bb036e06f40c392330e4a1d643c793051246249c84094ef0d8a3dda493c1bb037a06dc0c38e53001a006c49380b29247248ca7e85ab0b3a1d6449586810efd24ae49181bb036e06f40c38e53124f1d643bf92330a2e45741a1816907a9248e0c381bb037a0dd40db81b9124637e47b58f871f123d8c13f8f9b1285248e0dd81bd06ea4c0c493892b124606f40c3905692470e5c4914df99bf200340dc81bd002a07bc6fd820500fe0d147de4df9837606f41ba81b91f7e414482a8fe706ba09fc4a14def8ba217543c1420d9bf208040fa820d1bdd37e67e1820703de37e2784cf091e2e40ca7e1cfe91be13c5e7c282651cfd3c267848f9904b63a4a784c25904be396a36cc6a3099a1b6270cc67b0efd37ee70c820703de37ea70ccfbf03da3862740cf091e2e07bc79c4e539ca63a047f182651cc13a06126824f1d01394e7b58f8704a6394a7d8cfb11eea39bc13290009f633ec4129824d1cb53ec6a7a8f989f530bc407582d29f3f3e7c7d48e6304a2395a7d4c25729d13e7e7488f97049e3ff27cecf9d04a609947b94f9d9cda093472c4f9b9f120d747b549ab84ae41ca4cfc5d30f05061e9199303133e3e6c0c387590f1e0af481c86471f3d061e15e8375260a1d643c792330e4a40e44cf90810c8e3e747d88187135624b44d68945051e3ea43608fad1f7209347b04fa99f8626a24d5d167057a0dd498287590f1e48cc3929039133e42043238f9d1f62061c28b870b29be490449589ab29e246f47e189a6933f3ec43ac878f2072191c0c39231057a48cc39287210e2614449829303068653f4a3e86811f3e3e4c1ba94cd0d521df4a7b8fa90dce3f24a0081b71346267c174856701de46b27e4c9a1135a2694294856728ee0bd47e44fb18eb21e3c81c8647030e48cc981835920063e4c91f94cd1f61400e2cd859d25453f0e3008fce9f633f0c7d8835b1f5d3e6e39281de830f1d640c3877e9efb258c4b39240830f48cc39285170eb21e3c98286471efa515435e863121023e4c340834307aa1aa422d90d5030e15927bec7590f1e191c7be82fb057a48cc392872126063e6c1a194fd28fa3e7c1ba868129f63ea64b1896721753e6e91987590f1e191c7ce8f7d057a4c149818f9f06ea3e6c83b9017049a3ea27cdc2fb29f62d044b1896717e24b843008bee9efb48cc39287590f1e4c147be90390c8e400c1e983431f3a4204833903504b23e6a840c6bd22fd400e7be90390eb21e3c32382bd24661c9428b93050d823e7c80194df1f261a04a64834307aa1aa422d8565210218c486a8187830e53fa801d4550ba6400aa7fc09b01915326a7781c72007400c7cd824d20cd48fe0dd865329fe090281cc7590efd3df63ac877f24661c943ac878f1efa1b0432386a9057a144415a834307aa51f434094f7034e48cc3ac878f1efa1b0432382bd056a0d0c1ea8f9f06ea0a34982923f207151f60e2870b05d540e639286470d52196c15e86890e421c4c28b85110eb24c0c8b3925b0dce1c2c3408f9308b615940a6816702b20ba406481b721aa5004a3e88fb2a1240e4a8094c90ace242c17b9502aa13283c2ff89d8a9934c2c46b5039a9961f2a7cfd4c929c524f62fc8017001e0f7c49e4f93802a005c9204f7da4660f4c1a187591efa1e3c3238f931f3b174ca6f81c69f2740e47cf825920d53df63c182e31efa54247ce82611f25542612c825d20d13df67be903704ce409aa83c03b236b174c0e3493d927624f42ff91b512613f0e1af83611f8554161af9004aa0751dc48f550192f226849d38916a9ff007492054fd85620d0c1e954fb86c20d6c80054f98f7221aaa7bc4b90b0953d674994f3849e4002a78c6470d021b04a71935f290d53bea2a8632a9db39041268e3ea9d708e480054e984d23dbaa73c0d7265605f2a72c3611e5d538e329823ca9c301e480fc07300453fa60fd8f609f1726b44c38fe512b53dde7f48f77203e09147c54f77849609447bb4fe99fd23f4c12e8f6aa9bf00340079240a9bb14c42c454bd833e52f2a6dc52d0af953660e094d78a8e15f2a6ac78f0f221c948fe54d38ad215f2a68c5a30b521aa2a67c5970d5153360f287250be21e4a913c3890d124332904c52d2412489a17fc1b1036a0bfaa65d2850d6d53261ba837902ca) (ReplayFast.packedGroup 6 0x15f443096078dda52caae3ca6b2652295aa59d1af106615c433594b2a85f50bc67f8b2f158e581c0d3833924be33e423392190a823334ae383e709aa3d2ab03c569186214b42be885f221e4e9c63b96058746056c3b2837b034e03fc1a28fbd27a2025c88a93e4ac071fb427b542fa48e50bab00c15902e557fe0db82e8a48f119c92355fdabfa04549d3818301722e6aafecbef1712054cafb5247834e03fc8dc83451f7a0564923542fa85e28baafdc9430f02158c3ae914502e950be9818abf0ad22afc2968a6b0afa510c42f942f14f957e611c8368abef02e40c055f58cb61b9c3c055f3818657a2ae3d3d32b8e1012af8c153070247c2af7c0b905360e541e288110f6e57b605680e0abd71cbc1e255e98d2257943d386b6abcf1a44af287a72639579634894a0abc715c41c095752bc349c41e155df800e002406455dd81720e548c781828f8b054c1c787c52bad576e22980bb02fa57669b78496a53b4a7439c55d782a60e3c92953db8a924f6aae8c6650ee1198e331865f105d55e62989578a1a719a486790d308a21a2423995d12b8557560a9838f06fe562aae9c0ad0cd211d435d95d19072225aae7c3170edd573630a862123f9572e7c194291fbd572607f95a6ab8f04240bb4ec99db63ae41268ec8a0333fc43979018ab8b0f8426e8520ab8719a435b524b8a52492aae0c8690a6e4c5c8f353018a264c02adfc2cd2b7b045c07655bb8a1a14640a253d18a224f42adcc11b00d156de1f38605211556d60de81b906354a36287928cab67105c03455b181fe21a429b91e70baa101ca5f8176ab5f056407f8349248f491c0a055ad82ae06f416985ad21cd4c6626b856d10451cce297857107ce1bb498c842889f71ccc27d873aab5715b429485ff07ce492e925873aa7f3054c9fc52f98a524be2485c2f105d21b8416949099212242c01155a9823601d40a155a780fa4fa28bdc17101f645ec0b955a582b6568e0868170ab43114c33285ff1069567e8c28a6eab3b15c41f3926eab371b9cacb48358a5e15c437683e727b220d423652d18ae21bb41f391d525a2139aaccc50f0b0d565e2989595821a47daac9c2a306fe0efaac8c56d09d1554609180e900453df63938f7c8e6f0c9c39b549b8ae2526a9a0c52b26814b1e29392c6a2e714ac8b951f1872a47c2a44c3512aa151163268680a8530914a444abba90a2aeaa0bc34728894ca608a94288dbb149499444d9875a505a208c4d90db90f761ee841086cb17541b252eb84324baa7c4c0651f11031e23180c6ab1f027411d51d38a764a521d5c3ab23a54c8629285672641563629884f0a3ff06a490741a5834a47fa899c2cf2265562e8fd8180a98312cc258841b298156260aa819d02e1561e2bd8865250a1aea0ebc2c7038a070c0eb55858e4a1c848fe91cf0f1d452e26d914aab07103c24a5581a21e15dc3aa884902a6140c2ab557f89b612ae2b2809f0955466e393919aa34b06748d248b388a622ca455c8ab08d955f617882e90dc21c42abdc3df2af30434278557789ba0f842a1871b0a4155d61c0949aaae755c44a4839712dd55c61c6838b128155be3818782aadb08fc1bd556baad227cc3348a16aad319ac33389eeaacf056c1d19414a13718c40ff909aaacb03fc8e455638cca1bb485252c187be0f8c96055618a6247aaaafc6ed214155761a9871b1fc5556e1ef8868a5f31bb497c555986a6150c94a555780fa554aaaac0ff02ed54ce11081c6aa13032425a4dfd8ac61dfa106c8ff0bfe239a0ffd509141907ce106953303e63d9c0ff8dfcaaa70f7c1f0854108955546158862b0469553e1a1954d85620f62aa5c1bf1f3e099c7ce554986da1592aa3c75f0efd55162a083df07c218b485b554389ba0f84a95c7272a5555061f184dd2a7f056c3af8564a8bf0f7c1f1945eaa7b151c0e048698a6e21a2a9dc7592a730f8c26e953782aa1592a9ac3df07c619e4247520587c60f849025533841a384c7c081ed1f75516e1ef83e128b5486e111921aaa63088ca81552f8a6a13c2a96c54309ba0f8438f952b823a1482a1cd43902fd3ab605d8eacaa531c0c2a1834d2529549e14a8fdea28b025c12041d7862a07540eb914502be0de29c8cf870cfa19243c552f98ade4e4427544eda5f244721b2c4ed08110d8e1b2855506c54ed630c93b48c9f179c32785b28eef0a9ca9247718ee215243bb55258cce1ada989c52d2625548e00380110165102e02185d1081554860398146aa3f25744af85b2aa3b02ec5e4551b847608f4004950e964702f45915519837a06ec1be5517812e1fbaa8ac6e50b65205e0d88816aa2706ec12085a90045544602091b4aa1f165c0e3550d812e08eaa85d1d90e91540e2e695018082071aa7fc5ed03bd53ee2e6822929eb00ec0e354f18b3e1a02a77c22f0d9e0aeaa74c05b03c5533602d807ea99717c40ef54c981762e92a3ec05b03c1457e2f681e0a0cf457c83354778db61bc2951c0ff035948fe0279054a35b086402d85f103c145fe02781d0a1771ac4840c5dd0c11419e028828720ab178c0e75051813a431281ac0ff028d3dae3848f6aa007472c0c14fe98c123f9e42c87de9fcb17c443a4fe38a861d2a7e4c2eb09da0ba27e1c64d22c53efe21d87ec9f7b069c0bb4f9b81763e2e8ac81809f13147c3c5878d0be20c440f24f878c8e)))) (q (q (ReplayFast.packedGroup 6 0x406680c942f145958963768ef6a85f50bc80c95fb81a258940ad84672352145cafd5603a236580ab15d10f265158a62e787109dc3033c1ce90ed1dc15896b1288f711e6474456147bd8d461ef2b13d0011fc209647ba562594f60e64b08c1530eaa15c41c19617116e2004b085623883612d2b0fc3cb1e8950be80c942f14d158461b4823914a950bea1780d0a907312c3028b52a69f0e9c1eb530f8c0a15b41f3924aa5cb3fcc12a9064a573114422988731839406680c80d1269e520c29685690afa217c41d92e50e322894431885b2572119cb0886e70dda4c3c51552b986420d0c95c561d8b320b4aa41c52d0ad2520cb0f54b5a6522922a41c1150e3214b4b1183a3219a46a4a1e86ed0d46144437391f7152e294c556854d26514d3e80c80d12c3a14b42b4857d10be20ec9a792e594660fb646388c907da4b929a7d6110dce1bb488d8a2a8f7b21cca5a855f08c2187c9a745e5874643321f6c6890d46287451490ed29410f76b0b8a7880ab135ca4184e710a6039c1f680550bca03c43de83dcac3b5874b1096238a5a15a4a1e86e7241615f442f910f295150cea198a78ac3b5874b10c52d0ad2587e2be885f221e4ca49d38a48ac3b04542968569287a1b9c376911b0afa217c887883b07464ca4b0e543d8a5a0e8ca69871910be218c887885b0e6a4b0c190943d265228d2b0ed0cd0d121a8c9d08bc6a5734ae450d561b874e0f4ab0cd6170706201611c8804a033034480c942f2c3214b42b4857d10c246bc9178a5d2c2f1d54b0b46d98db21b4ab0cc4db08ce056cafdc3a30eca4334b0985650d361a8c232412182ae048292fc6e70c1d4066a17925ea02b406480a4805900a0da2a17c32f08ce57eca17561787065232a17c3a70e4e50baafdc32f073e57eab04c0b905260382afdc15b058e0dd417481752b5f025c2ab5551865e0e9c3939185285f0f4c3c894e30d821b1c9ecd0752026095484b52e58eb24b943c5525fa4be299a9cfc66b015a11ca92fd609245f235446b8a6f23a3459c3ac92df0df647443bf433985ba414a068c0d106722f4e0ce81552371271e08c92008673034419c8a8c8e6f0bc42abc04101650ce655f855706721bb43739167158d15ce0aa8573215d0ce619c85568ae7065c04995508aaf067c0aa8171021a2ae219cc52d0ad2529c07784eb0c1a2184a6940d1867232945828bd30ae6271c2ab86e70e6e0ce46528bd301a232b45828573138e155c373852d0ad2320c2be88631052119c1f393cb01de0ccc17882ed0fda0b1c26a8c3f2bf641b48308153200e1cbc1ae8e530851155e2968569190615f4431811d08ce183c2ab8c9e938f0ce46528b0517a615cc29685690afa21ac3dc80ff138d3e26225939f0891271e2a0811d1392271c199814700d601ec03a807d09da0a845af4737a476327a2b9cbff0a5a15a42be849f90be443c9948baa81a32f4c19c8ca50a5a15a458284670ae603445ff811d093e320c307857d193e218c2abc8690a6e0404ae083e5118a4f640a38605067a2d7a24fc541023a27244e38727230a30fc0a9849f09b621a48f3914b25ba17542068415192e47f405d93fe893f461461f8557193d034619c8bd30ae63294582849f01a115ce37685730a6e327a068c52d0ad2320c2be886310b6217c887871908ce1cdc30787350e622d7c64f83210bf221a4ae087ed00f208cc2c08f89274e034224fcbd30672150424f85738dce1bb48f38c9e893f2f4c19c8ca50ad22c14233857309b603fc2a08719194a14b42be885f10c6443c42d93a725861cd43988c3f16be0c842fc815b0eca42d403e93b7089a15943c5849f09a115ce08a8569193e135c2a087190a5a15cc2be86dd10be218c1f2885310b61034961873116be17e485b4bd386722a32593d3450816112248dc51126e50ce6a17857117a6069cad78b290a5a48bc48d8ae90672497c59386ed0c1e2c442a09218a45f14b445791e929a52b360d380ff245d246e296891d1236069c2b8846701fe0d147de8141006e583c59386ed0c1e4b0c58895c91599581639383a7023a0ce40d38fbd028205141e8c54107a156be0d380ff068a3ef40a093d12b5e047490c8541074e0f4601b83d1063a086402d8082ab5f03fc7de81a7068a050401b857708ce5814b0c8a0d141630a463781530eaa583c67885290dda4c6445392c316e656bc0b8560f81fe585a98cd1af0c1a15c429486ed09ce583c98c460f87ce183ab0cc52d2c0a03fc7de81a7068a050401b85710afa217c8879619274e4ca45cd561981fe119c4c1898517de155c61296178a6e56c48db95a921cd2f4e5178bd3157d524625884b5082613527c3cf87292219f2b0ac4db0295584e3b2910706f52f4e5e9942f0a5a15c42be88610c1a584c077810d24ba2ae2b09c4670ae214b42be8861065e461453e85571572583437394b28aaf15c4296857d09ae1b743768556ac1b58348fb5611a96621822abc861235e217c2bb857102a61d542ab960f88d21dba5e9cbd3285d582e22890a897a72f4c077810d26262ae25e9c5710a5a15f4430883310be443c5e988f911f629acb0593a714f95836299930eac17136c233815b0eca0e8c8c5817506f6159416780a7012e114432b846521520f9427b84f10e1e1444a0093e497a715c4296857d10be443cb048c2526522f4ab04c5710a5a) (ReplayFast.packedGroup 6 0x69c1a7814100fa00f4ae0447580de28f21eec3dd08ea222476555b78bfe0f9c9d6c2a72ba5222644493ad0d5606ac2c4853908ce162c267851108ce1aac8b387590efe1e2c2e786a50d014eb644481ab0d56119c34186691eb94a8602493ac9c5717fc95048898356119c4448e2b0b12143429c84032cba2ae454d83e726da295cb0095b714f959760d5965c9c5706ac563938b0562162c54f8a45010e1b3c302806f1c5559762c586cd207156de11c9008911306ac233872b11121624b1c85110a720d0c201965d157256dc54d565d8b161d643bf965b8d7e1e2a444c1ab158e2af49c59471153e2ad422980bb081e125c41f88291112440c52255b7948218e4adb541f8d7e4e72201cdef08054ba60ad875f25d20f2ca0f920aa5d3056c92194c505ae4ba2a22c5cf2889595633486baa2c3106c0114ecbacaa05e423394430eb229ec3bf886f14aa02b405c82391d963584737809322c24d7ab2cc3cd030d5806a8696010295595e2218638aa4f08e43349526acab0f745614fa99f520baab29c093019159460218174a7c713dc88d95cf27c5593e0a5837aa8c30434b064475a8c211d20eec1dd03be01942f956498a6247dc98b958cac7f04340bb55fb88762314203549782d6159299ac669054e02b473e52e98ebe0df4a8b877e882f105c8a54f5b8b32525a23ac3dd12562b0a238c4710a8e11d22abc6ab0d050f762ab83dd1eb5246e1d1891b0b110f761ee95fb0cca06ac7ae4f5ba66a58fc2ab93351eb64ba2aa8c1ab1ebd3d6e0d583dd0cca5544afd8f5aac8b14a492e555187ba1aac3b584670e565544b2582df05ce559c33290791f5608f4126901aa5d3155c974933507ba1994b249645214959260b686650d561dac233872b2aa20b9c83c8ea504ca3eaab22c5572bf70f7435584672bf558de0ad92f98eca0dea974c55707ba1994355876b08ce4ba499a855707ba199435580ef0ed6119c39595512c960b7c173963707464be2b1bd18b047a3d0cb1d8f10a5f329ec3aa92f9156d4fe605c829d01c14cd60868556a5d31a0c7ad4ee18a5e4cd21eec10d07ba58dc77043ed8c9a09021eec3b502f20fb40d585890a224e2c08692e9068651c42b891a91dc21bb41ee8aad152e28f4460882d25153b861da817907da06ac7708f5ea5d3043477092e927f258de3768ab8a7f3119c3b5868327f14ba677083b502f20fb40d5858b07b21b3436792e927f21cbc83b876d21394fe633590a49dc30ed40bc83ed035603bc08682e507aa0e8c7708a7d0eaa4fe2770c1ab07aa0e9c2c485110b160f6436382b10d9a1e2c974874f1dc228f41938a66ac6714442898318a7f33b8455c52e98cd64192882c41700ee112a491c0bb092d155e23393f92c6e155c33281ab0ed658ca39bc80106cd155eb1b81ab24864fe43958737068605dc0b88563065e162c2c48e310a2218e43c6878b079205643b584670d06155cb224737924658dc0d5817102b205dc2338736924758dc0d5924312464fe43b584670e5655440b8856302b244141a1832f05c64ba4b2486651eb959360d583d6ac97165c2d38710ac930d0c0d5858b0b1238c4288878b2c8a591e1e4878cac8b119c86294cb099e021c25381f3167a02e43358ec8ac8314a455c5105ac6e06ac491817102b2055c0bb9243220a5904b21c5d72a0159060d5872b0ed605c40ab92432afa0ba42cc82d3074e58f60d583d4a20b1dac233872b0166010401b957d220a0ba4119859905a60c2c1ea563983560f62b1bd637076a05e424d866512464fe43b584670d0658fc85256378e56248c3b5846727f25544b1e83b502f2126c33290792c720f34b1b815b219a1d948c5837b05ba3eac13285f51d4958de39584670ed65544b1b563f8dda2adab1ec3b502f2126c33293f90ed6119cb19563b849a3caab18c5d5008644daaa8d5512c51248e491946183565372491d3f9076a05e4233849b0cca5184afd90791246490c1e7904b2c7609647d54923876a05e424d866508ce4fe4a3095fb20f21cac7ae83cb21060d0cb18911b124618e484e563185b258c482c563b85c6580aa30c3b502f2126c33284db27f2119cb06870f28c257ecb1b815b2c720f342f2876523164dcc3288565037a0f8c9205639a0960a7452a56378cca50f483c56358e4e1e42b19c6831eb958c61ad8a7aac5f056411d562d90e2025c2b296218ec60902afdc76b0d05573e2e785d109ed55462cc85a70cf951861da8179093619949fc876b08ce05c40ac81770d0602cc08584d51ea150f61c18a7aa7f30ed40bc86ab07da06ac2c585890a2205c42b193f9035605c40ac856302ee1624288858b2486119c05980410f1a1e2c1e490c50d7e19ac83c95cb048e406a9fcc3d90d8e1e2a917c57727f14066294852f197d0fb60689019093628b49178a330a5a15a42be885f10760fb2a19c417089948be0779313021a28aa770c66b25f1126e80c80d1093648bca19943d28860e8c2f286a31dc2296aa1ec49b2c4248baa19d433021a0e8c2f2943d0d461bb4a308a52a86703bc296810d262615a4a19522fabf6126e80c80d10936554491780ef262604345335551aaa20342a17d5cf0e69367604b80b2893715dc0688a69230a0e9c393930314f61e443c68ac302a6295434486a30e9e15c41cd8aaf1b3a114c06188230f8e20f40c285070935)) (q (ReplayFast.packedGroup 6 0x142c1db8d33064a567c415923915022ad454f815323bb0e3c05d93f723b94ece05c8a5a9a67142c1db8467105648e455a8a9f08a6477441e883f108a20cc42d87cf1a662af42b683e7015a11ba699ca9f0a5e565c69986e71502568439a51dbabb2060a45fd1f114b520c6273884d0c1a18ec45391da8e67579452d43b78a160edc41887330dda48e455c82af276629e48c292d08e6720c428595810e66566c19295e3117d566eacd88bf917e29dc53e80bb055e579c52447b38c0213ea399d5811062142c1db85710e6658441929671230a29ac3d98a66ace329e43d98a7cac2356041db850b0ae21ccc41888f32b37461487d92d10a52441c38c839321ff43fc39a510794d657bc52348f394fa57bc5244837815a0a8cb0391069063566c47984db0a165604abc810d07ca20dc19288bf1062578e8c28a6514d602ec15795e7148d22fe1c7882315620abcaf148378ae2119cb53883102b61d940ba8565014e1144b38838921f60f14406883308dd20c62b88a7714fa114c05d866508da20c441b910f107622fc24b876f0a0e5842b53c381071e475493883c0ace31d94b09837b2b3b195c2325581a4720edaa17c29901c14e660678ed891e7436c1db473382a60e3c8ea88b7221e1cccac0489182be1592399c45111e606021dbc50b0e66527c1db8a9711222a544118a73230a29347708a6091232244539815b10562a6c8c28a610e320c949cc4891871e0e04765880d078620ac1578a9a876f0edc44885710dda2ab422991dd107a20cc9cf4891a93e15c42348891230a4b441f384e7108e443c41d91dd14a24ca453252d194a6299c770c299064a0454aee489194f229dc1f391dd2ce2139a234c57108d247521dbd49f1dc220ac1db86ed14f22ae415786650bfe1aec448918510b650bc53343b7876e2ae453e918514d61c64192959c9dc357c49688a528e67142c2338ee10e662a54b5488238176114c2b8857702a60e3c3aa818109fe1f1c28188228e6719ac39948ab90b64d9a399c7330ae2119cabc8d3307ca29dc22988ab23b91cce29785710e6611a6b538381071e054c2b888b71182230c8879581105a2054424818108d20f0c28396ab81b210aa770c50b1dc25aac4158a9aad57119c15793b32d5334cc53953b3871e578a770c50b2766566c1dbc2af0cca17fc35d889110b6225c416888f235e20cc446910f0a5e15c43b8876f1dc21cec2aa93db01aa0edc0c053b388ce5aa441593b2ad5319acb53c75507020e3c2b8877511865a8e40a964985460f0aad0c509109150be38c832524514ece6998a7ca6ab1a249f24733ab364752285ca910a162a343328733150e4c9605d942f14951cce86d8732906b02ec07047339522142c54686650ae22a0c29785ff264a2a24ad083e70dda1ccc41a8a871bf64d5420685070aa611443e4889127654c9623393251a6629c2992ca910a162a3454185ff0cca15c4b5188bf250a1aec14e8a4a8a1748e42858a90a3bb114c9924d3382b65922285ca830a5e4774538857702f2292c05c882b230a2a1c0678a5f08a6103c6998719022a142a8eed23923b95a9605c8a4aa3bb2a0c3aa81530ae215dc0bc8a4b017220ac54380cf08a6103c69991dcad471d54acd876ead43482c3b2877f0b9e1a049b686472d3f145c3c5569d9b3235d41308db8ad3714e420984bd088d5a662058174a2a30f848a85697815a5a5615180e4a71320cc8d79388a85f0a74af453998ada199437693990e6a50bc07788a702ea20cc05393daa58f4ca45d044e98ada17fc27492c70c1a14144539228ad271ec40705649821a05d429894bf2c915a468c28bf4ab6f15b4adb568f82fa02e45c7568d8ba2171c222566b855e2f7ab08c55502f9576e1ca8b9aaac302b43348472a527444407050d38bfe4eb23d9c571015a581c15390d30f6602d4070482b8d461304a38882b0b0913fe2bb84fea20f1ecc07048f58e4e1e2a27fc4530176576c0be84ff10461f1a479c0b5219d23c61f286e72ac11e6e64b85ff18f91d5e1228f98817f02fc1ee8a8b230a29a419281152cee29521b1d1070295014e029814f02a21e6c3df80f084df1c6419287348183443cafb40bf94f6054c1ee966b15160dfc05f8a69064a04548c840bf87ba29ecb359611158623dc47987592d0e2afc33482f3151623dc47987592d0e2afc1528a7b06fe054cb3588f511e2295411c958b078602fc060880b101a443c40087e310920da41b1826f04e204443ab802d25260b0a9cbc5fd272d585e2b89616acdf0e3cb37568bacee2e1ab44c2a505222f5ab43c77f25c24b7ab42c10d0e1d5a0e8c28c72ad0359dc5ed557d85e2173cabe567f8dda1dca906c80d0aaa4832971c56102e94b7e3ac92df25c61df2387c70f23ed58668c283dd19520f7461e81532cce2ea43aa85712c3159f61ca8393170d59ee3cf87dcacf3075430a8729083a17dab3bc2992bb959d62ff86b8abcb030caf2567382b21592b38c841109959be1c98becacdb32741c78c66acd72a2c1c78a7aacd3158c0ba5667acce0e541c78b98accf30f41cd8ba8accb079420c85f10969598e2f981e2acc31574290565f8b3a169431852478b36168c31843dda48e0f72b2ed47d029158761109642ac0355f4b0e82e8aba7047418e5319822e008a765c57702a61d5498c4a3d80ae0322444c10110d2) (q (ReplayFast.packedGroup 6 0xe3c64a51e7acce479a927d27f017d479e15483c5249e203c27e84f923cd493e15483c521fe203c284850523cf216cb3b84ed09f618048edcbd70d462f22899c3e71845434e08093249da721a4ae081012ca1385e73f8e1701aa3b4a7e4cee717a13e260448cbe992b575c5fec50921fd2d7627e90fe91331b9c32bc0ff249d13fe39492f289db02ec22991da89b30ca41928b4689670a641548b3a8017002c276875f02b602fc259854107ba27144e1846701fe4a4428584d92d0e2ff406884ff0df658c432b8b5d00fa0d247c490eb276e189c28c84470aca1184268465788ce0f7405f800b096613b40ad80ff0a1627144e1875f2d0e13645fe80d109fe1b9c9488c9d0a524b0c7e488a489ff4a4464e85290ebe15044e289c3219244cc32d840b064e2d7403e83491f1243ac3138519225513b61ee80bf00164a4464e852901fe27144e184b308ce1d64b4380d109da2ff427f86e70f02196c1938b5d00fa0d2487582f10a32046c0e1935f22390c9e38c82ad0c020c9c94e44ff87ba30f405f84b3001603442768bfd07321c649488c9d0ada14a40a985410842119c27f8b5d00fa4e9c3e387c90c1a216c273873107ca17e47c444ff822a1c642b685290aee4b0c19388a5114e443c3fa860d030a015618082fd01760152276c0ff138a270c08e888d06662d7487582ad0c0201ac03d807509da1ee444c96548967002c1ee89c5138602fc6409291193a0f9c2b687592d0e434c06840898a6e0404ae094bf0a15002e05f83dd1952002cb0c8bfd011232743768ca917524ca4a5987c6811303fc2a089c51386136c8f3810b0e1e022461e815b0eca142cadf8565214e008c08d8075082e43ac92082d90cae0df2044c54123ce1bf437380ff0e1e042c26d81150ae227144e181530eaa4e9c27f87c70f9632548d78841082650043b78665194a21cc25f846108c612cc92080892632494a543c0ff150e21a2929c4db22964b742068df51929002e1ee8ca90ae202fc2338c810a5e494c5fe800b193a0f9c37684e7108e3f2688793291751002e5fe871901fe320429788690a6e479cae087ed0dce1bf400594bf0a1630f49d38fc90f920c849f34fc986b20b4c7e45253817e0f7407f8c81195215c4233811d0666494c5ae8605264a32741f386ed10614c9629b95c125a323140a3525387ba02fc640852f195215c42338ee7193a0f9c37684e7109622f492991851879494e1ee96171951441e45688690c76530a831c727075a4f92773c5370202570446288f29c5703fc4464a87823a1c9c199914b086243aa418c52f106123ce08e833d028d23962fa837a91ab1d64459c3b30f19225e5f687331859223e0358140911b047403e833d21d520f62b8838529191cce2b891d48a17056c0ba44958202100e08e8333028d02fe1ee80bf076e2a1c28587590806125439990fb107a223c192888c911f43ec44795ef14924b44883920b0a5222ca447d64111a920f624a90fb0eb246145398a7d149202e43bf90db0cb657a453b4733892a1d6441e832521f61ccc446ca6114d614e42c2877f097a196c53280bb2bd2291a399c38f02a612543ac87270f161a2444787330a72161425e877f0cb61adc446910f0302224e05c8e2a8e671d6447388e50e661df49298a94911f2a6c52b8539017216140c084bd0f962ac442094a0907b125487d918f017202ec52690db14a112563ac923911ce2394b434403876e142c5438467092a223c449832508065a8452e440388421d6423391850e4e29e49928a7d14921e2c1f3883d094e02e42018ee6912743ec2978759112e23542ff8893078a0e4c88348d594fa29ac90588b38e320e4c37390fe912f4614479488f876e2a1c297875911aa1c6419283930efa1b9c416c2a321fd1256210875908ce1cac831832511aa12545358a670efa100c38588b2892b418c19288d521f60e3c0a9852f0eb21c9c3c58689092a59d4446888f112e443c306882d1092060428380b92452294a24ac6890eb223ec47c84950efa494e35386a524971c2c37d85b291ab1d640bc882b11aa1c9c9b480cf0f160a6405c8eef0d8e3b4a831c38f06b214bc210875908ce43649298ab90efa15b41f384030dce418c92584e70c0a211c520910f066257f2929c38f02a60a8c929918f022a02e49b488d58eb2235446b9686a6d31c9c46988cf25bd46563db9194a6bb14240c153258842119c53c83e708064222914c52f0ada0f9c273872f0851436615785ff0f8938ae05d8a509beb114c4914d3381722932543cd33150614e491c8a870b0934ce28583b70eb22384471968715120f9c2b690d3151922ce4598e2a950f12f45468a870cd24c92459d1a30c6113a60ad83e70ada14a427495ab245203bc37388a702ea43244199368907b119c21085ff07ce133c84a8df521111cce3ac877f0cb6293414d95f2892b2ac455c8453081e15b41f38495116620f432d860d270a1dea285d35d076f142c1db8d33158e436455e93b3156a02ec39993f6a76756dc86d8a9ea1b3142c1db8d33158e436455a80bb2b021cce192959f1502054c1c781810f962104399518f82a60e3c8c78180a1b314c41db8d330a16566c192959f2b2e55e454090d9071e054c1f286e7158e2a7c6fd87c927660602ad0ca6f022a59dc52d559b8a160edc6999581958e4fdeaf78a5a9a67) (ReplayFast.packedGroup 6 0x1b9c8b38089017e0154373923b064e319c0058cf507bb57c45e84327817e0154373923b0112002c9278c23022a59dc5e8408980aa0c9c005856d0dda02241ee83250e5e105c1f3865f130225f4616875907f5197e02a86e722ce002c02a86ed09d35a0c5ed846981720a64aea441790a20a645d943dd8112015437686e7064e002c1ee8417022a459c63982a32bad105e605898112fa30b45f6875921b25a1c61443dd80aa1bb4373800b22ce2f6cb4180b90532463a044c0550dda15b43738327001602fc3b283dd064a1cbc04483e7113226044be8c2d07f75a1c9d68c2887bb1d9402a86ed064e002c1ee8719022a59dc1fd895512ae5a04b4384e917ad0fee08a967717650f7692787650f8a0152044c65718150156193800b017e119c0448719064a0e4c02a83dd07f614bc87f8735055e22944fe910f2616053476943fb864a32fc62591b1252233221eec3dd0a5e20b21eec4671f1101561c983250e3214a42b6949900a90226193800b017e119c1ee8c0b0a5e0fec611808917da11a49488c2c87f70f741938c0b12fa2604005856d07ce3074418884b0bfe22f461483fb23a2225a1fdc97d1302002c3b29687185a2e1c05c883687bb0c9c00580bf07ba119c08e8727249e0fec19090d32b6a406432f8cbf2cda319c4ff815308d233d45e892df01720a6467881810bfe1f243e58dfb0f6e4a1420b465f864e119c05f811d07f60c8486990190e4e56d4005924f0cbe0a641578bb3110a198a32fc0bf00160c9c92783fb07ba599c07f856d08ce047419090d320321c9cada865f10a20f9c60e8831108e21342ff910f0f6e221405c897b8302502c070488592ae2f22428cbb318961cee05c95d48cbf197c1f38c1d109a1edc33180b92bd9198e5cc846917b5197e5d98cc92be2312a1fdd24f017e0c9c00584670cbe0fec9278727064e002c1ee85290cc60a641578b99176625544ab8bd708d22db2331cc5f18960f9c60e966724ee214232fc327001602fc0f382a918be312ca41852f261e01bc39d910718cd0fee1fd82991f922cea1fdc3fb1dce40649298bd087f72d8c59d852f24a50c9e00580bf08ce0fec193832106520c944c0897d168e01f407f90eb0a32046c08b865f0dce2d743b282f10386008c853850a8cbf0c9c19080bf00160ca41fd8325168e01f407f90eb021e4edc85a897d130225fc4bd8541192a2fb442487c70f921f2c30691af10b61edc942889725224b7c6118c290a52307415783e51346112c05c80bb0bf21cc435c86bb0e2e1c5432f8663110a1a6264ac0bf064e0c84005832907f60c945a3807d01fe43ac08b811b0a32043c9db897d130215043b2967d170e02e414c81830f8e1f2c30687b7250a268c60e8c230216008c853911c983b14a42b684e693470f9422585f90c5a30a420bd3a501c10c9e1fd800b017e119c193841713462d7408a967717322cec4aa89572362575cb4082af216a2f2696f8bd696bb1b9c91d898112fa2d1c611807d0dda30b407f90b506921d6496f90eb0f020bb408b8f5b05a5268e20b83fb0016268c08a8b5d2cee317c5cc4b5d8546002a4fecc6713fe27f467891b123a233d202ac1150e3215dc294856d0e6a2294453910f0fea183402a818293472fb41518c5e882f0c9c1fd800b017e056c3b284170dce1f1408a9677167625544ab807d01fe56fc1a4850b21d60bc428c811b038648823e2c0bf0dce48ec005898112fa2e1c61195ef0dda30a4b438c2c882f1d940ad832707f602fc00587c52cfa105c4d181152cee2cec5e8807d09b6042c080856505460454b3b895712aa0f1487f880b09f2443c3fa84ed03060c0417e8bc9016a072415e841308c656e4ade80229347105cb3e8b872d160a645ae47c5864e0fec05f8541001614a4b3e841721fe1cd414c82af114a2cec5c38bd7221e01f408a862d28d254740c144178a121c64b45432787f6002c15483272cde0f14405910f082e02e4994918f17d9105e5c393a717310c9e00582a907f602fc2a08179064e02e41ca95dd2bde0f1427e85070a120454614880b101e4ae441d885b092e1ce460e85f90d4621cc23184bf28d228f48684327817e105c373923b17a2105c373876507f614a43768b8712aa255c5ed968721922f5c32d8326882f1d940ad83fb017e150400587c509fa13e4294967d12aa255c5e884ed09b6042c080870f2b7e2f242b2846308c2008c920811b082d1f1600582a907f659f45c3871921fd0fee05f854100160474aa18727249e0fec19083292b6a4bcc05c8299072a1f140a981810f961edc07f811d21d601ac03d807501ba029c88e43fba49e002c05f83fb25e602e414c918f0f8b38ac5a943fb817e0fec373923b249e002c15489a318ce463c3e280b5017202ec3008ce523b649d467849a380160aa41fd924f0e4e02fc2a095430dda325405c918f134631ccaf792df18dd325637682a90e4e1504aa1811d17321f1430083332b6a2f5c5b6d2df17b50fee05f929d07f603fc543888d16d90fee00582a907f6317e64a84fd2bad0fee00582a9253a493c39380bf0a82550c08e83dd1346319c26d886922964b741fd840d082a317c8fe80bb08a6125c4228815078a0e248f38792a53b002c05f8529253a4bcc14c9252a5e703fc4468b3aa53b002c9278529055232545cc9253872a2ff65fe95dc992b))))) (q (q (q (ReplayFast.packedGroup 6 0x38a060d2bf16e22cfc85880c110bd1f2693f8333257e31b407f90b1028221ac5cf806b0f722d8a39bc3331e7918ee05d8bce87bb46141ee4469a52606021eec3dd00a6113e1bf8a8087bb014c540830182a622fa17fc56f017f1bb48ea405385fe03fc1ee830105fe02fc922966f00a60c841948325028225f44c08bed168e01e4039800b02a60e043aa90e7182a05bc05782a300460f0cade880b057a1cda029c44f08d215bc37680532d4e2fb2234cc2319ca319a227d66f089e054c1c087c92322203c91d885b0dce2132227cbed001621a491d8c5507ea1b9c625852f070a27f21eec2ff01fe0bfc199811d0e4e56d493f8301017e0504227832908d20f7403c807300160484af889a527da31521eec333023a1c9cada8469076a49fcb3383dd0dda15bc5a9815307021d5440291d488d30ccc0a089571676002c090807900e64fb45df43dda4fe4afc1ee8c66889f0bfc7a9852324fe4afc18080bf076a113c2b786ed2d4e2e64b33829117f9113e1da8c672cda054c1c087550f92202c40095f917a10c0617f863b06010b16343852d298e21ac40a886310b6217c3fa910f0e320c941624301a48a11a2162c393022a0bf44d190ab06021ce41e281830dd2053c02885e103ea09e4162844f039d11a634380ff0a5a531c43587b908d20c84194832502822d044b3896300d601e403990e702de1ed6053969488d30e1429694c710d62054234463b85fe49fc31d40f3857e039c3f887a101e603c401986dc8c770bfc1c292190a8203fc39386870a5a531c435881510c246bc42f883b0ad602fc31d86ed0f6a1dcc3b885510cce0a8c1e1838911620e241ca8793117a2e4231dd2bf172e0a8c1ca83c285ff223c05f863b05fe29a402995a5156d0bfe29694c710c218342b5863b111e569417f8a67220e591217fc52d298e21ac40a885f0fea443c02982fe88d311a41e08c5f872a2df25aecc5f10d5265e1c282a3078d223e8c2863b817e18ec29694c710d620543438a49109f0e5414c838507851ed62b181708d0f14b4a63886b102a21848d7885f100215ac0a9838f0702452a31dca7b2be229521fec3b31e910bfe5338719064a0e4c08a830103060f1413c8a52817f1a1c29e857905fe0ff405f8053109e4954a35919c817f0ff4343853d0b0e131c05f43fd85fe1a1c29e857907fa14a40299255109e46745f792d501fe2f942c385ff09720abc5f4840f017618ec3da810f16824d441a4888f266d213e376856f23aa5a9c45b88c10642443c427884916ba59121fec2ff0d0e14f492a80bf0b0e12e44cb8153070233941fe90b51849265e05f86870a7a161c25c92d505fe49544cb8c4918ba22145f54997817e0ff6343853d0b0e041c86c958c817f1a1c29e85870d0e49542bc83fd02a60e3c1c08ce5017e002c60940bf8a7a041cac691f70baa57ec0a18141021e02fa1fec2ff0af2465c2bc82ff0d0e041caad958d2b620ff400589972c1d46760058be6a32f002c629514b8eaa0da41e190fd84961dd285acbeb216a306a85fc8150785229615783c285ff491434340538dda15bc29484d70aee1c641928393022a09bc937946d114a0f6c019910f0fea214c855818305fe014a7a9c333233920de1c296488d0f20dca35868698bf0e1415192868d0f1a1c41b47a7819e3aca343d0fd0d0e452c2b786ed231e4b543d385870a1e317c0a9838f0702475485f88b708b612bc88780b50301317e3958f5314e51e9e2b786ed231e4b5425c87a702a60e0462f47a794e629dc2ff82af0176103c3d386911491463e53e95f114ad452e53c95f114a5441e0779242a1fb1d9487e83851e8143f60ad817308f215941c28d40a17f42fc3768c5ea17f29e485a8aac9ea717fc7a990bf1e9d1a1e3439579021a43662418176a1a71a2483150b5855e02ec1c7958a98bf47c485a82af14920e3c62f50b5956229f405d838f23aa51640c04837906e434485a4465a14e1192868d18514ea57c452750b5a16a0c9453150b594c642d438c95a502b62a8c0b880ef28d942d653a8153071e0e043e49191101e216c42686e70dda565c5514fc980c203227c4d1fb02fd3d6e87d83c29dcf14b4a634e2b81de22b62b79644904f0fd4434463b8dda15bc207852f0c7613ec1908145029203bc0359645104e10b231dc56f0a5e229c456860d0c76591494480ef00d6050a67ac5150ac933c62b791d499cb0c948d84c958702317e3aa95e10ee52f2625c959924592db615780bb2b152d8e14c943096bb043c95d4b45a38a531a4bfc15b0ac90bf638c811505f91fde2348c27247629ba17ec2fd0fee47a48cb897e93fb0e4c13790fd078120c61e0880f106222524d1c26f114a22bc88791e912ff42ac4aac54b0af922f634486a32b062e52458cc6f0f1a1d3c8d048ab8bfe2e0244cd3f31015225e1ca839317191e9e35c87a70931221605d852f0e320e4c08a854d0305214694388b0909b13f49b3484b871e211e1ca8b9e907b19ac05693db107920de2bc800a906313f4455482d864a29ba3e4c38f24b11f160a9838f1f35198e19482a90789197e1c483c488d314b41929466882f1a8c83143fb86520c945a2432787262fba05fc321232102261f38c1c8017002c8ff80be80ab15b41f385ff1061002e05f800b00aa1b9c91d8089064e0c94611889918ce11a45e8432780aa) (ReplayFast.packedGroup 6 0x293c765866514a61dbc373868c82430a9cae140ab81f60482054c3f3092601b40d3852d0af211542bf885f221e02a45409303262d02a6296857f10ca4a14431885b10c246bc42f910f14ea15a446e88d9076a15e43328a65117e1dbc05480ab0aaa1d4c3a88aad02fa539c05c86bb263a17ec2fe8799110e1a62556c509022604449cb873094cb14b437386ed14f20434a30911b0642443453948d181722e7a22ac3b502f21152448c5532ac10fce03681a7076a15e40bc83f31122233624d8aa69123054c0d3852d0afe217c88793a7119a233c4488a6326062aaa467ca6526062ad2466c52d0afe217c88793a710c6216c43091af1076054c0d3856b0eaa23343b78665154202ec0be85070a12493424c48cd8a5a1b9c37688cd11222a8c3468a62919b2994556868d865e51821f9c3b50af205e41f984558936315a1f9c52d0afe217c41d8a4914ea579453b406d834e0ed4296846726324d9c2bf885f10c2218c4358865221e46bc42d88290f724a149d28153274e4abc5238a5b119a234439383a70ad61d54197845514a21a3452685ff00da05f405b88cf0ede1cc432e866107e5233e2ff845b0dce1bb4529810d23ee13dc28783e523be10ba346d3370a071a243bb4455a21e4abc3aa88d1119a233c46993a7148e054c41d80bb02fa140c283850902260444917849908aa115c346924d26d21b9c3768a3514a6449c9c453a58a5a15fc432928510d61ee442f883b221e069c5408a490ad60a7405c80e1014e4e9453b934b14e64eb63339292a697116c25b9337091a1a249a553a581721a449d153a18a0e12629c4c10d059122c643292850eed1fee3338501854e1aea22cc8b102e90fce28087170e2a1164917406d8a0e142421684290e621ce4037806d0b861bb419587fb07e54e1608684f6a49b49343985369855a180407080e30d761cc401286610dd24aa29b3c1a714fa14b42bf885f221e069c52b92af82a64aba99bc45b096e4f7a98cc1a70a5a4c0c0c383890afe217c88789e7262f52d452e530f8f96443c420885f29ae125a7c9d62b10bd19d60c38389260614b44f3910f10be534c33a49e782a64e9c0c080b9148d19d60c38759237a1dfc0bc867527ae1e2c0678bbb0d7e02e41498ece8ceb19bc33a87590a2e146c3c494df1f264d7c97f92e1003a0f8ca8489e6a5ff06dca4352f38f161e343448389257606042a585530afa4b8e9d581c0a5bb4ca45c748918ad215f442f910f10764b721ffc3ff11211a7625d845b0b96104c34e92250cee0fdc86352258b66057c91252278176443c41d8183244e4e8296fc727074e1e4296ec45301764ea295cd2070a364ae49eb52bb8f96443c420885f29b14ae625d855f0d4612c490385cb10e648143c88063079a032436a86d7003619dcae68636957b2a041cc8a81157a054ca1c52af8172508294ec10d0a1513ae27384eb07ca03bc971848a969b2d343008c30a52717fcac347f586921fd20b7c56102dd488628c811b24414a1e20c8520a4ef0ccc07f8140a4df1804957525397fe4e9c61f524f8eb226d44d99686a46b1d648de51fbab0a1e328f3d65f108526fe3ac89c1137e5a1a8d8c0d1191946760ad9518a32f09447904a69864a29a28c8c3951711452e39393c086cb011c1b2510786fe229286cc88b078542d6278931723ed42ae9f5881281f34d8485e8780818303e40604d43822a0e4c0c14ce5837a06e418f4c5f8726317a549c00b1525319e0ad8d432c9d308e0ea95b297fb180415586b8979306f40dd837496e346146094b53872a475a5a3c9951326474259dc39517212ade03580ef028127f642287cf02f9268e621839b175d25f62cf867e917b03fc7de48af917a22ba45fc56b0a5a05e424d86650afa4e2443048bda3d23b9a458c56125fe439a447c56102e521362d5867e90630e0c3ba482d97ea4e9c61a480580ae008a3fbc52928b91cde294856f0dda09bc18b91d489d314bc9e34163822a29ba060c1632b7d014e06091ff00a50ede9e4848a85fb0a64b3540538182014c1da84e914b60edc563805305fa0e3c0a980c10af2002c55592d5153e17fc05c81810f964a1435c86890d222f2455a43b7a8d60edc55544e98532296a17ec05309d20c9417e873710591fd603c8103028113a606082fd09d2491429e857900a62fcc005858718b6130c25c8c51110a3192274c0532b410f7615183c485fb03048c2805324aa2a02060c0c105fa014c6168115064a5a0217ec05309d2030606082fd071e054c296805307ba0c942bf885f221e06043e4c0b917190f76029837f071e054c29683c11062222c37385670fed0bf61ee8053112e0bf41928737a48a2fca17ec52d00a61cdc3b287c905fa268c15e86e701fe056c0bb82ed05de0df41a487f18082025ca87823e8f932e34ad28c270fe242c239bc52d00a62fcc08a82fd134603fc44a82bd0dce0bb41e2834905522d5a1eec053105a0f7439b87c9221e202c91a47c98a5a014c3e48053105a1fc6435881524691f262be854b215629ba39bc05314b50f76029889681830f7407f80530e6e0ca43e4838f02a60ccc08e87272b6a4afc7a981410a1e150403580c100f201cc3f890b110be218c88788291092060428380b9016a14b44af8bb90242008c05d8bcf085a43742ff86a317bd1fc61c7815317aa02e414c81812222)) (q (ReplayFast.packedGroup 6 0x4ccc12089650cea1d8438885d50bae12244bb806b0e5658049db811721d6134c45591de92ef0c841a484fb132e2d3233ac6750ac9259623c93d891bb136c434962d0906121c9ec483197de1a1c618482d8a5a300c5ff8be30fc715aca6387c990c246bc1f9c7550cce20c21ddc15b01fe142c1dd875f014e4a4406080af01625464aa0802307e60a8c23e877e8dfb40ac82182551fb511f63af867522b90fce5ff8bfb054e42c443588650f724a1407280e1016a02ec5fc845b083643548ef85ff17e90eee07f850b014e056c1f983bb0dce48ec3b282a30cea45742b2847908fa422478088dd09ca309a1ddc0ff0a16056c3b2817b077636fc2b284792131177e1c2866720f10eee395964b2666029c1f980af0a5a177c1dd82a3078a43fc284889487771d94057815b0dfa159423c907507760adc0a5872da09609547f046fd9b360eec33ac2b71aed177eb25876502b60e24ab643f38a5a300c5ff856b298e199c153886b2526249c3dc8bf50d12038499b80bb17f109b65f581bf86fe592205bd23502f215e403681ad0a5a02dc2848719037e300c3e4857f10be443c44b8182837f03fc29694c70bbe1a1c0df852d298e21ac40a83850546317c1e141bf81fe142c05786750a5a531c4358815132e03fc28580a702b60c84396852d298e21ac40a88610fc61cac1c282a323420f0c3a7838906f608dc13681bf07e60bc22efc85f221e1c642ef886b0f72142c053960916fd02de036852d016e1bf44b0882d17e61f240a9838f1f1525866018c430e1f45649d346fd816e05e42bc806d035a03fc296850b0dfa1c3c416c1150f870c941c98795912a0f72387c0a7054619d461390b110d61ee43e480e08dfb056c0bc857900da06b4601876502f6328c858885f221e0ee69948bae82f7136c8ab8868816f05e42bc806d035a1aac233852d0aee15aca63885f10c2218c435910f0c1a216c3dc817b105a1a1c162896512c21bf45f5925d0dba1bb401987350e620ca42dd8a750226044407887bb0f861e544108151016e0fbc0c084250772038a37ec2c50d0e259c4b180ff0a6e48ec38786e70dfa473c29694c710be21ac40a8385054646841e1874f14ca0e245f487930a36481a416c52d298e218c414885b10be20ec88780ff0d56119c2bb8977022a299c9d38c3b10d248ec8c483e50dce20b439a832126ee30e4903840d26364eda4bbc52d298e217c88785df97c60fee9578b7e82f714b4a63886b102a05e42bc806d035a03fc060850b015e02c42ef8675132e0b1405383fb0a5a531c43587b9102a05ea4b5c07d21d505ee1518385078605ec07043fb86520c8429694c710be1aac233857714ea25dc4bc83fb12d6008c03e811b21d529d629694c710c6216c430860d10be1bb4926496b864220ec887897712f20fec604802300e64edc9bb9207183519d60ad86748bbf01b40bc8579035a14b4a63885f221e1aac23385770bbe045453387a10fff4ca45d347a182b603fc3a9c50b0ceb136c434847d26ad177e07f850b016202bc05380c10a5a531c43587b910c6216c430860d10be15ac4b7896d12d225ac011804b023619d45fd925d0dba1bb401987350e62177c08880f10f761e843ca87ff016e4a9c19545df92d625bc0ad910f0d56119c2bb85df041e18145568bf50d3a2fe233ac96b12de056c414885b0a5a14dc434923b23120ffc1f286e717ea2fe439a840f064210ac0358146893718b4222416388b6511a036c1630af2069c1da817900da1aac24d87592886061c3bf923514ea0f34437867482c715e40d383b502f201b4355849b0a5a058c55594c710be443c3a9918514ea4abc52743ff89b6116c25d85cb07fd299e29694c710c6216c430860d10be1bb49724a65817620ec88785550aa24ea20b1c16314a7056c3b283a314c9058e52981a700da05e439592b90a5a299c086918902c6531c42f910f107629e453b8a5d14e604549bb41638a5a29bc5408ab502c62a7c38c854d274d299e52981a700da05e42bc83b50d56126c2968577157a531c42f886110c6443c306885b14ce1bb48938a5d022a1c64972d2c3249b177c39851278a5a531c42f910f034e29e69d392af148d299e53393a714f12af653781631579294e03683a70e4e1e4434f878d065e53f4b0d86c10d8e294a84bd2e520bd2ab605d940c8ceb061c1c4852d02a63e6c33a4a65a3520dec28b836294a7157c244848d07be44640b682f105d217540de91fc91bb41d43b6909681531d7c38680a88f3315840b4848e8a0703bc0b693f5264111560dd823d10e208ec43785a900220024057848f28260f94077932080db01b40ad876507460dec2bc81a70a061e6422a45df8ad614b426b925d0dba214c01985bb0bbe108c30483ef11b3206c43c48cd853a02e4767475394c64ca4527450380da0e8c2968753298e1d9443292850a061e3a45fc865250a140a443c45d047d1e663c7878d0a2e1c9493490f48ea701b4a2181a70a5a15fc42f910f230a52a4537475181764e8a090c68902411a6615396548d1b42c467c45fb99f242c442f910f26522f7a1f9d64b047d02a60ad84db253a04348ab84f680db069c296806d015215fc42f910f274e4abc2fd818707e6296a2fdc3a7148d0fce2bc852d0afe218442f910f255e15ac22a93a707e511561da817911990fce52391af0eaa) (q (ReplayFast.packedGroup 6 0x33ac3518163016a3e2a429cc6d298e20c64358815106d20b61ca838f172d1e6e08e8727066656d407f80ab09b614dc434955b028e100445d942a8e730abc949469385460382320d1190bb22234204450986521eca282d43f05d105ee0bd850a87eb21a41fa8c8689af143427084d700451406247849108b6134a26bc07311e5127e4188c3a88af17c498390bd0b66116c3c084238baa123a208c73918690fa60ad88e481e714b42bf8423016e01b442f886310ca443c42d8829250a03cc1f484110bfe054c29692af0e4e2ebc3ac85010a1214140bf817d085a0e2406c91e0882301b4079885f07d2443c3cd43e981e62194942886310b6217c8878423077603fc036852d07d217fc24f850b188605d40a685630a021424b4743eb8cb64a4a1f4c0f310c218341dd80ff00da14b424f850b188630fc9488679187605d43cc856307ca1e043738a7881e7108c1dd80b700da03cc43587b907d2135c431882910be443c29692af174e1c9c2108333023a03fc26d853710d222ac0a384011176020a1f4c755014e0e0c8d086e70dda48ecb048ba681e7108c41680f284db0a9c94940f38ad6218c414885b10c246bc306885f1076443c21180b70776047407f82f300da14b424f850b187e263c4c58853243a2d3c3938b8f017222ac61d826d2c8a1b7425d80f307d20fac61c8a6526ee103c99d84990ede142408981110c82115c3498411255122ae26d853710d2160429083e500d6103421548538dce1bb491d8c3a893f02dc1dd806d093d1f0e0de95fe893f029c43587b9066604748cd9609171d108e296857f016e0eec199811d01fe01b442f910f0846127c0ba81590f8622ac036885f221e1ce421147c38666047439395b501fe02ac39c854122a259840ba449f8666047407f80ab015e02c439395b50e7215048759543093d1ce69578ba08847108c432928510d61ee41dd80b700da1f0c199811d01fe142c61a888d21d62d3c03582ad01c64d2c05d8c388847217c88780b707760ccc07f80ab00da108c39c879b8f36214a455c07b21d5214e9578bae8f3748d49578baa8e73217c88787390f36135c418d2af174d135e3aa856b10c246bc42f84d70dda1b74917876f07ca47b23cdc11d09b614dc43491892ab6051c20089b30e4e22ec88e47398eaa047405780b107061c9c8d095b50dce1bb491d89c10e7231fa211c0b707760ccc08e80ff015601b421187c30a1630fc61a8c43223e43ac03d879a8847218407f84230f86142c61d8c3f186a131413647c38666047407f80ab015e02c48cd879b9322263439c8c348ea701d48754739a1d6127e03a8022884703fc8c49185186909b62b3860d0a5a1bb427540b784da045429687c3016d0fe6192852d022a0e4c44a80c1854a0f1205bc26d016e01b429683bb0afe127c3a980ff0e320454296857710be218c432910f10b64a149d3926f01822d3c4c8898d18760d2426b8853081a108c4b087590a0217e42ff8c350a8201f4875844b089a046c1fc84832239140639886e70f02196c2804423881a14b437686dd0e620f9421185f9186a0ee62a090b6818314b4431885b10be443c07f871902b6142c06080af01620ee43af95412a32008c08d879b258e15048a8807521d60c8439c87350bf21b9c226848521911e6e08d875f0a5a17fc904873106421b9c86482f10cf645740e3850d2a410ee607f815b0a1602c405780c10a5a218c42d926f10c246bc42f910f0ea61c6408a857710621e6c3ff84d710a610341dc85670a8214b437686dd0cce1cc41f2876f0bf2112c3a7807500fa546449780229063218c42d885f0a5a17fc398883109ae1bb4429840f054e1d9464d867588b619d2418cca3105b0a9c2b593ac8f372194942885f190e0a9c3338765244e1aec33a845b0f351d4e296857f24761b9c07f91890e32217c431910f10b64e9c39885ff0ea630d224fc52d105a327c24f90b0905b03fc9488cad298e217c88792530ea7056c3a943bb80da15e40bc81ac84db05e42bc806d035a02dc1dd882d10624a4405b84670a5a0a8c455857f10be21844358865221e183440a928512ca05342b18aad0f02196c33d86730d6e1aec34485fd0bfe2af41e2826d02fe1cbc2b388830222139c01983ef01e22d363df881c957b0e241c78f7d0f252ab62b1852d016e0a8c455857f10ca4a140368179155a1e6432d86b70d120ecc3c74aad8dce14b42bf886b102a218430683e514ea09b453cc56709cd29d61c78c5e92cb14b494882a3115615fc43587b9102a03fc0ba80a727f22592533c4e109be0b4a4b2c97716f922ce22d8cf5096922ae5f78c251156054c1c7856721b122ae1bf8bee906320b40bc857900da06b494880b707762f8c5fd90b110be443c1fd482d816e01b40bc8579035a0eec41688ab054614b4418857f10d62054431885b01fe05d42b1815711661c4c39082d314ce48ec17683210e6a0f141c7896494cf14b42bf886310b603fc39586e714ce1cd4388832124c522ce0bc88b294cf14b42bf886310d246241f28dfb18221a1c5f248ab80da02dc0bc8579035a0eec4168169077620c429682a30afe21ac40a88ab247623744b28977871e441a4b2cbf30dda2faa46ec2b7209d22ae05382a3077620c4296857f10d61ee407080e527f22194942881510c6216c057872b0af203fc37388dd2c96) (ReplayFast.packedGroup 6 0x1a660a9888b037d127e6298be7082242c2239c395071e2e4a214ce532162218c41488610c1a14b453c842b08520364af543bb983a57d4236412180aa0b1405b83bb0ebe0fec07f850b014e25848c2815b2a325504b4384730a5a15a42be841102422194942886b0f72205424f83890cc6211c5c48b33069201f43ff85f90d31211e05c942e893f03fc3b8850a824314b42b4857d10d61ee4430883302b615e426a849f024230349fc8b80893f30949fc8b8488e70fe4858886b08221ee460b93f917050fe660983f919a911be1a4807d021e051a208c86b102a0a8c42943fb82b6043438693e3219104862b4846e80ab01b416280b70a5a15e44238759077603fc94888f30ad215f4430886510664a141fd80ab0e4e047419995b512f646c402a8541111a43acaa1807500f6008c88e90e7012602648538515057611cc2688121096901562bc91b10a5a15a42be886310522184419885f221e1d6402a87810cb6127c20888e507ce4a4c06d847080ab1b9c24f8055082125ee1998727023a56d4948875912f65a1c4c7c5412a850fee03688470a5a02dc16283bb11e615a42be885f221e0fea4c5c7592d0e1dfc00d800d28f123ce9488c892162217c88788f292f715a43ac89bf249e497c3be4473814e15a4334847308a215946c88dad1ada091c1218d5e92c3010c996484780da0b1405b8847077523961f3928e908f15e43af954102b65464b4391b124fe03fc28580a70a5a211c2b4857d10be2184435910f10661ee445587710cd20e242398553261522ae9fc8b7e908f49fc9488c892162217c88789608fff1504a56814688df0f9c2378da124cd0b1603682c50af205e4951479587362f8a3b8c76502b60dec1b185f50a2e4f92162c0b700da15e40bc81ad0ffe0b143ca852d0ee20a6405c8847230a316c95788ab221e46ec66c47718f2a14b45e285690afa217c430886310d6443c3068829102a25ec5cf8153071e06047298663167e22ac446877111ca2ee24bdd1850f2925962b4884fa6564aba3cac52d0f2a0a6405c8ee11832211e2b4857d10d61ee4af64795912e14b45c681150d0f0c943ca42c58ffe0b1429694c710d62054427852d298e21848d788330d0e20f45c942c5a30a14b4a63886b102a1ffc427852d298e21848d78833058a20f45c147ff8a5a211c42f910f0ffe2ebc99492af1806461462147ff8a5a211c43587b910be443c43087ff11e60fec08e83331156127c7659341171e30d405c888d21d62d3c035829701c50fee4b293a707f5259696e8be28fff46143b2852d108e2184419885f221e25844b296070ffe2fea4b2c15b09b621a494e856507ca029cb05496197464ca45fb48f397464abc61b48e5a4520f9cb5583c491770ca4154856711160f12455c333023a2a1c9924853864a0e4c1e24847a98e15f42b48c90906b02d499d482d826a0c7222bc7272b6a1d641d6914b06f20dec168831d0ca6115a3cdc50b0dbb1c9c1d680f38eca0fa49f240b78a5a15fc05b816301e5135e1c781be88ab0dfc1644163871e03e64358815037d02de22a875902c602dc8c2872701e601b4296857902f206b407f8333252203e428490b110be218c4358865221e20a440a87b9250a135c0a6856102d206040bf85070a5a1b747cd80b917362e549a58b910bfe10b48ef806b276d135e08e95b502ea029c05780b10dba0f1441a832909ae02e407044d7928a2e5459a845b09ae159236ec2af05322e6a284cc690dba0abc2bf885f10d6443c3dc897a81f302dc0bc857900da06b41998727023a56d422a929101fe1d640b1918501e60e241ca831d0f2617c43448b971736251485882af01f2218c43286e710b64a1428486b9166a17fc4468b908c831374a20445582c603cc22a852d0d0e15fc43588150c811dc69578bd48c830e3c17e837f0785115605b91850c8203cc1dd816318ee0abc296879b0afe21ac40a806d108e0f0c3dc8c6d18ee0abc5cf82b708aa4fe43a7c2531fc11b7605c8b968c8314b4a638861235e15ac05b83bb06661c9c395879b01fe058c8c280f30c821bb436e83e50e9e1dc40ba85630f321e2c32391432af91dc629694c710d6205443091af015e08ec1c283c30ee2092c800474f8e4e0e243c6874f070a1dca320c52d298e21ac40a882d106d058e91a816285930a441e1416381e602dc036852d0af205e40d688532162217c88782c902a60e3c34392af1f36060405a8bcf0d46058a164c06d016e03cc0bc8579035a214c858886b0f722054430860d0f360ccc07f852d11760b2445583e514f21b9c17880490c8122ae3cc90c711c90b26858886b102a047439383332b6a03fc8c2852d0ce219dc45586e70dda0bb44d882cb0546473c2d983c506522d5cb3c82c891cb46140ba80a711c922ae858886b0f722054430860d0ace047439383332b6a03fc8c280ab1156029c05780b1090a23949029161240d23961518837106a319245dc06d016e03cc0bc8579035a214c8c2839511761bb45cf48bb80da02dc07981790af206b4429852d216221843068a7907ca0e541c4886b0f72159c39388bb218e2394247855f0f1923961ca80a711ca0a8c41a48e5a30a2e5245dc6770ce24634165811d0e4e0cccada80ff230a02ac45580af0162251489448ab82ea13ac2b1965a90a71e6c8c2852d105a214c0a986871f36)))) (q (q (ReplayFast.packedGroup 6 0x15fc2a5854709f206049b78922884702747e441c189fa07021fbc10124f10fae8588e811942209c64242fd8a961272089c79f02260fac23788ab00aa069c33a896905fa1a9c352868902b61d9493484df09b6146422d871b0a8619041fb83ad06821b7467286992802129c2fd8bdf17aa42c44329285084517ee1ca80b91a5d0fde35386a50d12056c3b2926909be136c28a845b0e36150c32085fb117e42c47408a07198a500425b83f72d1a122245fc8970a8621ac43288bf102a4a1405c83c50d72257419085f92a1517ee2fd8c3092d3056c3b2926909b64cdc45980b505fa22fc8588e81198922fe43587b901c2029c14a48ab88de0fac02a81a70cea044c3cf89690e36056c3b288ab023a0eb41a0831d260e0dea455c9690d121d94455849d0afe42c42a5854709fa22fc0e0c0bb13fa0702455c6890e36217c41d896d18420e4c455496d817654f43f449698e361d948a593e5071222ac42f849d0afe42c42a5854709fa13e40bf87cb1082248c45fca53104e33aa455d10f057630849948bce8f3f044c2378055034e0fac33a85430eca056c656879f1936116c934851909b6328c858885f10d6219488787b9250a22ac3448baf265202e414e8c0301c60d0403581470d6e196c28148ab8eca49a426d8ca30ace1c6c8a58c03022a15523cfc71b0eca02ec3cf86890fd229e42a392e28f3f1c6c9f2838912f629e22aac76527ca0e242aa44238d721adc2fc865b08461d221f4c395053202e41454151a652443c405883682271d9402a846f034e0fac33a871b022605443c983e9052b03fc28541518712053e2b588310939044e8c2856b10aa11bc0d383eb00aa19d438d8113052a056c3b2856b022a05442aa9329029d155645980b52006127214ac7650ad61fa424e885f221e4ca45d2415182261d9402a846f034e0fac33a871b07120e743c9814f917e2eaa089c76500aa11bc0d383eb0cea1c6c2b587e902b62fe45ff896d12d249a426d849d17f6217c430886b10ca443c8d787b9250a22fc9f288b3071202d40c088ab16fe060c2aa8151029e0a7408980e3004a1e7c14a48bf8ad622fc24e47e98176272c24e838910be1e4c887883b0f431a249d14675a30a19d46198aad10be443c9948be08ceb15ac3b2815b0fd2280c3d08675022a0e4c5999269070a366a599cce90a4a225441b4675a30a1d940ad8c2f183e0abc33a4a03a30a300455e849c8fd315ac3b280bb139612741c4885f0f1e20ec913868927410fae3b2846f034e056c02a812107d6280c38d93bb279a4614344878d07120ffc3f48c21179e2dac14c929f2651280e0ad8765024233bc6578a03072a2f823f4c78d07120ffc5d28b5b17f24ca405c829703961fa43e543ff8f1a0e2405d92f309fa13e49b8855328950fae0ad87650c8211bc1f5871b0a8603fc1a687c325910fae2b583ff08de01548c2856b02b61d940908b330f42307c1f5885f221e4ca45e641218d460482599c9cb07260e545c543ff8eca11bc0d3817907fe1c6c9dd9373279a461434f86a303be033c1c489cb174a2d6c5fc80b903963b021ffc46f034e01541ff918518010ffe02a846f034e056c3b28641022a0ffc65090b1157b217c887932917590ffe0ad84e3104e0ffc2ba8c8494f342c453c882719452ab68588e8119f6209c6674a87a17e21aa53cce81190d2996207930e9407272c15d83f910be209c7408cce87d742c4a638a05140633a429583ea94a73a0465e49cb92f612724dfd0b112f70aec42f496b81864bca2bac0bb0a5615ec207885f261e20ec2ba49638c561d2a4b0c2631cad23ce38e874a91234ca442ad1cb09391ffe30b874a8ddf0f8c1ef848e87ff272c65083ff19311bae71b80db1d9d1a761c288a48d331d94320848d09161744912468f86460f12345c703241514268f494c68a0f3e4c858449f88b6588a237c1790af2294c0d6441187461dc21fcc56b0ace33ea14ac2950cce54943b7868f0d161bac377885487d71a741ff8cc28777005c00e83e1019212ba15dc83b221e02ec0c181810a0e4c52090c45b097633d491640b7821205d202ac2c50eb2048402a806d016e15e40bc81ad01fe0eec2a083eb01560474199888d2a861f0c875968700ea01ec88e80230126429c15d83f905460dfc6b343f9854634ac6b280b906522cd21f5c3bb07d60e3c0a980ff0a5a0fe42b4857d1116217c2088663221e2124957810f166610a61a4896a87f30e3c0a98541252203fc1fc85672162222c42f84110cc6443c5a1846f10910fae1dd8541252203fc3ac852d093e15a42be885f10c221ac208910f106620544b389632d0e2fbc1578c5f0cc60f145a0832100fa051c087889102fd0eee34c83bb0a5a15a40b1857c87771a643ff92910a5a15a42be841107d621ac3dc881510c21834419885f221e1d6428488f307ce0eec2a98429030123ce07f8b47189a2e4405c93f928160602284c0ff06661f0c948875913425a1c28443eb8ad21d642968beb17ca259c4b1860f2d0e1b9c5f78781055e0faa3ffcc5f0712498234cc4730ffe4a4429686990ace15fc42f910f255e2ef23ffc0ff0ffe0ccc3e1847325221d64296899918a63114b4385672162315c42f8863055e17fc949910f10b6196c3c08b930dce02e49ae87308fff11cc948849f07f2159c34c43f98eb20fe44f589e92d0d) (q (ReplayFast.packedGroup 6 0xf0a67ac19d258933b699885b299d714ec6744a078762281a674c1a10b11339e8cf876127751bfe14d838d07851bde0899244843b430c8e48341023a150c38d8759252a4eec95986f70dfe0b7c2f385b3063608748c04ce58a7a161a650c11901fe0d348e642c5858a014a503c125140d326e3af815b298a4574aa34c97a0f23e64649c251200131a628c850d21653196af0847c98c719dc2d94c5f918a42d262ec7070b8e1d12622c3db2835309e38d87909843573c27b91f7090e14cc9c94c1f8b86307a23ac475152d307e272914f225e1bd23a6c6cf086618e2183c513060e1d3260ed63b1e851d363a681e300ca14820d7d067035d306e008800901052fe6008800900fd17167cf8f9d04d60954727443f8e8210fc31c42c38db60b0a018c5c5006206ba5f5c5bd035d164617b859097d30ea40c345fb817617ecb494be79e92539479d40f181ce03c25eace21084a41ba5e7c41508952f3600e800f01652f1e00d800d016517562ea9392974b14fc29d84d488c3118425a4b9d85520ab45d546b18d621acc8514b97815a2e5644f8b8ba9f203825c2c3af02c24dcc866851f26a6066a2c8c7d70fd645fc2c882c28347068c08c871b240506160a98115073206122b9c16d0ae52e0e2dd881707de206c3ec47d38fa606ba53cc2af1711258653c896096d705843b291f926a60dea5adc19f02aa568a0ebc39f03ad2d1e6a28564968714b42bf48bf8eb20d140d388bf2d0e0ad4915440190d214dc08081a72b620d1445e8171080205142b1815724412d060aa94bd271e064a145c1cb05152cd635193bc896312b4258841b01911d1e2a187469667014413c81ce957b3de47c781f51ec92ab60aa819694f329e4556825904b63a42556ca791cfa09946fc4a7984ce09a412e8e7292c329e44b08e5104d637e24b0c26112c129e67c18e5904be3e5a2f9c5f327f929de32a823c94cb59a43bf4a538722475a17ec7270f2507062fd885f05fa070224cc2bb0932217c3a84a07834242ba501c7650f1527f601285b708d6279e21283ee93970dac86249bf86a255324cdc3531fc525561c5925891fb1c6c9e648bf80aa46e407f87f5028201cc87345058a0a0bb227cc0ff2c090fde0a9838f03010fd608e871f09f1058e1fb83f502c60e3c2bf84fd1092443c40581be82c70fdc0b183f490830ecc98244f9868256d21fac3f707ea13e40d388fd1082217c85888be9083443c9578ba487ef0fd427c88fd022621048588c5d07ee266a420c11307ea13e40d38c3911fa2194942895518ca1d649dd86891082318415786b7a5561ada4aac95502260fd427c81a7106230e24aac11307ea13e40d38c39072a2e521fac3f512aa0e3c4ae495592ba23f427c811307124c144aa899ba1621274740856b18a2209c63643f592ba23f427c81a707124c144aa90b1093a3a042b583f51945255647e871b0f42217a467c6230c2e47f245fcc9307ee209c64d8f1718f921064cd899d0a864a023a8c183030213f44aa45fb9076443c3a84547855250ea27cc8fd0e3615e40bc81ad022613e42a3876b0eb24c0c9829167237a233c9dd838907960f343bf8701022a191c45f4547822623f427c8a77156a15ac24e885f221e4abc52844f98e3613e43ac93bb0d120ffa27cc71b0f42217c05d81130bf61c6c1c487910d1226fc0a9839b093205f427e857d0ad6296a24cc7cb2576210427c8498838312742bf8547038126fe540896d8ad612723d0c0bb221e20ec15d83890f421e4247ec8fd00aa26fc4b690b119d2209c7408cba92db25b402a885f221e4abc5e649bf92ba25b447e81a700aa0e3c4bdc39b175925b647e81a7022601546208c63017625a415d885f216231ac4138c4f0af60fac2a5818092d30e545ce495d8576248e42f85fa91fb015447e88ff1566248c3ac8e190efe46f43398a59158a490434883fe924701545598055159215ac0898a7f13960e6c52c48cd802a006c06448bf8af205e406786a90bce1d2c29f84d3117e443c42f90b1178e233467348bf8306279c05c8b9487f7056cad640a981520fea455c52528fd204629690188f3f149cac8479b8a8256a236ec52f2219075e0db81d68d3314bc90e4555844e42b2281c727280911f62b8957488df1c6ca1b44578ad60fca1f5c52b01762992168d6690ef905ee22e8658826b143c9b241138226550491a846f02b60b441f5817b023a1e6c36e813508ad0faeaa0923502b61d7ca8c81a70e36482c3bf86f7217a468c7f18135054611f4285417b85a2044caa0815b0ebe546423781a700aa0fac93484df02f61a9ca0090bd24f905ee0ad81130ebe015423781a705a20fac934851702f648d40bc88b327ca0e2428182af016a146428680ff0a16029c05780e1147a1edc0a3881106420f12281cc2f19ee04542b3855487d748d40bd83eb055e1d7c0bc80cf0cea056c07f850b056e34ac2814675817602e45e645038aca45741b184790df90fae6178cf719da0e4c4df417b8ebe056c080817a85a3044caa0815b0ebe546423781a700aa19d434c8727075a452c1f583790d12217c168883b12da326422d92690d4e136c3cd90bd0a06328233ad541246a056c3af951902f21c6c98283f707124eec9058e190d121bdc1ff9401056e19d40678ba5054e4fc234ccc01157a0faa33acc97137e327a2fdc0bb1396) (ReplayFast.packedGroup 6 0x17642df8de7224e46022dfc7ad1e3e4584783911903ce1bd421085bf1e5a0b9c16e8ef91e423c74013826101ce3c6c1088f15009e46323d6d1611e0e446410f91808b7f458478391190b7e3c5410891808b7f16fc8b08f072232079c37a8421009e443477c802700e21eb442c8f2104c23c6c1118f290e5e45522c8c0e70b2144362df91611e0e44640f386f508420b6c7908f1d04c20bdc78d82231e521cbc2f0910d26191bd68b08f070cb61bd479287ed1e4e120c72046f5a302458478386f504463ca41088f150bc245fc6f3804f043e3c7c0f3802b084a3c844368f2d23230b9c16e8ef91e3a039c8c6c0710b221ea2436c4250b6e1cbc3b6813d0c163be443c82db10da51dc78e46f5a2c23c1c32d86f51e52540c72046f5a2fe379c8b08f0722323c9432d84250dea0b9c79682e11e423c7c3b6820f0f062d9a37ad17f1bce458478391191e4a1094015865b1df23904379d1191e4a1704b218f2d09ca453c40e88a11e421db437a86f30e5e1b6c78f82d51e3945fe8bf91819e360984790517fa2c23c1c01d865b224e08842eb85d91e5a3c947208c1b010e02cc07f84671df245f689e803309ca2d32098c059026201fa10dc21b2445431621084832725208641087ad00e11eae03887ab0f5a206c42c83ef0cd21822720d0c51c8a390412a8e4aa2ef3c1c78882551e15446e0218407223644da60ecc1d22c3099c8cb514b8d9645f2895c5e1039d449e01d9532a247448c78382651e41448e129824f1e1544461708176a21b3f9c30550ff9e5e094c7a250e5843e1d1286fc10d2c0543168628f2b04a63d0a862c26b04ae3c8279ecf5f1eb21cbc79e50c391b2163a85fc5a70d092d365a680f4a17b108404050b78d061a043ae90a6a1673cbc7a282471e6d3cd67988f351e56091c7a14f3584c2092c7904f319e363cd412a8f308d1f0aa434742c58ed60b12457c719064a22bc3fb50ad86fe57e2855d5c1080933960d48ce4a147047c290506782a60e047c45019820214dc0a347cd871e0c943e693a69c93150c7244471815a19ac238500f88a64e7a801c09328f13d2e3dc8815078a038c190806b21c939261aa81488a8f53e42a34b4587022d141e14955864a255271bcd651ac60bdc6a94ca18eb64d82618c71b26e530be1b8935898531c6c9ba4c2582220cb260bc543069a051a606c52f0dda437a5ffc2a125492fbe03c81469717520431a4b8997161272574ca6b2222211a535c3952bed26160ad912b2a8d0656535819517a62ba2200c19d19410c9e38187830efa3174a1a8744832b0654618832712563092193cc1718520c9c617819525da30c2193c05508022ffc858886b102a26149218bef064e06fa4c2c0ff14d506565358195035230a40ce8c0d15d106565c4898517de065428f83af14f32dac556419588022ffc60b8c2914f221ac40a8b89130a2fbc0ad81951bd70e2441b4c17a3fe29aa5c4c76b08022ffc5748053185e2e24606c40117fe29e44358815232220da5a4c861106646bc41e4a798ad642c444f857b184a305c606882714d526162008bff1692261453c819d14d5317e2be96a310d529e65748153130a10045ff838114d606a4614856b111659224c2c985185e29e45c4d1a7185129e64c28c2f09e630942b7840117fe0e04292857d10d6205453c8b49871a2e2253cc40117fe29e41e1498588022ffc1c0875514d647fc61491a10dce1bb4807498389fa531a444d2db1abd10065358401110230a2200c889184a100460b8983181a0f9c2bc84d5034e3d2c9e980ad1c91260e2bc8401182e0ed42a0898315d203fc8d2835320cd260e07f8889184a42c443587b9034e05dc0539609171122262008c17034e260c4c28101111214dc5a4958915d240642bc8c5f0f3638da62fcc0d09aa317c0378dea8803260c4c29003104e1002801c1a7184a271c5748881185242c442f910f01fe490c801506781a230ba80ccc29237e002c617500fa4763092801cbef255e2e22447c88f091d10de290843702913f860de81b90629279e2dd89e69f9b05843b283af06f53bc680782811f993b960ce90f6839f073c7f386069bc337843638fa11dd137867788ee5084a37827d0cddd084a3b8a704d007084a38227cfc4251f413e761d793049f3701540054f97a0f640041418fc69f270e0437f4f8f80fa4392145c297051511561c684549f1721c4326917904813df630092d287a3069c1e84f7b822a575a53cc29914f132ae0058caa9ef30a9c4e44e4385460a841538b5e813f027c0664de981fe4fa2568ce4301aa37a2567c571273d29d653a8ad115be0e345674ad187160e445684327871e0c9a7b7c11b11713d2604d8155019525f62ca897c9e77592c9994ecf971e2b4c1cc8b7e9d970d8413f82fb16f93b0624286829cb3056c1b783629caf29dca71878a9ca718d4319871f22ed3946728948b28523f52728cf7b1f2e092c7b743d1823a0d1490c8acd117a14441e84e4fa0be3e640f58fc699cf1b146734e378216439c8db43a587420e941694e19a0fa1cbc83b499b93361724aac4dfb8d86339a1f8c18d019d0cb61969123058504f601385b9084a13941f888d90c1504be09e812f0a4112ae3ac81550342162428685110a261e2c25590f68a1314244604df9881e52522b9c1090ae5357e3aa83832bf134be2958cf7a156))) (q (ReplayFast.packedGroup 6 0xa0c7764aad8752005c00e8aaca0cf1c6c0d1853f2b8a419c010801725be1e441d48128a0cf1c6c29f95c520ce534287ec53f06a2503a833c53f07be003c1f091c10c520d44098844a9e37029ca9a4f158a4a183a556c19f019a2ab25b6d4d1277925d642f94d28b8b552c2e243d1823225d20d1c3d103462db407f81a706a60d6401085ad05e60b4c0a094fb05d12db6aae83d092eb007400b917687a3068c41182bd00da0f448cb890e87a327141cc895c8347150c15e84dd07c2068ca95896e8347150c41184dd07c2068ca9583d092d701f4317955287a30e24036800f0042007400b896b1301068e036882307a226040078021003a005c0d181c10d12309a4b5c95d0347068c48448d586a6150c38f91c91e2a3c6c90b4823a3fe0af48df88e2857b0af429d882312d6235448191e511ad25ae15e896b23fe0bcc29d89238e363be2411c2bd12d6248c03688d50702054c1c7882311d246445b688fa91ab47fc15ec2bd11ee25ac491806d12ea283405d854302a60e3c1da835909ba0f8447e88d52a5624e4509898106460aa41c0887a92eb0af447b896b124654b44c0811502a60e3ca948a1307020abc7c4496b857a465c67588f692470af4401c91906d347fc46442bd857a25ac1b488032a52248246ac54309ba0f8438d952b11a9200e1c7806d12d655dc0878849221e248a1b4d577021e0f8426e85432a561c6c2b58381001e008400e801706d224241c5896d10c221ac8d7881523aa0f0437383210e8d0da62b583810eaa0e3c0a9884920ce1f1c40191af21fa0da24b5c2bd00da23244b5856b093a054c1c7885f221e060406188d292d70af4464806d07be240c7bb88ef0a4a1c6c3ac896b11a50af60369197057a20d6a9d8902857b465c38d83812336235c0929161076225d429f88ef11ce42c442f880110760cd418c82bd106a0e3446948358eaa0d9c2a9883523c5466e1c58381232e13cc47790b110d6205416488d2a32f0464abb49bd8e3626f48c051918a7648528c6c38128dd453e06a8e2093f7054ca5549f987624c124fbc3df07c612224fad571122b0ec400e8017024a24524ded3050316469a37fc6ff12a5267606690f692eb14d438f95c492a31d944a848ed8eca056c320406d80da23b248ac0cd23c5226e263945e909f46bc678406d80da47fc4fb406d87be21a44fa806d13f654ecaa08915109e2672036d14f13f20f7c43489f500da26f437682c5122a0674984806d137a0b1448a83af24ae26744ba83810eaa1c64192889aa29f0f7c43489f500da26f426e83e10a8655dca95810f023225d448a83932162217c887914f030525460b0864080db4634036944313f501b68cb89f712a227e4036918d2b4a46340ad919713ee25444fc806d232203bc0b8519192a227e44fa9197262627da8c6d19112a2463401085ad05a623b41ef85ad068a21a407f8504a32346444fb9197910223b28c8d18d12ea26745f481870eb224541c4923102a652ac4fa518d89f223b2083c537020d460629d95c4a2ef0334772495192a246ac4ce4c1d983a45da4a8c34712a224540cf917f87520f524a8d1bf13ee13cc4fa884f8ace14944278950a2c31c7c8aac1252b8901b6036819f1229453e05c8950a26b156c290510da25a47ba81fc5b9084a1eb23a1c53b0e85409606b8ede9fd301140e34fe7a7724a226e1c0d71b853f0628991b2946b28d40378a4c933f0b8c4cf81c69f6f06c42f187a49e5b0d1c1ec4f299cb20df2380c7010ef93c9691c9215098e14c49b141eb83d64092720c56508f24d7a650c6fb19411e8e1f3903e867f1c7c19f87a286770e9c393833b1c821e3227ac101247614dc0ce8155270e4692083c10709e9258e28891b28f4714ec4b1454f82323b922a6c54d0f46153ca034f21876258d2023c047267205022f9d1350be53c7ea2a86349e3b110c26a4f1b823a0b7c18d4f15823a5972308c71d0c221d2a783d21b05d5279e01589e69df3005c01081292b89390638d853f119e1d2a100cfc104023eda6f3c0ff0f852d0638d8c27285a1e32451cfb91d9a0a047ea4405a99607742ad93ba808f011c20241998332065c28f85632939228625f93de913b0554a5e8b41007e05c244cc3cb030d21ee44c83bc90db191c360933290af191c3608680831f063c04d86f58962033a379c5e103f2014414081ce8b7f17842df46978bba182443b87d70506205a34ac5e103f616fe3048fe72225010e021915726bd163e42b8696800707ec00142c390ae1a52001c5e1084a00ac2e08b83102e19a47f44001800209547a24001a2c2196c78386f5084216fc79280011e3e390479082611e36087c37982e11df1000632d91611e0e1bd421085bf1e4a1704436910d1e5a390479080412a061db40e38f290b2a1cbc3798ef905b63c7436d86f1113a228c3eb87eb103e000c78a858f07de000401582c31bce0bcca74458f8cb6458478386f5084216fc79285c110da44347968e412a063ca43978f210eda01043798ef905b63c7436d86f1114221ec23386690b1e083c0598de701fe2fe2379d5031e5200cc379510d8bae071c0208e4090db16fc79286f50842458478381e71e42098478d82210422379c78a802b009e46448b08f071e42098478d82231e52084478a85e10b7e3c941108de703ce21b479647ad8066453a2dfd1611e0e) (q (ReplayFast.packedGroup 6 0x2424945860f122107fe0df88c9037e24740c981a3034e5724488924709a617fc7a741bf955a064a0d4c5a90b3619fa0c9c1bf041a07fc15e81930352263c47b41a9862e06a400590cb11d10c5e96a800b23fe23a20c9c1ff062e14e42c481ff062e0af40c9820d0346068439385a90b46432c19b83dd8d5243ba19bc913123a16a42d6859b09362484388867d2ac6245a18bc2bd037e245448c42bd837e064c15e806d062e0cdc50691ff11f50cde05d83f7221e202c4bb4317801e008400e8017062e24241e888d6862f06fc0c9820d03fe0af41ef8719064a0cdc48e8a0d03424b544f783eb2af215c418b8a00866f0af40ff820d037e0e2c19287190182203c42d88030d2254ec50983dd0fee148c19b46918a7233a226cc2af078b0c941e243eb923a54ec50b4193832606fe15e820d0a5a06fa0c9c1ff07d6064c4c781fe832708340ff82bd03260fac7b195451302136449c82a907a23dec48c43eb80fe23da18bc317017d0f7638c83df12aa203c42d826f0fee1b9c1f589fe8327083415e819307ba235a331c83511910fae29991ea832708340ff82bd2a8a064c1eec3dd102647a45a143dd864a0e2c1ee419387be21a40078021003a005c4bc89290ace0aa424e886b102a064c331838f121101fe1ef800f07c2005c29c83eb099201fa18bc3170fed183e2a0952a841b068c15e820d03fe23fc3b98a050a82183a0c9c15502324c240ce8193071202d47a5460f941e0f8c26e83e12a86261c265891f02aa04643c2930889970e2c4fd420d834647fc47f41ff841a0fe40ff442b9232002c4f643f9821a0f7c38684f683ff226c21581ff09960af410683f91022068c92383df0d2227745068a0113de159c1f3860f210a1cbc302906112760d2447d4691913610ac0ff84cb057a08341fc81a3248e01b437f8691129a0f7c2ff9085129e0f9c4a946ff8346132c92386ff0bfe534484946ff899627644eb89d32162217c41d806d29420d642d4801d0b46005c120894d0d520e34af28ef120fe24441d881e483ff01b415e889b041a0fe440881ff2a7627fc3e2891683ff083415e889b07f201b40ff89d92a7624bc48841ff841a07fc2b3953b057a10ac44d820d07f201b40ff881107be0f8c26984890cb61f1439c891c83ff083444d81a30856491c0ff953b0eb22464320806d002e3d2426980bb1dd10fe60d1806d141e2814858885f221e54ec48f83f70186256a1dbc4d3076d083644d81a308560af4106884f0dfe283c4f083f914321f2478b46ff8b5a166c44d81a3057a10ac1068711248e1bfc0ff8a132abe27fa37fc5ad0b36226c0d182bd085608344278711248e0f7c37f89e5141217fc84590a109ca3c0c07f89028dff068c15e842b113608344278811070215ac2be886110d646bc40a91d50dda1bfa427ca15141a285c50090b10dda213c430420d87be08344ee8a0d142e15ac78b8861235e4754373810711f508360d192472ab608342699094913710ac00e801712de47fc00b81a300da00740659247119223ec05d820d1de510ae15e81a300da0f8c26e801d002e10ac4fa91ff133a032c574889b0eb215940a688c923ba23a2574d1ff0b5a166c24d8711120623fc47788c90dda02ec77b49f58856068c4f08579133a244400589d3098e3394473499d803a005c4b7c1a119d2144c4ce442b857a068c036842b13c22764497891103462784a9d89e507021d541ef91a10dce1bb49c289d6925f14b43e2482587be4e144bc442b885614ac15e81bf8afe21ac40a8455037e0e3c4fa8906892f4004819824b20f110ae21589ed00da103c15e88f71bae209440588011076125c2a9855112ae20fe1c690ac904b068c507801d002e255c066838d2b260c944c0811d104a3b9448c482582a657c45748f1b142510ae0d18a0f00da119c266892f104a10ac2128dd707be007400b80cd1dc510ae03681a3141e119c266892f104a0f7c007801d002e10ac0408957019a02f47d0442b881e25bc29783df107e20a421583e710d227fa4b7c453081e3762412c4530a5e103c4b7842d104a20ec6ecc4971baf02f44ab496f80d623dc0058919033a37a2497ca0f001e168c2cd80170c6e24e4041860500de388a411c4dd07c214dca954337aaf627fa03fc07f088d0af647183d1057a24bc0d189cd00da243c471833723fe271219bc8e309ba0f844ae83370732218c4b788292a564a2c2a089b48ee714ccabd433787be42c443489c0857b0cdc15e449b8a6255ea15ec2bd1392068c036849b0d22252224dc9c9139a27140368773138242c442f886310ca20ec4149285093626d4471807d2aa617e415386b88ee70f7c43488e2893714bc2ff840f1fcd0fae1ef83e107d50af615e833713890fae29c84c909350cde8ff88e2857b068c03682bd11c655144da833713a21d6420783e309ba54ec2b2890f029a02ec1f593ff030a1c9c4b74337939a0f7c3aa8f1710c246bc43489c10dda0e0c3b942bd8ad615a44e892351375068e15e81a311c601b40d1882306b20f7c00785a9003a168c00b90670102239c19b88cb00de090406681e111a602f414b8ddd1bb2375c6ed84d305061b3c6f043378346003c00b9067010201b441183590b5200742d1824111a60cdc05e81e51d7d0cde1d392df066e534275fc01d002e03342d485a32912134c3548ec71d7e) (ReplayFast.packedGroup 6 0x2fc17e8959017e034c4a689571d02217c88786b712be0f8403683e3002e007406488b10969034e4ac82a7017e007400b865f12ae02fc4ac806d21aa253c44f885f10ca443c94286b701a6257a35bd44317d24c0c4a28907274e250232fc0c905fb0ea498488d281a701b41f183e1096a4354344931d129d02fe069895707be02fc4ad82fd0cbe42c4469886912a5197e29f889b129225641ef83e1003a005c43588150f72197c05a80c901c6458403589412ae6112c94d862f1249197e432928510d6205443091af0a7e256403683e30b5216b41f085a30b3612d486a8689129e1ae423e85f92a3e4cfc98283210cbd0bf605f895b12ae252444d89590b46166c2d485ad00da0f8c1f0894d1d0221844358865235e20543dc928505fa254c2b388232a3e232c25a86890eb21ada465c01d002e02d406480e303fa01ac49288d302320674724482392920e041e195732a5a234a17ec95707be3ddc29a895f0ad6475437391ea817f02fc4118952817f168c2cd85a912b216b44ab894916862194942886b102a21848d7889b0ace02fca8f875906fe25241e183892ae60e3c39382fd120e234c8aa86890a821ae42ff894c904725244ab8b4310d6205444d837f078655cc41188d291631a244ab856b1162232a46bcf9b120d232e24e895691373de4157829912b122263658682909f1b1ca5148358066307a183c51f060d203e53a8ece90070ebc5b547c980562e0a3d6c571201d06661d481988f431c6c4cd4499817612623b9c5691e290fae00e83ea8e871c6c3a147518b861eb21ddc3e307750f4609383d080a71dac02940a38146567239cd20500d915ee960806c8aeb3f8489445478a52239227bc1652c250fae00d941887770eec03643d180ee308a105c153255e0e6c44442018f621edc88788650ea107f62a3857a83d7054c2b5838121b107a60f581e9157a07c40fc8f8083d707ac10081fd040a3eea0f5cf651ec2082c7b341e983d207bc0f54369964a2cb43768b2a837f2c2458086ed160d033685c851f23f1030e0df8a1280db23b4036407f8a2243ba036c07f00da26948ff88de80db030c066805500d9083629c91b280db03340bc806d003a005c39c40cd841a01fc46f895101990c5e8f582e709e10bee16d82dd09ed08361e880cc83270fac4eb40cd80fe23b448640c381860bec1b480cc818723b40618193019a01fc8df89908187064c03f80c32a5a237c8c280c380fe030c47689668187030c03f80d391da2512061c0170b46079400e82fb01a60e4c1da8193019a14ec03f806d0b5a008406188ed05a60ecc76a8ebd05ee072c76b892d06aa248a066c0cd00fe23b44d241c19852237a0d1c52b21ae20ec4ba40cd819a064c03f806d05f60c5c10681a30d1215d40e0890c8aeb1a24036871b26e60e2424c8913124252849d5896c8347068c1ee890c8347068c1eec71b1405068e38d87a110be068a18bc317002e0074065857900fe01b41ef83e10aea133429f8629089601ac3b983dc8f8b21ac3dc80de8ee70f7c7bb954113322684858886b0f7202b4a04457587be3ddca2d83dd01763b8caa0899913420f9c4ca43ddaa82243218bcb6d0af2134400b801d019601b403f85a90b3619f418b871b0eca083477583dd123a27bc2b487e887bb0f744ae81c107124d521eec9130cca248218bc59b0b5219f44cc89b1121a26a405d86651dd50bee0c9807f1852465c46f428fa39625b2106c0bb041903360c988ed00fe237c036807f051e03344ca896b0346217c29f85ad0b46008400e8017232e550c065890d05a6259c0f180bb0576058c75682fb1d5103362bc842109a601fc4d4806d003a005c4a280cd29a24d0a147c07f00da0a3c4ca84f31342159c46f8317232e243218bc575021e55da0d1c3df12da068a147c4c528b5068e85889b11eee26820c9c07f11da26b203fc07f0326068c1478aad123d0a3e03f81a3051e283c0c9806d11fe0f7c4348a05216221ac45e8acd0f72029c0359408851f47fc03f81a311fd06fe37689fe810b08e4147407f8326068c0368317010a06fc1ee81ab0b1214442c5946b001e007403f86c701661e2c19bc56302e501fe00b85a303560cdc1d381e50b5a166c24d871100fe51ac1ec83430c6e1dcc1708177014e1f1447788e70c0a240c3768f568f8b24c449a8933181a24fa3b9c00f002e02040f988ca866f06ac2c485110b161e44363964c837f0cdc0428317037e064c0058773246a27b23b9c1ab28d623a239cc0cb01763aca042c08507bb0c5c47b8337837e0c5c5a1885f221e4e9c46b81bf1686217c03687270f4102160c981a309360c5c2d6859b07ba1c4404283368dff23bc37689028d2328043768a16810b126c2d6859b0e2206ac1ef800f002e3d3471892471e7a3d641a180851bda11d421283eb8dda27921eec193035616a42d185890a220f7219bd55103250c5e0c981a706b200842cd84f901fe2b349159127068a242a0ffc0011d6106fe0df83df062e21a40ff8193034616b42cd833712421c441ef8869122e1bb40d38f5e866f003c26e92350eb24d7c45e4317837e2322147c1cb051e3eb215ecff91fb609647b841ff832607fc0d2819303fe2204464420d817a241a0ffc06d037e246448e81ff120a232429683df001e137401083e1003a005c43489172162218c42d882924de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314c4fa8b70893327bc66989ff19ae12641628cd8893327d4609872713de334c3ac910121de1e346688689071212624ffcaa313d227ac9e149ef93ea27bc60949f5954647fc66989f519ae54a466c896d10be443c9948bbc93eb3b845de49efa4aa2a8a1fdc3fb16f5278605182fc895354344b0409f80c614542b284a9013d27760d5946a93b35634241935a840f38847cc820720ed26f674990791363095c80042bd857a26f412689b0937b26f47ca49d7868654424e9c50f0a2217da13ecfff04fa3b123a7c63b20661d3c73f49cba05239dc1298fd88c7718ec800825f1cdd26f615e82471efd26c67fc824520551d5eb1389b10eae40ca4d8d47b048e3e12256c3e107c612b403649a59ca226944d8824704c23dca4d8cf8304aa3da24d2ce512916099cae5499d844e540a4cdc09704862646b10877e931f1d7c53b4987868e4dea4c0d473038d15b611f80a102e5149e2b6852692ff21bc53b877e8c7709241238e928b07160c4bf8981049218ea4c0c97f1ffa097c736497f84c2098c1258e6284f309e47d74977812e544a4bac0011e55172e22d85ca92df0a3406c86ea8823510c1d1876512de3d1c4ba81b70ba61044a27864d23f6007411f441187463c8c2088e4704a63cfa4bac3a31e1a25d4791824d1e7d25d61d18f0d12de3d1ca8b8e4704ca3cfa4b7c3a300021d9479f826b1c8e025c633496b82b60dea4b3c39b12bd01fe03f8588828b051408b890a87f72de42ff8b6680270ba4485817100260fea4afc0b902a606048e58b428ea7046c3a9495b8abe1e1c25a42cf859e1b921a7c34f29c205023e2c7c52161151e55b854682cb08fca11823d02ca1592407d44304791e5653a880f0f2a0e5c1ce8aec8f2b1e54570495986922fba1e0c153071e222c1e049578a7e1c6c9774955a4964adc3be435186a24ed43a2412b875e04aa4a9c5c1005e0fba4a8c5d3224e12043e09119044611324a7c59529e125360dd89cb2a2918d629a852083231734111863480bf017c0c846338b9a088c3194949957652142928ac0928341ac4a09052928b1d843b191cf297525061b09000927704742f9831e8c830f84320806c8edf43843b749398a5a149467d41cf80a2178413c81ce926b1c6c29d91d30b921d2a499ca21071a2872498c38f07262fca497c395071a2be2496c2a9167d24a66d686af1b5d249628b855b0f25248e2ad969e92430144b3d49198aba504248bc2631b29245612f8d9a84f709ec6d949139a7236e42728da484f736e43978d88839b09ec0e6491185ee0652483c443010d24163b68db491ff156426d92a10f8210e424648d38376137c26e864d0ba616ca3fec1f511a507c63fe87da839b07c417b85e3039923ee06b8d2c91df1db46854807900e0afa474c5190a1a051c0b6814891cb136c28a850d0896113424192a091af590c0ba48d38bc22cca465c5c70d9218d2402c5e710091f2621287c891631434a2648238aba05d2402c4df09ba171ca0e46b7806e1374270809310091ad628685648c77091c74845838b0618ec72f82551ce518ee13582571fa9160e73e8fdf04a640ba25ecda1084a36aa1b7cbbf0d6a322a189d2af178904de0c683cd026e0dbc92883b31406145c3b283f1094225fa0c7c4db0ac904de0c6836f24a223d41e682b307e20dbc252818d24a20c440c7937f026e06dc0e291fc8623005c00e80c8826f0fc41b784a5031e12f409b830504660c441899134826f12f40c7818d06de577c1e68583035a0cf409b863b04651ad658c8cdf2be2315225ec36f031a577c1e683f100ae12f409d818d07e20f34aef836f00ae12f42ad84a52a5512f60d684bd0101149e2939248860b0c0c182913488c73204642805515f50dbe0c695df079a0fc435a81ad01fe118c2af878706de12c2231c46306920aca231c0ff0d6e1e2c288851f08c51ade35182b68d6b0fc41e6882b056d18ee1b78fc889531454254856488c7577c0a3836f1479063e1f884c1105606341f883cd09821b2c36786c50c76577c0c7855f08c6197c0d680b30529197e47a83b2831f06341e684c10d9e0eec36283f1031e12b4258851500361594ae682b28c77116c2588093091913061e682b686df004400d801d0126447217ec36f2a9104ae0b09414817f02e431d408980da02fc17e84bf129a197c4af84bb129e13044ad812b12ae14b42b5857d10c21834044895307be21a4469465faa7601b405f83e307c2190600e801701921a8c25a44c1817e01b41f183e1003a005c35184b50192465c46942fd8e7202fa0bfc4c1265d04ae036882b017d02263768088817f01b405f812b129e12e42c5806d017e04ac4a784b903420eea095c0bf05fa04ac4ad81a111ad04ae17e80bf07be1c6c8c08641129a05fc4a9958d0256234a320c06d07be0f8c00e90cf2d36062451e417f92b205fc4af86650b3616a4233867d07be4fea0bfc2fd017e256403683df0eb219040a6865f0e364ef4997853b137a3ddc98291810d1212f448389530712043c4a6856d0a4e05fc1f387c70f96183494284e70dce474c35a88991135197e05f82fd12b2168c2cd895b0d6e254c41185850a72197a411c2fd12b61adc4a980bf12b201b42d1859b097a197e4a686310bfe0f9c32f46b7817e1d6432083df02ce563232fc3df21150bf605f920f11a5034e2128e24817f) (ReplayFast.packedGroup 6 0x32323e9cba300162eb22f7ca8500162a3a294c7590efe459c2e78551273a23d2236ce5115490dbe1278e92867739dc0c0833b06de4bb4552800b08d90dbe1b7903886772adc0c087590a5214f42c2877f1b36154447a952b0bde0cea2a8c7951ba514a60c085290a864ef438d87590efe3ce49ce4529956e06043ac8d9b0efe1df437385cf0d024e74896878f11ea0e242948f4502d23a4c2a880ad19b915467cd8c8b18aa336c60a82a50f9914a65818b2916562b9c152892b1b5a14a459244a389463e6c6458c5512be2efa251cca718e2257c5ec446d92fe4004638823917b10dbe56b8af510de53aa0c0c36f156e06021b7c18106de47fc5818d9b20ea135426884130c1e0ecc53a906a86df06048ff836f001611b46528c6f19fe57c45eb446d88da128c83c85511a0231c4157838f18c915462a18b3e89471994639815323e22f6a236cca908da329a19dc647094506067a2833b030206ac5968e6d0aa10cee0c0833b1e891dd63418e2320f111b6332846c867706ac3ba8a111426337c0058d0120ea1c6c26a8ba5067643f45ed8c2d16ea10149654775876a1dd466d8c6f01a233f438d8bd707362ab46ee90fd06011dd63ba8c5500161994638846d88da41e23bacaa500161994a4d9079116e443c23692af17b111b638d93911e722e9483a430189aa41d20c0cf451cc606041808a2f144e11b449786650aa31a0c83c446d944e398c2368a3288e716f43e987d888db19942b890791666229440691af08fa57443ba8af70dda15442368af2860311cc0058301231e31dc0a991f117bd212e1c795da860311cc461884b20d60c041579033026e234476f48c38cca41e459988c3071e25a2461ca7f08fa230c40a8f5a88e711cc62b8ce12be22f02239c47320d625ec1579033026e3b7c4d1c0b9172525ee0a991f1149d06065118e63150a002c546818113460e2433290791d5225ec6204ea98a763aa2756c4cf20e93aa638d8f391f0d0606548866520f206046208b338e3614ec599418182a6526c45b910f2d4a0602748c0871d0b036c7104e7d95fa19945844e7783563d12739c871228139b659486651631388e7118cff0cd2337a731c1ad1e89397e5528a2d1ca3002c56045998b32169c33f4e49987631043768c429c8f00047a14c539e86314c7854e259d0a3e34134905c9c47199c3358cda9bdb166485f4de39bc62b1c3358aa69bc7199c3348aaa995b32b43338669192132b6656866b191937863358ea49bbb0a7414b8b728f3f377482f45478a8e1e7a6eed61f20d5376605d939897db1aa41c68bec96432c845754dd7965a0da464a4b99817202ec8ed46a987160e445cc40c1864a0302219c4330c61128e25186a89ba70ecc8354dc385322cf26dac32514b936be7db87de9b5b0c9495e826e90a327ac24447358e320c94428873483d70e3c0f54dabaa8247420ebc33103ad12b625694c0860f1464183495388d6254a167c767059d0fae00883ea9b431a7c34d86a300da16ca44ec19f113910de2a084368d2f07ec34b432786960c9a2c8c1f70b2126163b489849a733b845ef4ad19ba62b4406c8dc295b30abc56c4ced81ae378a590c39115b92b6e33a8adb017a2c82612cc2506cd3396394928699b3114c99d4b8b8d9a1ce224cc3e107c61262478d269262111b63328833235e11b447895d083ab10c40414127824e075418d430386062e2a497c92f15b924b614c892c99af1b9c14c838d19293356363907499a71a8c9dd4cd182be33b2644c71f066a1d22633c4af00d9318e896867e98a709a47224c2387220b22230c461099d0fa625c922c839307241f44c1f8d4649d2609c52519ed2566081895897df18ec8194bbd9d9a40c47ea4b83875e43325bdd375075e147c9354b7988f21592320c3e30c81210e00a800d0102210a5b8d1fd27752b6614c8ad896db063469f4b6ba802033a529caf907162baa1f9c3f324e2441a3bdd3bd0eb21c0c8e987430ef60d2c8a44723864a294a18cc72306312cfe38d8b339e724e4258bd49109a12c1e2af856106f12ba62af877c95c302ec20793fe957b179c3a54abb86a6557467383d8928b25148fd4aada0660f3483540c18a5a03024f7c38d059123564f7849c8c234acc31583530a86184446a4aa3a2b24ca24ffc2a7171127ae3388c6293d3464c13748bf8b9a175c3a447c79e121876a8b8756893312d403644118c3a1d1210dc32f0e064a0c197871f23ca505c381956f0e8a0f4c18e853f18ba086a10ec49919a62ab458b821d19121f1c62991ab19ae01545568b17043a32243e38c5308222ab458b87c718a646145de839d18251f1e45f8cd907062ab458b821d191227fc66b8aa32aba27ac4f487a116820e9c60995590dce126466988bf19b215ac9d387c7235e52e24ffcaa3155a2c5c10e8c89117e336424c8cd31dce217c88793a709f2304a45fcaa313fe2a8c5568b17043a322424c8cd313d627a445f4ab7834e3d12556cbd3154503062bf91c5018129e6900819f0a3e29e2543d0b90a3e4dd24fac1a10b1527be1578a86893347fc551421d9546126466c89ef19a6087402a89fe92bf054c8f8421d93ea304c4f78cd3093233644f589e9043a335c5a1886b0f72257c62994c5014e211c5de495f93de334c1c7895f177927fea948cd6893327bc669849919aa2ef41ca829b03d6)) (q (ReplayFast.packedGroup 6 0x41bc1a48e211d260b0c0b3906f080a4a840248e931c42009410b85d1038e437c108821f0395101610b8e931f32388412790011f860e7606a8ede842f059c83780d7042e0d2621d9074842f41e47498e21042e0b0a0e5c10d03963f1c82f82dd1dfe1eec2c89052842f059c8378e9301ae0d2402492a1036e38841ef8421005215e46cd9075087241dc2db84051dbe213c83d86ad039a400434b8fc700c2043488e41cd813a052a0e5c4e3021a03d477f416781ae10847498167042e06dc01d81cb2066098c83c85d320ea110c83b85bb17de071c4a181e700ee084c11284bf0d7e3f1c82f806d20f6447485d82db10ee414c3eb81cc8397085c0b381cb20f20c062e991268397085c0b3822101ae3a4c0e590750886110483b8257224e40042eb9685224241f410e8fc709ca3bfc170905f0e8a07e470c8b68842f3a4c7cc821704b640ca0b3ce931c42059c161c0db2065059e7108e93005e00a42bc8d9b042e0b0c2e9885720ea1b34341868106021924325912d0efa13440ac816702aa0b8c16e94911dfe3f2482f90531f8e16443dd80f08587085c7108e9301ae108483c85c112a6207c43e8257200244847e39075058641dc0fd85e101aa182476f86ad26a641ea161c6cf04460ad210bce931b363e641a4907920ea1b34127868320024db443740d78586085c1ce846d00762fbc32690331d26035c76f9379052a08f2236c2171e110e76749821720f2098c81943538bce08a496742c3842e40cc7428e92842f085c1a9821705863a4c014857920f241d436384cd0692088401d80870106017402b84b50ac205cc099817485873a4c10b839d0d5600a42bc90750d9e1b1c83d82c309261332161d0771c420b0c83787ed069309a47cc42c38c7e17744fe82c310310c060bb868305ce023e9098172811b023c04683692001085e01485790601072e2359075087641ba0c0c2f9261900a60148181042e48e41a490330836072c213d5172a221d5a0e5d1ff0395106e8198d9b20f2125c13183bf8296025c74943499cee0aca19fc0d91dbd085e15a90331cee390a0e5ce911d250606014818103960cfc1a483bf220620ac10b43bf894a0d267a2834902b64be46cd84f702950d2691c86ab1b3604dc72c8edf20020d241ced07906a71b3483a434984a23e64110822304221fb471090771f8e2f542db8694839700a41a49103069240cc0c0802903960cfc86d80cf1dbe0fd456c853902b6366c3b2856501460df4237871b0c5e1d0c16c874a83973ab41a49033030200a419f8d9b06a6072c1ce8ad3053a2c121cec8a5053a1f4a1a9c349206600a48ff90fa869300a473b82b6842f033c1fa8ede841311b451241cba65e1c6c991402983024614014411988421332014c1cb030200a4023c3a114f100a60e58181005233d454540298396060461482090396060401484b3056640ca014c15b0052417c1ce8119033a46dc7c7804720de0d4c19288b680530d2435584a50642079c146822b043e08b410b8e211f3241dc7e3804f005216f42f08beb0fa21f543eb8859261a205c30386090722109c21283bf1b5a2034373883324162a942388ac2880b0354749439d94d22b021b4cfc31dbd072e0c081cb04110d4e60a91331815072e0e59033073a1014731815b0c821d941b4919d1dbe577c06787bd0d463b4c85583dd20de0d4c14c84a0880b2b5c14c8b02873b46140e5841b074641ac8d58405073a2efc0058bd888372b5c149903283970a342a88f45083604dc8c28edf03960da605c83688a531a8c1ee43698d562efc0058b9907ba2f620e5c41b0c821d948ce91d10712398c0ad8b190a522c0c0e58c1f078623f47698b0f101a2c941b4860d0a4d15461468f45034e2ab452a9185145a0e748d5840483972b2c56b8d9b15ce072c7e394cb03ba144450142098412060220dd06b08364614b3e8c3106a5106e56b8b030722461457342099b364db43ba418183020cfc104818108364bdc790905120ea213c35f8496883708240c08f45033a067c545841b031a41ac3548bed170d106e0ce841a894b0a8c819441b9dbe295405e8aaf1dbe1a8c83d8285050e40047e38871096a106cb3244a1977e2ecc1f38bd084130604104833f83423d12104c33f030208242508ca52d120cea250c4a10412295414e833a894341d408c930902aa153c6cd84d5094a12842a08784867f134483a4209833e3d120c0c18104120cfa236ca9315390d46512806f14350cfe2a88351247247fc41580cf1dbe11b4237833f010e3884251c0b9146911be05c80bb0cea002c5dd446d819e43a476f43f587ea02e4a6443f595fe02f4569435186a2398c47e846d0aa20fd4a9692b30966339c819446d9cc6270c4e293c286a33d142518350880b30540058c2a86a7322c0058ca686a3398c7a28b0315ea2c642a8872715ae14a41c682990d464404835903311ea2cb409b855f0ac615c49a38ed31bad082623691bf030211b432083531e8a11bc10484cd20e90826320871b166a1a8c9eb8c270ec21d8c1c483cb079a2ab43cf82090c56210c1a886d90b9e1a12104c0871c42082451f4353834e184447e854306a6230c20281b71c9e24da461c1a7157511b673b8ab708da2adc516452995ae2c7c0678528916f337467983e7198d14a605e8ede86770adc819418183020cec29448a59956) (q (ReplayFast.packedGroup 6 0x1e3a142c0bf15b909fe09b817084fb3adc1288ec484f3136c31a42779b2200947a042759ff209447ca42738eb65154327420582d21944102424f81720d4210bc217052e2e7210bcdc316bd081e151829305422cda102c4650049080e1018ec504e63aea101c27504f107be2f385cd0c6d078e1b986e305a5078601d94cc839722d418d41b18082012424741af8a1e14442fb94268323246468e405f813a017a0b3c1ab02ed04fe950843926b5041e28784b481af47fc1068086811b020c04385431edd00c66cc8d8f09ca34da016c27d04ee09d476e40298842101a012c1690ac9000e0168003011a000c2338029004a00b409f83011c421b042e986470cfe00c483b81071f8e366c06b9001051a41bc3e4827f056e2ab47a240318bce00c209fcf9920ea00b401280031b36121474994f301af191c43780358eca0592016c13f000600a40129079006a41dc01680d71c4208840b391190921059e110812d8d8e0ad206bc03520ee000c014802520f200b4749839d005200940019079006a41dc0168e9326a626c2016c02d1f3204b4710822101ad04b60168f99020e3f1c83a85f52002119c241906f0f920a0476f81198d8e129c92882b7296e048c90041078422035e66a82b4806b00a401280351d2641e406b8f990b9a088c4d886531301035e0148025006a022e749826920f100d683c95311f3200b62fa8c92804b00a40018467006a00b41808e21004a41dc0458fc701ae3a4c06a8edf1f863e5c3e4906f011b120483a408b805200d40168211032100960148035005a0c0471085d320f6000c233953104463a4c0e39119011a0094022906f1dfe0f6c08c9001036619140838fc71f2e178c027812d0fb248fc0fb905f05c60b5483e90530b86022a096c1b307b6206c3cb913d01ce0ce483e4107805a00d401495311d2645a40968ede805b00d40018f99005a3b7c7e18106805b3e640b3907703623f1c0f785bd006a41ec00180d71d2600b40d741b19f3200d40018107006a00a47e18edf2a2e3a4c8a78219032341d436682b482cf3e6401a8003020e046601480351f863b7c08c8e93025b1b2c6cd80d51c4241d47a2822f0886232ca7780872cae04ec09685e9079e4a5a08cd5170069041e800824f1d26035e2429074806b41ec014800308ce41e431f8035023240040d9825704a23a4c7cc80412a625874110912720ee41f488c85950b6a177483783db020e51f406b8fc6820f41bc1ed907920f641dc356878320fa119c0838fc71f2e059c025805101063b7c99b94b6820f016c975808303c64acc08392ad16ed046683c863f08ce046411094fb224e448488c90770b2e16d42eb8fc720de17748b1907d03620f6c76f8051050e059c06bc1f920be0b8416a80d71dfd059e0d886ad0bba18fc82a912b0fb2217441786e90cd9046683c8d9b1f3209a41df4035a0f641e431f80290006119c710813f023240040d982571d2654c483b85b70bba059c8378bd5006a00ac62281e7041e590c82f907d05aa1b6c8294167890641d208cce2102323a4c1ce8d9b039904fe7cc907904a240041348e930233366c0f640359c4200d483740d7a0a6022e89e86db0b2500a683a841b000612147499033204a106c0018485005240ca026c057010500162218004806b2f544f388d903b900c63b58223032218cc0e3911908421cac381804520de41f441a8efe80533f0c31d40058d860d4a001c02901ae000c018804d000a3e641109510800b41d40268031006e02cc0498edf0132367480085791b361b34002808b027e1a0c26890771bde524483791ad006a3f1c2f0847322250136018804d29f641dca8882131f8e079c2e99033006e15e46cd8d9d0166400404990b704e63b7c35587fd0fbe202483a94fb20ee174c7df941f20de41ec2dd90c10b7e124c08c404d806200dc6ce87568063366c02680310082174c83a813f8d9a42dc0594031a0ea3e6402685790d9a059c26886830062215c062c5cf22cd00c67108683027e41dc06285cf1bde41f43be906f0abe524404980b3007e3bfc0189403207d03166cd80c50d0104fe6cd914b018b44b40b48f44809b013402090331c4202cc049833e809b388481980d906d21d5a001c0d7000600dc103804d04425874059911920fa306c5fc906f084203fc77f84e50ea200cc5a6404d809a3e62045c1e7006e366c0029077040a07bc82f8fc702624bac02d813f0106598c21a83090a41013683c80371b3a324a002c6cf1e39000e06b80291c42080c02082072a6241dc00181e703f6083cb219119038e3f1c82f907d20de165489082d505c20f6c01588752002414c77f8edf03660244073903f009a0012001ce210af241e40e584212a6241dc2db80411b3a02cc80080931dbe01340f08fc70bc21a5414091130d56000c3ee87df20de1ebc42c860b20ea01040598159011615e4268849310fe031402a817083c3010405980110422071c2ca81e083971fb4837953120ee16dc0208d9d0166400404986431dbe41d426a84cd0d561b1c0e5849320f621dc2ee82850b1d081e06b82030082367424b420381ae3e6483c8d9b04a240040f6c0970295059e7cc8e211b36079c10381ed04061b3c7e3905f09a213542f6843f060e104c0b3852083bb1ab484041cb8d561b3c363907720f6109484041678612077206bc0d702ce) (ReplayFast.packedGroup 6 0x7065f4864082ff01b400785a9003a166c0d5858b09721a040598dfd02e504c603683e1240d032610d864102620324471806d043605fc47b83e301120a6419789030ad60704439838d070234bc473432f826205e43b5866285030e044f7421b8b52166c10d92ed0cfd086e2d4801d047e032415b809e83330074a4786cd10fd032609883df001e16a4010801d0b36005c8df821b019246aca898199033e0f3c1e6871b0c8202241dd867f056a43f426a80030a02026ca9887450e960b74b1988df0706524c4c44199802e008400e800f2356544c10d85a90b46166c0cc8001065e0224320831103ca19fc7588f19050225d20ccc34722fd032600785a9003a155406480b30e5903268d583df07c615542448199002e008400e800f2a261bbc03684dd07c221dc06488a312b6009479848a3802e155400e8021001e544c2cd89a507a6221e1a181c6833301b40cf81990752129c6134555843601b42d483e10b361a14903867e8437086c5e6956f090a54ec1dd421b9146005c010801d001e5504a8985ad0b62166c1a38703130e086c1698f070e9d086e38182d1068e4a0c4c3800f0b361c7c10d83cd110e15540e348a382e61c0c9094887aa820074a47487f8b52007411f85c48e5b08fc2c144978a8645c47f1409f813e1cb424b41458f361272098d1970c8221dc00b801d019254a42d1952d03ca02242d4859b047e19fc0a288ed056e0ecc3ca81311fae095481b48778526022243ac4850b09010e434810109b6056c3b2804302e9219e29689e91dcd13661c584d890bb01ac6f448598e0e22fc178484f8eca056c794918a8bab17540bb483f82b653143af90c9090a20fa380c7590e01210e43394c6907f11fc5a347718ee205d23d0c2f129f632220a2d1ab068e03fc0d38acd0a861e841ec912702890f062b58381078120e60d08a86813f125c12382612035026e64b809b1f5609547ba409b849a099c80d4063813e026c03180c8906b2bf402a8c8e905f095475a4819903238cc1358eb89033099c1328e38902f205c13382651c95205e71f826b1e212036135904a9013094c7eb41058a6e0412254c09d284643cc2b244a38952269218bd119062d101689194ed0809041608292d086a3128c1a847ff8e3a2af23f2c58b1c62133a3f0d21f1f511f7e466831116d5180e3018cce8bdb14944b245bf81720804a29410b821646da06dc5270b7e4f2a06cce170bda036406d8e3a8fbb39cc12047d98c3223ca3ebcdbf1b52139469d47d580ee50ca3e9c71d0a7e1ffa3e8d34920c63f94936428f851e4aba21bc4370c711e6e2b485670439042e080810b0f351f3653f805514411e6e3cd90e68f93541482b452f817614ba3ded24126e51ebe5968cdf001634023cfcea50eda3a9a1a4c4892a2e122a197c32f06911e5e131902a8f0b1c5c38a8c448eeb00ec01c82f08b0314dc2c08959203d1d8638382f08e831f041b282ea8e7b06f494c420f9ba23a241078ea08dd31d5c4cd8f088633136c93442cb85960c62371d4cb29fe1b4a36cce1920bd1b0e88c82fa8b7f1b9c07782f0819b03342df8fcc8d7f29a454545b788be221a249c4e1092507762db81dc827f04fc3f641e184260782354c6531299004e9218012828b3d4c0a241f592a24a820e7c1f5039d03c62a080f08d3b53e45ff46118eb2184234bcc7900aa2be21f9c6ed0a110d9e1c5838d148d0cb62b583f282230d9c27e8111065a142234ac2a918491a4e77e903d09ca412233ac0cf1d5d19b6373850882bb06eca2b815c8a1315ac284465f8a4a1f8a284c5092971193e1d893088a93152c2a48801107d154e15187cc84e308e433580ad04e21f843f288011072357c2a98ace8c8b2d2444f464396ba3b9a31dd10f26522e7a0c2c39902a602e40c28d5e8c6f00047ae4635ac122e82319c50d029629dc88546118cbe4bc2304c22b0e95061696d81848c0f02b46064103a9c60a5a078c333023a040c03d8146804f009c07845ef9b5236ec2358d28857702ec15d87b1015a1a4a2f6cced1ba1164e0568de08aef164c460454d8e3e04741a0831a8a5f103c2978577022a1c642a693508bd30adc8234571abe22932105c20b14ad15be2b785708b1f163c56345dd81723aaa268d1af09a116fe9a994ae8b7b199c152869d1f12152c90645b586824b321f9c38b07e5164e41c84708b1f28bc0298ac48ae315c410e45518bde288a268c56f2cfd12ce0378a9c83e307c4195449f8b2a127a252c4df004912862e98684893f167c342449382ae1592239c7c323b111be8388e1b084a41b2236c3e107c6319a1dfc5c7077d11967e184990c9a06ec9208a0310dd10fe326843f10dd110e1cf823c84b735346b3825b1a3910fe3af81648873024c9b5406780ce05da21ac04120050efe92083be883714640a34407a5c243ba202d1231c8903de05780f72789019e0ba8155035900b60168bbc80cb17b48af806700c90efeae6878a82f71e2c0bd9240873b109486189e686d33fe44d58e8c86a7108426a420380b222e2098c2031145023639e874102624b64046404d879e0ae2002c03b000a110c2698083009a127a032c0651ca50d261d383d4867f173489843398bea1794a86430985ee35e2128cfed20ba09447c64307967202f45b042c3879a307213ac27520e509a676d8e3504d23ada14bd0cd14ee)))) (q (q (ReplayFast.packedGroup 6 0x114c29383e70cd64c9a268c4d11a06181466644d18c02180a253c59d1099126e45f8fe88293143428c814889330dac175447d83be127c371446d84ce09ac72a445785862692215c00f0a42428c0c490e287fb150c3a443f98a2e45721f0c0af01620f821f4cd6b25ae34d21f1d01d1df6139480443e1801e047c85743df842254021b7c00f12fa19fc2d5864716e10cbea1e8ac284f309e4126836e84f33e641298e5a8117022c7cc8e5b04d63eaa045c08b04ce09e218fcf4506233c4c1268f2e84f30994752421b902e314a0e0c1950cd2199c60c41b98a6a54bc85a843104f1041e8d981ab020e1f920d4cfdd1cd6097c7fd41998ad616f415284fd19ed064e11c837f2001063e39381b9037a0ec4092831e828b1d948ce413182da030a064c6b50b0d030e0dd92fe81131d7c8ce406d83425292029c595299d008605680e4803b202c409910f23d2260c0c14017801e06eca2b400f8042005c1ef801d002e0f7c434849b11ee003c00b95392af6148c1ef886900a61d949c288df0dce0e042844053802e0f7c434806d11c5003e00b83df10d201b4471806d002e0f7c434849b001e06b402988c880db01b400b83df10d2126c47b406d801e005c1ef88690186232402a80890a5a4e14ad286e700da237a061cb5b002d022600b83df003b21a4481400f8192008450c801707be0f8cabd849b0a46283c2b593850dce003c4e694c710c246bc8ea89ad02b61d940c7400f87be005c9c286e7021a0324010849b141e55ec2918a19001e00745ad891f00da26b428595a5022602ca036c3830a1100861fc8017802e01b40a280170b52166c33f857b2ad62f34010406d905601b200bc145019201b41f18017018604c404489d1139a27044dd86ed0ee626d44398145002e02244e880c9139a27043768131137616b42cd87110b5219f490889c881130224098814500da0f7c1f183e1033206a450489f30532064c25a846d268e1b1c3d189e48327051406181a90532064c05a83111712029c1368902835306640d481310186070410e86ed0a5a01b4a63886710c225cc8d782ff082e26620e0c199018606a40c9814500da0f8c0e08499114202d4188821b05322e2405386ff04db0674aaa421b8186064c296857d10c6216c43091af0e6609bc10d87731342418c4bc421b932a418c4b841c183820666136821b0d1203240a2859b0262030c0d4852d032616b4388806d058a0cbc5008199123a15f484c8861094e46bc5bd82ff13510cbe14d852d298e21ac4328815250a3e4c391931d133246144b9426d84361a2406181a90a5a04c40a28a1713e6534c14d8865250a2ff435c9675127e17e44f295571205086e06181a90a5a064c0a284990afa21ac40a821b142e0c4479087231311086e0648145002e030c0c981a90a5a15f4435881510c246bc2cd81310b5219f42d687111136086c500821d08fa1c8c4d091851049086e24c83110a5a15f443091af07be1bb417f908f214a086c5c189988437126405a846b17110706351806c835304c406489f1028a286432280c2826301b41f092070b52166c0a2867f0261064e0a285670ad62822098c0c9002e051403685a30b3604c40cc89f7096e18c40d481931432177c4e641a9913617a2098c0c9002e05142d6859b0e22226c46e40c3819205142d6859b0e22283c50980c3026228340d48667214906a60a281a90263005c10d80c9141e051406189c500da0f7c8638089052203240a285ad0b361c445c5904e802f051400b81c10192283c06185ad0b361c4403685a90b4609b4098867f13ee12dc84d426d802e086e0a281c10192283c06185ad0b361c4400785a9003a27b40598685015a3a8a0e0ca1300da0f84333866b141a481c4f64193828a17fc0c94199828a03243488a14802f16a42cd8145002e19fc0e080c900da06644fb88ed096e086c3338a15140226a4858875507061344430421b8ad60514064821b142a28044d4869121621d543b7421b8192086c502865f1359086e2b5852d0afa21848d7845704da26520ccc0170b52166c0a2867f003a003c05981c12ad200862d4801d1d4a41e4129823f2035005e2d6859b028a01b400785a9004216c41f0801d002e481c39c8da101661a142f295130b060ac40e381988383051450485a90b36070433f821b014e02b437789f28437051450481c1142e16a42cd867f0ace032450c806d054e42c44329285043627dc25b89e52cea1a2424c80b513fd086e2d4859b028a19fc007801d016655ac75241c180da0f7c00783e3003a04c443980b313e62794056946482ff05540d08172828b1d64036954102fe0f7c0078021003a005c0a294632a26226c15b8f3707c61374012874e828b0704a9d821b2a820cbc3208144865f03244f88a05135a247c2928965011105160e0953b043655040bf8759001e008400e8017065e243c48e890d055e0514435881509b224241ddc8f50d124aac493432f838254ec10d852d0f361d6426e83e30aca0534aa0817f00aa13741f08089077613542be885f221e0cbc1f4860f07f90fa653588e2865f0e243c687270f29086e064842b141d0706036882b2a7607043ac893d0efd070603685ad07c2166c1f487df21f105fe0e0817f030e07045f49303019201b41f185a907c2166c81c868107760c4425b8485096a22f43c485451df1) (ReplayFast.packedGroup 6 0x280a164c6bd077d04be09781ac8517054c1c78455101615244454289a25a174434240ed81da008a11cc75f12d507de4b786eb01aa39e20c3c5d3228d06166cd8d2904be35da066c86f21c501968138e8b04923fd2023c065145e03343ac8047095605fc3bf80bd890a27d2023c065145e03345f48a8d008e23e402c80bd222e3e740ca8ac5054614b41928735078e1b9c40991e91d02227c8588a9b154e13bc55c40bd80ca28bc0668be9151a29f452b838d047243ec3ac8155008e0adc0c280b5017a2ac47ea887129c60e84a4841859faa563c6958362819b011c0328a2f030a2a3406683af14ae43ec53e8239030e05fca8682b71fa9061e563818500ca28bc06683af14fa2a341c4818700b103360c28065145e2b1c06681f714fa082e5c28fcc83ef019451781a100b22a340c3838d14ad061e3228aa7054615ac0238c9518be1b9c292852b157213bc54d40cd830a2a340238065145e23e492b80cd0152065453e86831bc60e2c8344185808e019451788f90752067c0c280a982aa0f840b9404780ca28bc0548ac707060e1453e8047151902a60328a2f17d22a341bf8a7d25da0eac41c80a9158a25240ca805915720a8c2b3857d10d620541e28a56830b1a0c6f1907880cb061c5638065032a46141054065886e01640328187158e06ac48d8a7d030a295a032c43700b2061c5638a8d14ae43ec1ca80b900ca0e0453e815b0eca46140ca93290f961edc9398ee1158a1c6c5018689108e0a2c14480a7148208dc285834b06fa0b7c8e9406594ae02e4546839521f6061c56381f700ca2b1419295f1059107de1de887b1016054c8878a7d1a861f32032c43700b24cbc29d871b151a43ec19089350e96154c52082b9120e0c8c6b38e0f032a01940fb8fb88aa710dc02c91d30df214ec38d874b126a4cbc52b80b902f223e43ec862f0c1e15ec3d18a9b0d4a494455884cf1a5a2b840a688f085931f3453e401d872a02e400e82c889f30adc69f4437886e061c56384f90417082c53e44f9830e2b1c8d58ac51dce015443095a5248618347158ab8886f061c563857902f22a340d682c50b1e13cc55c90b110be443c21b8a7d230a571a21bd0b110c246bc42f8801221e054c1c7838113f621243aa81eb07821a546784187830e1c2c8b3418791f210dc81c86470d12061c546817922ce1ccc37d86a70fbe43ec5588893056e34ac766843f0bf6094c7614437830e4bb45628a8d0eb223e447a90ef124606542c3898514fa0dfc2a94187a606065408a944314fa054c0c3838914ae23e48b390390b9e1bec21b8059041a06ac54d807f0d1216f46fc8ab0886f24aca218a7d2606065408a81531572061c1c49438874349a44598b6d1ad10d1e0cf94bd07420f821a2c70321910cee0de81b701fe0d3417441b9870606e2138cc9b26d906e6149827080b32afc0dc805909f2065202cc059157d07a60b6815b07461dc202cc1b917ae016467f81a7138e2ca40c2924518dd034611082b480b3282c0dc805919b60ed40688cfd064e55bc4c383470b62253c78f405983722afc1a2833b1416069c07f8acd117a03dc79693d12b76016c02c8073086e083c0f48b72867706e45058abf034e2b3445e80f700e60ad20dccca5037233fc18cc385000506e60dc87cd06322ca45e98abe86332f5c18c868b19f90c667708ca483733294b448c6f06fe0cea0a3c543068204740a391c90e36136c91d810503723dbc38281630a4e33942bd831881ef02c407b43c587220f123e6d185032909166b087cd048e09146a647cd9ace09346a5456d85c2205a17ac16922b90b460d5856c841f0b442eb81c700125404a7a870305ba0b9c412876b102e299428583ed00061f343f583cd05ea083c1298fea8fd71fac73882471cc11fae12f82531fa51f3616885d72a020b9c40b81ab0006071c0048a650a160fb43818fbd294e0e1c1af835b0e9e0f3480243878f9a29ea17ac3b50fd6094c7028de51c06381c17a835b070d1fae6e48dc51b9637046e6835f05ea0e1e40383868657213412f82471b890afe51b806f14e5083e1da8e4d1cde38f47448e83079a09541af8e951d4a0bd415f87eb0ff20cac10781f722de3972439ce211c1a094c6e8485187da2642426cdc704a63802168c7830ba654440e3804505a112ce2598a42904b0b84171899f00820b4240bc17702e25444a8085d72569042e32984d8801f003c08547bd801e1ef22c0c00f0b010576007815c877f003c1df4273801e09ca239c00f08e5101e007840681ef003c07b4459801e11620bdc00f02f506be00781ae8fcb003ca6a41cb801e072a3d1c00f16e11e260078cd08edf003c4284739801e27aa208c00f08211cce0078954869f003c1a746a9801e1aa2396c00f12891bfe00791c28ddf003c5a04327801e0c9a371c00f2495047e007811e8d73003c6fd41d7801e075a348c00f119d19f6007898a8cc7003c912465f801e47422b9c00f0ae5190600793008c63003c8bd4627801e22d2307c00f2769180e00786268bd3003c97d45df801e4f122dec00f2801140e00785028b67003c9e145b1801e4bd22d6c00f277d16a600791d88b47003c8cc459b801e467a2c3c00f248115ee00791fc8aeb003c4544555801e15d229ac00f2239149e00790e682bf003c0af44dd801e43c226cc00f0b65008e007802288a7)) (q (ReplayFast.packedGroup 6 0x521c1ec80bf8686083a01fc407017e0c34001803f1b3a0f3c4eb8310880f02fc18683cf2486090c4eb831e861b545c05f89d70ead0c2e2ae935e817f0c2c34180bf22cd0c2ea8b80bf0e7a548c185830d00821284a8885270562553c1ebc6490c960f5c6cd912c87af00946b082471aed0c3605f82f102da0c7a185c0bf06160bc40b683d90d9a0f5a185c0bf0efa1d6c208855b0e7a1fac9059523008210d4a8880b3056253f4aa686150032069c0cf816d05da0b4c186830b083208d404084ff0882041c76f86d915b5041e8098247208902fe2e7850f0ef2041c1ec963902d2545c05f84070ada2f1c26f8da08adb101c2e7850f0ef2041c1ec8bc7040a1bec2ba44078a1e041ca8b83d902d22f1c2e787792c72101c05fd39d0d0202fc2b6938f008209142b2456d817e2c5c83a8555a25a35841238d6c820f143c2e78857020e0f3497841078b9e215c28785550f86041c2038680820f143c2aa81710ac21574a5395170b9e215c3bc866f2a464d7cb298351020e2c5c1eb455585ce00fc28795170ef24d7c10dc21b1b35143e2e786850a1e592c26d86490c96193434185552a220094aa7455589b6009418f450f8c92192c326868309ee00944df9511063d13de28685171b3635843a58247049a1b2c31595111a95131e12f82471cc9122e896868488fb02c4057802288eb32842aa446d884a279c015882083e338a470e82551c15060617c81f10301115e0b994c52c5d114e2e9842786a2071a1ebcf271e820934787439f81fe55f21b6cd8903f2356a1a8c045008205da168cf0f1ea2099c7a042a18a321454270848a852f143c289806884fb3b2413e8267052d09d613a82a104aa099c7b842a1a01a09347d24297905e3b22128ce9d04a64032127c17702e600e4293421b9ac2093469e40c581ee0312042c5d31fd101fe0d5821b010a0a5c03f824f04a10a5e1a1829700de0ad210dc297010a0a8416883cf04350c1e3c885110b110b462368e2485433ec432682d0852f3c240d590b3049f54340ad880a83e7365469282651a9d077e045950d0135021603f8084817f1a0c3258ae90b9e1a0203fc06f0d0606ac05f807e818b149c0b940bf8d0603149ce4085864202fc0424103852e040c3c691150a2e13da06bd42305fa206205fc1ab236602fc1ea408583563072037c3f5035601bc1ea83d92366162c366808508ae02fe405836d0c6502160d5806f07b20ac48d9858b0d9e1b3404296431e790216a628177011618cc17386d910fe09ac129901480df1ad40d594dd06864e2c1fa86eb0b1e22042c580d7010a077c36786cd049e033c3c18a45017e01bc3028dde83bf077c0f982a100de18147078e130d9238542a9826b133a371a0f9c343148a15b497486e883bf0d0c2b781df0ca201bc23a8a3914761bb422941df8686033c2138ad0810b06aca6e834301ae162c440858f0dd61ad49c583f5010a1dac12783d706a21944364849f1c420e0c53994c5073e033c0ef9511098e07cc183435188ea1bb40678a3506a20a4c768424f8d9a033c3288a35049e589423a40858356162c8d98511010a0f243638790810b06ac9c588810d6a02149058a9e810b06ac8d988810d6a0d0c9c583f514e6459c9a7863317722d9c23e808518211ad60d582e30b161cac35a88170d9a42ca40bcdfd270d1cae8d98511035653741fa82e30e56592c40b938705ca490c2b181590482591c4d248179bda58a235ac58928e20fd443b80a3102e1fbc3bc80a10d690c5e2988343062d22161238e7a88db11b474382651f2121fe737887b84aa3a9243bc97f2a8e22c421f4819a84629dc8bc823a84d32064134484d806e00fc0a0480da066203473f4825931e1dfa40bd547133625823f5c77d0fd61e0a409cf451eba099c789480b82e205cc01f8d9c828f04040a348079dce47141e247f99b5e074a167c5af059d0eae3b183aa89a324c4529449b85c2126a1fdc4d107f5104639e8410887308f44d2418183f20602085c1bb021508c60208438811302246d542298082121c059408d84620232002c22900091a8639e8f0688331a8420c47eb8eb61bfa3b8c1a10b12144c1fa806d02fe00fc9c790f68dd70fd47e0889c8bf705540d095a2898f17ec6ed42859ac2092e125824704aa35c2125cd670496365205fc285017e2c8a1fad46b03421bac1fa83b5242a14f491c882b098e3c9406787050e6a28cc54f8ab5110a29bc76c9185089d1cd61c28ede8e0b43b44498a1c8dd70fd490a853d098e20ac8c88f2515662b244fa8a31070a37621fac4c7105627744fa86eb07ea3bba375c82b019d122e0348022816f4464248848b236a158405b425184a21bac7b682671fe11bae12682551f21113e375844f15211bae1c2838314e1097612e8d4b1a9e09846a6425d84ba09641338d7084bb365412e8d668d2b356c6ae876d1aa9106e2ad8559083624146c946519c4238bc3b68e2c83ef07dc71342cf8b520b3a2eec2990bb917ee12c8dd48b63042407d802286af0b1c1ab45538b6217ec2a98df08bf709741308df28b6338546fb82591c3d163e0d594708aa7099c707454981f6042400b4419883218549bf44ef9d3a098473c4437813a51d4ac7441b9b6615921fec50d0835042e2f3810a87c30b1c19982e8877f310461e805515d90ef638f83fc875719449dd43a18b0e) (q (ReplayFast.packedGroup 6 0x4a840db911905c2112a0d9c27b0aea15b20c8c283036606422bac27b09b600142ae82db2d3215d22d5c51509b6143400281f52232092430d88d28aeb09ec2ba82c7000a23fca86800511fe54c4142457584f600142ba84e109be0b4c2ec85172232088c124836b02164f92124c4db1ac20a14205824889bb13746b2457584f615b616d80050092136c95081b70a1f112c88c44dd9b06136c130856d08163622225c55d09c214340ba83eb09061f54011427b84f60a3400284db2542112c141812704c234742418d908897001428b911922ca09ec146804909b64a840db84e10a2a1464286840b090209246b088d30c3611343ea821300460c6c287856d09ba112c17b8d7904be34622b6cd8304be346a287cd1504be355226ed11f122a00b2225c2a70329049e0029119051a012426d92a10bb206dc26f84e10a2e14346c48d7f050a0a0c6928483012e008c09387d50c5a08540858d5b1252244213dc0050ab6136c28a85170a321434225911922ca13740fa83ef04221e046c48d7f04f60c6c2238d5a89bb0014225911903ce108426d8d751aca358c6b886db081609246b088d30bb6186c6b7872f0b72182c89f86f08897112c6c18d65000a176413583ef224e239468d444b8ab6196c3c080050bb2145c28c911922ca0fc41f791270422239418d802d04d6366a016cd271a32348c0168d14888f0bdc61943f1800a196c26d92a10506345c2418d6c87d30d7c6c041f991de343a0e0c16d1a81024628b8519063614343a48da71b0a35ec6ab8da30eda00b617b872f1865005e28b850d0e92363c6cc8d831b2634746aa846b0e5e07e45b44005805a0b6c17382e10a2a143400b83ef08960c0400b850d0a2a00b417082e705b60fbc22582210a2e1d2400281c1012209ac12b8d8f1b32360c6c98d6108d61cbc8908b6903f23552048c02d05c20b9c16d801707de02446ca83e9049644846b043ef8b9a1a821f4c02d05c2362416d8d7f1ab60bdc28b851906360b9c28a850d08961d2413d8db304420db45a541c1805a0b9c2ad8781002e024416d82e1000a145c28c8d271a3a346468d8d2504961db46b091210636345417b81c125fa30cc690872f0d9e348a00bc091005a005c04282831a3a06ce69282611a2d005e28b850d005a0b8417381b30a2a1114225809104923584022800509c207148828213002e143c141856d11a50a0e14189171acd0a0e12f826b1ae106ce04882491ac2001428a850d29f6111c1f8858e81eb15d46dd4091800a02441f495af0509024601685150a1a021404882230602112a048c02d000a05b4ad790b2805b00142ae855b0a2a145c28c850d01ea175c16e82e3005a024422590eb0366208c1f795312a0235841be82851aca358c10a862f007e0d7c18d8a7f1b6a29c2125c25504a634920d9c0f50122143428a844b005a15746b3822311ad024607a82dd005a02441808d631ace0b8c2eb8005036e157428a85170a321434a7a94fb042611146a9831b1c6e507c6b985f711a613746b0835f05062df2048c02d01ea175c8938d671ae20a1413583ef1a2d00b607a82dd051a00b42d58d611046024412540e79b0e0bdc6ac4091836e1adc0d99511048e53ec1098d371b1e364c6bc8d2d1aaa00cc1ed80e7012224843fe45ab8aba0fbc0ba456da83e17da016c919000a1454286844b088e00b41f7819107e2098469243f18d92250a016c0f505c61464875850d0a2a111c2258919051a00140db83f11a3a0a1401f88050d9208c401690fb1495110e2ae817081eb110c07a882307de35846ba82471b31110e41183e987de358428a850d2a62112c1808d9b04aa36ea07ac42108860fa469a8d6b0ea200cc40e87bf01ea34d2221c823088600c426d83ef000a0a141518293007e2e9a221c82307de0fc61238d6087df0014ad740d19a3a1db469340058aba00140ba8005088612dc0db855d0ab6137c28b8041090a0344a7d85cd2a0608541118285012e042c0b882a107e21e4a0f0c3fd1b2a359c6cb86af008d03462218485008213140db84e10a2a143422580d1050a025c1f78022800b06dc2ac850d000a123c05785b103c215b42c7cdbb1b3615d61308d768adb54c41f7d1050fe107862ac848f0886131428682852a62441415a400585b60b841738443036e137c28a850d0ba6121404280050896180c350864d005f09246b0400585ce0b840428443090a03fc16d84c3098a119c210800503c201dc18082491ac21524a27876b0a1e15b46b58d751aca358c6b785c3005e1b6c39783ef225e1bc22b6c25f11f5143e6938d1f1a36345c68a8d231a22170c39782a7039d09261248d1d048e345a124c2530492359a221c5150a1a111ca7d84448623088c3a5408f90de3ec201fc08f007e1a0ca22920b10dd00fe01f808f10de1b042f2403f807e023c326880e84b3096412d403f807e023c3268ded0d0a174c2e783d308860c4201fc3430a1e00fc784450f811e19342e9820f0d0906a60d48253049240b2047c03f0e9e00fc28781770ada174c21382e70562023c341456d807e1014287c03f079a59643418fb1036e174c39640278b221eec01344ff9396092412f8ff6898f131c40444a19396091c73344419cd62214747443580ca131c73a44198b561a12208cd29087d101e6a8856484b3345c12c8d1286230bac1b58fa8861b) (ReplayFast.packedGroup 6 0x48e406880150b4a007c20f80e70d8e1b3c9dd8791267e44d4182812881cf06ec0db801f002a1c6c4d281312cb61f0c89a833502510346073853b237e4cbc67480d10d721d0c38383b30e59039e3b2919d0e360f7434f869b0b520b3c2cd874281a30cd42d640a587ea011a048c333012621340a0805180ae008a018c55d0406149a016c54306821c7c42c811d182e0b1c1f0854d042653d200bc7030e7a0c9a000c0010ab6145c00b83cd0f19005e2ae855b06a205c40b982e705b6005c0188452802f366c0488dbb03ea09546b0400189b600143e0805100820004110961d1836021c05980ff08ce36a469d917d1b7d0006028819111d2005c26d8051000254c402080a703220a340db85170a321434068802d04aa358489080972b5e0a8405a813701c20c7415b87b707ea1d2c43289490afe363435f8cf2805b0144a98802d002e136c00287c11b4a36cc0528d0c81a3005c26d80050f82363c6858d93014b109454b400180a200b422182db012236ec0fa800080a300b426d80050f82005c26d8559091e17bc10e402d856e1b346d840178322005c180802d07fa174c2ae84df09c2145c28c850d014a0344a9883df03ea3584028803f10ea1d2c6cd8171033e0f3418e82d307d20e1a028c0a501a207d400b85d307be54c40c881b700a20adc26f84db0a2a145c36084f70bee1bfc38840d1805a208a052c02d002e0c042e981b70aba156c28a851702e205d4020953107be02942fb88d306fa0b7402840a58aba156c2fa885706f602bc09b82a080a300b426d80050f821f5a016c0170aba156c022808505ce0b6c016816d006300c41be864d024d00c60c883010292145c11182110ba600140db84df0a2a00c40288857014a17dc37f851501664e3c86e84cf1a8902962278d9a80a312146a240318322084418081b70ab6156401f82b1090a02bc1ea877d0542061c1d486f4805b005c173855b006200b432386c10efa450a018c55d02e500b60db8017060201140428211005a01440188137124900c62ae85590061014610882230a2a145c46994e30bed00b628b82db010a084411182e70aba156c28a837d11a617dc360877d289d005e00b82db005900c605282a0805b15740ba84db000a1f0400b82dd0062156c016851704aa35842fa81f506d61e4a016c01709b600143e082db05ba244a00bc0171afe039c2ae8d95036635840ba91211ab603440c88d8905ee06d426d80050f8236941ed82e7044e170c36d802d06b20b043f9879d0fb61e94028863d22c634c2068c4df0bc617846db8db30b9a042a028cd5b00a2001428b850d03a6074414381e706da36dc24d81ef1b6500b636d82f729c6563c6db8d310bc60a1c02887f90c7a08f200bc0e7002e44840d98d60802f005c0fc85170a32064418d855909b600143e080e7091e15742ad81c103ba078417382f70f0200b41358d8f1a1611ac6028c19084a0fbc20d402d89b600143e08d1f01a230641f38c10802f07e428b851903220c6c2ac84db000a1f04073848f0ab6143411082e70f0253ec0f0849b002e089c135876d005907e6073882283c3346c1358d8283bb35e41358d18838335541358d1481cf06440db855d0ab601040e08091042a0df41bc9121012e09fc1504091aa6201040c881b70aba156c27085150a320b9c3c0837d06f2049c89080970bea165c01187f1224e01a40f3938f026e03fc23380e71a8e145c286874909b600143e081e103ba0242073c5170a320c6c2ad87810aba106c6be80e714dd07760fc8249084a279c40f887d03ba36f43978d8a849334243978d0e83f3145c28c831b049234246838d0503f2111a124c425073a199c66741e19b06363c6c98d991b2e342c39786ad073907060fa8d6103c236ec12a81c083c307d46b095310322136c00287c1042a0ff41248da51afe36cc686842503c20d7c539424984aa078210ad61d05d907d602081b72242025c8a2958f0b2e449c15041e1aa62064426d80050f82145c28c8d830062363c6bc8d930bae590cb0e83df18d2342c18d8d55084a0bdc5304191843e15741708171079e0aca093c55d0ab651241be4005800a064410f81e0800b0014093911883c344640024127800a136c95085150a1a049c0c882230442113426282b68367092c6ca82571a3906462c7800509b6102c0c24127842a06cc3b584db000a4a840db84df0a2a145c09381f5049206442d5944f0e7247042fb850529c60dac1e94191800a049c0fa82490a3210a40d9804909b64a842ec81b709be138428681910906025c01187d500ee09ec316810b2d3a07843b68d711252011a0fac00503661dac26d85d909be145428b850d03ea449c11188e521fa000c3888282824f00140d984db0bb2145428682e705b6049c0fa83ef224e23940018283844e1db46dd42279a4e09ac6dc4127800a085402481b709c20924093823500ee008c04b8184824f001426e85170a32085416d831b05ce06cc31685ab2d3a1a5409386670eda0c240ca4127824e35c210ac1b309b6001495085150a1a084410a821311ca1134240819105060b9c0688d24836706cc113827b800a136c21e82e30bb2137c17391190b560b7431682230492042c0f0827b07e235c213dc261024d089e0d980050092136c95081b705ce143a0d9c005036609ec113911884f7001402481b309b6))))) (q (q (q (ReplayFast.packedGroup 6 0x96e32987bc84b31ac482586ad0d66413212bc51127c109462e78248849700fc242858a8493193433f4241a0b6408c1238fee83a7074c406422f86d2094413582551cd1089e11190e4842b3e7c713420d8cee1cb2102c98d0706273a0d4c1a90881019603284c7086907e64d28961012e07420fac933144501fe2dd807e83e30d041de41ef8a5a04541c988950d1d079633c803e83c3056c3c4416f82de123a0eec4d324d213520e9c1d304c6097c83c41d39d4a098474941d184ba052a03fc4250bc201fc30540fd8a860d543ec40f7836e06ec4d2400fa4760404434800f0ba9031607b80c501fa05da0e0d0390c8e168a0dac17702e252fc29341b389fe128205bc0852a2202dc22941af8b2e09020d2c333073d064641a8c8a83173e9c1328e9e8253095480e90170e5e04a20b3d08304aa401209fd669224904de6cd8d5104ce36ea098ccef070a3262096caeb02c630b2094c2550eda0f8c67d412786fe0e144d7410ba0ca09ac74440b7a23205d405b86cd0f310346aa38850810f0994694408185ce142a03fc879103602b44f3401b856e0036006807f05c2059c006807f05c2006c0db80412a4606ac2ef407f80360204006801f00fe03444b08087006e154c1a191ff041a12ca068c081001a0f241e78307068603442e2810b0a2204b42c640d182520032043c01b010225846ce89a48037049c006808700360344094c081079e0ce460e4127801a021c00d80d1010206ac48d84a281a301044434087a1960204006808712c2160c18b87c10b6e123a043c081001a0f241e783070b12246ca7183430a2217143c691192701006e06880812072003400f812707920f3c19c858912360d0c28685110a261d3460e888121960d0c04383f505c6006c16a8be7057d049e2cb80810356246c8a28f3481a3020400685850b16143428883cf079646a43c68563296244e42ec962d134902060d5803f07ea02048b3800d0b12246c2c5850d0a22121409485d301a21e44a71840481a30f2406b9486810300fc1fa800d003e173c04094dd0b16121479d85890a2200341a1891b07ea48cc4bf91530619020644c83cb009b129c8a387e4801b258c006963c803719441fd81f0801b0034b1c83cd0036165c026863680df1b640a48255202d01368d4823c803746a4437800d0ba600fc0d5858b090a3ec2006c01f009a005400d800d036e06ec037888107ea432c04091e7056a58e2037c03f01661712026c04d07ea00fc415806f2352069400f8adb019e049ca86827d236606ac06883d8824f069441580cf003e01bc56d83f5007e09a40d5954d084d01368d4804d207248cc01f886f2c720f342c5848521fe3932026d6390252013409381370f2204c41e683df2a6206bc2c44137826e04fa0a4d09702834294397909c827f01348658127224e000409481a50f1a0f34a6e85890b161f0415a925104220a5c1a8888f0a4e390209bc7872c7904c686587910f160f349c094dd0f81049e0858129024e1712094c67f228e1d8c3c54127809a042cb1e83cd0b16121404d404da366143428985390a7a0134b1e803f024e042c2e2801f079a0e9c2c584cf2a464d3415a86a703ca10cc119412782160b0c3c8404da3660344026410ba352395a068c50d07be54c402081af016606ac853878707a9013602687910f160f3419b404da24e46cc0d281ab0b1605cc213835124a2149c1088296803f46fc026801f056d023610f831080bf08bc304404d824e0134068853b0b0a04a402f810b011a26944b086f90e0e16f421c8c3113c211e417e410b824e017c4d28961012e1c6c50196212775017e29d804d0e36017c171874a80bf01342eb80d10dde1cfc094853b0b0a469c093801f0e121be408584d90c1e468c2f385eb29021f4c2af87c10262017c25a84cf2a06123a098c04d01a2175c37c8127234e04a4085860f2a02160a085c59f0ec60eac3d18561021600942c14129824e013426f89230252172408582848253013438d853b0e960b8c4918127134a0234a248960824f14ec38d8f39009a007c381836e81cf096412d825f04ca352a026d1d306960132046c6530c8e2692026c04d011a1d0c00f80e724f64eec0989149067e25844d2836b05de05b48d340e7809a02343a1801f0eca1d8c073853b234e1d8c3b285630ab6013404691d30e86459c068801f0f0e0f2c8868127025104c600f93bb2262452419f8597087104a621c83b30b9a0c0a093c18b087252042e687a281cf309c8a4833f087101368e98743003e08b402691a6811b474c3a180d1003e188c31786ef22a61c6c00f87430c46185c06886910dde1e8c073853b22ce432c59f8583011a38c2073d0f50d5202748c3408d803e1d0c06886910c5e474c31186ef07960ae430b87a30a76459c8658b3f0e36039c4d2813f00820014046969b0409039e04b86a881a3007c29d81bd036e06ec06890cb25da2cfc2e280e71c6205b417740e7a3fe46fc470853b003e4bb406890cb037606dc59f8709134a05148ff86e7051a236c0dd81bd120215bc1c0900120a60d8464a40d1837606dc00f853b0ef6034406189a510ea2cfa068cceb0ef606ec0db801f0a7646fc8d380d129ee2cfc2e2816d0f860d2c15c40d1802a47fc0a291bf0ef6006c06588e1120223ac46d918d118d007e38d853b105647fc674932f234e) (ReplayFast.packedGroup 6 0x19dc98f82ea8207013409b836b06e6040a09bc0bf025b04dca8b802b007e004c09641378356092a096c04d0eca0134015812d009a02dc01584db04ca5124b25827c825b056c8ae82828217026c23f80d584ca159205fc02b1f610286a11808b026e4504a24408f811600ae01581ab009a023c09f9566811f01340f4802b817e023c1ec802b041e028400140bfa222023e01595010b2e5124047406f8db2052484b806f04c5023e05f80d5011e0f5206ac3c905aa0dd4006804c817f00aca888f3480df1cbc03740a19c9a09ac1298f5d017e3cba015c02b011f00341d1804c810315943bc8c62809711dc4388582805753f40408157029a012c09f834307a6000c1108375046e4a74950802a8103055c0a6804b027e02041ba944f160e123c246834307a6000c108822100020f540eb81b7011e0d1c94e81cd05ce1f0425b810b028204b40ca86670f3e194406a8ef48097012c1a183d5034e011a025c15702ce0284020804b1b3a58da0b3d51712d608e43b49142814354c44ce83d2809701040ab81e7036e0ed40c38375015e0d0c1e982210422000c16680230096425c0b380a104aa3f440c0909c830f06dc04b85f502b608fc12c85970b3e169c000878882af01340a6c3432c79020602680812415050611982f904d1042e085905e805700ac15a413f809a0b6c28540bf8ba6513c32682b1130102de8d5804c811f05dc1e6813e809b055c04781410ba602fc1808acd000201341588c6302aa05340db8187289e02dc1468a331502296c1cd80b908d21f941e690fe816f050404785d3017e0c04566800302ae0134158800118c60554197897d036e0e0c2b58a21149222442818a5c809b023c0a085d3017e055c01f8427016e0f340264157817e05040ed803e817f023c0cf80bf07b2069c0a081e5008e050401f819f011e02fc1ec81e5054e35dc0ab419f8282023c01f820d06860f641e982450ba606dc121816907ae067c8a1424590de1d3a017d143289e1924325802f0ac908360a0808f007e544404283eb07da1d3a0cfc48508fe19c416486d71b421e1c252408f833e023c3ab419f8282090c784808f828221bc0a0803f011e09947d8831f079a0f3c0b6819f0f8608320cfc485090e05b48ba933305e10506181809b059e0914a98830702da0f3c1e683032072425c18482dd0e8a067c88c86c3028204a40014141a0f2050480d9083214a3c14846835d09ca31aa0cfc2cf048a54c418383cf06120b743a28303033e069c1e683b503ce0844110800302ce02841ae838686130b3c1229531060e05b41e783cd06060ed4176961d0bae590c00183df03ce059c18a80a104aa3f447659058860f0c0c31b43058a2e0c745334303aa1a0b3e0e98235059e022a17ac2f506061e5c746430384d613ba17ad0792086097c74e42cf80022062139c38320f1098e12a901c848b027ca8681d2846b098c4de4233a10609ac74a421ba026094c74f41db92fe023a0abc20f038607140db8759207224ac3be86730df60b9c2c384d90f16468c2de85f1046a0bd40ba85350ac201dc1db40a19fe6405c7da8e0d009e0602047d6590026083c1108acd017e0f540e281b70eb240e41d491670ce61bec2c3878b0fbe16f400bc7051d65004e04d8303011e004c0b682e905e205a405880af058e19cc23f877922ba124c1229443079a0282009c3050606023c05880af058e0f644958c1d0cf219cc33d8485056a005c0ed855d242605ac0ab86fb0f86004c2ef8733069e189c394841d0a4215143018077164d076e18182c7183a19e41ec808f056a11fc242867b0ce6510c18280b1015e086c0b880fb002e0f543ad87790e7a0bac3f082cf0e6618c41d281db147a1bd413982328437086c8ae4305811e0b1c0d5824b18390c0e16382f7863e0f3c3ab408f858e1714a21808e85df117cb3942d3a0e2402c1268fa2859f0cc4055847512561df439e82f105d61ccc011862701fe0c3c1e8841d0a8a44d2163c2c7056e1d5a064c06d02fe121423f80c8858f19e404d42b9a90e12144d24265857235820fdc1bd05dd028637082d30e160b6423a407f83f611b2038cfb10fde028443794230ebe101c13284108057079c1118211043e0b1c08582cf04d638b4846909d1fa201fc0158425009e0b9c0388f050f52164416e9058859f3a647528ea11ba239742e084250056013c2f087aa858f00fc23382c710e640247da82cf009e11b2167d01704a63a82163c0010ba610fc12442c38e224c7c27842c188420d9215fc6c10f1509de1d785190a2e200c935423d84ee0b9ca43864d01ce00d601a823c8543137c12281bb0c9a136213bc2e70c3908c6339803f0cde0adc32690b304ee19cc01f864d0cde05a4896823105410ae66a8824d1b350a8615b8244846314543238231000a1182064c16b02da032213bc64b0c9209dc324867305420ae4020830a8573193489680010aa90a8632682979f4e41d41269012850f026c2fa808a850b1b1c26042838116026c13fc09721e6508c09b80251025099e0d5817283e707cc133826b1a2509f6178816d09320f5213dc55d02b62062134ce5d04d63f42131c263203609ac737426384a621ea0ccc3850331098626d93d5251a14dc320852084bb109480b407f9c5a423484e8ea51fa2050403f4051806e024c028425984b2427c84e86af208d)) (q (ReplayFast.packedGroup 6 0x443c40081111091051e0a880630242461462781eb05362eda031c2370472019c031817d028d08e6973918523fe28948ff86ab0242293453990fb0e7508de54f91ff00c605f6033817d162a02e45dc417d80ce090c0be8b1301722eda0e4c0730a4d05f60a88121055e1d641dd41479a662892031c063028e003403381ad1d65051e033812102a23acc0a38b15055e090c58980ff168621ac40a87b901c2029c11c4147823a1c9c090815100aa05f46678147068242c442f910f0fce0fdc6289063075a1a2418e81c9177105f60a88055048605f49488cc282fb04840a890b110be443c1fb9185189d018e033812102a20abc11b886b216215fc24e8b4309fa152c0978063162a090c589406382fa018c8ca87ca825f2a7c9768a9c80c700343938151023a051c3ac82431986018c26d92bf025e40620a3c9e3198a051c667423782420abc03387cf102a1ee407080a7046e08f458a83f7230a314211ec11d0242019c39381510eb25554121823d00aa0fdc627815b075a0dec28584231059090e1a0804c847b019c09080ff0473142c577845515a908de0068121035a28941fb94c514e5019e006812102a21aac0aa92f70c9e02d41578237153e1d644fc937d153a1a245a1892710d6196c3dc878101c21b9c053806701de0d9444185012afe2a5a11bc64f149a0544090896d10d620547c98233a30a29ca090c00d02422f4c5414121801a08cc4d98239024206b42d98462824300341198151046e08e40448c8712da217c8878afb0242105c9638bf482430034119812115f6060426680bb0ce90486006823302a208dc11c8089190e15ac3b2815b15f6044c0b9812102e206043b2895d0fd20e2428b83f906f22de416d82d08473003411b815b15f608cc0a88239190e25b443587b9047a044c0b980a70c6908f6006823302a208e4643896d10ca4a142b58c83046e2bec63d8ba1053a224498e90d317e908e6006823302a208dc57d823918f615a45d088912d2108e6006823302a208dc0ad8afb022620fc0b992430dce0b9c05780ef1106004cb0a8c7e846f003457d8c350466054411b8c870ad62e8442a92ae846f00345d0800d186a2bec1198151255e443c42f90b118fe1c045a18c84846700348ff8a82841b40e43ac80c90955067e8c2819e805b03fc016419f81120544614820d04662c54294819e84670e4c4ae85290301083657187650e360f74669868907fe06020edc33b0b65053e044820d075e4c2454f820d075e4c240ed8151029e461435191f91dce144428d871310c2481c41991af046620f460242339dce218c42d832510ce1fdc107c6e72b2a2a5a106c08903b6054458a918515c62b540f2c299100d076e0a882c50112076c8c28c1083b70b147708bb882a32a640ed8c4b02a233d458741519766003464081db189605446638ee1230a302a0a8c151161e100454c4151801a07946648c811766076c625918518160e440a841e9a4d206020f2c1db0d16312a0edc00d19020dfc00681db161e32040a991f11765076e5e98a98812302ac0ce854f04da03fc04841d7801a0ada0e6c14f1626073400f8b0e839b053c589819f15c613cc8c28b0d15de42c4435881505022b520d3d18515de0e047a2419f829e2c4c00f8b0f12da21ac40a838518462b520a7c19f034e053c58686ed161e3b9c433886115c646bc17f81c1a30a2bba0a7c1a7033e2c3c26d814f0712070491d85370dce219c5718727023a24ec2f982d92ba507060d38a24829f053c58741a7833e069c0ce84f52612193c9628811071207040e6838117ca22bc62441cd839a30241f98be4839b0c940e691c71891073619288428383312c6058737197d069e0cf81a714c2070454c8ee710d620541c089ef149907068c1876514e5069e54c83250c85067e0cf81a683571c8c56a41a7a3fe527c54b8a250dda01b40d080ef115a183492b88a704de29820cfd1ff0bf628920c3c66b20f106060c08cb723fe2a520c0ca9503022f4c5854181801a31f40c08c47033e32f416281871975067e0c08c4725da32ec4b38bb083032a540ad8181197601548dc4187801a275463e81eb152a16cc1578cb883032a54006817913aa31f42d98181075a2ec460381870226033c15b85dc830f32c42b488908303003463e81811972061c98281991979061e0068c7d072a2ec20c0c9d50b662a520b7c71b0d4a1a9c2d4874682cf003409583570fa1055e2e7848a829b16a43a241499f9e10947e540ed8a4e03b20a0c9570d3e1a6c2d4413f853e07aa09bc00d108104b61c088d48207167420c40a5856e359a03fd1ff014a2aaa027c04f00fd02de05b8f08817f05d43cc816e816f175c3a781d3049219343bc818502c9023e00681b703760b1a038cb83075e096c7e6404d9bce1d643be93bd0a861ffc0e0403f801a0eca015c7c703f1003601f800d079e00ac784803f001a0f3c01581f92a2e01c2006c02b10260034026815b00e21934a24817280e300ac17b803f805600fc04d8071005600fc13f4071811e00fe015803f025a02dc1fa8071017e094443782eb06e2099a038c03f005604b40388012816f02dc096802b08ae3ec2038c43f00e2366a05bc04d025a056c0ba80b70ebe482c11e83cd05be449205bc12d016e00ac081804d02b600fc0ba87c71f620f3432691250ece04dc99982ea826f) (q (ReplayFast.packedGroup 6 0x2c220b2c00d1445054e0068c00824f00346534095801a327a043c00d188501de0068c3e8033193411f8fc3001200642564049809201dc0db828280ef01240dd81b7090e3ec2024c0770092158c04385d10ce2161c15f408780ee01242b1855d010e4f3c363878f01ae17142ec817a810f003403b8087012a1a8c159804900ee158c2b0855d2a6e05ac0b48283019e054a04ac0870092025424180770ac615842ae81272a6e05ac0b486f5096230740a9c5d9224e4fa438281fe824f00341598076810f01242ae81ec80ef01242b185610aba01dc338869b0cb220640ad804880ef012403b874f090e027a03bc5630aba0592024c04900ee021c002913a810f012403b8153010d02860068127040901de02481530ba201dc3e386c108ca3ec203bc0490ba212040bc815301421f0431681b702fa01dc36b417d836e18b410891270d8205f40af886f043641d20bec9d322b502860a9810d2cd101260508049098a1f040a98005046a4a7440c40fb8e1a1e0a03bc7870e5901260a991390142001402485d9036e05e40ba848d05de03ec08682db05c20b9c2d8874108ba454403b862d04ae1b946d084d903b217da050c153014217120bcc00d02a644640bc8481056625820bcd11902a605e4045808788f6022c89d8407010e366a0bcc00d0566054c89c9119290e1d94437415382a605e40db85d90af61a7c0bc91190c2a120c24386d082f3121c1414153890e455c141800589b600143e041518892018a0a7c00d0565051e3a781d3289e3c22096c59d036e16bc38881fa80fb01f40314121a312018a089c1a300c502f614c83c480cf00345d6406380ce02f40318a7281130ec419a85e880c7018c05e8a4c80c7048414c8121071a044c03180890ee205442b580bd168a32542918525041d044e090806300ce044c32f897f0326252a089c0bd153d022605e8089144902f6031808900ce04848ff81db02a22f4c5778b130a5a044c58a8381017a2c34336923a822700340448bd300ce2bbc090861129c6064c56a40bda3fe054403181db01122f4c589852d00ce2bbc090838107e5018e0448063162202965e98046811302240318067189a048405e80a5199a0e3c0a881530ad6222c1408bb4817b022403180c8814b018c04480c900c602240bc8067008e02946658243026d0296044806302a2048402a804700ce31340a9838f13b64a440878cc111762d92044c00d011205e405281ad017a0484088c37f1e89029605e812101120544145837f1e8a015405285b3176d02f6090808902a2019c4c981110b66313c16280bc8223019c53940bd8cbe3142052c33b13bd022600f83f50af205e48ff820880cf02f40888067024202240528385029e0544151896d10d620541e1838902262c4c9848a9c822702f40908111029e054404480a5070a00745db4111817a0544031812d1622051c0898d490221051eb50806319660484666812f8d060e140c3411180c604b4588811119961c6c090815b0eca02f40a8812f04e23334322856b19661fa40f4412f82420a8c03180bd02a204b4588811319662e5c05c8bb4825b018c543819d008d0446031812d001a0444090815b0eca02f40a880550546077415b8f32825b082c5884111801a018c09080bd02a209dc5888bb500aa0a4427c40bd80c602f4064d1ff008d02f61fa8121105602248c288390302033c05e81cd162902f609080bb0e6a048465a889705750296090814f199e019e0cf812080c7018c0888067024202f48ff815117a62bbc0218b0d0a4a02942bf886b102a4bb40d58b12814b0034033806315de056c3b28121054a1aac58a81cd0cce0e1483c8683014a49a205ec067144a082c5398063801a0444355812106b2018c096815123fe007c0bf806d017a04bc11b82b72a1a0dfc0649020825f04841928a9c81930b844d240bd817a018c0968151041a155a05ec063025a05440bf80bd06b2018c0968151034205fc05780c92c4204841bf8e4681930484031812d02a20dfc10691ff019241e43338a9e825b04b4090806302220e2c5e980c1153904b6976812d00c6100454f412d82420cb40884063824204441c5835900ce018c097815101822c4c09b8b150ad604b2097c06723fe2892088c06300ce2b8c5e98a6080cf0484033811102a247fc00f8a9d1dc22932088c067022204bc0be88910a0e15ac0a3417d8242019c1c9811103322ee20a3c4f3198904be088812100ce0e4c0608ccf0ad622445db41118242019c1c980c10ed64bb409792911986141c5db406780c6019c5c0410fa37237a43fa81c880cf018c0338c1114c247fc0a88121055e0e5405c820101c2029c9768c0f00aa5552033c06314c247fc0a8812112da0b1442f886b181e443c40a854317020e5405c85bf16a6060c0358321021e40d2031c12100c6044403382c502a247fc2b8812100c6044403382c502a247fc119406782fa051c0d08066828f07045128063034e04848ff81510ad6051c56a417d80c6495c0be41a782420e040e0417d834e04820a3c38d11a90446088814700ce018c0a8856b024212744358815230a2bbc7c98ad4828f007c5038b12822304448ff801f1539044603182f3024205440a38111230a05f211bc2af024105f60908b3b02a229cc08e80ff182e01ac2df8b90822307ac1c7815307021d541e082ab23e6) (ReplayFast.packedGroup 6 0xc76064817f00b20b140698bdc807f05fc425817f019201641628047007e57c41e08bdd011f03240bf801301a100fe064804702fe01644ae82c50026269c63a8c610e360d340b7808f007d05be1a6816e84c30404130402f802600ba0e8c7ef03a10c5e13d83628613004c1844019837600620a3c013028d0c0e0098302809711e40254131802604c2187c32b000507260098f3a831f004c0e440a180260282081c013020502260c780888493004c124430180263b0217fc013228d0aae00982aa85ef004c43642e780261a1216fc0130d050b66009849e85a7004c4be42d180261662041c42101050b1e2108408853f108431c4063888a018a144c4bf00c509d621d8062849b10c403142418c52018a11ac61300c508be30f806280eb01d4031407b80f6018a10dc53300c5085e20a8062842714fc03141eb80260a220e7c3350f41070e0098c6280a30144886418ba21e217c279868c82ff05fc0098319165d04fe0998534825f0b647134117ab4e018a083c62f00c503c6264806281c7130c03140d186420164279808f032a0c8c0689329221e217c74090b1113e018c5b7821d0dee03c2068c19509e6034403180e301e22dbc2658b5481e303fc3a984f3067610a4317851d022e0ee448581c307d64a82068c115072614ac740889510be443c8fa80d101c71bdc5e0812f17bd034641b8c76811f03fc19d854300b204748c280ab080601ac04793af111a2564011806307d63a04430886b235e1ee45b18bdf1736585c5e0408f81fe150c201806b015613cc19d8059042e023c03180f10ea6008c1f580d101c633e463b85ed19c1038e02c80d3870a0072068cbdf03d62e6a047c2171d0221ac3dc80e301722f7c59e813f1735004e06980130efe1d7c047899b013d023e17f80138026062a028c0d30026086c0684013aa2e08bc06984850026041c815401381a60344117808f0cf2004c242848708fe08d4a888213060253ec33d81cf01a201443ac8492839f0904153824d048e401c7638fb3201616ec0e78f270e5e05a40409010849b09047a0907120da3b647e28ff902d216ec37980810db108d66b08d6d048e3642117c0d30eae08bc5e3865e81a30344069802a846303fc0ba422f8ba60b42002c559000a1222068c22f0462025c0684231845e034c06c809d01a31fbc068422f81a61d3c1189511045e034c0e2809f05a21214185423181a6027a117c0d3045e08c43bf875d0ebe451404f423185fe08be33e818a843753ec16342158892018c17b8e108317034c0c2843f0e9d034e0c580d303ae000c11a86cd0435062ea11898f0efe062c000953f1f15062e3bf80d303ae1b340c5907482930124a11834881a7034c04b80d12a2e034a07dc00305a611240318e09049a0852069c14f01f605241188275045e0c5c110829f00c61fb406942318292053c07d82970462452c110829f1c4e018c3f682d9a12a10948444149829205b40b4814f01f6119c00980010446088416c82df0cf6121c23f867901024264844917d1e010b7e0318013062e0c3c069c0d3000505267aa80fb85be075c36386cf0efe1d743c1814f013606dc1108211043e010416e82e70bae03ec371909713a6052402491368293000c5e78063004f0524013825506370c6c84e40279df638340138fea863738b4212908c862f402c848825520e108be117953104e907ce00081f2861f0c3c9ca431186fe000a187c70d0f810b6616c830e853f54c414f8448861f053c110822308910c36110814e8617041c83a42c99d2e373c74d844905910c26341808a85ff209411a40a1828a02820e4c2ff03910c1e2a08062860707ec1c1823686030894a8842ff86fe0e1463941c9847a0e0c0e442e986960ba2150c9a50c92192c2cf85970542159217cc34d06ed034e704825501a6421a01fca03007e1e420d4c425035105260a48dfe85ef40ec212904085df1b1c0eb42e18446053a16fc6cd03ad0b6602481d685ab000401242d18d0208c4341429fa68a4a82032c29f007e0192167c4c500c50a6e3b28024839715ec85341af807e0a6c0e5408582e6056c0ac8177291e0d4404281c7035e160a166c44908de018a081c1b70376040c04d42c9884a018a163d48701ce10fa0e1c0230386242a0a0d34500c5044e9dd86890282044a15fc82700c50aee2098062836b040429b93dd036907d691b8062801b00340fa4131801a04c20c8c00d03210ade00683be856b003441a42b3801a1542158c00d1c91081e0068206855f003473e4217801a085a0dfc00d037d0aae0068cac853f00343ca429b801a4ac2148c00d139d0a2e0068946835b00340d6427f801a300a13ec00d16b109de0068afc84e30034647426f801a2fda134c00d1919099e00689b684c70034645425b801a26e212bc00d187109460068afe8497003461d4245801a2a22121c00d17f508fe0068c9c847b00346544239801a328a11bc00d195d08ce0068c90841f0034542420d801a2a3a104c00d152108160068a8a83ff003452f41fb801a31020f4c00d169d07760068be283b3003461b41cd801a29c20e4c00d18790706006898c835700345d741a7801a2e3a0d1c00d1745067e0068ba6833300345d44193801a2eaa0c3c00d16fd060e0068a4a83030034581417f801a2c120bec00d160105ee0068aec82f30034569416b801a)))) (q (q (ReplayFast.packedGroup 6 0x13c03ac48327b1013e001801305f604a48468e2d213a013c7e8407380d2053c1118221090a08a4035c12f02a101a6132809b090a121c61080690d960142034c09b029e004c07d822b2af9017e0b4816d007a053c009805f04ca026c34188890d9a018c17893e30456102c07d40638026055a02fc103029e000402080b300be07140e5405f8082053c1108003043e088c012816d007a079c00985950bb60b6484b805f00de583488d81291e0a4234716909d027a429202fc14f0b421654111821100261c4402f806309e2086c4e986c706a5018e2ca8029042e1c940a7822304220bbc2fb405f85b24f62012c16902da00f40a7806300be01a400082210422088c10f8041092e04d405981ad0132024c012806b05b21c743ec85f70a26066c14293d880d7089c2eb80630af501a6031801304ca026c44482d9069644b40a64063837a06dc174405f829e00f4035805f0af6018a02fc0b1015e05b401e814f0c3203f438e81ad023e01a404d848505a6121c07d86c10432274c02f40698e3a186405880af0442084410f8227011a04d416e89d301da0bdc034811927b101ae03585d7044d01ae312809b090a121c62e822b01f5018e0b4816d007a053c0858001043e089c012845d08e5011e35581d6807b025c879942305aa545c141403b84b21b4c01f403797ce0dd40034031848200fa011c0f103e9001e031800723fe011a010c3f5007d001e2bc8063000e00c401180370802025409b8020806f018c01880230802018c01880230e3e150c003803700ea3a0443587b900d603fc10187b5104500de0318031007a008c38f83410676150c01d80370a4e03fc055885908fa53d40a7897709460a84173403b81fe01cc011833b007601ec29a403b804613cc2bc889f10c620a401e834100d6001c041803b0eea2bcc381802080e7008c01e807316a22bc411880230682047419d80070a4e041403d879b134607f2039c71f023a0cec2a1806b018a04cc29a882300f614842958e81081a218c414842d0bf24aca01ec02300d6001c03e8e8110d61ee401e833b00d60a8c07280a700ba2bc45b18b9280bb01e4039813f018901360808174807b001c740886b0f725a5a01dc52b0ee60f9c373842f0bf207c2011c007009a017400980ff0156024405b8697007601cc03c80228077004c05b804d00ba024434b80ab01fe001c01d807500f6008e01183eb0c8a029201dc013016e023c026805d0122021c85888610c1a0ccc07f80dd010600ec01b803d034a036c05f80a481bb016c00980b7011e013402e8091010e42c443588150d2e0ccc00387271bd6574a05bc04d00d6001c90c9555060e029c740886b0f725a52047c53702025a144628869009a017408e80ab011e01f42c083eb0051023e29b88c510d2136c026811d0e4e080c0ea852080bb0ccc6f3404d802615e4003808f009a2fc2018c57900c6001c047803100ba2fc4009804d97e60b14026405d80260172052cc5900aa2bc2043cc6b00aa2bca02ec00700ba032493b8c6d033a31ac1628af280bb138c07f812d000e024493b83190d2d00c603180310af20294003404d97a62b7a018c0ff016d001e5e98579000e0adc018817b01fe13cc05b824b03ba42c442f910f2652069a003c0310382001c00781d90496227c292886310b649dc6f4939b03ba07a40fd92c300260ac2003c0310382031400380110236098412590b110c6216c07f927705f237a40a181dd03f607a42748306806307040189555014e01340ec80c5021e01d40f4869d1d0101360e0803108ce003c12580ff01b900c60358bd302f607042bc8139056e13cc12590b110d61ee408881d902c601340ed8087007e0a9c0728031014e0172088cbd30af20adc279824b027201ac09d807b022104ee8588863105214943b983e70dce10bc2fc916c822303fc09c8bd30af20adc279846702de092c858886b0f7204ec035817b038201d403e852703d25044088416fa5421d8489b411181ca5024156825700b300fc120805881bb05dc053806b17a605ec3e280b9034d018e03181cc81a305540d640c98a6e125205bc5430b690296009808f06322fca04ac17b011e2b7a010c3190041017607f853508b201e43ba84bb029e02da018c45b00ea017402b8e81095e4ec443284bb0d124a14a92803e804313cc07f833b0a86011c0478bf318da559438f8403216201ac430886b0c1a1ee404a82a3039e00c40108c5a80631b9c2b3852502c613ac0ba84bb006202dc03c814e812b03fc2a18403014e01ac15188d101b9023e001838500c60bcc0478401012a04dc57c409580c6023c20082f3026e011c04784f318da42c431d885e811f018c023808f0a6e496c27a89af18f21a5c57c81ef036a2d5a047c013011e04541c9804718f224e4343408f80c603fc009958915f101de0ed803e80c7000c1c280131501016614482bb00c5011e0c78002807f029401f817f0326011c42f910f255e4ca43e68076808f032402c803f1d02227c858804704d20afc04a403f81a200fc009808f18ee032402c817f17be062c95740d182fe00fc009808f18ee032402c8d0300aa0442047c03f02fe004c0478d03230a34e40ca408f8f9a00fc064817f002604545ef967701a2011a01fc0c900b205fc01f8765028a011c8c28195022a0e4c4ae831d011e4eecb3b816f1795) (q (ReplayFast.packedGroup 6 0x6dc0178052803300040e9809f0bea012a008c0970075001604b8001004e0014030922d0a3a145417080370022026a002c097004e0004002805d00320c2a002c05b004e00c40db8097000200fc2e68083000a49a2018c7c7050e009c000922d0a36021a013c05b012e00040188035036e1f0c39e8095058252c401387c6806b00d4038805b012e000401d804b005601d4a7d830b00d2014e23f951100a60262034c0011f8607da01dc049004f00dc0008491021e009a01ac0970b2e17342e485c700760bac178814f134a01a401a4071812e018403885cd005500c604b80b7012e04440188073002602c404080830f864c7c39e40b1812e0444039805b012a016c04385170e4202c205bc11100e3018402e80f700e1009e0a78223004d025e00082a7008e35b404b82bd0dfa06dc2e680b7017e03f204bc047000203ac04b82f481d7171c0754097812e0a9c00080471ada052a003c29b000d018e1ac8062809f1aac02741138d560d4a01fc5cb007d0446117803e821f052401f410b822600fa084c3590605040667a800681fb078400340fb8d560c22079c0f3000d00b6016800681eb059c0034089811200fa024c049007d01c6038800681e300fc294800681db0d640ef400d86b20032075c6ab049103a61f0800681cf0e8400340e586b20fb2071c771007d03861ac84d081bb0d64a8640db868a001a06cc6ab05bd035e0a2800681ab1aac17f40d1909e001a021c043000d0336669803e818f2a1c00340c3a71a00fa05fc6ab05a502de35582d081671aac15540b18f12001a057c76f007d02ae614800680a31aac02840a98416001a052c3592b1d028e8648006813b0a5400340998cc6001a04ad519000d024e28580068123195c003408fa98a001a046d243000d022e93f8006810f47e40034085a30a001a041c15f000d02063b3800680f71d9400340758ce200fa032c6cd007d0186362803e80bb1af401f405b82c2001a029c615007d012e36a803e8077188401f40378d9600fa017c15b000d009e00d8c1c8013199c13940018012075c36680010116006c40940018012075c02482cf0d9e1b34000830d00060c6c12a826b004e00bc01b842503da3a6201bc1ed1ba100be0f68ea0804f402412e8e0c8013009c004800303a6025c87980f5062d002600484851f860362013c0090006027c2408485061e06cc01386c903520b3a013c09f090a051a008d4231032035c6178161086e0182004c009090a027c00480af002253ec24285f5007500460e882b88013016c004815b02ea00e4099802f0572039c0e880d70022009c85e80e3035900be004815b29f600dc1fa80e3097200bc01d805300e900de02d800902b605d4099820b0359002600480370b06541c15c4037aa3621bc4b040098096001c02d80c300ba0194008800907d642f40718275035a123c01b818d0199019611d874e80b7030c0b994c502ee093c22b808502aa0564a47803900b6019411282db035e0c5203cc39b071e060a03ac583284609ec24781b100e900f60018215048e00f203ad383058d01ce11a803e80df58fc068938280d326941b58438809b01340d6817280c7001c1c084d080c30bf4935405f875e001a027c29f1eb100f601e8150808b03c401f403d9c12402a013c037000e04ac01e81bb004e048c09280e90a32078c88485b0806f00f401381230a9200f41ac94e306b200dc013851d0a32055401e90dd0fb900f601b8027024600f42b980c70b6100de01a80371f6205540278197006e00d4013851f0a3a146428981b7008a10ac2af923c809f00dc013851f03120cdc3c64037806a05b42b981bd006d00d6013804f02aa146405185650caa146401a404f807a05542b9804f00be074c017802a80bf075c027c027007a02a40c4857302464c2402485b100124fbc99e86cd059e42f406c4027821242bc0b691e302aa000c013809d09521fbc0f98184804f05548f190af02da009c7e68006804f0d640138d9b009e250480082db04f1009e1ac80271d2a017c129900480bf367c027c09d0fb9009e1ac804f013a017c01387dc80bf0274075815d05ae018418287dc809f0d6c1ae8feb05b63ec201ec1bd03762f240038941007a0d741ad8fea807b06f40dd8bc9000e1f244a040279b020d6c6cf4025905600fa011c16b001608ca00dc015003e00548ff81a102d205b401e801b0046009404d8301052d00960a783f505e2026c115822d116207ac36680fa8047053c0538001004a0fd4011882b004e174c89682e6804f053c001821f0446004c146806f15b604c407087b110763364138831919c5009610f82230002004c0e281c300de2b2418c820c803700540b4816d007a053c0128001043e010416e85d70036004c1fa8023016600a485395790dbe1412012c013004a026c34188b100c500961fa89d90392026a00ac16902da00f40a78013004a017c05780b1009e009c132809b090a121c23f85cf05ee035436f80810e220b0c365812110d203ec85e8219002a01a2013c03d02da05a4012805f015e013c0a78013036e000410882230bae009c242822908fe02048ae82f70dbe0b0c034c9d30edd009e01e816d02d2009402f80af009e053c110800305ba087c11182110002004c84b807527b22de436f8505004e0482027c467029e01a411082110446087c1768073212e) (ReplayFast.packedGroup 6 0x19a400240598cc2001202bc6670009014e332800480a31974002404d800209f2025c00119c501260008cde808b000410e4043800209da01fc00104e100f6000826e8077000413340398002098a01bc00104b500c62ff80048053000411940278002083a012c0011555007614e8004803300040d1401180022c72003c311010900160008005004e001c10780130412004404480ab030607fc1cb81b8802300040128007005201bc00280270026082410780190dce4e14aca83e5003a004200cc001000e009c1068019041e15a4296857d10c2004ca5982088053000400c8027000e083c2b4820d0a5a15f443080130412581c1224027800a009c01481010702000a014c0270002006400284f50f36004c3278077127215f44358815005200c467140298002006400284f50f36004c03b89390afa21ac3dc854f016a067413680a7172a037c42e892c804f009c01480010032004c5558a5b113e21ac40a8454805300040138019000a021400980ab1556296c5378ac9113e471405e4027804e00643228001147200a4527800100322aa4773886b102a0a040f2808514c500a600080190ad6001405580c319ae293a013c001003215ac00282a9005200dc2798089015608740138367182500de00082a903ce00640028aa91dce0ca44358815078e0e0407a8a6303ca293a014c6450031009e0028381015500660128007040a004c18c8ac28023017c28880f2800f2f4c002c005000e006418c801080330004012801300ee1eba003c001000a0044003801300ee009c08182a3006e338c00c852d001e1e6c2be885f10d6443c40a802910a6022c60c4037854601dc009889f172e21ac05c881509ae022c5f0801310a62e32018cc19017a2f12014c00100260c4a013c005000e00440138001058a01dc0698bc2804f00143228010804300045e2400780ee0004010852d000e009c26d88690a6e5a149488031023a0ccc064810500520934a954031a4761b9c008804300c614240704027804e0c4400840278026001c1c480ff004e047419980e901220b2ca1f40278002004c010852d00221e6c2be886b102a001c5908001132e19141928ae4800f00842968011000e009c2b5838118bd009e0008007004200440189291004e2c72018c0010a5a00443cd80f90af9001e00080210a5a004401880070f3615f443588150026021457580bd15b9001e017802509b621a48db804d25220f9400c80a7113e218441990a908a2001a018c021002220c477340218002004458d80130c8a2cc2008c025002201dc010401d8aee585a008c01d002201dc0334011803a004401b8031113e217c887932900ee054a01bc011003a00c444f885f221e4abc0424031800201dc138401d80020044296801d0f3615f442f910f0062068c99492af010a09ba018c001002214b400e879b0afa2184018819f0026581c0d5403180020044296801d0f3615f442f910f255e02140184035860e4862018c001002214b400e879b0afa217c887932910c2090c009960704fd007600080550a5a003c8db828b04b625940174017802605aa008c001002e218413b801302d652cc373923b002206fa00bc001113e09da008c001002605ac13b84f302fa42c4430883308e21eb41f283e700220942002c001000a007400b8165041e060c44f885f221e4ca404281fe802f000400e80050062289c50e889f10d6205400b80f1010a28c405e8a1e802f00940d680cf002d00c6000801d000a01ec06b80130062293c52d82c514b203340858a508063007401281ad072a02e414c8f551e8a3cdc03282011eba09ac423401d8002001403d8025035a28b472f8a55019a02e43d34005802600940028a2d040a2954af88ac2800b00140b28209051e060a002c01d000a009e07c889e803b00041078aab144e293c1c0801c804b47fc01380e3004a033c3828eee804f47fc07180250af2009c0188a290016007c55940318002009c8ff80251541009e00091ff01c6009c5138027006a01148ff80e3003e28c40098a330c0e28ac2989579021a5a148628030804f011420780350af202ec0138df5001621143e783f71a86007c8ff808514d9009e0008035008a47fc00f8013004e01fc8688a62806b00048ff80e30af2007c15940318622024a013c001081e14bc1c9811509da2aa2011c0010706008c0844021801a060200cc00119c6015458e400d80020034131401184260162006c00b024d001603c800c800300040088047021e053c0028221052d0016008804700920014000806a802300048228011036e00aa008c019009200140008011059a00f412f8001000a05441648e27097a07b2008c01105460a4c103807d0305004601080010032012499e82a3004e00441498f5502c605e42a7818280430064151829300420662008c0570196055400890bd00724992013c0190092000422d803f015e137c99e814b061500460ce854f00ae0312002c001000a004401382f5000a009c008899d03f1009e116814e802300442e380d512460044013856300a1009e2e38011000a468c9dd914d045a0062008c5c700ba01d400180a10022039a002c027008e0012013c00500330a9c0009044800b0014008c011003200440008049267a03941854011806e0b8407640058022001404b802100560064013808f013a06b2013c0750b9a))) (q (ReplayFast.packedGroup 5 0x29c00580070ad2031c44f886110d620cc3dc800f2c1206ac029800c801f000c053816b00fa003604d8d4708a2525a005c00300f20184056904b00363a92004c04700fd001e06d80018006005c003800d001614b402a94d310c221ac30687b901260024047808d0146029c07780010dce58244558141033d002600180070016002400b852d001a021413f8aa30355002e00180070016005a000c579000100360098003002a000c003801723fe003c006852d0e1e25940c38003000e005c7cd8034801f004c00180070062005c8ff800d0ad2536c431882910c218347cd80090522013c0078011047209fc19e8088800f004c0034017800600640048016803302a400c854f014a024c023809e8033000c009801580120822008c0030732509444f40078006002411b400180023d52001c0070006004c0144007800e000e18c800323fe009a001c039000613cc0228525002200e44b6885f221e006400a93290085005601c800312da1c6c4329285012600140378689010d000e0018026802300f40408084800700dc00184f5012a003a001c0110126000a008c0390ad600fca6d804510ca4a141908011002a00c403b401581fe0c1c08b91a50121004601c90b110ca4a14431882910b6218430685250ad600ec0268063004e004401f93130dda019403984e70d32020c398863f006601643c24011a162217c88785250802010c008803d15460062008c401008600b495780188007000c01f8011069a009a001c0390ad61daca6d8863002a0114086806b043656540018010802b15aca6d886310b62184306852d00764c4c37687f700d2139c27d808b0e321c5438b803300ce013401e8c450662014483240118126419402b807900b6001a004c053012601842c9904b00363d72001c00305c60262001c2e500060b8c04981f9002a204a001c06d0af20024171809303f2006c046800306fe008a004c2e30696053c0154007800e002400880130096008404b4011a5da0044012402187220082008c0111ed60112008d2ed0012001c20080110a0e0082004c00900260122004d1ff00260092003c013000e0172002c0090009013e02780048137514400240018002044c0024047808e001204cc00101f6001204bc0c10009003e000800e812b00040c8409380020364002409180020ad2045c7b3000902262a3800481071aec00240818fc6001203fd335000901f600082af000901e60028001016501de3fd800480eb000495040739efa0012038d527000901be3bb800480d71b740024069a2e60012033c5fd00090196300800480c70ab40024061854e001202fc2a5000901760008c1880b7) (q (ReplayFast.packedGroup 2 0x1c0498005035601c406e807e800f011c00180070002007c0cc801d0012024c005823d00a613cc11f871b03f235c403a8041207a0f9c109800d038e0d2c083916b05ba0342006c003012640f41f3821303f21c1c0e2849b0d25002600180930011002e9768000800f024c005808f005e002c0b8800300f6) (ReplayFast.packedGroup 0 0xc000804700be024c02d904a8003011c00092ed0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36208 : (runProg 6 (evenMask 217) (s36208,get4 s36208 0) p36208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h40 h64 h78 h87 h90 h94 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R (R Z7604 u64 64) u94 94) u128 128),(R u1 Z5 1)⟩,⟨Z1002,Z4680,Z1002,Z1002⟩,⟨Z1775,Z5669,Z1775,Z1775⟩,⟨Z2646,Z6806,Z2646,Z2646⟩⟩,⟨⟨(R Z189 u72 72),Z3811,(R (R Z7811 u64 64) u128 128),(R Z189 u72 72)⟩,⟨Z1160,(R Z5010 u12 12),Z1160,Z1160⟩,⟨Z1981,Z5756,Z1981,Z1981⟩,⟨(R Z2783 u86 86),(R Z6983 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4114 u12 12),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨(R u43 Z2217 43),Z5866,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2984,(R (R (R Z7282 u40 40) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1523,(R Z5523 u87 87),Z1523,Z1523⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6530 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7429,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7643 u94 94),(R u65 Z32 65)⟩,⟨Z1027,(R Z4926 u12 12),Z1027,Z1027⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨Z2667,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R (R Z7848 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5029 u12 12),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2026,Z5776,Z2026,Z2026⟩,⟨Z2819,(R (R Z7030 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z554 107),Z4248,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z5295,Z1413,Z1413⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6078 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7323 u16 16) u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 Z807 78),Z4532,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1601,(R Z5542 u87 87),Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z6630 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,(R Z7468 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7673 u40 40),(R u65 Z67 65)⟩,⟨(R Z1093 u86 86),(R Z4948 u12 12),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1881,Z5714,Z1881,Z1881⟩,⟨(R u49 Z2687 49),(R Z6919 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,⟨(R Z1276 u26 26),(R Z5048 u12 12),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨Z2870,(R (R Z7094 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z612,(R Z4376 u87 87),Z612,Z612⟩,⟨Z1449,Z5352,Z1449,Z1449⟩,⟨(R u107 Z2277 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3098,(R (R (R Z7364 u16 16) u40 40) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R Z907 u26 26),Z4568,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5562 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6714,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3418,Z7526,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7748 u40 40),(R u65 Z126 65)⟩,⟨(R u22 Z1110 22),(R Z4993 u12 12),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 Z1930 109),Z5734,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,Z6960,Z2745,Z2745⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4082 u12 12),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1347 90),Z5248,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5833,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4469,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5383,Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7399,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z985 u87 87),Z4612,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5584 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),Z6745,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3527,(R (R Z7577 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7617 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1006,Z4688,Z1006,Z1006⟩,⟨Z1781,Z5674,Z1781,Z1781⟩,⟨Z2651,(R Z6812 u40 40),Z2651,Z2651⟩⟩,⟨⟨(R Z193 u72 72),Z3823,(R (R (R Z7822 u40 40) u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1172,(R Z5015 u12 12),Z1172,Z1172⟩,⟨(R Z1990 u110 110),Z5762,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2787,(R (R Z7000 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4206,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1395,Z5275,Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z5990,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2988 90),(R Z7296 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨Z1572,(R Z5528 u87 87),Z1572,Z1572⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z6554,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨(R u127 Z3255 127),Z7436,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7653 u94 94),(R u1 Z38 1)⟩,⟨Z1031,(R Z4930 u12 12),Z1031,Z1031⟩,⟨(R Z1858 u40 40),Z5698,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2671,Z6874,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z251 8),Z3860,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u8 Z1218 8),(R Z5033 u12 12),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2035,Z5781,Z2035,Z2035⟩,⟨(R Z2836 u87 87),(R Z7054 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z559,Z4268,Z559,Z559⟩,⟨Z1431,Z5303,Z1431,Z1431⟩,⟨(R u43 Z2245 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),(R Z7327 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z816 78),Z4540,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u127 Z1608 127),(R Z5546 u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2516 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R (R Z7482 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7683,(R u65 Z71 65)⟩,⟨(R u22 Z1098 22),(R (R Z4968 u12 12) u87 87),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R (R Z6926 u16 16) u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4056 u12 12),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1283 90),(R Z5054 u12 12),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2092,Z5809,Z2092,Z2092⟩,⟨Z2878,Z7103,Z2878,Z2878⟩⟩,⟨⟨Z616,(R Z4384 u87 87),Z616,Z616⟩,⟨(R u90 Z1453 90),Z5359,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2300 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z936,Z4576,Z936,Z936⟩,⟨Z1656,(R Z5567 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2550 113),Z6720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R (R Z7545 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7772 u94 94),Z139⟩,⟨(R u22 Z1114 22),(R Z4997 u12 12),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1949,Z5739,Z1949,Z1949⟩,⟨(R u22 Z2750 22),(R Z6965 u40 40),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5254,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2177,Z5840,Z2177,Z2177⟩,⟨Z2947,(R Z7158 u40 40),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z699 78),Z4473,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1490,Z5394,Z1490,Z1490⟩,⟨(R u45 Z2331 45),Z6462,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),Z7411,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z990,Z4626,Z990,Z990⟩,⟨Z1745,Z5656,Z1745,Z1745⟩,⟨(R u113 Z2603 113),(R Z6767 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3540,Z7584,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7621 u40 40),(R u65 Z24 65)⟩,⟨Z1016,Z4702,Z1016,Z1016⟩,⟨Z1807,Z5678,Z1807,Z1807⟩,⟨Z2659,(R Z6823 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R Z7833 u40 40),(R u1 Z206 1)⟩,⟨(R u22 Z1203 22),(R Z5019 u12 12),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z1995 u110 110),Z5766,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2797,(R Z7005 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u43 Z525 43),Z4220,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1403,Z5281,Z1403,Z1403⟩,⟨(R u107 Z2229 107),Z6030,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2993,(R Z7303 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z767,Z4516,Z767,Z767⟩,⟨Z1577,(R Z5533 u87 87),Z1577,Z1577⟩,⟨(R u49 Z2496 49),(R (R Z6578 u40 40) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7449,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7657 u94 94),(R u1 Z43 1)⟩,⟨Z1035,(R Z4934 u12 12),Z1035,Z1035⟩,⟨Z1867,Z5703,Z1867,Z1867⟩,⟨Z2675,(R Z6885 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1245,(R Z5038 u12 12),Z1245,Z1245⟩,⟨(R Z2046 u111 111),Z5789,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2847,(R Z7064 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z599,Z4280,Z599,Z599⟩,⟨(R u90 Z1441 90),Z5310,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2269 107),Z6154,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R (R Z7334 u16 16) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1617 127),(R Z5552 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2520 113),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3392,Z7493,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7700 u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),(R (R Z4972 u12 12) u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1890,Z5723,Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z6934,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4067 u12 12) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1293,(R Z5224 u87 87),Z1293,Z1293⟩,⟨(R Z2099 u72 72),Z5817,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2887 u128 128),Z7116,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4396 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1457,Z5365,Z1457,Z1457⟩,⟨(R u45 Z2309 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3111 45),(R (R Z7384 u16 16) u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z960,Z4584,Z960,Z960⟩,⟨(R Z1672 u94 94),(R Z5572 u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,(R (R Z7563 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3769,(R (R Z7782 u40 40) u94 94),(R Z165 u12 12)⟩,⟨(R u22 Z1119 22),(R Z5002 u12 12),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R Z1966 u40 40),Z5744,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2763,Z6971,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4101 u12 12),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5260,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2203 u110 110),Z5853,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2968 u26 26),Z7164,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4480,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1509,Z5406,Z1509,Z1509⟩,⟨(R u45 Z2337 45),Z6478,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3180 u64 64),(R Z7417 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z994,Z4640,Z994,Z994⟩,⟨Z1755,Z5660,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6781,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3560,Z7593,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z7628,(R u65 Z28 65)⟩,⟨Z1021,Z4724,Z1021,Z1021⟩,⟨(R u107 Z1827 107),Z5685,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z6834,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R (R (R Z7842 u40 40) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u8 Z1209 8),(R Z5024 u12 12),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2020 u40 40),Z5771,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2813 u63 63),(R (R Z7021 u64 64) u128 128),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u107 Z545 107),Z4236,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1409,Z5287,Z1409,Z1409⟩,⟨(R u107 Z2234 107),Z6058,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),(R Z7316 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z775 u111 111),Z4524,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1584,(R Z5537 u87 87),Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z6594 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R (R Z7666 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u22 Z1044 22),(R Z4944 u12 12),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1875,Z5710,Z1875,Z1875⟩,⟨Z2679,Z6897,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z308 8),Z3874,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5043 u12 12),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2077,Z5798,Z2077,Z2077⟩,⟨(R (R Z2865 u40 40) u64 64),Z7078,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z608,Z4296,Z608,Z608⟩,⟨Z1445,(R Z5331 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2273 107),Z6218,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R Z7348 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,(R Z5557 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7503 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z7729 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u22 Z1106 22),(R (R Z4976 u12 12) u87 87),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1913,Z5729,Z1913,Z1913⟩,⟨Z2731,Z6942,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z359 8),(R Z4077 u12 12),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1337 90),(R Z5231 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5826,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2892 u128 128),(R (R Z7139 u40 40) u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4408 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,Z5374,Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z972,Z4604,Z972,Z972⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5578 u87 87),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z7571,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3794,(R (R (R Z7793 u64 64) u94 94) u128 128),Z181⟩,⟨Z1154,(R Z5006 u12 12),Z1154,Z1154⟩,⟨Z1973,Z5750,Z1973,Z1973⟩,⟨Z2774,(R Z6976 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u90 Z488 90),(R Z4106 u12 12),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1365,Z5266,Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z5858,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),(R Z7175 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨(R Z1515 u94 94),Z5413,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2435,(R Z6498 u94 94),Z2435,Z2435⟩,⟨Z3189,Z7424,Z3189,Z3189⟩⟩,⟨⟨Z998,Z4664,Z998,Z998⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨Z2628,Z6794,Z2628,Z2628⟩,⟨Z3581,(R (R Z7599 u40 40) u94 94),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7607,(R u1 Z9 1)⟩,⟨Z1003,Z4682,Z1003,Z1003⟩,⟨Z1778,Z5670,Z1778,Z1778⟩,⟨Z2647,Z6807,Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3818,(R (R Z7814 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1161,(R Z5012 u12 12),Z1161,Z1161⟩,⟨Z1982,Z5757,Z1982,Z1982⟩,⟨(R Z2784 u86 86),(R (R Z6991 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4116 u12 12),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨(R u43 Z2218 43),Z5869,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2985 90),(R (R Z7286 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4498,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u22 Z1528 22),(R Z5524 u87 87),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2479,(R Z6534 u94 94),Z2479,Z2479⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7430,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7646 u40 40),(R u65 Z34 65)⟩,⟨Z1028,(R Z4927 u12 12),Z1028,Z1028⟩,⟨Z1840,Z5693,Z1840,Z1840⟩,⟨Z2668,(R Z6869 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R (R Z7850 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5030 u12 12),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2028,Z5777,Z2028,Z2028⟩,⟨(R u127 Z2821 127),Z7032,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4258 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,Z5296,Z1418,Z1418⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z7324 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z809,Z4534,Z809,Z809⟩,⟨(R u127 Z1602 127),(R Z5543 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2513 113),Z6634,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,(R Z7474 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R Z7674 u40 40),(R u65 Z68 65)⟩,⟨(R Z1094 u87 87),(R Z4949 u12 12),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1882,Z5715,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z6920 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨(R Z1278 u26 26),(R Z5049 u12 12),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,Z5804,Z2086,Z2086⟩,⟨Z2872,Z7095,Z2872,Z2872⟩⟩,⟨⟨Z613,(R Z4378 u87 87),Z613,Z613⟩,⟨(R u90 Z1450 90),Z5355,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2278 107),(R Z6262 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3099 u128 128),(R (R Z7366 u16 16) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u90 Z923 90),Z4570,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5563 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6715 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3420,(R Z7531 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R (R Z7753 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u22 Z1111 22),(R Z4994 u12 12),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 Z1931 109),Z5735,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,(R Z6962 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4084 u12 12),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1348 90),Z5249,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7152 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4470,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1487,Z5385,Z1487,Z1487⟩,⟨(R u109 Z2327 109),Z6450,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7400,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z986,Z4614,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5653,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,(R Z7579 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7618 u40 40),(R u65 Z21 65)⟩,⟨Z1007,Z4694,Z1007,Z1007⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨Z2652,Z6813,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3825,(R (R Z7826 u64 64) u128 128),Z194⟩,⟨Z1173,(R Z5016 u12 12),Z1173,Z1173⟩,⟨(R Z1991 u110 110),Z5763,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2791,(R Z7001 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R u78 Z503 78),Z4208,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1397,Z5278,Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z5994 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2990 90),(R (R Z7298 u16 16) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z756,Z4513,Z756,Z756⟩,⟨Z1573,(R Z5529 u87 87),Z1573,Z1573⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),Z6558,(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7440,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R (R Z7654 u40 40) u94 94),(R u1 Z39 1)⟩,⟨Z1032,(R Z4931 u12 12),Z1032,Z1032⟩,⟨(R Z1859 u40 40),Z5699,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2672,(R (R Z6877 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u8 Z260 8),Z3861,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1219,(R Z5034 u12 12),Z1219,Z1219⟩,⟨Z2038,Z5783,Z2038,Z2038⟩,⟨Z2840,(R Z7056 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z592,Z4270,Z592,Z592⟩,⟨(R (R Z1434 u12 12) u26 26),Z5304,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2247 43),Z6122,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3052,(R Z7328 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z819 78),Z4542,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1610,(R Z5547 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R Z6654 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,(R (R Z7485 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R (R Z7684 u64 64) u128 128),Z88⟩,⟨(R u22 Z1099 22),(R (R Z4969 u12 12) u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z6928 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4060 u12 12),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1284 90),Z5203,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2096,Z5811,Z2096,Z2096⟩,⟨Z2879,(R (R Z7106 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z617,(R Z4386 u87 87),Z617,Z617⟩,⟨(R u90 Z1454 90),Z5360,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2301 45),Z6302,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u128 128),(R (R Z7377 u16 16) u40 40),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z941,Z4578,Z941,Z941⟩,⟨Z1657,(R Z5568 u87 87),Z1657,Z1657⟩,⟨(R u113 Z2551 113),Z6721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,(R (R Z7551 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R (R Z7775 u64 64) u94 94) u128 128),Z141⟩,⟨(R u22 Z1115 22),(R Z4998 u12 12),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,Z5740,Z1962,Z1962⟩,⟨(R u22 Z2754 22),Z6966,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4094 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5256,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2178,Z5841,Z2178,Z2178⟩,⟨Z2952,(R Z7159 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z702 78),Z4474,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1503,Z5401,Z1503,Z1503⟩,⟨(R u45 Z2332 45),Z6466,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z7412,Z3158,Z3158⟩⟩,⟨⟨Z991,Z4628,Z991,Z991⟩,⟨Z1746,Z5657,Z1746,Z1746⟩,⟨(R u113 Z2604 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,(R (R Z7587 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R (R Z7622 u40 40) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1018,Z4704,Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z5681,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,Z6824,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R Z7834 u40 40),(R u65 Z221 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5021 u12 12),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z1996,Z5768,Z1996,Z1996⟩,⟨Z2806,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u43 Z530 43),Z4224,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1404,Z5282,Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6042,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u111 111),Z4518,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1578,(R Z5534 u87 87),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R Z6582 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7453 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R (R Z7659 u64 64) u94 94) u128 128),(R u1 Z44 1)⟩,⟨Z1039,(R Z4935 u12 12),Z1039,Z1039⟩,⟨Z1869,Z5705,Z1869,Z1869⟩,⟨Z2676,Z6886,Z2676,Z2676⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3866,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5039 u12 12),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2047 u111 111),Z5792,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2853,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z602,Z4284,Z602,Z602⟩,⟨(R u90 Z1442 90),(R Z5328 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2270 107),(R (R Z6165 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3074 u64 64),(R (R Z7337 u16 16) u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4554,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1619 u87 87),(R Z5554 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),Z6674,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,(R Z7495 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u1 Z101 1)⟩,⟨(R u22 Z1103 22),(R (R Z4973 u12 12) u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1892 45),Z5726,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z6935,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4068 u12 12) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1306,(R Z5225 u87 87),Z1306,Z1306⟩,⟨(R Z2100 u72 72),Z5823,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2888 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4400 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1458,Z5368,Z1458,Z1458⟩,⟨(R u45 Z2310 45),Z6354,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3113 45),(R (R Z7386 u16 16) u40 40),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z962,Z4592,Z962,Z962⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5573 u87 87),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6732 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3773,(R (R Z7783 u40 40) u94 94),Z175⟩,⟨Z1149,(R Z5003 u12 12),Z1149,Z1149⟩,⟨(R Z1967 u40 40),Z5745,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2768,(R Z6973 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R Z4102 u12 12),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R Z2204 u110 110),Z5854,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2971 u26 26),(R (R Z7166 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4484,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1510,Z5408,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6482,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3181 u64 64),Z7419,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z995,Z4644,Z995,Z995⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z6784 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,(R (R Z7596 u64 64) u128 128),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7629 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1022,(R Z4921 u12 12),Z1022,Z1022⟩,⟨(R u107 Z1828 107),Z5687,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,(R (R Z6850 u40 40) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),Z3835,Z7844,(R u65 Z231 65)⟩,⟨Z1210,(R Z5025 u12 12),Z1210,Z1210⟩,⟨(R Z2021 u40 40),Z5772,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u127 Z2815 127),(R Z7022 u40 40),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4238,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,Z5289,Z1410,Z1410⟩,⟨(R u107 Z2238 107),Z6062,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7320 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z4526,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1586,(R Z5538 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2509 113),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3323,Z7463,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7667 u40 40),(R u65 Z64 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4945 u12 12),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨Z2680,(R (R Z6900 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5044 u12 12),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2078,Z5799,Z2078,Z2078⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7086 u94 94),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z609,Z4300,Z609,Z609⟩,⟨Z1446,(R Z5335 u87 87),Z1446,Z1446⟩,⟨(R u107 Z2274 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1636,(R Z5559 u87 87),Z1636,Z1636⟩,⟨(R u49 Z2525 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,Z7507,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R Z7735 u40 40) u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1107 22),(R (R Z4977 u12 12) u87 87),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1918 109),Z5730,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R (R Z6945 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z365 8),(R Z4078 u12 12),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1341 90),(R Z5232 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5828,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7141 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4412 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,Z5375,Z1467,Z1467⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),(R Z7393 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z982,Z4606,Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5579 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z6736,Z2575,Z2575⟩,⟨Z3503,(R Z7572 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3797,(R (R (R Z7795 u64 64) u94 94) u128 128),Z182⟩,⟨Z1155,(R Z5007 u12 12),Z1155,Z1155⟩,⟨Z1975,Z5753,Z1975,Z1975⟩,⟨Z2777,Z6977,Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4108 u12 12),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1371,Z5268,Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z5860,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),(R (R Z7226 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z741,Z4493,Z741,Z741⟩,⟨(R Z1516 u94 94),Z5415,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6506,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7425 u94 94),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z999,Z4668,Z999,Z999⟩,⟨Z1771,Z5666,Z1771,Z1771⟩,⟨Z2633,Z6795,Z2633,Z2633⟩,⟨Z3582,(R Z7600 u94 94),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R Z7611 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1004,Z4684,Z1004,Z1004⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨Z2648,Z6808,Z2648,Z2648⟩⟩,⟨⟨Z191,Z3820,(R Z7818 u40 40),Z191⟩,⟨Z1164,(R Z5013 u12 12),Z1164,Z1164⟩,⟨Z1985,Z5758,Z1985,Z1985⟩,⟨(R Z2785 u86 86),(R Z6992 u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z500,Z4192,Z500,Z500⟩,⟨Z1393,Z5273,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z5974,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R (R Z7289 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z750,Z4500,Z750,Z750⟩,⟨(R u22 Z1534 22),(R Z5526 u87 87),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z6542,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨(R u127 Z3250 127),(R (R Z7433 u64 64) u128 128),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,Z7647,(R u1 Z36 1)⟩,⟨Z1029,(R Z4928 u12 12),Z1029,Z1029⟩,⟨Z1853,Z5694,Z1853,Z1853⟩,⟨Z2669,(R Z6870 u40 40),Z2669,Z2669⟩⟩,⟨⟨Z244,Z3858,(R (R Z7851 u64 64) u128 128),Z244⟩,⟨(R u22 Z1216 22),(R Z5031 u12 12),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2029,Z5779,Z2029,Z2029⟩,⟨(R u127 Z2827 127),(R (R Z7033 u64 64) u128 128),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4260 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1420,Z5298,Z1420,Z1420⟩,⟨(R u43 Z2243 43),Z6086,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7325 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z813,Z4536,Z813,Z813⟩,⟨Z1604,(R Z5544 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z7475 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R (R (R Z7677 u40 40) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u22 Z1096 22),(R Z4950 u12 12),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1884,Z5717,Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R (R Z6923 u16 16) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z326,Z3881,Z326,Z326⟩,⟨(R Z1279 u26 26),(R Z5051 u12 12),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,Z5805,Z2087,Z2087⟩,⟨Z2873,(R Z7098 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z614,(R Z4380 u87 87),Z614,Z614⟩,⟨(R u90 Z1451 90),Z5357,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2294,(R (R Z6270 u16 16) u40 40),Z2294,Z2294⟩,⟨(R Z3100 u128 128),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4572,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5564 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6718,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R (R Z7533 u40 40) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R Z7765 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u22 Z1112 22),(R Z4995 u12 12),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1939,Z5736,Z1939,Z1939⟩,⟨Z2748,Z6963,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4086 u12 12),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u90 Z1349 90),Z5250,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,Z5838,Z2175,Z2175⟩,⟨Z2942,Z7155,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),Z4471,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1488,Z5386,Z1488,Z1488⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6454,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7401,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z988 u87 87),Z4616,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5654,Z1731,Z1731⟩,⟨(R u49 Z2591 49),Z6751,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3533,Z7580,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7619 u40 40),(R u65 Z22 65)⟩,⟨Z1008,Z4696,Z1008,Z1008⟩,⟨Z1784,Z5676,Z1784,Z1784⟩,⟨Z2653,(R (R Z6817 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R (R Z7829 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1201,(R Z5017 u12 12),Z1201,Z1201⟩,⟨(R Z1993 u110 110),Z5764,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2793,(R (R Z7003 u40 40) u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4212,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1398,Z5279,Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z6014,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2991 90),(R Z7299 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z758,Z4514,Z758,Z758⟩,⟨Z1574,(R Z5530 u87 87),Z1574,Z1574⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z6566 u64 64) u128 128),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7444 u94 94),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R Z7655 u94 94),(R u1 Z41 1)⟩,⟨Z1033,(R Z4932 u12 12),Z1033,Z1033⟩,⟨(R Z1862 u40 40),Z5700,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2673,(R (R Z6880 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3862,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u8 Z1220 8),(R Z5036 u12 12),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2043 u111 111),Z5784,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2841,(R Z7057 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z596,Z4272,Z596,Z596⟩,⟨(R (R Z1437 u12 12) u26 26),Z5305,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2248 43),(R Z6134 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3056,(R Z7330 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R Z828 u72 72),Z4544,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u127 Z1611 127),(R Z5548 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),(R Z6658 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7489,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R (R Z7686 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u22 Z1100 22),(R (R Z4970 u12 12) u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1888,Z5721,Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4065 u12 12) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1286 90),Z5204,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2097 u72 72),Z5812,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R Z7109 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z618,(R Z4388 u87 87),Z618,Z618⟩,⟨(R u90 Z1455 90),Z5361,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2306 45),(R Z6314 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z958,Z4580,Z958,Z958⟩,⟨Z1659,(R Z5569 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z6723,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7554 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3765,(R (R Z7776 u40 40) u94 94),(R u8 Z154 8)⟩,⟨(R u22 Z1116 22),(R Z4999 u12 12),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R Z1964 u40 40),Z5741,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2755,Z6967,Z2755,Z2755⟩⟩,⟨⟨Z455,(R Z4096 u12 12),Z455,Z455⟩,⟨(R (R u90 Z1356 90) u94 94),Z5258,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2201,Z5847,Z2201,Z2201⟩,⟨Z2958,(R Z7160 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z708 78),Z4475,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R u45 Z2334 45),(R Z6470 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,Z7413,Z3176,Z3176⟩⟩,⟨⟨Z992,Z4632,Z992,Z992⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R u113 Z2605 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,(R Z7588 u94 94),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7623,(R u65 Z26 65)⟩,⟨Z1019,Z4712,Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z5682,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,Z6825,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R (R (R Z7836 u40 40) u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u22 Z1205 22),(R Z5022 u12 12),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R Z2017 u40 40),Z5769,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2808 u63 63),(R (R Z7015 u64 64) u128 128),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u43 Z531 43),Z4228,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1407,Z5283,Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z6046,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),(R Z7307 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z773 u111 111),Z4520,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1580,(R Z5535 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2506 113),(R Z6586 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7455 u40 40) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,Z7662,(R u1 Z45 1)⟩,⟨Z1040,(R (R Z4938 u12 12) u87 87),Z1040,Z1040⟩,⟨Z1870,Z5708,Z1870,Z1870⟩,⟨Z2677,(R Z6892 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5040 u12 12),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z2048 u111 111),Z5794,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2863 u40 40),Z7069,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z603,Z4292,Z603,Z603⟩,⟨(R u90 Z1443 90),(R Z5329 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2271 107),Z6186,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3075 u64 64),(R Z7339 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R Z5555 u87 87),Z1625,Z1625⟩,⟨Z2522,Z6682,Z2522,Z2522⟩,⟨Z3394,(R (R Z7500 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7707,(R u1 Z104 1)⟩,⟨(R u22 Z1104 22),(R (R Z4974 u12 12) u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u45 Z1904 45),Z5727,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2725 113),Z6936,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4074 u12 12),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1335 90),(R Z5226 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2101 u72 72),Z5824,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2890 u128 128),Z7120,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4402 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1459,Z5369,Z1459,Z1459⟩,⟨(R u45 Z2311 45),(R Z6366 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3115 45),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z970,Z4594,Z970,Z970⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5575 u87 87),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2556 113),Z6733,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7569 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z176,Z3774,(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),Z176⟩,⟨Z1151,(R Z5004 u12 12),Z1151,Z1151⟩,⟨(R Z1969 u40 40),Z5747,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2771,Z6974,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R Z4103 u12 12),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1361,Z5263,Z1361,Z1361⟩,⟨Z2205,Z5855,Z2205,Z2205⟩,⟨(R Z2972 u26 26),(R (R Z7169 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4488,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R Z1513 u94 94),Z5410,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6486,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z996,Z4652,Z996,Z996⟩,⟨Z1768,Z5663,Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z6788,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z7597 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7632 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z4923 u12 12) u87 87),Z1025,Z1025⟩,⟨(R u107 Z1830 107),Z5688,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2665,(R Z6851 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7845 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u8 Z1211 8),(R Z5026 u12 12),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2022,Z5774,Z2022,Z2022⟩,⟨Z2816,(R Z7023 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z548 107),Z4240,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,Z5290,Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R Z6066 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R Z7321 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z804 78),Z4528,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1589,(R Z5539 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2510 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,Z7464,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7669,(R u65 Z65 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4946 u12 12),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨Z2681,(R (R Z6916 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z310 8),Z3876,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1254,(R Z5045 u12 12),Z1254,Z1254⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨Z2867,Z7087,Z2867,Z2867⟩⟩,⟨⟨Z610,Z4304,Z610,Z610⟩,⟨Z1447,(R Z5336 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2275 107),(R Z6234 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3087,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1646 u16 16),(R Z5560 u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),Z6702,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z7512,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7737 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1108 22),(R Z4991 u12 12),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1924 109),Z5732,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2736,(R (R Z6958 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4079 u12 12),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1342 90),(R Z5233 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5829,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2916,(R Z7142 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R Z4414 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,Z5377,Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z6394,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z983 u87 87),Z4608,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5581 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6742 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,Z7573,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z187,Z3799,(R (R (R Z7796 u64 64) u94 94) u128 128),Z187⟩,⟨Z1158,(R Z5008 u12 12),Z1158,Z1158⟩,⟨Z1976,Z5754,Z1976,Z1976⟩,⟨Z2781,Z6978,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z496 78),(R Z4110 u12 12),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,Z5269,Z1383,Z1383⟩,⟨(R u43 Z2214 43),Z5863,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2982 90),Z7234,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4494,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5521 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6514,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7426,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z1000,Z4674,Z1000,Z1000⟩,⟨Z1772,Z5667,Z1772,Z1772⟩,⟨Z2639,Z6801,Z2639,Z2639⟩,⟨Z3585,(R Z7601 u94 94),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R Z7612 u40 40),(R u65 Z19 65)⟩,⟨Z1005,Z4686,Z1005,Z1005⟩,⟨Z1780,Z5673,Z1780,Z1780⟩,⟨Z2650,Z6810,Z2650,Z2650⟩⟩,⟨⟨(R Z192 u72 72),Z3821,(R Z7819 u40 40),(R Z192 u72 72)⟩,⟨Z1167,(R Z5014 u12 12),Z1167,Z1167⟩,⟨Z1988,Z5759,Z1988,Z1988⟩,⟨(R Z2786 u86 86),Z6997,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4200 u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1394,Z5274,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z5986,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),(R Z7294 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z752,Z4504,Z752,Z752⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5527 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R (R Z2483 u110 110) u111 111),Z6550,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨(R u127 Z3252 127),(R Z7435 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R Z7652 u94 94),(R u1 Z37 1)⟩,⟨Z1030,(R Z4929 u12 12),Z1030,Z1030⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨Z2670,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5032 u12 12),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2032,Z5780,Z2032,Z2032⟩,⟨(R u127 Z2830 127),(R (R Z7036 u64 64) u128 128),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4266,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1422,Z5299,Z1422,Z1422⟩,⟨(R u43 Z2244 43),Z6094,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7326 u16 16) u40 40),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z815 78),Z4538,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u127 Z1605 127),(R Z5545 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2515 113),Z6646,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R (R (R Z7478 u40 40) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R (R Z7681 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u22 Z1097 22),(R (R Z4967 u12 12) u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1885,Z5718,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z6924 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,(R Z4054 u12 12),Z341,Z341⟩,⟨(R u90 Z1281 90),(R Z5052 u12 12),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2089,Z5808,Z2089,Z2089⟩,⟨Z2876,(R Z7101 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z615,(R Z4382 u87 87),Z615,Z615⟩,⟨(R u90 Z1452 90),Z5358,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2299 45),(R Z6278 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u128 128),(R Z7373 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),Z4574,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5566 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6719,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7771 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1113 22),(R Z4996 u12 12),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u22 Z2749 22),Z6964,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u12 12),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1353 90),Z5253,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2176,Z5839,Z2176,Z2176⟩,⟨Z2946,(R (R Z7157 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z698 78),Z4472,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1489,Z5388,Z1489,Z1489⟩,⟨(R u45 Z2330 45),(R Z6458 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),Z7406,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z989,Z4624,Z989,Z989⟩,⟨Z1742,Z5655,Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z6766 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3536,Z7583,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7620 u40 40),(R u65 Z23 65)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z5677,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2654,(R Z6820 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R (R Z7832 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u22 Z1202 22),(R Z5018 u12 12),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z1994 u110 110),Z5765,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2794,(R Z7004 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨Z1399,Z5280,Z1399,Z1399⟩,⟨(R u107 Z2228 107),Z6022,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2992 90),(R (R Z7301 u16 16) u40 40),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z764,Z4515,Z764,Z764⟩,⟨Z1575,(R Z5532 u87 87),Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z6574 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7448,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7656 u94 94),(R u1 Z42 1)⟩,⟨Z1034,(R Z4933 u12 12),Z1034,Z1034⟩,⟨(R Z1863 u40 40),Z5702,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2674,(R (R Z6883 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z282 78),Z3863,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u8 Z1221 8),(R Z5037 u12 12),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2044 u111 111),Z5786,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2844,(R (R Z7062 u16 16) u40 40),Z2844,Z2844⟩⟩,⟨⟨Z597,Z4276,Z597,Z597⟩,⟨(R u90 Z1440 90),Z5308,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2250 43),Z6138,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4546,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1614 127),(R Z5549 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2519 113),(R Z6662 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,(R Z7492 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R (R Z7687 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u22 Z1101 22),(R (R Z4971 u12 12) u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1889,Z5722,Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z6933,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4066 u12 12) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1287 90),(R Z5223 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2098 u72 72),Z5814,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2885,(R Z7112 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z631 45),(R Z4392 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1456,Z5363,Z1456,Z1456⟩,⟨(R u45 Z2308 45),Z6334,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,(R (R Z7383 u16 16) u40 40),Z3105,Z3105⟩⟩,⟨⟨Z959,Z4582,Z959,Z959⟩,⟨Z1668,(R Z5570 u87 87),Z1668,Z1668⟩,⟨(R u113 Z2553 113),(R Z6725 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,(R (R Z7560 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3767,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u8 Z160 8)⟩,⟨(R u22 Z1117 22),(R Z5000 u12 12),(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨(R Z1965 u40 40),Z5743,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2762,(R (R Z6970 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z459,(R Z4100 u12 12),Z459,Z459⟩,⟨(R (R u90 Z1358 90) u94 94),Z5259,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2202 u110 110),Z5850,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2963,(R (R (R Z7162 u40 40) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4476,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1507,Z5404,Z1507,Z1507⟩,⟨(R u45 Z2335 45),Z6474,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),(R Z7414 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z993,Z4636,Z993,Z993⟩,⟨Z1754,Z5659,Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z6779,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,(R Z7591 u40 40),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7626 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1020,Z4716,Z1020,Z1020⟩,⟨(R u107 Z1819 107),Z5683,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,(R (R Z6828 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R (R (R Z7839 u40 40) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u8 Z1207 8),(R Z5023 u12 12),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2018 u40 40),Z5770,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2810,(R Z7016 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z542 107),Z4232,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1408,Z5286,Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z6054,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3007 43),(R Z7309 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z774 u111 111),Z4522,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1583,(R Z5536 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z6590 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R Z7457 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7663,(R u65 Z62 65)⟩,⟨Z1042,(R Z4941 u12 12),Z1042,Z1042⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨Z2678,(R Z6895 u40 40),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z302 8),Z3873,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5042 u12 12),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2076,Z5797,Z2076,Z2076⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7073 u94 94),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z604,Z4294,Z604,Z604⟩,⟨Z1444,(R Z5330 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2272 107),(R Z6198 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3076,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4557,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,(R Z5556 u87 87),Z1626,Z1626⟩,⟨(R u49 Z2523 49),Z6690,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,Z7502,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R (R Z7711 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u22 Z1105 22),(R (R Z4975 u12 12) u87 87),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 Z1905 45),Z5728,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R Z6937 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4076 u12 12),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1336 90),(R Z5230 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5825,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),Z7129,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4404 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨(R u45 Z2312 45),Z6374,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3124 45),(R Z7390 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z971,Z4600,Z971,Z971⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5577 u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z6734,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7570,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z177,Z3793,(R (R (R Z7790 u64 64) u94 94) u128 128),Z177⟩,⟨Z1152,(R Z5005 u12 12),Z1152,Z1152⟩,⟨Z1972,Z5748,Z1972,Z1972⟩,⟨Z2772,Z6975,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),(R Z4104 u12 12),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,Z5265,Z1362,Z1362⟩,⟨(R Z2206 u110 110),Z5857,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2973,(R (R Z7172 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4490,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1514 u94 94),Z5412,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3184 u64 64),Z7423,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z997,Z4656,Z997,Z997⟩,⟨Z1769,Z5664,Z1769,Z1769⟩,⟨Z2626,Z6789,Z2626,Z2626⟩,⟨Z3578,(R Z7598 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,Z7639,(R u65 Z31 65)⟩,⟨Z1026,(R Z4925 u12 12),Z1026,Z1026⟩,⟨Z1833,Z5690,Z1833,Z1833⟩,⟨Z2666,(R Z6852 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R (R Z7847 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u22 Z1212 22),(R Z5027 u12 12),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2025,Z5775,Z2025,Z2025⟩,⟨(R u127 Z2818 127),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4244,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5293,Z1412,Z1412⟩,⟨(R u107 Z2240 107),Z6074,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R Z7322 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z806 78),Z4530,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1599,(R Z5540 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R (R Z7467 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R (R Z7672 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4947 u12 12),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1880,Z5713,Z1880,Z1880⟩,⟨(R u49 Z2682 49),(R Z6917 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨(R Z1275 u26 26),(R Z5047 u12 12),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,Z5802,Z2081,Z2081⟩,⟨Z2869,(R Z7089 u40 40),Z2869,Z2869⟩⟩,⟨⟨Z611,Z4308,Z611,Z611⟩,⟨Z1448,(R Z5338 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2276 107),(R Z6246 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3093,(R (R Z7362 u16 16) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z883,Z4566,Z883,Z883⟩,⟨(R Z1647 u64 64),(R Z5561 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z125 65)⟩,⟨(R u22 Z1109 22),(R Z4992 u12 12),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1925 109),Z5733,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2737,Z6959,Z2737,Z2737⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4080 u12 12),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1343 90),Z5247,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5830,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4416 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,Z5378,Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z6426 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3141 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4610,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5582 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),Z6743,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7574,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3800,(R Z7805 u40 40),(R Z188 u72 72)⟩,⟨Z1159,(R Z5009 u12 12),Z1159,Z1159⟩,⟨Z1979,Z5755,Z1979,Z1979⟩,⟨(R Z2782 u86 86),(R (R Z6981 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4112 u12 12),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨(R u43 Z2216 43),Z5864,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2983,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z747 u16 16),Z4495,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u22 Z1521 22),(R Z5522 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6518,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7428 u40 40),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z1001,Z4676,Z1001,Z1001⟩,⟨Z1774,Z5668,Z1774,Z1774⟩,⟨Z2645,(R (R Z6805 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3586,(R Z7602 u94 94),Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36208 ok36208)
