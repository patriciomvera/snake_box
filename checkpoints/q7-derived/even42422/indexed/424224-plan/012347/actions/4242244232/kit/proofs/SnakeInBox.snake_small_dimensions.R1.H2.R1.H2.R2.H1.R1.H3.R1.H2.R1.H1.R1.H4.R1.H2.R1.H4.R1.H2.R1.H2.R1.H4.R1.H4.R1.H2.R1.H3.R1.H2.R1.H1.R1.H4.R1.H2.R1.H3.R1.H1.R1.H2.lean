import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
set_option maxRecDepth 524288 in
private def s35588 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197999) (lf 8601364067310628) (lf 3589)) (node (lf 11817509) (lf 7472850127589392) (lf 11817509) (lf 11817509)) (node (lf 5840188786643076100) (lf 14178785991720) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33481411241) (lf 8174200038640648) (lf 33481411241) (lf 33481411241))) (node (node (lf 22722974343) (lf 51147804) (lf 8386962519522364) (lf 22722974343)) (node (lf 14642600491) (lf 13764315345944) (lf 14642600491) (lf 14642600491)) (node (lf 14918915599) (lf 8950049110786102) (lf 14918915599) (lf 14918915599)) (node (lf 65922739) (lf 6274519346467852) (lf 65922739) (lf 65922739))) (node (node (lf 7258857692533894) (lf 14592999467062) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32528492194) (lf 17066889341980) (lf 32528492194) (lf 32528492194)) (node (lf 126687) (lf 17069305282632) (lf 126687) (lf 126687)) (node (lf 17557085609182) (lf 5992633124538388) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 48049799) (lf 7469551592681488) (lf 48049799) (lf 48049799)) (node (lf 16525326907) (lf 21226353694) (lf 16525326907) (lf 16525326907)) (node (lf 6381115388755739682) (lf 16246159497252) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 214325) (lf 27959271472) (lf 214325) (lf 214325)))) (node (node (node (lf 99987) (lf 221567) (lf 15965762904106) (lf 99987)) (node (lf 48057991) (lf 11565283686424) (lf 48057991) (lf 48057991)) (node (lf 8106588688450694) (lf 8949360573836332) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772907) (lf 8316449356544008) (lf 62772907) (lf 62772907))) (node (node (lf 71179) (lf 13423424854046) (lf 71179) (lf 71179)) (node (lf 14645746189) (lf 14588952221720) (lf 14645746189) (lf 14645746189)) (node (lf 10892384841) (lf 17479207796790) (lf 10892384841) (lf 10892384841)) (node (lf 65400563) (lf 6697281570497548) (lf 65400563) (lf 65400563))) (node (node (lf 21647138445) (lf 33337176122) (lf 21647138445) (lf 21647138445)) (node (lf 59965) (lf 14183076237340) (lf 59965) (lf 59965)) (node (lf 31765017) (lf 17488066179168) (lf 31765017) (lf 31765017)) (node (lf 209815) (lf 8315214016566292) (lf 209815) (lf 209815))) (node (node (lf 79387) (lf 5921851526102032) (lf 79387) (lf 79387)) (node (lf 8202770973) (lf 17475986561054) (lf 8202770973) (lf 8202770973)) (node (lf 28627557) (lf 28369779760) (lf 28627557) (lf 28627557)) (node (lf 211273) (lf 11429457447972) (lf 211273) (lf 211273)))) (node (node (node (lf 39131781) (lf 26210244624) (lf 8601227433662506) (lf 39131781)) (node (lf 14105727525) (lf 7469964983286808) (lf 14105727525) (lf 14105727525)) (node (lf 31325522569) (lf 13767000756268) (lf 31325522569) (lf 31325522569)) (node (lf 62245549) (lf 10189285632012) (lf 62245549) (lf 62245549))) (node (node (lf 10342375949) (lf 11842341328936) (lf 10342375949) (lf 10342375949)) (node (lf 16243074880676) (lf 21226339356) (lf 16243074880676) (lf 16243074880676)) (node (lf 109267) (lf 14596199980090) (lf 109267) (lf 109267)) (node (lf 33485089513) (lf 8601223407130636) (lf 33485089513) (lf 33485089513))) (node (node (lf 47000211) (lf 14595423774792) (lf 47000211) (lf 47000211)) (node (lf 25683650199) (lf 33317503004) (lf 25683650199) (lf 25683650199)) (node (lf 128733) (lf 29967278092) (lf 128733) (lf 128733)) (node (lf 211229) (lf 6909076073117716) (lf 211229) (lf 211229))) (node (node (lf 81439) (lf 8948394743058448) (lf 81439) (lf 81439)) (node (lf 17062194719) (lf 7470929203451944) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 11013942417416) (lf 64342725) (lf 64342725)) (node (lf 221525) (lf 12254091698212) (lf 221525) (lf 221525)))) (node (node (node (lf 43855495) (lf 13770107686936) (lf 16798721298480) (lf 43855495)) (node (lf 31182900360) (lf 11840171038744) (lf 31182900360) (lf 31182900360)) (node (lf 16108059722890) (lf 17065547186220) (lf 16108059722890) (lf 16108059722890)) (node (lf 66969319) (lf 15964430192652) (lf 66969319) (lf 66969319))) (node (node (lf 23123270276) (lf 13770112929836) (lf 23123270276) (lf 23123270276)) (node (lf 31988468878) (lf 23100676124) (lf 31988468878) (lf 31988468878)) (node (lf 45651) (lf 17480549963840) (lf 45651) (lf 45651)) (node (lf 65923773) (lf 6909075267811342) (lf 65923773) (lf 65923773))) (node (node (lf 28493292676) (lf 17070927179860) (lf 28493292676) (lf 28493292676)) (node (lf 31752759) (lf 7048715393062942) (lf 31752759) (lf 31752759)) (node (lf 24422989) (lf 29973626916) (lf 24422989) (lf 24422989)) (node (lf 208165) (lf 16789606033444) (lf 208165) (lf 208165))) (node (node (lf 25946308241) (lf 8949356815739920) (lf 25946308241) (lf 25946308241)) (node (lf 17070641) (lf 7050091124785192) (lf 17070641) (lf 17070641)) (node (lf 64868007) (lf 21510512648) (lf 64868007) (lf 64868007)) (node (lf 218465) (lf 8597240898675748) (lf 218465) (lf 218465))))) (node (node (node (node (lf 69253) (lf 218023) (lf 14315952300070) (lf 69253)) (node (lf 11842341913732) (lf 14587878479888) (lf 11842341913732) (lf 11842341913732)) (node (lf 15696547384002) (lf 8951421621282856) (lf 15696547384002) (lf 15696547384002)) (node (lf 33481396905) (lf 7330049980126216) (lf 33481396905) (lf 33481396905))) (node (node (lf 22722974341) (lf 51157020) (lf 8317006091683900) (lf 22722974341)) (node (lf 8199099917) (lf 17062862812184) (lf 8199099917) (lf 8199099917)) (node (lf 6020685853485732878) (lf 14592978753590) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31779413) (lf 8174475453420556) (lf 31779413) (lf 31779413))) (node (node (lf 10876100109) (lf 17066900647990) (lf 10876100109) (lf 10876100109)) (node (lf 31283) (lf 28476208156) (lf 31283) (lf 31283)) (node (lf 126615) (lf 17070915889228) (lf 126615) (lf 126615)) (node (lf 33354337) (lf 6696320571557908) (lf 33354337) (lf 33354337))) (node (node (lf 9857674860046344) (lf 10877012555792) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8471209515) (lf 17475986551838) (lf 8471209515) (lf 8471209515)) (node (lf 117443) (lf 16795915315236) (lf 117443) (lf 117443)) (node (lf 215355) (lf 12943194355762) (lf 215355) (lf 215355)))) (node (node (node (lf 5509637) (lf 25812567616) (lf 6908391831135274) (lf 5509637)) (node (lf 6587436581) (lf 13214557419544) (lf 6587436581) (lf 6587436581)) (node (lf 14112033289) (lf 14179318133804) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 8177086256685064) (lf 121453) (lf 121453))) (node (node (lf 37558923) (lf 26213905438) (lf 37558923) (lf 37558923)) (node (lf 5408123594653059084) (lf 7473263518194712) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 10892382737) (lf 14182002491450) (lf 10892382737) (lf 10892382737)) (node (lf 66973427) (lf 6909074999375884) (lf 66973427) (lf 66973427))) (node (node (lf 28093784719) (lf 26222827584) (lf 28093784719) (lf 28093784719)) (node (lf 16009749) (lf 27669338140) (lf 16009749) (lf 16009749)) (node (lf 65385161) (lf 29966229512) (lf 65385161) (lf 65385161)) (node (lf 208137) (lf 13076581081108) (lf 208137) (lf 208137))) (node (node (lf 8140299) (lf 7469963909544976) (lf 8140299) (lf 8140299)) (node (lf 50690733) (lf 14589760677918) (lf 50690733) (lf 50690733)) (node (lf 30726757) (lf 32807643184) (lf 30726757) (lf 30726757)) (node (lf 209227) (lf 8174203796737060) (lf 209227) (lf 209227)))) (node (node (node (lf 51718789) (lf 21915287568) (lf 16379155080240) (lf 51718789)) (node (lf 12866057) (lf 6063277284020248) (lf 12866057) (lf 12866057)) (node (lf 8177645701663940) (lf 8739491290320940) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 25168269071438) (lf 6906326220285964) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 4829408839209325572) (lf 22591356968) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 50157223) (lf 17475986537500) (lf 50157223) (lf 50157223)) (node (lf 109141) (lf 33317503034) (lf 109141) (lf 109141)) (node (lf 17144231350488) (lf 14315163262990) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 76309) (lf 27700010060) (lf 76309) (lf 76309)) (node (lf 33201942183) (lf 6415121812836382) (lf 33201942183) (lf 33201942183)) (node (lf 114331) (lf 15349981412364) (lf 114331) (lf 114331)) (node (lf 218397) (lf 8598063384919060) (lf 218397) (lf 218397))) (node (node (lf 10069198377856014) (lf 7048713514014736) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 50691743) (lf 12529508576296) (lf 50691743) (lf 50691743)) (node (lf 118375) (lf 6624300948789256) (lf 118375) (lf 118375)) (node (lf 217431) (lf 14315683864612) (lf 217431) (lf 217431)))) (node (node (node (lf 5509489161) (lf 26212352024) (lf 8316454993688626) (lf 5509489161)) (node (lf 10492234943190562) (lf 8737564460603416) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 10891856397) (lf 13768341877814) (lf 10891856397) (lf 10891856397)) (node (lf 62771921) (lf 5992632050796556) (lf 62771921) (lf 62771921))) (node (node (lf 21378702987) (lf 23128227884) (lf 21378702987) (lf 21378702987)) (node (lf 6588486161) (lf 14179318126620) (lf 6588486161) (lf 6588486161)) (node (lf 36375) (lf 8951012525644864) (lf 36375) (lf 36375)) (node (lf 64338621) (lf 8386818906552334) (lf 64338621) (lf 64338621))) (node (node (lf 14430743) (lf 33337176160) (lf 14430743) (lf 14430743)) (node (lf 33321) (lf 11840981587998) (lf 33321) (lf 33321)) (node (lf 49759) (lf 15346766466084) (lf 49759) (lf 49759)) (node (lf 208167) (lf 22858981418) (lf 208167) (lf 208167))) (node (node (lf 25812090000) (lf 14587878470672) (lf 25812090000) (lf 25812090000)) (node (lf 25953925280) (lf 13216713310248) (lf 25953925280) (lf 25953925280)) (node (lf 12674634408839208) (lf 5992631513925640) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 200035) (lf 8175715625236516) (lf 200035) (lf 200035))))) (node (node (node (node (lf 99973) (lf 199555) (lf 7331290957248550) (lf 99973)) (node (lf 15691169481860) (lf 7473262444452880) (lf 15691169481860) (lf 15691169481860)) (node (lf 101959) (lf 12530045447212) (lf 101959) (lf 101959)) (node (lf 29152843) (lf 6626912288924680) (lf 29152843) (lf 29152843))) (node (node (lf 27022140041) (lf 28505319452) (lf 8390123615475772) (lf 27022140041)) (node (lf 6588484109) (lf 7472301445513240) (lf 6588484109) (lf 6588484109)) (node (lf 32132931215) (lf 7473267544726582) (lf 32132931215) (lf 32132931215)) (node (lf 65399525) (lf 12938067861516) (lf 65399525) (lf 65399525))) (node (node (lf 6581131785) (lf 25812566074) (lf 6581131785) (lf 6581131785)) (node (lf 16016933) (lf 13769684058140) (lf 16016933) (lf 16016933)) (node (lf 23374409) (lf 17488066179148) (lf 23374409) (lf 23374409)) (node (lf 51572699200) (lf 8314801699702804) (lf 51572699200) (lf 51572699200))) (node (node (lf 29167530645) (lf 19342571536) (lf 29167530645) (lf 29167530645)) (node (lf 5660817894048289818) (lf 8950045889560606) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118435) (lf 14523744937002) (lf 118435) (lf 118435)) (node (lf 209815) (lf 16791485081650) (lf 209815) (lf 209815)))) (node (node (node (lf 18094597) (lf 13421542128656) (lf 6697972791801898) (lf 18094597)) (node (lf 12866087) (lf 14588952197144) (lf 12866087) (lf 12866087)) (node (lf 5912387942937561096) (lf 17477865600044) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 25028547090476) (lf 11014211902476) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 40705675) (lf 26213914654) (lf 40705675) (lf 40705675)) (node (lf 25412589197) (lf 8951419473799192) (lf 25412589197) (lf 25412589197)) (node (lf 13040392721) (lf 17480549957690) (lf 13040392721) (lf 13040392721)) (node (lf 64868023) (lf 8386818638116876) (lf 64868023) (lf 64868023))) (node (node (lf 28093784713) (lf 25812582464) (lf 28093784713) (lf 28093784713)) (node (lf 10844766128850964) (lf 34124371996) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 47691) (lf 14519710525452) (lf 47691) (lf 47691)) (node (lf 197903) (lf 16375128547348) (lf 197903) (lf 197903))) (node (node (lf 21247108234) (lf 11564214669328) (lf 21247108234) (lf 21247108234)) (node (lf 8740697631) (lf 17475986571294) (lf 8740697631) (lf 8740697631)) (node (lf 26511909) (lf 16247773780018) (lf 26511909) (lf 26511909)) (node (lf 210255) (lf 6626366291203108) (lf 210255) (lf 210255)))) (node (node (node (lf 10228231) (lf 26212317208) (lf 14318905096240) (lf 10228231)) (node (lf 22726658697) (lf 7470652178059288) (lf 22726658697) (lf 22726658697)) (node (lf 8177645701663880) (lf 23110653996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 122603) (lf 11291505739788) (lf 122603) (lf 122603))) (node (node (lf 4830535840239196676) (lf 17477338463272) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 62750379) (lf 13216704909340) (lf 62750379) (lf 62750379)) (node (lf 6128983214411523092) (lf 7261750335934528) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33355323) (lf 6625951021549582) (lf 33355323) (lf 33355323))) (node (node (lf 7612933) (lf 33337176140) (lf 7612933) (lf 7612933)) (node (lf 16929599868054) (lf 11566098436126) (lf 16929599868054) (lf 16929599868054)) (node (lf 128715) (lf 28361959444) (lf 128715) (lf 128715)) (node (lf 215327) (lf 8601361919826964) (lf 215327) (lf 215327))) (node (node (lf 25677346447) (lf 8737563386861584) (lf 25677346447) (lf 25677346447)) (node (lf 66944695) (lf 8738253802859560) (lf 66944695) (lf 66944695)) (node (lf 29150791) (lf 6624438387743752) (lf 29150791) (lf 29150791)) (node (lf 215387) (lf 16789594464292) (lf 215387) (lf 215387)))) (node (node (node (lf 4757210232804084740) (lf 17480959458328) (lf 8598067411450930) (lf 4757210232804084740)) (node (lf 45438603) (lf 7049401782529048) (lf 45438603) (lf 45438603)) (node (lf 5984586550283113540) (lf 24452822070) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62511312) (lf 6696319497816076) (lf 62511312) (lf 62511312))) (node (node (lf 38084231) (lf 17477875334188) (lf 38084231) (lf 38084231)) (node (lf 20897309151248) (lf 17477865592860) (lf 20897309151248) (lf 20897309151248)) (node (lf 114393) (lf 17068231540800) (lf 114393) (lf 114393)) (node (lf 33618507964) (lf 11703824700436) (lf 33618507964) (lf 33618507964))) (node (node (lf 40185491) (lf 17488084270200) (lf 40185491) (lf 40185491)) (node (lf 61993) (lf 6767927609027614) (lf 61993) (lf 61993)) (node (lf 114383) (lf 29973569572) (lf 114383) (lf 114383)) (node (lf 207147) (lf 13491876431914) (lf 207147) (lf 207147))) (node (node (lf 20003) (lf 7050087903559696) (lf 20003) (lf 20003)) (node (lf 35395) (lf 7261747114709032) (lf 35395) (lf 35395)) (node (lf 12674634408300584) (lf 6696318960945160) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 207209) (lf 6909215659555876) (lf 207209) (lf 207209))))) (node (node (node (node (lf 75403) (lf 211867) (lf 12254897004586) (lf 75403)) (node (lf 48059047) (lf 17061789089808) (lf 48059047) (lf 48059047)) (node (lf 60658375) (lf 7260510700989484) (lf 60658375) (lf 60658375)) (node (lf 62248651) (lf 6697968228399112) (lf 62248651) (lf 62248651))) (node (node (lf 7048438653193348) (lf 33337176092) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14642600461) (lf 7472851201331224) (lf 14642600461) (lf 14642600461)) (node (lf 8389164252632206) (lf 14592981903414) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17075377129684) (lf 15961736372236) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9575649051678728) (lf 27700010042) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 30696997) (lf 25795002396) (lf 30696997) (lf 30696997)) (node (lf 31769177) (lf 8953900622737486) (lf 31769177) (lf 31769177)) (node (lf 201607) (lf 6626089265810452) (lf 201607) (lf 201607))) (node (node (lf 14864921996436) (lf 14587878455312) (lf 14864921996436) (lf 14864921996436)) (node (lf 17070651) (lf 8950595645378590) (lf 17070651) (lf 17070651)) (node (lf 124611) (lf 28366627888) (lf 124611) (lf 124611)) (node (lf 202053) (lf 16243071440956) (lf 202053) (lf 202053)))) (node (node (node (lf 37032581) (lf 26210235408) (lf 8316453919946794) (lf 37032581)) (node (lf 27546151) (lf 5921852599843864) (lf 27546151) (lf 27546151)) (node (lf 28104298121) (lf 7472304129867820) (lf 28104298121) (lf 28104298121)) (node (lf 62248621) (lf 7328126371634188) (lf 62248621) (lf 62248621))) (node (node (lf 53302923) (lf 26213924894) (lf 53302923) (lf 53302923)) (node (lf 31859235493) (lf 11566088993820) (lf 31859235493) (lf 31859235493)) (node (lf 54894225) (lf 28476217402) (lf 54894225) (lf 54894225)) (node (lf 62069) (lf 7331837223405580) (lf 62069) (lf 62069))) (node (node (lf 14315164081288) (lf 17480559688768) (lf 14315164081288) (lf 14315164081288)) (node (lf 16543271) (lf 17482429013020) (lf 16543271) (lf 16543271)) (node (lf 63003) (lf 14521858017292) (lf 63003) (lf 63003)) (node (lf 211225) (lf 8315763772384276) (lf 211225) (lf 211225))) (node (node (lf 9998691925767188) (lf 7259544870211600) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17062723103) (lf 6767241756432424) (lf 17062723103) (lf 17062723103)) (node (lf 61196965) (lf 16247776401468) (lf 61196965) (lf 61196965)) (node (lf 211285) (lf 8174478674646052) (lf 211285) (lf 211285)))) (node (node (node (lf 39654023) (lf 13424765463576) (lf 16792815695920) (lf 39654023)) (node (lf 22726396040) (lf 6415395885439000) (lf 22726396040) (lf 22726396040)) (node (lf 5948486421909898250) (lf 8951009841290284) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 66969295) (lf 12940773193740) (lf 66969295) (lf 66969295))) (node (node (lf 19364385924) (lf 23128208428) (lf 19364385924) (lf 19364385924)) (node (lf 62738063) (lf 22573764636) (lf 62738063) (lf 62738063)) (node (lf 7755433910044820) (lf 8950600208781376) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128747) (lf 12938336296974) (lf 128747) (lf 128747))) (node (node (lf 20440228996) (lf 17070130262094) (lf 20440228996) (lf 20440228996)) (node (lf 28185) (lf 8948396622106654) (lf 28185) (lf 28185)) (node (lf 113245) (lf 15346493835284) (lf 113245) (lf 113245)) (node (lf 198949) (lf 12941315307556) (lf 198949) (lf 198949))) (node (node (lf 7824008820894862) (lf 12526292069392) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 98881) (lf 14591099696168) (lf 98881) (lf 98881)) (node (lf 61198023) (lf 10188748761096) (lf 61198023) (lf 61198023)) (node (lf 211297) (lf 7330603494040612) (lf 211297) (lf 211297)))) (node (node (node (lf 4758337233298133510) (lf 26217568284) (lf 8601228507404338) (lf 4758337233298133510)) (node (lf 88621) (lf 12527371054104) (lf 88621) (lf 88621)) (node (lf 106063) (lf 13218587115574) (lf 106063) (lf 106063)) (node (lf 64875251) (lf 8385169370662924) (lf 64875251) (lf 64875251))) (node (node (lf 41754251) (lf 13426115510326) (lf 41754251) (lf 41754251)) (node (lf 91699) (lf 24447577116) (lf 91699) (lf 91699)) (node (lf 108231) (lf 17481623705672) (lf 108231) (lf 108231)) (node (lf 33353327) (lf 13078214245396) (lf 33353327) (lf 33353327))) (node (node (lf 41758355) (lf 6062176698642448) (lf 41758355) (lf 41758355)) (node (lf 31752729) (lf 12528176360478) (lf 31752729) (lf 31752729)) (node (lf 12391577405141072) (lf 15349719267364) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 203057) (lf 23932724272) (lf 203057) (lf 203057))) (node (node (lf 85667) (lf 13213492084752) (lf 85667) (lf 85667)) (node (lf 102083) (lf 8950596987555880) (lf 102083) (lf 102083)) (node (lf 33481412265) (lf 8596275067897864) (lf 33481412265) (lf 33481412265)) (node (lf 203117) (lf 8599302482993188) (lf 203117) (lf 203117)))))) (node (node (node (node (node (lf 5637) (lf 201071) (lf 11704603792422) (lf 5637)) (node (lf 5263725831013024772) (lf 13763247902736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5840189336398889988) (lf 8739903070313512) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65393353) (lf 11700577260552) (lf 65393353) (lf 65393353))) (node (node (lf 27017941639) (lf 25812566044) (lf 8598068753628220) (lf 27017941639)) (node (lf 8199099941) (lf 20421047320) (lf 8199099941) (lf 8199099941)) (node (lf 14918913551) (lf 7472855227863094) (lf 14918913551) (lf 14918913551)) (node (lf 8813030826419378) (lf 6626363069977612) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 74257) (lf 14594749278262) (lf 74257) (lf 74257)) (node (lf 16654588003474) (lf 17479207775260) (lf 16654588003474) (lf 16654588003474)) (node (lf 114327) (lf 17481623715912) (lf 114327) (lf 114327)) (node (lf 17557085600958) (lf 11289871009812) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 6414433838244998) (lf 10464712994832) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8202774059) (lf 14589757518878) (lf 8202774059) (lf 8202774059)) (node (lf 118501) (lf 16247770109988) (lf 118501) (lf 118501)) (node (lf 214327) (lf 31180509232) (lf 214327) (lf 214327)))) (node (node (node (lf 6836920372497540) (lf 201089) (lf 16240641859626) (lf 6836920372497540)) (node (lf 60649127) (lf 11840162641944) (lf 60649127) (lf 60649127)) (node (lf 102985) (lf 13217241789484) (lf 102985) (lf 102985)) (node (lf 65918635) (lf 8386818101245960) (lf 65918635) (lf 65918635))) (node (node (lf 3938827) (lf 12528863702046) (lf 3938827) (lf 3938827)) (node (lf 5406433919755634700) (lf 20426299416) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 13040393805) (lf 8953897401511990) (lf 13040393805) (lf 13040393805)) (node (lf 66974455) (lf 8315762698642444) (lf 66974455) (lf 66974455))) (node (node (lf 28089589389) (lf 34142485562) (lf 28089589389) (lf 28089589389)) (node (lf 18965) (lf 26868748316) (lf 18965) (lf 18965)) (node (lf 56994505) (lf 14518635730952) (lf 56994505) (lf 56994505)) (node (lf 222127) (lf 8596688995374100) (lf 222127) (lf 222127))) (node (node (lf 8141339) (lf 6414432739015696) (lf 8141339) (lf 8141339)) (node (lf 17070637) (lf 7473264323501086) (lf 17070637) (lf 17070637)) (node (lf 30724709) (lf 31197024304) (lf 30724709) (lf 30724709)) (node (lf 213321) (lf 6274247689784356) (lf 213321) (lf 213321)))) (node (node (node (lf 43326085) (lf 14182422453264) (lf 12943168136240) (lf 43326085)) (node (lf 10766857) (lf 10878103600152) (lf 10766857) (lf 10766857)) (node (lf 31329723081) (lf 7261747651579948) (lf 31329723081) (lf 31329723081)) (node (lf 122479) (lf 6273007517968396) (lf 122479) (lf 122479))) (node (node (lf 10346570253) (lf 13423427475496) (lf 10346570253) (lf 10346570253)) (node (lf 16241060825228) (lf 14589757504540) (lf 16241060825228) (lf 16241060825228)) (node (lf 108227) (lf 28479367226) (lf 108227) (lf 108227)) (node (lf 17144231350488) (lf 11703823127566) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 47001235) (lf 26894712904) (lf 47001235) (lf 47001235)) (node (lf 33201942195) (lf 34124382236) (lf 33201942195) (lf 33201942195)) (node (lf 113307) (lf 14525079255052) (lf 113307) (lf 113307)) (node (lf 212253) (lf 8316450967156756) (lf 212253) (lf 212253))) (node (node (lf 10069194215795726) (lf 6415394811697168) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50691767) (lf 11842323765288) (lf 50691767) (lf 50691767)) (node (lf 64342693) (lf 5779876012365832) (lf 64342693) (lf 64342693)) (node (lf 210263) (lf 12941289087012) (lf 210263) (lf 210263)))) (node (node (node (lf 52252295) (lf 14182424550424) (lf 16799258171440) (lf 52252295)) (node (lf 31182899336) (lf 7259820821862424) (lf 31182899336) (lf 31182899336)) (node (lf 10891859525) (lf 17477865619500) (lf 10891859525) (lf 10891859525)) (node (lf 66969295) (lf 16239308101644) (lf 66969295) (lf 66969295))) (node (node (lf 73231) (lf 26217584684) (lf 73231) (lf 73231)) (node (lf 31993713806) (lf 13217241782300) (lf 31993713806) (lf 31993713806)) (node (lf 45639) (lf 7473268886903872) (lf 45639) (lf 45639)) (node (lf 65919677) (lf 7331287736023054) (lf 65919677) (lf 65919677))) (node (node (lf 28494080644) (lf 17070935568468) (lf 28494080644) (lf 28494080644)) (node (lf 14438937) (lf 11840976345118) (lf 14438937) (lf 14438937)) (node (lf 24422941) (lf 58540080) (lf 24422941) (lf 24422941)) (node (lf 197927) (lf 11704633152550) (lf 197927) (lf 197927))) (node (node (lf 25946305169) (lf 13213483693072) (lf 25946305169) (lf 25946305169)) (node (lf 33329) (lf 13216708067368) (lf 33329) (lf 33329)) (node (lf 60657319) (lf 12940772145160) (lf 60657319) (lf 60657319)) (node (lf 220075) (lf 6697971986495524) (lf 220075) (lf 220075))))) (node (node (node (node (lf 71301) (lf 202101) (lf 15965226033190) (lf 71301)) (node (lf 15691170269858) (lf 19352557584) (lf 15691170269858) (lf 15691170269858)) (node (lf 14595424355460) (lf 17065010315304) (lf 14595424355460) (lf 14595424355460)) (node (lf 8741766846058664) (lf 12937530990600) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27017941637) (lf 27669317148) (lf 8387374836385852) (lf 27017941637)) (node (lf 14645746219) (lf 17475181245464) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853485730830) (lf 24452831286) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 13096848487663700) (lf 8315212942824460) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 6581132809) (lf 17068650459190) (lf 6581132809) (lf 6581132809)) (node (lf 26149) (lf 25195548) (lf 26149) (lf 26149)) (node (lf 8670640303869078) (lf 17483234322508) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33354305) (lf 6907426805663764) (lf 33354305) (lf 33354305))) (node (node (lf 21649239701) (lf 11564209944592) (lf 21649239701) (lf 21649239701)) (node (lf 8471205403) (lf 7472302250819614) (lf 8471205403) (lf 8471205403)) (node (lf 120551) (lf 16797525927972) (lf 120551) (lf 120551)) (node (lf 217403) (lf 13080633310258) (lf 217403) (lf 217403)))) (node (node (node (lf 9703941) (lf 13420736819216) (lf 8175029235770410) (lf 9703941)) (node (lf 10767909) (lf 13764315330584) (lf 10767909) (lf 10767909)) (node (lf 14114132489) (lf 14591636567084) (lf 14114132489) (lf 14114132489)) (node (lf 25028547102796) (lf 8317823746088968) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 40704651) (lf 13216058474526) (lf 40704651) (lf 40704651)) (node (lf 25412589221) (lf 14176638508056) (lf 25412589221) (lf 25412589221)) (node (lf 13040393745) (lf 14594320924730) (lf 13040393745) (lf 13040393745)) (node (lf 64874167) (lf 7331287467587596) (lf 64874167) (lf 64874167))) (node (node (lf 21647137417) (lf 14182435036224) (lf 21647137417) (lf 21647137417)) (node (lf 30702117) (lf 28476217372) (lf 30702117) (lf 30702117)) (node (lf 56988313) (lf 14527762571272) (lf 56988313) (lf 56988313)) (node (lf 198925) (lf 13488899514388) (lf 198925) (lf 198925))) (node (node (lf 15482395) (lf 8736601314180112) (lf 15482395) (lf 15482395)) (node (lf 50428588) (lf 8740314044999710) (lf 50428588) (lf 50428588)) (node (lf 28625477) (lf 14525357653042) (lf 28625477) (lf 28625477)) (node (lf 212301) (lf 8314941286140964) (lf 212301) (lf 212301)))) (node (node (node (lf 51726981) (lf 26210254864) (lf 16791473513520) (lf 51726981)) (node (lf 27550249) (lf 6415121007530008) (lf 27550249) (lf 27550249)) (node (lf 7614145052117128) (lf 8950597524426796) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 25168269069390) (lf 8313701114325004) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 4830535838627795972) (lf 26216546344) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 44912271) (lf 11842310131740) (lf 44912271) (lf 44912271)) (node (lf 15725791765) (lf 34124382266) (lf 15725791765) (lf 15725791765)) (node (lf 33484820696) (lf 5992632319232014) (lf 33484820696) (lf 33484820696))) (node (node (lf 7614997) (lf 28496930892) (lf 7614997) (lf 7614997)) (node (lf 13081309170838) (lf 11566093717534) (lf 13081309170838) (lf 13081309170838)) (node (lf 108235) (lf 16247763818508) (lf 108235) (lf 108235)) (node (lf 220445) (lf 8599300335509524) (lf 220445) (lf 220445))) (node (node (lf 5155429569463331854) (lf 11839097296912) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 66945727) (lf 6767928951204904) (lf 66945727) (lf 66945727)) (node (lf 29151847) (lf 7327988395808776) (lf 29151847) (lf 29151847)) (node (lf 218455) (lf 15964957597732) (lf 218455) (lf 218455)))) (node (node (node (lf 9804456457) (lf 17064347627544) (lf 8386823738390578) (lf 9804456457)) (node (lf 10492233063875594) (lf 8948670694709272) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14651005453) (lf 24447579190) (lf 14651005453) (lf 14651005453)) (node (lf 62247633) (lf 11288797267980) (lf 62247633) (lf 62247633))) (node (node (lf 38084235) (lf 26217594924) (lf 38084235) (lf 38084235)) (node (lf 8737020433) (lf 14591636559900) (lf 8737020433) (lf 8737020433)) (node (lf 60951) (lf 14594324080704) (lf 60951) (lf 60951)) (node (lf 62241469) (lf 7331837491841038) (lf 62241469) (lf 62241469))) (node (node (lf 8138259) (lf 34134096992) (lf 8138259) (lf 8138259)) (node (lf 33305) (lf 8737565265909790) (lf 33305) (lf 33305)) (node (lf 48719) (lf 14522669618212) (lf 48719) (lf 48719)) (node (lf 197931) (lf 12254925841450) (lf 197931) (lf 197931))) (node (node (lf 25812086928) (lf 19352548368) (lf 25812086928) (lf 25812086928)) (node (lf 25953925280) (lf 8738940997632040) (lf 25953925280) (lf 25953925280)) (node (lf 12673603213496360) (lf 11288260397064) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 199017) (lf 8316453114640420) (lf 199017) (lf 199017))))) (node (node (node (node (lf 71303) (lf 201607) (lf 8175715893671974) (lf 71303)) (node (lf 10347921624810502) (lf 14587881629712) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 20746823) (lf 6767929488075820) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 6697281033626632) (lf 29152811) (lf 29152811))) (node (node (lf 27022144137) (lf 42778652) (lf 8600955240108094) (lf 27022144137)) (node (lf 14642600485) (lf 13214565826584) (lf 14642600485) (lf 14642600485)) (node (lf 32132404879) (lf 14180665039926) (lf 32132404879) (lf 32132404879)) (node (lf 65399509) (lf 13075507339276) (lf 65399509) (lf 65399509))) (node (node (lf 10876099081) (lf 26222821434) (lf 10876099081) (lf 10876099081)) (node (lf 16016917) (lf 25789759516) (lf 16016917) (lf 16016917)) (node (lf 31765077) (lf 8740320487450702) (lf 31765077) (lf 31765077)) (node (lf 51572686912) (lf 8385170444404756) (lf 51572686912) (lf 51572686912))) (node (node (lf 29167530633) (lf 13213483677712) (lf 29167530633) (lf 29167530633)) (node (lf 5660817756472759322) (lf 7472852006637598) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 124651) (lf 15348378657834) (lf 124651) (lf 124651)) (node (lf 222127) (lf 13081975487548) (lf 222127) (lf 222127)))) (node (node (node (lf 9710085) (lf 13422884311056) (lf 6909079025907754) (lf 9710085)) (node (lf 6587436553) (lf 20426274840) (lf 6587436553) (lf 6587436553)) (node (lf 5912387943877872648) (lf 7050091661656108) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12814616116631596) (lf 5780013988191244) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 44899979) (lf 14182426123294) (lf 44899979) (lf 44899979)) (node (lf 31859235499) (lf 17062862831640) (lf 31859235499) (lf 31859235499)) (node (lf 13040390673) (lf 14595394670650) (lf 13040390673) (lf 13040390673)) (node (lf 8953906156129462) (lf 8597924872222732) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11014615144584) (lf 26222837824) (lf 11014615144584) (lf 11014615144584)) (node (lf 93751) (lf 14596199980060) (lf 93751) (lf 93751)) (node (lf 63069) (lf 15344344246284) (lf 63069) (lf 63069)) (node (lf 206095) (lf 16787446980628) (lf 206095) (lf 206095))) (node (node (lf 8194894349) (lf 6766963657297936) (lf 8194894349) (lf 8194894349)) (node (lf 17062723131) (lf 8953894180286494) (lf 17062723131) (lf 17062723131)) (node (lf 62247653) (lf 16795918985266) (lf 62247653) (lf 62247653)) (node (lf 213327) (lf 6696735035905060) (lf 213327) (lf 213327)))) (node (node (node (lf 10231303) (lf 13421544225816) (lf 15968178829360) (lf 10231303)) (node (lf 31317118629) (lf 11565298372632) (lf 31317118629) (lf 31317118629)) (node (lf 8177645701662856) (lf 17065547175980) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66969319) (lf 11703822603276) (lf 66969319) (lf 66969319))) (node (node (lf 23257750155) (lf 17480963652648) (lf 23257750155) (lf 23257750155)) (node (lf 62740111) (lf 13766462820380) (lf 62740111) (lf 62740111)) (node (lf 32940337813) (lf 7472856570040384) (lf 32940337813) (lf 32940337813)) (node (lf 32302651) (lf 6626088460504078) (lf 32302651) (lf 32302651))) (node (node (lf 22297109) (lf 34142485580) (lf 22297109) (lf 22297109)) (node (lf 16930540702870) (lf 7470652983365662) (lf 16930540702870) (lf 16930540702870)) (node (lf 104091) (lf 11289880184852) (lf 104091) (lf 104091)) (node (lf 217375) (lf 11704364717092) (lf 217375) (lf 217375))) (node (node (lf 7821947101064334) (lf 8948669620967440) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 34275683999) (lf 8949360036965416) (lf 34275683999) (lf 34275683999)) (node (lf 29150759) (lf 7328125834763272) (lf 29150759) (lf 29150759)) (node (lf 218459) (lf 6626916047021092) (lf 218459) (lf 218459)))) (node (node (node (lf 4758336132710927364) (lf 26213891100) (lf 8599304362041394) (lf 4758336132710927364)) (node (lf 61692587) (lf 12527365811224) (lf 61692587) (lf 61692587)) (node (lf 5984022775292528652) (lf 17066889344054) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62509264) (lf 7329638200133644) (lf 62509264) (lf 62509264))) (node (node (lf 41755279) (lf 17480964701228) (lf 41755279) (lf 41755279)) (node (lf 20899323729936) (lf 24442858524) (lf 20899323729936) (lf 20899323729936)) (node (lf 111303) (lf 17480549974080) (lf 111303) (lf 111303)) (node (lf 33616410812) (lf 21513658388) (lf 33616410812) (lf 33616410812))) (node (node (lf 41759383) (lf 10464695169040) (lf 41759383) (lf 41759383)) (node (lf 61977) (lf 7049402587835422) (lf 61977) (lf 61977)) (node (lf 130783) (lf 14523743364132) (lf 130783) (lf 130783)) (node (lf 216365) (lf 15965777612842) (lf 216365) (lf 216365))) (node (node (lf 22051) (lf 13213486841872) (lf 22051) (lf 22051)) (node (lf 36419) (lf 7472853348814888) (lf 36419) (lf 36419)) (node (lf 65393383) (lf 7329637663262728) (lf 65393383) (lf 65393383)) (node (lf 209257) (lf 8316590553594916) (lf 209257) (lf 209257))))) (node (node (node (node (lf 83595) (lf 213375) (lf 12942094393386) (lf 83595)) (node (lf 44387975) (lf 17474107523088) (lf 44387975) (lf 44387975)) (node (lf 60661447) (lf 7471616935095340) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 6909074462504968) (lf 62248619) (lf 62248619))) (node (node (lf 7048439726935172) (lf 34134096924) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199096845) (lf 13764321644568) (lf 8199096845) (lf 8199096845)) (node (lf 8389164252630158) (lf 8740317266225206) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 126583) (lf 16236615327756) (lf 126583) (lf 126583))) (node (node (lf 9575653213215756) (lf 28505319482) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 30696981) (lf 17068231524380) (lf 30696981) (lf 30696981)) (node (lf 25473561) (lf 17070915895380) (lf 25473561) (lf 25473561)) (node (lf 203659) (lf 11702187873300) (lf 203659) (lf 203659))) (node (node (lf 14863981684872) (lf 19352533008) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740173341) (lf 14589757528094) (lf 8740173341) (lf 8740173341)) (node (lf 100003) (lf 29977240624) (lf 100003) (lf 100003)) (node (lf 206149) (lf 14319999819844) (lf 206149) (lf 206149)))) (node (node (node (lf 39129733) (lf 13216054804496) (lf 8597928898754602) (lf 39129733)) (node (lf 14103629321) (lf 6062590089247768) (lf 14103629321) (lf 14103629321)) (node (lf 31325523593) (lf 13217250181164) (lf 31325523593) (lf 31325523593)) (node (lf 121573) (lf 11015017211916) (lf 121573) (lf 121573))) (node (node (lf 72205) (lf 17068644167710) (lf 72205) (lf 72205)) (node (lf 31855037069) (lf 11840967949340) (lf 31855037069) (lf 31855037069)) (node (lf 54891153) (lf 25204794) (lf 54891153) (lf 54891153)) (node (lf 31779433) (lf 8317824282959884) (lf 31779433) (lf 31779433))) (node (node (lf 14315164080264) (lf 17480969944128) (lf 14315164080264) (lf 14315164080264)) (node (lf 8470160935) (lf 28479367196) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 15346491738124) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 213273) (lf 8386132517086228) (lf 213273) (lf 213273))) (node (node (lf 9998691925767180) (lf 7470651104317456) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8471211551) (lf 7048716735240232) (lf 8471211551) (lf 8471211551)) (node (lf 64346853) (lf 16247776925758) (lf 64346853) (lf 64346853)) (node (lf 212309) (lf 8315216164049956) (lf 212309) (lf 212309)))) (node (node (node (lf 43848327) (lf 26212332568) (lf 16243326221360) (lf 43848327)) (node (lf 31182900388) (lf 11840166320152) (lf 31182900388) (lf 31182900388)) (node (lf 61710027) (lf 14591639726124) (lf 61710027) (lf 61710027)) (node (lf 130799) (lf 13078212148236) (lf 130799) (lf 130799))) (node (node (lf 11839114384516) (lf 13217267744812) (lf 11839114384516) (lf 11839114384516)) (node (lf 62750351) (lf 17065010286620) (lf 62750351) (lf 62750351)) (node (lf 8600134121530516) (lf 14594320930880) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975475) (lf 14312731074574) (lf 66975475) (lf 66975475))) (node (node (lf 14588969297028) (lf 17482447125582) (lf 14588969297028) (lf 14588969297028)) (node (lf 62007) (lf 6415396690745374) (lf 62007) (lf 62007)) (node (lf 25475669) (lf 14522665423892) (lf 25475669) (lf 25475669)) (node (lf 199973) (lf 13078754262052) (lf 199973) (lf 199973))) (node (node (lf 7824008685366414) (lf 7471613176998928) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17071677) (lf 22573773864) (lf 17071677) (lf 17071677)) (node (lf 61197991) (lf 7328538151626760) (lf 61197991) (lf 61197991)) (node (lf 213345) (lf 8175028430464036) (lf 213345) (lf 213345)))) (node (node (node (lf 4758337233298133508) (lf 24470383644) (lf 8601365946358834) (lf 4758337233298133508)) (node (lf 6588487205) (lf 8738251655375896) (lf 6588487205) (lf 6588487205)) (node (lf 14919441995) (lf 7472305472045110) (lf 14919441995) (lf 14919441995)) (node (lf 64349875) (lf 8596275604768780) (lf 64349875) (lf 64349875))) (node (node (lf 54337163) (lf 13770115551286) (lf 54337163) (lf 54337163)) (node (lf 15494707) (lf 14180660309020) (lf 15494707) (lf 15494707)) (node (lf 126675) (lf 8739907365280840) (lf 126675) (lf 126675)) (node (lf 33349183) (lf 15964432289812) (lf 33349183) (lf 33349183))) (node (node (lf 48049811) (lf 6414020422152208) (lf 48049811) (lf 48049811)) (node (lf 31740441) (lf 8738252460682270) (lf 31740441) (lf 31740441)) (node (lf 52837) (lf 14525353983012) (lf 52837) (lf 52837)) (node (lf 204081) (lf 25274906672) (lf 204081) (lf 204081))) (node (node (lf 87715) (lf 8738937776406544) (lf 87715) (lf 87715)) (node (lf 104131) (lf 22573783080) (lf 104131) (lf 104131)) (node (lf 65393381) (lf 11425699351560) (lf 65393381) (lf 65393381)) (node (lf 204141) (lf 8600951750447140) (lf 204141) (lf 204141)))))) (node (node (node (node (node (lf 5639) (lf 205711) (lf 6626366559638566) (lf 5639)) (node (lf 23264053893) (lf 8739487532224528) (lf 23264053893) (lf 23264053893)) (node (lf 5840189336935760900) (lf 14591102855208) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65393321) (lf 6274518809596936) (lf 65393321) (lf 65393321))) (node (node (lf 20573393541) (lf 26222821404) (lf 7331843665856572) (lf 20573393541)) (node (lf 6051088909) (lf 14588952212504) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485732934) (lf 13768348176438) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 125557) (lf 6696731814679564) (lf 125557) (lf 125557))) (node (node (lf 2285640201) (lf 24470405174) (lf 2285640201) (lf 2285640201)) (node (lf 32527697042) (lf 25786610716) (lf 32527697042) (lf 32527697042)) (node (lf 126663) (lf 8953899817431112) (lf 126663) (lf 126663)) (node (lf 17557083503806) (lf 6274108103346196) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 78361) (lf 8736188997316624) (lf 78361) (lf 78361)) (node (lf 8202774043) (lf 21231596574) (lf 8202774043) (lf 8202774043)) (node (lf 120549) (lf 16383598451748) (lf 120549) (lf 120549)) (node (lf 210235) (lf 31717382192) (lf 210235) (lf 210235)))) (node (node (node (lf 68101) (lf 205185) (lf 16790399770666) (lf 68101)) (node (lf 8104935117636742) (lf 12527360030744) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14114132549) (lf 13766999700524) (lf 14114132549) (lf 14114132549)) (node (lf 61707947) (lf 7331424369671176) (lf 61707947) (lf 61707947))) (node (node (lf 11278859) (lf 13424767036446) (lf 11278859) (lf 11278859)) (node (lf 5408123594653062180) (lf 17062862821400) (lf 5408123594653062180) (lf 5408123594653062180)) (node (lf 10892384785) (lf 13769684058170) (lf 10892384785) (lf 10892384785)) (node (lf 65400551) (lf 8597237677450252) (lf 65400551) (lf 65400551))) (node (node (lf 21647138441) (lf 13770118172736) (lf 21647138441) (lf 21647138441)) (node (lf 59941) (lf 17069305270300) (lf 59941) (lf 59941)) (node (lf 65385173) (lf 15343269451784) (lf 65385173) (lf 65385173)) (node (lf 201993) (lf 12251944214548) (lf 201993) (lf 201993))) (node (node (lf 15481371) (lf 10877019896848) (lf 15481371) (lf 15481371)) (node (lf 17070621) (lf 14177443814430) (lf 17070621) (lf 17070621)) (node (lf 27576901) (lf 31733897264) (lf 27576901) (lf 27576901)) (node (lf 214345) (lf 6626091413294116) (lf 214345) (lf 214345)))) (node (node (node (lf 51714693) (lf 14590444349456) (lf 13080607614000) (lf 51714693)) (node (lf 27546149) (lf 8736602387921944) (lf 27546149) (lf 27546149)) (node (lf 31327621769) (lf 7472853885685804) (lf 31327621769) (lf 31327621769)) (node (lf 25168269071462) (lf 6624851241478156) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 10346568197) (lf 13424769657896) (lf 10346568197) (lf 10346568197)) (node (lf 16243074880652) (lf 21231582236) (lf 16243074880652) (lf 16243074880652)) (node (lf 124627) (lf 17070915889210) (lf 124627) (lf 124627)) (node (lf 33484826856) (lf 21512085518) (lf 33484826856) (lf 33484826856))) (node (node (lf 47003283) (lf 17069324955720) (lf 47003283) (lf 47003283)) (node (lf 24608853655) (lf 17488066179100) (lf 24608853655) (lf 24608853655)) (node (lf 114379) (lf 15349712975884) (lf 114379) (lf 114379)) (node (lf 215325) (lf 8597925945964564) (lf 215325) (lf 215325))) (node (node (lf 10069198377858070) (lf 11839092578320) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25954184863) (lf 8737566608087080) (lf 25954184863) (lf 25954184863)) (node (lf 60132005) (lf 5990982246471688) (lf 60132005) (lf 60132005)) (node (lf 213335) (lf 13078728564772) (lf 213335) (lf 213335)))) (node (node (node (lf 6977933276680327) (lf 14590446446616) (lf 6697973865543730) (lf 6977933276680327)) (node (lf 87595) (lf 7470927055968280) (lf 87595) (lf 87595)) (node (lf 10354461197) (lf 8953896059334700) (lf 10354461197) (lf 10354461197)) (node (lf 62773993) (lf 16376747056140) (lf 62773993) (lf 62773993))) (node (node (lf 10611335695) (lf 14591657289772) (lf 10611335695) (lf 10611335695)) (node (lf 31993711758) (lf 13766999693340) (lf 31993711758) (lf 31993711758)) (node (lf 45591) (lf 14182007217216) (lf 45591) (lf 45591)) (node (lf 64346845) (lf 8175712672446478) (lf 64346845) (lf 64346845))) (node (node (lf 77335) (lf 17483252431956) (lf 77335) (lf 77335)) (node (lf 31747625) (lf 7259821627168798) (lf 31747625) (lf 31747625)) (node (lf 24418845) (lf 29977296946) (lf 24418845) (lf 24418845)) (node (lf 200999) (lf 22322110502) (lf 200999) (lf 200999))) (node (node (lf 21650550928) (lf 13763241604112) (lf 21650550928) (lf 21650550928)) (node (lf 25954187937) (lf 7261197358891048) (lf 25954187937) (lf 25954187937)) (node (lf 119401) (lf 15964429144072) (lf 119401) (lf 119401)) (node (lf 221537) (lf 6909078220601380) (lf 221537) (lf 221537))))) (node (node (node (node (lf 75397) (lf 203659) (lf 6697972254930982) (lf 75397)) (node (lf 8033879178167428) (lf 17061789079568) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 15694935983236) (lf 17477328748584) (lf 15694935983236) (lf 15694935983236)) (node (lf 29153899) (lf 14311925768200) (lf 29153899) (lf 29153899))) (node (node (lf 22722978441) (lf 27700010012) (lf 8317830725410876) (lf 22722978441)) (node (lf 14641550861) (lf 7050088977301528) (lf 14641550861) (lf 14641550861)) (node (lf 28105873039) (lf 17066889353270) (lf 28105873039) (lf 28105873039)) (node (lf 65399539) (lf 8596687921632268) (lf 65399539) (lf 65399539))) (node (node (lf 10876100105) (lf 17479217511478) (lf 10876100105) (lf 10876100105)) (node (lf 26133) (lf 33317483548) (lf 26133) (lf 26133)) (node (lf 111193) (lf 33317503052) (lf 111193) (lf 111193)) (node (lf 33342017) (lf 7329639273875476) (lf 33342017) (lf 33342017))) (node (node (lf 21649239689) (lf 11839088900112) (lf 21649239689) (lf 21649239689)) (node (lf 16525325867) (lf 13215371132958) (lf 16525325867) (lf 16525325867)) (node (lf 124647) (lf 29974093862) (lf 124647) (lf 124647)) (node (lf 219451) (lf 13492950173746) (lf 219451) (lf 219451)))) (node (node (node (lf 18092549) (lf 21915252752) (lf 8315766725174314) (lf 18092549)) (node (lf 5513169417) (lf 20421031960) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877872708) (lf 23110644780) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 25028547102764) (lf 8388192490790920) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 44898955) (lf 13426109218846) (lf 44898955) (lf 44898955)) (node (lf 23264578189) (lf 14588955371544) (lf 23264578189) (lf 23264578189)) (node (lf 13040392777) (lf 25795002426) (lf 13040392777) (lf 13040392777)) (node (lf 66973415) (lf 8175712404011020) (lf 66973415) (lf 66973415))) (node (node (lf 28089588361) (lf 14594341644352) (lf 28089588361) (lf 28089588361)) (node (lf 30702101) (lf 25204764) (lf 30702101) (lf 30702101)) (node (lf 65385113) (lf 15352396292104) (lf 65385113) (lf 65385113)) (node (lf 199949) (lf 15962810114068) (lf 199949) (lf 199949))) (node (node (lf 41760403) (lf 8947707548285968) (lf 41760403) (lf 41760403)) (node (lf 97855) (lf 8951420279105566) (lf 97855) (lf 97855)) (node (lf 28625445) (lf 15349991373874) (lf 28625445) (lf 28625445)) (node (lf 215373) (lf 11704335356964) (lf 215373) (lf 215373)))) (node (node (node (lf 69127) (lf 17068640497680) (lf 13081949796400) (lf 69127)) (node (lf 14105727497) (lf 11565288411160) (lf 14105727497) (lf 14105727497)) (node (lf 8177095005538440) (lf 14179318143020) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 66969323) (lf 8384069859026956) (lf 66969323) (lf 66969323))) (node (node (lf 4830535840239196682) (lf 17065021599784) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 62740135) (lf 12529507520540) (lf 62740135) (lf 62740135)) (node (lf 6128983214411523140) (lf 17488066179130) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484296408) (lf 11289065703438) (lf 33484296408) (lf 33484296408))) (node (node (lf 11416121877) (lf 28505319500) (lf 11416121877) (lf 11416121877)) (node (lf 16930540709030) (lf 6766965536346142) (lf 16930540709030) (lf 16930540709030)) (node (lf 128723) (lf 16795909023756) (lf 128723) (lf 128723)) (node (lf 210207) (lf 8600949602963476) (lf 210207) (lf 210207))) (node (node (lf 25677872791) (lf 7470925982226448) (lf 25677872791) (lf 25677872791)) (node (lf 34276212383) (lf 7049403930012712) (lf 34276212383) (lf 34276212383)) (node (lf 27577927) (lf 8313150821636104) (lf 27577927) (lf 27577927)) (node (lf 210267) (lf 16239836553252) (lf 210267) (lf 210267)))) (node (node (node (lf 9808650761) (lf 17068642594840) (lf 8597929972496434) (lf 9808650761)) (node (lf 5372024290913567754) (lf 12527361092632) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 12502469133) (lf 14180660311094) (lf 12502469133) (lf 12502469133)) (node (lf 32005804240) (lf 6274107029604364) (lf 32005804240) (lf 32005804240))) (node (node (lf 27821153931) (lf 17065558470700) (lf 27821153931) (lf 27821153931)) (node (lf 10700453749739536) (lf 23110637596) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 6165082517612825622) (lf 8740318608402496) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33618516188) (lf 11291507836948) (lf 33618516188) (lf 33618516188))) (node (node (lf 8138247) (lf 34142485600) (lf 8138247) (lf 8138247)) (node (lf 62017) (lf 8948671500015646) (lf 62017) (lf 62017)) (node (lf 65119) (lf 15347303339044) (lf 65119) (lf 65119)) (node (lf 199979) (lf 12942120613930) (lf 199979) (lf 199979))) (node (node (lf 83491) (lf 17061789070352) (lf 83491) (lf 83491)) (node (lf 50691232) (lf 8950047231737896) (lf 50691232) (lf 50691232)) (node (lf 6489412817325690920) (lf 6274106492733448) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 201065) (lf 8386821859342372) (lf 201065) (lf 201065))))) (node (node (node (node (lf 75399) (lf 213919) (lf 8316453383075878) (lf 75399)) (node (lf 10351222039006754) (lf 8740312165951504) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 5876288089845695494) (lf 7049404466883628) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62773995) (lf 7330599735944200) (lf 62773995) (lf 62773995))) (node (node (lf 5921439234722948) (lf 51167260) (lf 8601230118017086) (lf 5921439234722948)) (node (lf 8200149517) (lf 8738938850148376) (lf 8200149517) (lf 8200149517)) (node (lf 8389164252632262) (lf 8739904949361718) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33484557013) (lf 13487825772556) (lf 33484557013) (lf 33484557013))) (node (node (lf 10884489741) (lf 26894700602) (lf 10884489741) (lf 10884489741)) (node (lf 30702131) (lf 14182002491420) (lf 30702131) (lf 30702131)) (node (lf 23374361) (lf 17070110589006) (lf 23374361) (lf 23374361)) (node (lf 51571114048) (lf 8596276678510612) (lf 51571114048) (lf 51571114048))) (node (node (lf 11015690987656) (lf 13763241588752) (lf 11015690987656) (lf 11015690987656)) (node (lf 5660817893911712794) (lf 13765126950942) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 120515) (lf 15349720840234) (lf 120515) (lf 120515)) (node (lf 198981) (lf 14318926078012) (lf 198981) (lf 198981)))) (node (node (node (lf 18098693) (lf 13424763366416) (lf 7331291494119466) (lf 18098693)) (node (lf 14105727527) (lf 17062862796824) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877871624) (lf 13217244938284) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 25028545517612) (lf 9776968768524) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 53288587) (lf 14590448019486) (lf 53288587) (lf 53288587)) (node (lf 31855040141) (lf 17475181264920) (lf 31855040141) (lf 31855040141)) (node (lf 54894281) (lf 17069305270330) (lf 54894281) (lf 54894281)) (node (lf 127609) (lf 8316587332369420) (lf 127609) (lf 127609))) (node (node (lf 14313150027912) (lf 17068242825280) (lf 14313150027912) (lf 14313150027912)) (node (lf 14444071) (lf 27674057756) (lf 14444071) (lf 14444071)) (node (lf 47643) (lf 21511579148) (lf 47643) (lf 47643)) (node (lf 211217) (lf 6626913899537428) (lf 211217) (lf 211217))) (node (node (lf 9996488740972556) (lf 7048438636105744) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8740695583) (lf 6415398032922664) (lf 8740695583) (lf 8740695583)) (node (lf 64344805) (lf 16797529598002) (lf 64344805) (lf 64344805)) (node (lf 216399) (lf 6907841270010916) (lf 216399) (lf 216399)))) (node (node (node (lf 18619911) (lf 11841667356696) (lf 16243057784880) (lf 18619911)) (node (lf 31317118601) (lf 8737289582694424) (lf 31317118601) (lf 31317118601)) (node (lf 104011) (lf 17477865609260) (lf 104011) (lf 104011)) (node (lf 62770895) (lf 21511561228) (lf 62770895) (lf 62770895))) (node (node (lf 23257750149) (lf 12530072972332) (lf 23257750149) (lf 23257750149)) (node (lf 50155151) (lf 22568521756) (lf 50155151) (lf 50155151)) (node (lf 32939281045) (lf 13769690353728) (lf 32939281045) (lf 32939281045)) (node (lf 130811) (lf 6696457205206030) (lf 130811) (lf 130811))) (node (node (lf 28628560531) (lf 14596229081166) (lf 28628560531) (lf 28628560531)) (node (lf 33335) (lf 11566103679006) (lf 33335) (lf 33335)) (node (lf 128667) (lf 14521860114452) (lf 128667) (lf 128667)) (node (lf 218399) (lf 22053675044) (lf 218399) (lf 218399))) (node (node (lf 7824008820896918) (lf 12526287350800) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 66944671) (lf 13216704918568) (lf 66944671) (lf 66944671)) (node (lf 62771943) (lf 11015016163336) (lf 62771943) (lf 62771943)) (node (lf 221531) (lf 6697284791723044) (lf 221531) (lf 221531)))) (node (node (node (lf 4758337232222555140) (lf 26216517660) (lf 8600953629495346) (lf 4758337232222555140)) (node (lf 61691531) (lf 7260508016634904) (lf 61691531) (lf 61691531)) (node (lf 5984586550283113484) (lf 17479207777334) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61984976) (lf 8174063136557068) (lf 61984976) (lf 61984976))) (node (node (lf 27824824975) (lf 26220196918) (lf 27824824975) (lf 27824824975)) (node (lf 20899323727888) (lf 13218583964700) (lf 20899323727888) (lf 20899323727888)) (node (lf 126681) (lf 8953898743689280) (lf 126681) (lf 126681)) (node (lf 32811104444) (lf 12253580518420) (lf 32811104444) (lf 32811104444))) (node (node (lf 40185479) (lf 5569595485728784) (lf 40185479) (lf 40185479)) (node (lf 17060377) (lf 12528171117598) (lf 17060377) (lf 17060377)) (node (lf 114335) (lf 15348377084964) (lf 114335) (lf 114335)) (node (lf 198961) (lf 16240655521834) (lf 198961) (lf 198961))) (node (node (lf 26147) (lf 7261194137665552) (lf 26147) (lf 26147)) (node (lf 38467) (lf 13766469128232) (lf 38467) (lf 38467)) (node (lf 61198025) (lf 8174062599686152) (lf 61198025) (lf 61198025)) (node (lf 199021) (lf 8598065532402724) (lf 199021) (lf 199021))))) (node (node (node (node (lf 99979) (lf 217471) (lf 13079533871146) (lf 99979)) (node (lf 60641959) (lf 8953892301238288) (lf 60641959) (lf 60641959)) (node (lf 54365831) (lf 12530055408684) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 7331286930716680) (lf 65920747) (lf 65920747))) (node (node (lf 7048439728771718) (lf 34142485532) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746213) (lf 8739488605966360) (lf 14645746213) (lf 14645746213)) (node (lf 8389164117101710) (lf 8951423500331062) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33354359) (lf 16786373238796) (lf 33354359) (lf 33354359))) (node (node (lf 9575653213215752) (lf 51167290) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 31269) (lf 17480549957660) (lf 31269) (lf 31269)) (node (lf 31765065) (lf 17483234328660) (lf 31765065) (lf 31765065)) (node (lf 207763) (lf 6274520420209684) (lf 207763) (lf 207763))) (node (node (lf 14864921996424) (lf 17061789054992) (lf 14864921996424) (lf 14864921996424)) (node (lf 16021037) (lf 21231605790) (lf 16021037) (lf 16021037)) (node (lf 8530729332999330) (lf 28369254448) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 209221) (lf 16798732839016) (lf 209221) (lf 209221)))) (node (node (node (lf 43324037) (lf 13426105548816) (lf 8598066337709098) (lf 43324037)) (node (lf 12866085) (lf 6414433812757528) (lf 12866085) (lf 12866085)) (node (lf 31327621829) (lf 8738941534502956) (lf 31327621829) (lf 31327621829)) (node (lf 62245549) (lf 5780426305054732) (lf 62245549) (lf 62245549))) (node (node (lf 6047406603) (lf 17476666063902) (lf 6047406603) (lf 6047406603)) (node (lf 31859235469) (lf 12528165338140) (lf 31859235469) (lf 31859235469)) (node (lf 28105609360) (lf 33317492794) (lf 28105609360) (lf 28105609360)) (node (lf 62057) (lf 8599299261767692) (lf 62057) (lf 62057))) (node (node (lf 39660179) (lf 26894702664) (lf 39660179) (lf 39660179)) (node (lf 5588619561848556566) (lf 17070915889180) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114397) (lf 15347297047564) (lf 114397) (lf 114397)) (node (lf 214297) (lf 8597238751192084) (lf 214297) (lf 214297))) (node (node (lf 5119330265992800268) (lf 11564224630800) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062196791) (lf 11842318522408) (lf 17062196791) (lf 17062196791)) (node (lf 62245573) (lf 16797532743742) (lf 62245573) (lf 62245573)) (node (lf 214357) (lf 8385584908751908) (lf 214357) (lf 214357)))) (node (node (node (lf 52236935) (lf 13216056901656) (lf 16793084132400) (lf 52236935)) (node (lf 15965644998792) (lf 6767239608948760) (lf 15965644998792) (lf 15965644998792)) (node (lf 54367883) (lf 8740315924047916) (lf 54367883) (lf 54367883)) (node (lf 122575) (lf 13490529011724) (lf 122575) (lf 122575))) (node (node (lf 23123270282) (lf 13426112888876) (lf 23123270282) (lf 23123270282)) (node (lf 25546017934) (lf 17477328719900) (lf 25546017934) (lf 25546017934)) (node (lf 8599858840176788) (lf 25795008576) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975467) (lf 8597237945885710) (lf 66975467) (lf 66975467))) (node (node (lf 28494080658) (lf 28496937044) (lf 28494080658) (lf 28494080658)) (node (lf 17067561) (lf 11840971626526) (lf 17067561) (lf 17067561)) (node (lf 25475661) (lf 29969375252) (lf 25475661) (lf 25475661)) (node (lf 202021) (lf 15964972306468) (lf 202021) (lf 202021))) (node (node (lf 21650813585) (lf 12526297312272) (lf 21650813585) (lf 21650813585)) (node (lf 17071665) (lf 17065010295848) (lf 17071665) (lf 17071665)) (node (lf 62770887) (lf 11291504691208) (lf 62770887) (lf 62770887)) (node (lf 215393) (lf 8315765919867940) (lf 215393) (lf 215393)))) (node (node (node (lf 20573393543) (lf 26220194844) (lf 6909218880781372) (lf 20573393543)) (node (lf 8200149547) (lf 8949357889481752) (lf 8200149547) (lf 8200149547)) (node (lf 14919441935) (lf 13218592358454) (lf 14919441935) (lf 14919441935)) (node (lf 65924851) (lf 6626088192068620) (lf 65924851) (lf 65924851))) (node (node (lf 41754247) (lf 26220206134) (lf 41754247) (lf 41754247)) (node (lf 32662972051) (lf 14592978742300) (lf 32662972051) (lf 32662972051)) (node (lf 108183) (lf 8740319682144328) (lf 108183) (lf 108183)) (node (lf 6885977045520137278) (lf 16239310198804) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 41758343) (lf 10464703033360) (lf 41758343) (lf 41758343)) (node (lf 8471737907) (lf 8949358694788126) (lf 8471737907) (lf 8471737907)) (node (lf 54885) (lf 15349987703844) (lf 54885) (lf 54885)) (node (lf 207153) (lf 25543343152) (lf 207153) (lf 207153))) (node (node (lf 91811) (lf 8950044010512400) (lf 91811) (lf 91811)) (node (lf 100933) (lf 17065010305064) (lf 100933) (lf 100933)) (node (lf 61197001) (lf 6626087655197704) (lf 61197001) (lf 61197001)) (node (lf 207213) (lf 8390120394250276) (lf 207213) (lf 207213)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 209263) (lf 12941557522470) (lf 4650039322884967428)) (node (lf 30781297317) (lf 8950593766330384) (lf 30781297317) (lf 30781297317)) (node (lf 30791799493) (lf 8740315387177000) (lf 30791799493) (lf 30791799493)) (node (lf 61182633) (lf 6626362533106696) (lf 61182633) (lf 61182633))) (node (node (lf 22720877189) (lf 26894700572) (lf 8176268602279996) (lf 22720877189)) (node (lf 14641550885) (lf 20426290200) (lf 14641550885) (lf 14641550885)) (node (lf 6020121941324106766) (lf 8950598866604086) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 30729813) (lf 6907838048785420) (lf 30729813) (lf 30729813))) (node (node (lf 6581132813) (lf 26220216374) (lf 6581132813) (lf 6581132813)) (node (lf 16654588003474) (lf 19952668) (lf 16654588003474) (lf 16654588003474)) (node (lf 102039) (lf 28479367244) (lf 102039) (lf 102039)) (node (lf 17556546632894) (lf 6625951826855956) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 6564361) (lf 8947295231422480) (lf 6564361) (lf 6564361)) (node (lf 16524801587) (lf 17063668118558) (lf 16524801587) (lf 16524801587)) (node (lf 124645) (lf 16385209064484) (lf 124645) (lf 124645)) (node (lf 212283) (lf 32791128112) (lf 212283) (lf 212283)))) (node (node (node (lf 3412485) (lf 209281) (lf 6697285597029418) (lf 3412485)) (node (lf 86569) (lf 20416313368) (lf 86569) (lf 86569)) (node (lf 10890807817) (lf 23105401900) (lf 10890807817) (lf 10890807817)) (node (lf 8812479994762410) (lf 7331836686534664) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11279883) (lf 21918938142) (lf 11279883) (lf 11279883)) (node (lf 5408123594249619468) (lf 17475181254680) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 13040393801) (lf 25789759546) (lf 13040393801) (lf 13040393801)) (node (lf 65400503) (lf 6697968765270028) (lf 65400503) (lf 65400503))) (node (node (lf 28089589385) (lf 25812572224) (lf 28089589385) (lf 28089589385)) (node (lf 59925) (lf 17481623703580) (lf 59925) (lf 59925)) (node (lf 56994457) (lf 15346490689544) (lf 56994457) (lf 56994457)) (node (lf 206089) (lf 12939141603348) (lf 206089) (lf 206089))) (node (node (lf 8140307) (lf 6766276462525456) (lf 8140307) (lf 8140307)) (node (lf 16013853) (lf 8739901728136222) (lf 16013853) (lf 16013853)) (node (lf 27576869) (lf 32804497456) (lf 27576869) (lf 27576869)) (node (lf 216393) (lf 7329778860313636) (lf 216393) (lf 216393)))) (node (node (node (lf 43330181) (lf 14594739316752) (lf 16241715602480) (lf 43330181)) (node (lf 14103628297) (lf 8947708622027800) (lf 14103628297) (lf 14103628297)) (node (lf 31329718921) (lf 13767005999148) (lf 31329718921) (lf 31329718921)) (node (lf 25166254492750) (lf 6695219986180108) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 10346576397) (lf 13426111840296) (lf 10346576397) (lf 10346576397)) (node (lf 16243074877580) (lf 17063668104220) (lf 16243074877580) (lf 16243074877580)) (node (lf 108179) (lf 17483234322490) (lf 108179) (lf 108179)) (node (lf 33484826840) (lf 12940773718030) (lf 33484826840) (lf 33484826840))) (node (node (lf 7400970914441363) (lf 17481641819208) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25683644055) (lf 6063278089326622) (lf 25683644055) (lf 25683644055)) (node (lf 128735) (lf 14525347691532) (lf 128735) (lf 128735)) (node (lf 217373) (lf 8316588406111252) (lf 217373) (lf 217373))) (node (node (lf 10069198377858062) (lf 6767238535206928) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34276212407) (lf 8948672842192936) (lf 34276212407) (lf 34276212407)) (node (lf 8601235784829092) (lf 9638992943112) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 214359) (lf 13491046998052) (lf 214359) (lf 214359)))) (node (node (node (lf 70153) (lf 14594741413912) (lf 6909080099649586) (lf 70153)) (node (lf 10488934528992266) (lf 11840176281624) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14651005509) (lf 13218583966774) (lf 14651005509) (lf 14651005509)) (node (lf 62773969) (lf 16789063919628) (lf 62773969) (lf 62773969))) (node (node (lf 9505142734590982) (lf 14594746656812) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8737020457) (lf 23105394716) (lf 8737020457) (lf 8737020457)) (node (lf 42519) (lf 8739906291539008) (lf 42519) (lf 42519)) (node (lf 64346813) (lf 8316450161850382) (lf 64346813) (lf 64346813))) (node (node (lf 8139287) (lf 33328787552) (lf 8139287) (lf 8139287)) (node (lf 31747609) (lf 7470927861274654) (lf 31747609) (lf 31747609)) (node (lf 113365) (lf 31733923948) (lf 113365) (lf 113365)) (node (lf 202023) (lf 12941583743014) (lf 202023) (lf 202023))) (node (node (lf 25812090008) (lf 19347305488) (lf 25812090008) (lf 25812090008)) (node (lf 50691260) (lf 7472303592996904) (lf 50691260) (lf 50691260)) (node (lf 16267907625) (lf 5851894024521736) (lf 16267907625) (lf 16267907625)) (node (lf 197987) (lf 7331290688813092) (lf 197987) (lf 197987))))) (node (node (node (node (lf 83589) (lf 215971) (lf 6909078489036838) (lf 83589)) (node (lf 15690632610948) (lf 17474107512848) (lf 15690632610948) (lf 15690632610948)) (node (lf 15696546595972) (lf 8953895522463784) (lf 15696546595972) (lf 15696546595972)) (node (lf 28628523) (lf 15961199501320) (lf 28628523) (lf 28628523))) (node (node (lf 27017945737) (lf 28496930844) (lf 8319479992864828) (lf 27017945737)) (node (lf 8200149541) (lf 13214560583704) (lf 8200149541) (lf 8200149541)) (node (lf 32132931271) (lf 17479207786550) (lf 32132931271) (lf 32132931271)) (node (lf 64349909) (lf 12250870472716) (lf 64349909) (lf 64349909))) (node (node (lf 10884489743) (lf 17480967322678) (lf 10884489743) (lf 10884489743)) (node (lf 59955) (lf 34124362780) (lf 59955) (lf 59955)) (node (lf 25473621) (lf 34124382284) (lf 25473621) (lf 25473621)) (node (lf 31769153) (lf 8174064210298900) (lf 31769153) (lf 31769153))) (node (node (lf 21649238665) (lf 12526286288912) (lf 21649238665) (lf 21649238665)) (node (lf 5660817894048293914) (lf 8738939655454750) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 118467) (lf 29975142442) (lf 118467) (lf 118467)) (node (lf 220475) (lf 16241729263666) (lf 220475) (lf 220475)))) (node (node (node (lf 9705989) (lf 26210220048) (lf 8597241703982122) (lf 9705989)) (node (lf 14103629349) (lf 14176633763864) (lf 14103629349) (lf 14103629349)) (node (lf 5911824443228325896) (lf 17065547166764) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12814616116631596) (lf 8599298724896776) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 53287563) (lf 13770109259806) (lf 53287563) (lf 53287563)) (node (lf 31855040165) (lf 8740313239693336) (lf 31855040165) (lf 31855040165)) (node (lf 10891858449) (lf 17068231524410) (lf 10891858449) (lf 10891858449)) (node (lf 66973367) (lf 8316449893414924) (lf 66973367) (lf 66973367))) (node (node (lf 28093784717) (lf 14594751899712) (lf 28093784717) (lf 28093784717)) (node (lf 30689813) (lf 33317492764) (lf 30689813) (lf 30689813)) (node (lf 17071611154584) (lf 10189294807052) (lf 17071611154584) (lf 17071611154584)) (node (lf 206093) (lf 16237689069588) (lf 206093) (lf 206093))) (node (node (lf 41760395) (lf 6063276210278416) (lf 41760395) (lf 41760395)) (node (lf 8740697655) (lf 17063668138014) (lf 8740697655) (lf 8740697655)) (node (lf 30722629) (lf 16246163167282) (lf 30722629) (lf 30722629)) (node (lf 216397) (lf 6274522567693348) (lf 216397) (lf 216397)))) (node (node (node (lf 3936775) (lf 17480957361168) (lf 13494268229680) (lf 3936775)) (node (lf 27546121) (lf 6766964731039768) (lf 27546121) (lf 27546121)) (node (lf 8177644761352328) (lf 14591636576300) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772943) (lf 8595176093132812) (lf 62772943) (lf 62772943))) (node (node (lf 4830535840238408708) (lf 17068646789160) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 50157199) (lf 22563803164) (lf 50157199) (lf 50157199)) (node (lf 6128138514200037396) (lf 13769685110848) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 128635) (lf 6274107298039822) (lf 128635) (lf 128635))) (node (node (lf 22295061) (lf 51167308) (lf 22295061) (lf 22295061)) (node (lf 16930540709014) (lf 7048440515153950) (lf 16930540709014) (lf 16930540709014)) (node (lf 108187) (lf 29972569102) (lf 108187) (lf 108187)) (node (lf 213279) (lf 8601224480872468) (lf 213279) (lf 213279))) (node (node (lf 25677872783) (lf 11839102539792) (lf 25677872783) (lf 25677872783)) (node (lf 50163359) (lf 12529518537768) (lf 50163359) (lf 50163359)) (node (lf 27577895) (lf 11014210853896) (lf 27577895) (lf 27577895)) (node (lf 212315) (lf 16377276031012) (lf 212315) (lf 212315)))) (node (node (node (lf 9808654857) (lf 17476664491032) (lf 8316592432643122) (lf 9808654857)) (node (lf 10492234942923786) (lf 6767926803721240) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14649952781) (lf 14592978744374) (lf 14649952781) (lf 14649952781)) (node (lf 62511336) (lf 6625950753114124) (lf 62511336) (lf 62511336))) (node (node (lf 21378702983) (lf 17068647837740) (lf 21378702983) (lf 21378702983)) (node (lf 20899323729960) (lf 17065547159580) (lf 20899323729960) (lf 20899323729960)) (node (lf 111315) (lf 8951424842508352) (lf 111315) (lf 111315)) (node (lf 33618516156) (lf 11428946791444) (lf 33618516156) (lf 33618516156))) (node (node (lf 14433815) (lf 17488075881592) (lf 14433815) (lf 14433815)) (node (lf 21017) (lf 12528166399006) (lf 21017) (lf 21017)) (node (lf 48671) (lf 28362956836) (lf 48671) (lf 48671)) (node (lf 203051) (lf 13079559568426) (lf 203051) (lf 203051))) (node (node (lf 18979) (lf 17474107503632) (lf 18979) (lf 18979)) (node (lf 50690208) (lf 13766463885352) (lf 50690208) (lf 50690208)) (node (lf 12674634408824872) (lf 6625950216243208) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 202089) (lf 8597928093448228) (lf 202089) (lf 202089))))) (node (node (node (node (lf 99975) (lf 210303) (lf 8386822127777830) (lf 99975)) (node (lf 10351220159693830) (lf 8951418400057360) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 54366919) (lf 12530050165804) (lf 54366919) (lf 54366919)) (node (lf 65919723) (lf 8597237140579336) (lf 65919723) (lf 65919723))) (node (node (lf 7047339141565572) (lf 33328787484) (lf 8601235755161704) (lf 7047339141565572)) (node (lf 14645748269) (lf 8950045084254232) (lf 14645748269) (lf 14645748269)) (node (lf 7825252091006094) (lf 8951011183467574) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64342741) (lf 14312462639116) (lf 64342741) (lf 64342741))) (node (node (lf 10884489737) (lf 51157050) (lf 10884489737) (lf 10884489737)) (node (lf 13388309) (lf 14594320924700) (lf 13388309) (lf 13388309)) (node (lf 25473609) (lf 17482429022286) (lf 25473609) (lf 25473609)) (node (lf 199555) (lf 6274245542300692) (lf 199555) (lf 199555))) (node (node (lf 7610840062175368) (lf 19347290128) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 96829) (lf 8739489411272734) (lf 96829) (lf 96829)) (node (lf 120483) (lf 16797527500842) (lf 120483) (lf 120483)) (node (lf 200005) (lf 15968193531964) (lf 200005) (lf 200005)))) (node (node (node (lf 18106885) (lf 21915268112) (lf 8175716430542890) (lf 18106885)) (node (lf 10767881) (lf 17475181230104) (lf 10767881) (lf 10767881)) (node (lf 31327621831) (lf 7261197895761964) (lf 31327621831) (lf 31327621831)) (node (lf 121579) (lf 6624438924614668) (lf 121579) (lf 121579))) (node (node (lf 44906123) (lf 14594742986782) (lf 44906123) (lf 44906123)) (node (lf 25412586125) (lf 8953893374980120) (lf 25412586125) (lf 25412586125)) (node (lf 28105872017) (lf 17481623703610) (lf 28105872017) (lf 28105872017)) (node (lf 31779433) (lf 8598062311177228) (lf 31779433) (lf 31779433))) (node (node (lf 14315164081292) (lf 17068653080640) (lf 14315164081292) (lf 14315164081292)) (node (lf 31223347) (lf 17070110579740) (lf 31223347) (lf 31223347)) (node (lf 38427) (lf 29972568076) (lf 38427) (lf 38427)) (node (lf 220433) (lf 6697282644239380) (lf 220433) (lf 220433))) (node (node (lf 9998687764228108) (lf 11564219387920) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062723127) (lf 11842313803816) (lf 17062723127) (lf 17062723127)) (node (lf 61196997) (lf 15971287879740) (lf 61196997) (lf 61196997)) (node (lf 221519) (lf 7330053738222628) (lf 221519) (lf 221519)))) (node (node (node (lf 37556871) (lf 13423423281176) (lf 16380497262640) (lf 37556871)) (node (lf 31317117577) (lf 8948395816800280) (lf 31317117577) (lf 31317117577)) (node (lf 20748875) (lf 7473266202549292) (lf 20748875) (lf 20748875)) (node (lf 122599) (lf 12253578421260) (lf 122599) (lf 122599))) (node (node (lf 11839114384516) (lf 13424770706476) (lf 11839114384516) (lf 11839114384516)) (node (lf 62750375) (lf 14591099686940) (lf 62750375) (lf 62750375)) (node (lf 8600134121530564) (lf 8739493974675520) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 128755) (lf 6626363338413070) (lf 128755) (lf 128755))) (node (node (lf 28628560517) (lf 27700019278) (lf 28628560517) (lf 28628560517)) (node (lf 28201) (lf 8737290388000798) (lf 28201) (lf 28201)) (node (lf 8811378329097370) (lf 11289883330580) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220447) (lf 12254120535076) (lf 220447) (lf 220447))) (node (node (lf 7824008820896910) (lf 6767925729979408) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17480567057566) (lf 13766462829608) (lf 17480567057566) (lf 17480567057566)) (node (lf 64869095) (lf 5780425768183816) (lf 64869095) (lf 64869095)) (node (lf 207763) (lf 6908391025828900) (lf 207763) (lf 207763)))) (node (node (node (lf 4758337233296296964) (lf 23128201244) (lf 8390122273298482) (lf 4758337233296296964)) (node (lf 16103487915146) (lf 7471614250740760) (lf 16103487915146) (lf 16103487915146)) (node (lf 5984586550283110412) (lf 7050093003833398) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 124531) (lf 8314800625960972) (lf 124531) (lf 124531))) (node (node (lf 54338191) (lf 13218609922102) (lf 54338191) (lf 54338191)) (node (lf 10700453749739536) (lf 13768341875740) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 111255) (lf 26868750408) (lf 111255) (lf 111255)) (node (lf 130687) (lf 12940775290900) (lf 130687) (lf 130687))) (node (node (lf 48050839) (lf 5921439209238544) (lf 48050839) (lf 48050839)) (node (lf 31752745) (lf 7471615056047134) (lf 31752745) (lf 31752745)) (node (lf 25475665) (lf 14525085546532) (lf 25475665) (lf 25475665)) (node (lf 201009) (lf 16790411339818) (lf 201009) (lf 201009))) (node (node (lf 84643) (lf 7472300371771408) (lf 84643) (lf 84643)) (node (lf 101059) (lf 8739490753450024) (lf 101059) (lf 101059)) (node (lf 61197993) (lf 8314800089090056) (lf 61197993) (lf 61197993)) (node (lf 200045) (lf 8598477849266212) (lf 200045) (lf 200045))))) (node (node (node (node (lf 83603) (lf 219519) (lf 14316489170986) (lf 83603)) (node (lf 24606232199) (lf 10878086297624) (lf 24606232199) (lf 24606232199)) (node (lf 60657287) (lf 8738254339730476) (lf 60657287) (lf 60657287)) (node (lf 62772939) (lf 8175711867140104) (lf 62772939) (lf 62772939))) (node (node (lf 7048439728771716) (lf 11841668929566) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641547789) (lf 8950594840072216) (lf 14641547789) (lf 14641547789)) (node (lf 107089) (lf 17066889363510) (lf 107089) (lf 107089)) (node (lf 33353271) (lf 6626912825795596) (lf 33353271) (lf 33353271))) (node (node (lf 19499129481) (lf 33328787514) (lf 19499129481) (lf 19499129481)) (node (lf 31253) (lf 26863505436) (lf 31253) (lf 31253)) (node (lf 23368217) (lf 8953901428043860) (lf 23368217) (lf 23368217)) (node (lf 208131) (lf 6696732888421396) (lf 208131) (lf 208131))) (node (node (lf 14864921995400) (lf 17474107488272) (lf 14864921995400) (lf 14864921995400)) (node (lf 16021021) (lf 17063668127774) (lf 16021021) (lf 16021021)) (node (lf 117349) (lf 29979867184) (lf 117349) (lf 117349)) (node (lf 209223) (lf 5992772710976548) (lf 209223) (lf 209223)))) (node (node (node (lf 51712645) (lf 13770105589776) (lf 8600952555753514) (lf 51712645)) (node (lf 6587435529) (lf 10878093638680) (lf 6587435529) (lf 6587435529)) (node (lf 28104297097) (lf 8950047768608812) (lf 28104297097) (lf 28104297097)) (node (lf 121517) (lf 5991532539160588) (lf 121517) (lf 121517))) (node (node (lf 6047408653) (lf 17480961031198) (lf 6047408653) (lf 6047408653)) (node (lf 12942525941900) (lf 13215362726940) (lf 12942525941900) (lf 12942525941900)) (node (lf 43603) (lf 34124372026) (lf 43603) (lf 43603)) (node (lf 62041) (lf 8600948529221644) (lf 62041) (lf 62041))) (node (node (lf 40708755) (lf 14183106911304) (lf 40708755) (lf 40708755)) (node (lf 25683650215) (lf 17483234322460) (lf 25683650215) (lf 25683650215)) (node (lf 113355) (lf 28356665356) (lf 113355) (lf 113355)) (node (lf 220441) (lf 6697969839011860) (lf 220441) (lf 220441))) (node (node (lf 9998691925764108) (lf 8737288508952592) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17062196767) (lf 7259822969346088) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 16799554660462) (lf 62245541) (lf 62245541)) (node (lf 217429) (lf 8596691142857764) (lf 217429) (lf 217429)))) (node (node (node (lf 43851399) (lf 13426107645976) (lf 14319978842160) (lf 43851399)) (node (lf 15965644998792) (lf 7048714587756568) (lf 15965644998792) (lf 15965644998792)) (node (lf 61707915) (lf 8951422158153772) (lf 61707915) (lf 61707915)) (node (lf 66969323) (lf 14315162738700) (lf 66969323) (lf 66969323))) (node (node (lf 23122482308) (lf 13767023562796) (lf 23122482308) (lf 23122482308)) (node (lf 31993713830) (lf 12530044393500) (lf 31993713830) (lf 31993713830)) (node (lf 8600133718083732) (lf 17068231530560) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65923821) (lf 6697969033705486) (lf 65923821) (lf 65923821))) (node (node (lf 14588969297028) (lf 28505325652) (lf 14588969297028) (lf 14588969297028)) (node (lf 17067545) (lf 6767240414255134) (lf 17067545) (lf 17067545)) (node (lf 25475613) (lf 28363014180) (lf 25475613) (lf 25475613)) (node (lf 207141) (lf 16239850215460) (lf 207141) (lf 207141))) (node (node (lf 25946308249) (lf 8738250581634064) (lf 25946308249) (lf 25946308249)) (node (lf 17071665) (lf 17477328729128) (lf 17071665) (lf 17071665)) (node (lf 62770855) (lf 11703821554696) (lf 62770855) (lf 62770855)) (node (lf 217441) (lf 8386134664569892) (lf 217441) (lf 217441)))) (node (node (node (lf 22720877191) (lf 42759196) (lf 7331431348993084) (lf 22720877191)) (node (lf 6588487181) (lf 13214557434904) (lf 6588487181) (lf 6588487181)) (node (lf 14918915655) (lf 8738942876680246) (lf 14918915655) (lf 14918915655)) (node (lf 64874163) (lf 11701114131468) (lf 64874163) (lf 64874163))) (node (node (lf 54345359) (lf 14182432414774) (lf 54345359) (lf 54345359)) (node (lf 24474633362) (lf 24452819996) (lf 24474633362) (lf 24474633362)) (node (lf 114375) (lf 8951425916250184) (lf 114375) (lf 114375)) (node (lf 34290392767) (lf 16789066016788) (lf 34290392767) (lf 34290392767))) (node (node (lf 48053911) (lf 6765864145661968) (lf 48053911) (lf 48053911)) (node (lf 8471737899) (lf 13215362741278) (lf 8471737899) (lf 8471737899)) (node (lf 54887) (lf 15972892200996) (lf 54887) (lf 54887)) (node (lf 208177) (lf 26348652592) (lf 208177) (lf 208177))) (node (node (lf 84517) (lf 13763242659856) (lf 84517) (lf 84517)) (node (lf 11428729413) (lf 17477328738344) (lf 11428729413) (lf 11428729413)) (node (lf 61196969) (lf 7329775102217224) (lf 61196969) (lf 61196969)) (node (lf 209261) (lf 8601226628356132) (lf 209261) (lf 209261)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3578e05031c3f22f180c52cbcb262cb828a1825c5702081bd3aeceba4068ff23165c530fd815a15884ed397c57a39745db2948d8d15acc36056856a13b442317681c31088eb506ec1ba00581c16f9ca5a0cd5bb70269be6191864a6ed9c5e3ccc3fa3cc5c4f3099c4b05384d5397c0823975c2b85181bd3cdcfae3cd5c1b3b18eb1704cbae2ce4ed71f889962014193051820e0644d9b2918a15031c0c61124d8b36289ea3664e2f38b8ed56ffcef23f7d01a3f74e5b4098e5938bce2e3ba85dd696cb728814edf3b78ece8704edb08385d939fca7e3794e5f06f8e573758dc68514e4788885e938cc3ee84f4deb3918e7d377cdde2a08de9207c7ee2074c2f0318a152cfcc5a17789ab1088fed134cb7233a44cf0fb808615b8411108d0263bb44172e1819f0fb8415026c3ee3b6809a10884d213c84ce107801a26a9c5e067a1ea157857270a9c121c19c3926ac4220fb84ce107808e6ed80866e5804a13484f238d9c4e1f88eda2d7865a70e855615c9c1271589aa05288de135a1fa39544cf1348b8671784ce6e5856e30b44cf13484f21088b7e1339c1271589aa2cf8e367138eda05288de712480b00a82c1134c42270683ee10584122df80867158e5e38c44230fb84d2108880a70a4fff0fba1d138ec3ee87344d36ff9c2a0fb84d2715857269644d31349c1213c9bfe70a8e3a70e856e6e5814a3078eda3ff5bff3b684f2134809a704870670e856e6e5814a15c9bfe7155c4b3178fea38b8ed61355bff7048c1e3ffe21613544d31559c3a38e84d270a4e433908ffd38edbfe0a08e396ffc3ee8874ec74088ec53b6c3ee0f983ea7049c2a3b68556696dc3a18f86426ed9c5e3ccc28287a4edb0fa9c2a0fb880b8759bb6023828269644cf0678e322029c5d026dc1a0fb809a13384f210584122df80867158e5f14c9b95133c09a0fb84ce2df841610785720239c3a38ec63e6ed44cf026819e7178e322029c127158b528598fea38b8ed61334e370fb80962e2841d319c8de3194e330679c5e0fb8412023864e6ed49ab0679c5e7159c1a0fb8c1a3079c5a704880a879841271380866e585a6237a1c9202c55630b419f71583ee2e18416107804a02180960239b967139bb60678c1e26a419f7158b5623787e23178ff23fe8e3638e8f32397880a0a9819e05289ab8869c11026dc1a113809a70a8612186861e134842270e9bb67179c1213c840a15b85721339b967158ed63b68c1e38b8e323ba8fea3b289aa1778c5e1aa8af62d0842a71484a66ff5ba73fa8c5d3b3ce363b344230fb861a1879bb61089c5d26ac8de26a9c4d134c3ee184861a1879c3a6ed9c5e15584230238b86108409b0fb84d26ed808e0a0809a696c4222c3860930bc64270e44db30b8c322ab44cf13c84ce706409b88a9c1213c84d26ed82820fba1ea717864270e856e15c9b96715814a30784da3b58eda38b8e323ba8eca0a083ee1828d022cc85fe023844e706809a19f9c4a695c7ba177409b1999a566969bfe109809a02980466e9816a0588aae2b382c188ac4d26ed82820fb855670ea21f87aa21d889c5de888cec64088ee9887c64271743030c086a5134c4d2704a1d6886c55618f9c39875c3ee87544d313486668868b921939c5d2e4c3ee2e18cf6108801a18144d38868b91133c4ce1349b963078576715621b13c863e70e856e15c9b96715814a30784da885ced638b8eea1139c1a884c7c61774b931938b9271744cf05284fe1334b931139c1a0fb8b8633d84220068022012808602586066e59c4e05284fe1338ed63b68e2e38c8eca2e484326ff4b931f8842a2bd8b922e98e562ce9c5a2378c2a715620f3b2a20b4098ed9881c3ee10862031fb80962e2881987fc3ee2dc841587ed0223b561f73eb8e5d87ccace26d61ef4068f3187accf618261e70fb80962e28419878cff2877d01a3ae61db312817213b61d7186864e70a9c5e874cb8633d860a0068421395ce563ca819e0a98809873c5fe180801a2c38421872db966e9826a0839395871c8de66f61c30f980a610b61bf40c8e9986ecb7a37661b733d8d3186cc6ee1b086f252561af0288b9e10b61ab05c8aad869ccaa2ce4f4f4048f4d868c46a1149be96a4cae285e5a8f6a39a92285460f33f83fa1a1860d33eca162ab8cfa2ce8dba359619f85883b6229c35e011489b22989e622649ab1fb89aa2e0881d30ecc3e30e8aad866ca560cd61972958339864cfb62f8d02a3dd4bdf2f88af62f7618f2b1899e0dba18b3de901e3a261872af836e2bca1833a1902a3ed48e722b88e585fc8ba24e44bf0fb83f212f617b20b893585ddbf611c9c1d85cca5a0ce616f0d2873e1c7433f3128aad0cac33e27b832985ac16e13b61673078c59858c2f20d683b5320cade0d1a15931ccc723208b39857c126227615b1daa14d855e1561b586b263f615754aa1531aa94f5853c2de0e2614b2b48ad668a6147055815e2ab61432cb8b0a84fc08e108613b0a0860584dc3de101613302081b1) (ReplayFast.packedGroup 6 0x7982720e980fa042835a2294e9b06098692f3d02a3a1a30d26be31261e8f7661d98460d28abe5af8e1261f8daa28c8ade46d91ba3a6938e26b98665e1986e255a2d22f357872b98cb220b896a380892a22d977a2fe8ce53a6cdaa5af8ade8e0986e2f38e9a40c8fb22bc894661a4bcf36a8ae62f3982635797858e0cae632c8e0228281ee4d762c32ba882e25ba2c18c4d87a8c4987e36a9c5a60986ca3dd5c5b2ba87a6716637f1ea8e0908dc236124823185ecaea07fa179267c97e26763138c498798dec1820dd637720988658dcca4a87c636f2b1a2418daca5a36363670a9a2418d8cd46363635f47391ca8a6635b2d98b3926dc9822b389b58d5c11e25d82718d4ccca377634f06098a9853cade1e0a14d8d2ccb6380634761a81ba060896272f634325898692f3cade8d049af28c8ade2f380da8be89663ec8fba40c901e3a68f4a21989d20e2875a5dc89ad8d0e14e8cfc75a5dc62e320ba2e18ceca56047827609c815206f808a0208896283832d39bcf2639b4f6340c8f615dccae65dc4a6729c8a660dc61f3260a1f18cdc97e28982a63448ac6268633338598c58cbce1a632632b27b8a1236363273528be6361625f2af8ad2349987225f8a1e897a1922bc63232fd8c76337625f3428d26897987126bce1261f480f20389ad87ccd2687c631f35386a58c6c1e60f5631780a88d673e6177805849e85d5a9325a9a918c4ce1261d57871e88e055dbc29a0dc4f775e18f765db630f0d2873e8c2c2960dc63072838a0a1a7629f3478b391a6c2a62b18d1289046971a58a121a662870bb8a4e0cc578f2a18a7a8a1578b047a1955dac10a03e80453ddd76a3dd978a384978e894cae636a8d5e1e38e0584fd02a3c35f1b25f87fe2665bb701c81b55e0ccbe5de4f8740c8f86276577b3548d5a2ce49b729389b53dad0123da576b5da8f761ad97895ddc79a2ba8daa5dcccb6382576f5e18f765e28e1e5dc568f17da16d565c64e0c4549385180454d7c97224d51873538d8d3ddcf765e151832fda2f62ce4f774d7968e3dd8d8a5658abe7c694928a7978e2b691824618c062fd8be66ed9776363a13e292a2f65e08b3a0a68dae378872e8ab877e5db535f5dea2520f0935d8c0c9d20c45bb73508f763628bae7c6949246091863018bf65dd8b3a84fa2f54d7d35e3dd8d8a7c6949246091863018bf62f9977604e80d6259a13e8bd8b3a2628d4236b8dda3418cd66ed577b5de97855dfce9a3a7903240a8e823dc8f9e0db977e26762db03583115dedf1a5248f7646091863628c062fd8be65dda13e8bd8b3a3508dae3638dda2928cd65e088125dea2da8bfc7fe7cd62f731b8db2376613f28d8ace84f97818b5caea1e2a2d602b83b18b5caea1e2a28a717835a0115f1b5659f1a5a383463dd8a5a3638d4e5daa29e5e38782362a2522b6a14e3a690323eca2f60f197864d78abe8b5a2fb28b89662bc62f78a7978e2b695967c6968e0d18f762968d8e353976a1e0a14e3a690323a08a1289483320a497862af83728bcc72e1f75f1b3dd8a5a3638d4e3508d8a2eb8a1289483be0cc976e5da8f7636291824618c062fd97762ce8c6e36c8dda2b3a13a5e088125de85f61ff9f198bbcc861714eaf3c98ead894d7728a7a2513c1d01e3c14e7b4078e798bacd4a8b9cd422ce501740690158b8ccb224a62df2b9879a0ea8aaa38162db256a2d730197758b4caf28a3e28e3a662cf36e8db62ce62cb02082b200c81bd8b1c98a36d8d058b0c1ea24b5efb26089b51f0c7c27be62bf26089ad3f0cfc63f0629f3dd8d468a78d8d8aec28217f62b70d287360dc629f2868a5a2928a528a762b38858e758abc3460b3a1d20e2629f5e197825dd949284fcad22ad897e565977a0a6895a1ff899e864a13d04fcae61eaa29d04ec13a004813d88dcbf688d629b3518ae68a64f773dd978e3518ae646091868a6cd1a3488daa8a662ab0a6a24325fa2413aac5f63aaa16e3f18f198a9cd468a8cae68a7cdaa381629b380a2973268ca62ce629329683318a3d0323ec628b2ba878a8a1c2fe0ea6233296a2318a0c35e07483a53ddcf76565627f353a27b2948c06365577f2328a7540bd03240b4f7734997822b1897e2b68d0a5e18a1e5df82a65de89a23dd902a3ed8af224f895a5dda2773018ce95dfc2a63488d1a2b1897e2b68d0a460918628789a23dd902a3ed8af224f8c6e88a977a2f989465dfa1a633962732b787620d5838989bc1820359b8189ac86a899cf76898d02a3d1625f0a989a1896c5f61c7623f296a23d895c2a60dc4f7b4078f79894d78e3869785893d02a40d624b3dd902a39d62473dd902a3a762432688f7a4078e8a0dc623f0ef82e60cc623b2ea8e0188dcd462b98be62ce8dba3268e0188cc2ee0cc622f2b98daa3518e023298c9a363a22b3468d222ce621f3f18ea9886e1820dc621740a8e85875c346320a1d30dca1cf3a690323a061cb2928d8d84fca362bc5c5f0d783a9101c06e1014bc72f18bc22855c5b)) (q (ReplayFast.packedGroup 6 0x89a899d919c77e8df64630228819917c15206d645b3028d89892e24a2684f5f23a8f5e3a3645700a82b1914ce06380875a3218392244a44f3da8ea5912c08206b63ef1e7a3ed911e14606d48672768f4e21964432cea43f22d8c9e24a643b3e38fd990dc0320ac486b21aa267899899990cd77a380492730e8926230642f8c9a3bb8d28de13e6cbd23e68fd98b0c122303827609c889a022986f05481bd26bd4ba24f89ae61d986a2568946619986e0488c0e8ee889a291a2c209d808a2078b7a33a62c352e987661a895a619893e26b8122303889a251986e0f3a2c207a88ba09a808a06f642b0b383460e164273718aad908c7fe26788e2907cf5e3df41df2b087fe077899d8aac2f201161af86b8d262b3a2a986bcd2686b641b1df8389905cb8220664132f88f4a39ea18f268831234289d28634423108a135903ca6e243428f0bc828d902e1de84d64073148ddd1c3c70e3c8640336a8e098ffcbe28cd63fb2db8819892e24a0c463f7092810e40363f310c85c98fbc4321a9430310f83018fac15a06f63e731084ed8f3c0962e2a2058efccb28e4cdaa38063678ec8e018bec8ae24262e312986a18b5cdaa8e062af2afa3dd8aaca4a362a2be7be8c0261161af3048d8952ed4ba61d61a32828d95611c09220654bb571a1a252ea3de3eda21661161a72b3a2bd868cabe61d58478c39845867c4321a5618f8f38865861ca52304889e2828d91712e34a380535f3148cdd409d026339518320b889126bc9ae571504f01d807e26c504b2f9918140ccad68ef502b293a391409cc2a86950232b1a365407c2fe8b5501b2b7a2ad404cac68aa500f2baa19d402c97e86350032b4a185183c0321834fef25aa2e13f9cae24d74fd32b4a2f9101cb621014fcf0f89c493f1c4668684f2711da1ad0e3cade0e344270f8842510bc3e210b442b0f88429135c3e613544df0f984dd200c7e220048071f88805243cad624349a325f89a1266c97e26643972b783950e1cade0e143932b7839137ecada37e49172b58915242cad624249132b589113c7cf263c74f933f18f913cfcfc63cf4e933f18e91392d01a3924f9b4098f993cbd0263cb4eb74098eb53e3d0263fb4f5f4048f5d3b9d0123b94f534078f513c0d01e3c04f8b40a8f893d5d02a3d54f2340c8f8d3c2d0323c248b33c888b120acf2220a4faf3c8904d3eacf224034fa73c88fe53cecf223ce4e673eb8e65393cfae3934fa340290492c0d0222c04f9f4089001398d0223984b033f38b013e6cfd22c04a773ea8a753e5cfa229d4f933e98a753e3cf9a29d4f8b3e78a75276cf922764f533e389d93cfcf962764e3f3e289d922ccf5222c482b3cf8829003ce3e00363e30b7838b2b783898f7ca362bccad22bc63db00c86098f5c2e60ea615b2b7a159203cace203623b2b9a2398e1ca5a8e1617b25aa1795dccdaa5dc5c5f2ba9c5d8aec3fa8ae5c4f0f99c4d86dcb8686d61eb0fea1e985fcae285f441f0fb841d204c7ee2044d072628d0585ac3f685a428f263828d106c3ee10644130fb8411112c3f211249bf26089bd26cc98226c49bb26089b9230c7f623048171fb8815206c7ee206492f2b8892d210c7f221044ef0fd84ed24ccae224c492b2b8892924dcae224d493b2b88939380cae63804e0b2b98e09182c3fa18246070fe860517fc3fa17f46030fe860184ec3fa84e63d30bba1710eccaea0ec43a72ba83a50eacaea0ea43af2ba83ad381cae63814e0f2b98e0d8b1cd528b1456b0fd8569876c3f687661632baa1618f3cbca36263cb3638d8a8c98d4246043b72ba83b58f1c75a8df63c320c8a158efc38629b890d8eec82e25b88a18edc07204a480f2608d2e203623b356a2398eccd2e347a2958ebcdaa71663ab0bf8a158e9cc6e5de63a32eb8c158e7cae220b8a158e6db9273e8476756639784f8e9d04fcd4604f63930cc833a0aa97698a0caea8a0638f3428d89898c826239885e8988f558e2c2ee0cd41df8998859074c1d207780458dfcade0b383898ddc94e8dd63530a483318d2cdb236b8b393d2d01e3d2633f8d48d893c3cdaa3518f0d8cccb3a88a8d4236162d331da2d18cbc9ae1b48f753a5cf263a562d331b8b3985eccba85e624f893a32e630624f387a331890cdaa8cf622f36a8f0d609c94262856bf36a8ae632da37d3c3cae68d249af3dd89ae1b794b93a6cac6288a2413a1e24e3c349af26b91b646e8e9a3a198753a6ca5a88b4e872af89ae29698460d2987e3a1938e8b496be6099866301897604788a2282873e3a68d863428d2661c8a1e89058272af8a5a0d28a2e3aa98263538d8e3428d2661c873e3a6a2413aac77e368834a3aaa14d3a1cabe29698460d28e866198c061cf8e9a0dc8e8240c8f0a87c98268e1cd4e36561f3368877a5a34e9b0a482a687c98713a1cabe2b498460d2a2fa3ed902a3a1873e3a683758d1e3464e363130609cbd8b4ca5a46d91ba0ee82e62ba81e60e9835a0d7976a0cb9c5609957870ee80fb0b98aea) (ReplayFast.packedGroup 6 0x3790465b1654f353829a2b1a54e1e282fe1a786de3dd8c0a3628d0a3ffa24a03384c5953cd4e89e829a2b1a47634289a29658be25b0a47f3ed8af225696c591dcd8a30286de3dd40d3034a4131ac983939dc962060900112fce124e840d326b80d2384a581034c29a2b1a4760f080d20b4a47e9048e7634289a22f88fb62bc896260b40d30a68ac6953a41239d8d0a268a24a2f880ce0348fb63dd8af2302893e25884be3398cea1308bbe30a91c688a4e773628c0a3018e763dd654f1ac938591de476342a59694ec6b25ad64770a68d8a2f28c0a3018f761b1982a037982e411c95a89a4e73863829a9078ac626b8e72411a25263198ca91d83c24e98d122688be294ccfb695364775b68d129655047411983a1b398c1411d04691d82d25af984191dcac60a6a53294e89a28928f822f88e963eda5762bc879a089a4761f3653b94ca53a1e6a57594ee5922b18daa3828cb21f3a57a94e8af194cc3c295f50470f2820691f90465b586ce5ad50479659046344983d411cac64118af20d1829a95d977294c875a267a2460e265330d1829a2b197721d6838a3a7a2160db86ce23498a5411c3463eca57a86fa53139cc9ae863a41e0a68ac635aa5a695ba252353a27a625a4124e983c296882ce9658e2234290463628e5a3028e7296765a747591d295898c595bc9ae969a56a95b65a726ba18e9078d6a0a683ca081a47e968a5963888d0a4118d8a3968c0a3018f7639c83120378e771b1982939cc3462b18e7239d8e7a86fa2162f88fba0e1836e2678af205180622348195968d6da44f9142958659f9678f75904c0d63f48966904659f0378311966ca523018891965c3460a68ac626890123dc872e86fa3c78f187cd964cd12632658f3c88e81901cd0a9016423288a421962c7968a865870e2a24626865831ac983d95ecfb6885829a2b1872e0dc834a95e657f4e186ce4e8657b61786ce608657763286ce61065732d98ddd95bc6b2610656b1e6a2a5959c1fe24e64c79138915863c9ae576a56689495e28638e12577618f95995da5758ab6511a41e353a27a572a56a93189660358fd23ed8fba2f88f4a39e829e863656b959a252578944657595da5708d4e89e95ca907a46686f8fb294a895a573656751186b256f656336aa29a351a2a638087ca8cf655b95694d5957c7861f364133eda4123ee655b38494d1955ce1262e65533849861953e52a952c962951d8aa38498a5950d5de38495e194fc962259988194ec962255989994dc7f62ab65330e2875a1f3652f32c988594acab62bc652732c8929948cab692da471947c7fe842651b2eaa2cd945c44201165133818e0e8d88d9636e8db62ea8b6a2ce650f021a205942c43212d482b03384b1003c82a003650710d84b1940cb7630a8b3993dc4321304cc30728cc224464f33048d95932c1ca08c64670d5a465931d31a0f0957591fc2d20b393860f096b5907e41e5328a3662d641f28a8a1e53362c33ce8ec1402ca22402587f7bea2be37682ae93a500b1ff82a6402587b0d1a14d61dc3460e255c72108a154e3c99a90788ed46ecac2239a41e26651b791f838526bc9ae46d91ba61d938e2b3a4c661e8e1261f8daa93c89ae4e391ba46da4f6571a32e61da4c661e8e1261fa4fe0ab8daa2b38a4e932a2be8e9a4ea3808cce8b064ff36a8ace2939efa8ec986638064f74e3987626b91b646e8ace931987a384987e36aa4f226ba4f60c7938e0ab9876571a32e2b38a4e932a2be31da4ea38ca4fb30384c593dd87646e91b626b938e931987a384987e36a8ace2939efa93ce3b2380a3a61d58de593bcfb22bc5d930729d9193acc7620664c72b38d2693164e70bb8339938c82e24a64df8a09029936c2ee86664d70d18371934ccb238063a731da3a561cc8ae3c8586b0228815619ca120cc538f4e3986661d98722ad8a1e61a895a1ff8af23ed8be226782a657164cf2f882a626864cb26b91b646e8dda36a987e384987a931ca5a8f264c3072838d8bec8268be64bf296a4bb3028d9507ec3b607cc1f207e80456e9cb026e964b78a38af192cc11a0ca64af36aa4a73518e01927c11a0ce5d730609d718d1c9e6283833522cc8b2003625f3008b394e3d87661c8ab628795c68cb8c0e927a4a60a4a25e61e986a8b0893e25d8af24e381ba3ed81827308be235d89a18b0d5c68b0a345929c9ae0498329927d5c68cb8c0e26b812661d98722ad8a1e897987a927a4a661aa4ae4e389622bca3ff8ff8fb592bcc0e25d889a131809292acb8a20764a726ba4a3049a199927ca5628382e622889760f4625f30389ae0498a56362a27a282a25e24f88a1926c9622bc64972808d9e2ab649328483393efcf6a3ef648f0b98339921e486268648b267a4872f8a4833ed8af191fc9d2243647b251a2f991dc72e0df64731dd83568f8646f3508601330ca6e0e14cbf3308cbe88a54bb02d84b526bd87626b94b991acdaa8d0cd5e1e88e051e9c7a60ea49af26ba3424e3626b1ff8ac2))) (q (q (ReplayFast.packedGroup 6 0x6f566e37e8853674e66df00681b1810e04281b9fd213da0a5810e04213e851e7dc60437e585068105d3374c9fd275685228295d339b79d321479ce99b7c53614a9f959b6ccb225e8ce98a8c07604d57838a88daa5e066d7117846a7e166d300e802206f538b4e295c2060984d9b3c31e04a66cb2df8419921ca1e92166c70ef83a90b1ca1e0b166c31cf90219afe6be063817e4f366bf4c8818658353b3063817e4ec66bb0218411218c8623a766b7586817e4f666b33109c519abc20e08aa4b60e166ab851a44986ecace34ba1ba8af66a782e871282566a386083759a7e2169205fff7df9ffe1409fa19a6dcf67ff85327e866978768c429a4e16a2ab668f11d9f419a2d61a17d96017adc6167ad66839a0a68a82384f67ee668b140850e7e0668700c82c19a0e05a80c85267d7667f851a36606b667b99e9fc21939e0999ec64a1919e7983acd7a35ca0e999ce67273684f67476677289869999cc50a13f9f8199bdd0280ca66b1489f5d999cb7e067666302082c1997caca06383790dfd85a05f93d50dac36a29a837d996cbae35966572b38c7634b8dd9994c912993ca622bc664b7598d6e7566647022a64305481b198fc15a06c663b25e8cea2488cdd98dc08e26f6633023809626c48a78ec88a6338662f37988a637860cf8338fb598acbee32b8ce5989e2be7be80920ac662322e8045987c93624c8a0e2a983b5986ca462286367020808a26c41d397b81d1229cdaa8e9a365074c1d20bee5ee0ec83ae0be88a5078c1d60788045985c10e03f8045531c086531661338197835e08e09983c96a32c8ce53d6c7fe2098ab63d6660b3038ce5981c272099897661a660327b8a0e22765ff1499f6597ece1251b65f72c98d31964c12296465f38e5871d97bc35a0bc83a98b0e2c220065eb25d82750a3c35a0a365e72878abe3a7a1be8858be23ec836e26788d22bc64072878ac625881822bc90023ed8a6e3d58be223aa40626865e3148853e79765df2f580ea976ce4e3f8640b17b8b5a9028ef1975ce1266165d30d68aad973c15a972c07206c65c722b8911970d93296fce1264e65bb31f8de58aac2fa8aa65b707983ad96cc2d20b3957996bc79296ac1e60ec51bb32d8cdd3d6c8e646e8f5a3d28d6e21648672b5882621965a70d1a37d968cc7e377659f2308aad931e4c60e5538f2b087fe4e3659795c9d3a142a049964cc0e25d8899960cc7e163657795da592960a03614d9cfd964c4f6148851e7416583141850a748657795d9f8673585127d6657795d9cd214a9f6195fc4f6149851e81c657b141850e82a657713f84fa737657313d8522746656f82c9d3a144a049958c08e955cb86881488728c8885953d986384998d94ccc7e1606523523a4cf384948591fd4f238494f98ffc0922074a430b782d252248872898a42556486f221886e2854bb32ec8bae285620b882892d8c0cab626862e75578a3668d620b16d8929863dc628d260cf3d588e9718cb6a95c5b9f31f81b5531cb7e15da205530c1ea0e954bf1ff899d4e6de6a265a0cd4bce20a3bb50477189b9e0889d893d3ca3240048ef2af8346935852a0db40d326ba18e03494ca62d88ee5b383c24e68f4e89498be9558abe353a27a6228fd23eda2168c398553d3c6b260d48ef62d94ca1ac983689498be2af8296615877e1cf9019218e2160dd40d38638ac625f89ae90780d25338ad221894b289494d623b872e52d834a36882a60dc8e823a2a2163c88f7a3ed899e2bc88c653048ef90794ce21894b289494d62b188ee3428f4e0f092f20a989a22f88fb63f48e1252fa27e5344f4f23b8d0a90794760d190221cf94b523be41e533886252ca2525358ac63778c5231d8c6e5308f4e3ed8f5653183c24bc81ba258818223b88ea1ff8a6e22b94be4119001531cac690794ce21894b289494d63778c7631b94c23d38fb62f8a2163ec8ad225f94760d182a6267836e2328f2236894b5218cac621894d6531872e52d834a87c82a6629c3725dfce923c654c721894d65318d0a5df987a51d83c24bc8ac60a989a22f88fb62bc8962530577f3428ac69338e9d531c8625358ac63778c5231d8c6e5308f4e3ec8fb686fa2163d5987a51d83c24bc81ba258818223b88ea1ff8a6e22b94be0db9047531899625a9d793d3d0ae42a8af2384895a53494be39cca52176a3268b9486342a90ae95894d236a94c2962a3a62188cb253189468ffa529218ce0a1e6947633894b624fa5210b1e28e94a40d3907a18e26b8e7203482c62188deb1b998c1218c29a9078ac6353a27a623886234289a23e08e968c39859218cd8a2f28c0a3dd80de62887fe2678f7e3e08f4e37aa30221842c790790465df83c23848dee2b193a2617a30e885a5310aec2c600682b95dfd0463848ada0a68ac625f96d661798a60d18da25dfa465411c29a2b18d4e89ea54e0b282ce41183c21e2869e1b78f763028302362a1ea3ff801a04b84c5411d6c24118d0a2688be291f50473628bca3028f76) (ReplayFast.packedGroup 6 0x2fea43152ed4ba13168cb894942da31c78e1f354bb52e812d9b6e6da33744e317284e217168c38e98de585fc96a85f68bf2318f218ffcb7a8ff41db20b81d9a2ec0b604c65f72c2a5f59e6c76a1d898e9984e79a9849711a2dcbee2ffa2cda2cdf9a95ea045a2bc4ee2c2a20584bc7f22618a15590e12e251964184bc94225696697ffdffe84b852613da08184be0c6143a04981fe0c284b850281f68ab74e899672068a32c28b16305689f27789fa0cc586727a9865032c2ea032688f7259c7a1499c819e2c3fa0fc86a19bec11ea27a88d984c7629be626725f8ac23e2485b447912201140f743e90f601140f38998859000c0f200080f585fccba93841f707da17d451d146452804586ecdaa381a61227aa1b99ccc2fe1e783b152fcac252f66fb1d787665be66cf11aa7314e2e6be4e2637b2b2a37905aca7e05a626b288a269077ca22077476f1dba7899b1c0769b364872ada4856d1c64e6d1657b13da5798b9c8868b964d72afa4d5988cae6a2865af0b9a6c5922c15a9be4fef0f0a5ad1e9c2fe1e944072b98fed0f7c3de1014d9b0a78a362ad89a23dca1be8df49372878ab6922480f291880d20ec93624c883a98849272608d99242c94e209890905ac16a24968a70ee82e60cea2825da68a326187f22968d4628547c31ed87c1a27cb1e2c49bf6305689b0639081a25e67a1859e29a24caaa379687b436a86f38490e16fdc976a1e4fc76fda86e3f19f5211f9c01a23c7ee1fc8a56227688b30284c1a21c7521f768833a58379857ca561fb87f2303a15d961cac6961687f2b989861fca85f357a85d930c77e930527b24fa59a49e8946256927d49ed2922539279833caba25188ae833a529a1ec7ee1fc88970478a56225687725ca525a1ce8723878e1a4b8687349b8e1249d65271fd87f2949686f6fd9c1e7e5845a805659b1fb87f2966686b2ada6a294a686727a89b1a18ca5a26187f2353a85f0bb8a15a16c2e68a468571cf834a0dc68538aba1828c3684f0a78296448539b190861e4e642c70b18389961c2a60d1a585a11c74aa11684b1fba70da11c2a62b1a1d5a10ca5a8d860d783586161849fd9835dfbe18ea0d5a0fc7965dc48bb49487fe49741db07688ba24b518325a9181897cc862f28cdd2fccbf2897501328a9011a0ec7821df98219f8c31e9f85af3a0e9af26ca851e6b65af313e9af1a0edb3e6b885066c75b7315a85c56d2db72a0e851e14e9b49a0edae214b9b05a0dc08aa0ccb7a207682f25799a9a0ac0fe941682732b8ca22ce682349d9266384926da07c4321a8681b67799d638499d9a05d3de1dd93c1a04d962656a80f384995da02ca8e379680716b84c1a00cc4e2ce672f029a72d3c9c3e23c967ff02d81299fec3f613b8b2a0115af313d9af19b2ce1a4ad5b736dc9b3e1499af16ddc0869b25acf55b8e1a5595ac72dc80861065a8f6b09ace1499ac527fdafa27f8a0228189e26dd9a8d9fce7f26a09a8a1479a759fce7f26b8852a6bc67f712085223dd67f314885366cf67ef38698153d6c3568df4a3b28e8f599f9cb729f967eb0c783cd9f9c4ae01e84199ecc4aa9ec5b7714f9b75052c4fe05267e32ba82560f267df57e96121de967d9f6cbbe1125a539f69ae21219a519f6c49211e9a4d9f5c88a04c67d338498e19f3d5fe9f2ce1258167c716487cd9f0ce1259867bf4cea7bb4cf8e124cd67b72a38a8a3288c4d58ed63258d8e1258e65172ed8449138c4e29455a9f0729a9d9e5cae62baa7969eda78a9dfe77e5c867b79e58ae62ba96e26409b1b1df98cd6b4dad26b884566c65ad3118847a6b467b32eda7af02d84499eacc1e13567a72a38a7a96e67a302780e99d1c262339424b05982491c3ce1256c424b2b88aea16584b2092a7451c2c70a1c3679f28b99a59e5caea9e5a79b1dc876e1d996dd9e5cae62baa79663a87625be67972b98aea1d7876a5c4679356c8e1a56e678f1df97d99e2c7821de96fd9e1d3664de8e1a4e06783028a7659dfc776658677b05384d59ddcb962f56773029a7659dbc77a1df96919dac0a610b67672e9842d9d8c0a62e7842d9d7caf62bf8b3d9d6c3462af836d9d5cfb294aca1e94a675338696a99d3d7d25f289465f1674b2f58fa73e98ed19d1c0ae08053734dc89464db67432968d956d1c63e1919fdd6bfdafe6d1848a6b85aff11e84966bf6737015a135052c14a9cd673f017a1359cec87e880673730985e24bc84d59ccc0a62e7a72f178a22210b672b2bd8afe317672703aa7233ce8e5196dc7920f0a5b59c7ccf6181671b01c823e9906717191861a7e06713191861a7ee670f2928ace349a2bd9c2ccaa20d8929932c94a932538f288938d058c27e05880458a3c9c62748af28a383899c1ca4e04282ae0cb67037489f8614fa0a99bfc07e2db888220666fb156a6f702181bd9bcc55e99966ef1ab86b252a66eb2b3881d9b9c01e00d81bd9a3cb7a2e08ddd3d6c95a3d65bf76fd848211a849a6f35bf79a3848e1179bf59a3e68e)) (q (ReplayFast.packedGroup 6 0xa8c483320c889d06dc03a00881b5ac2c8b624e6883a208f81ac1c27e0d86b032ad8aba2af9655abfc9469216afb0fd83ee94c6af71e587d99a7ca322afa69e9356abf0f1a885aaeeabaaaf67232d28852000a72220062df0ef82e6351a2ddabcca5aabbc33a0cc80ae01d8161abac07aab9cb721076ae31e4aadf0ef87d9ab6e4b20468e3212c6ad71e487d9ab4c98e26082c1909cdd69096acf7beaacb33d86010e5c3560b787760e5629f2b3a6568a78dd9a9bcb4a3c988023cb8ec99c0e3360a98f823a58369983e702a9b51c398384ed311cc4613b51bf46f9fc218ea0d946fc6121859fdd2e0c9ea28291be301918225a88a2362881f01f8b82349881d46fcd4e46f91c260aaa5a31b8c9e3378c0aab1c6ae3dd6a5b3528d422cea22aa966ac332ca4ad065c556aa6860a00ca8ad051c8de0518195aafdeaa1259eb9534c6de1b894d19c0eabe9c0851e1489d5d9c0eabe74d85369c06abf14e853e1499d21a9beabea9b9cd6150a701a9bc52ea9b6abf7e69cee14a9fd5aaec47a1229f052f1cbc65716ab71ec86da8556ab3a098cddaabc29640651b73d8a1be46d6aab2b58aba61c6aa72b38daa3766aa309f82b1283ca0e0e96a9f255aa7a2458a6b3ec8a69aa6c01a005855613b8b261826a97157a8ddaa4c2a61d39c899b0c34a9b06a8f351a4bd865ce1e26b501f0ef82ee86581164076a8b0a69019a8dc3561d8838d9e6d1ee994c2ee353a7893a9cc068e14a6b0e4838e272aa35271cf6286f8a69245cea69948f6a2718915984e79a984416b2a981698c0ca1e8c0664f287a64da55c976a5554bf28894bd99fc98299f587f2b3987d21aca2221a624b28aa249898c942898658b351a589930c432a3c490f1df83560728956930a28e2436a8328b8966072aa81aa1ca4aaa164f71e1a50a93d830201e812daa1cd2646161a3279a1a1914d85e91998c9244ce061d681ca255891227289c69148a6e9316a83209890da9fcbf63646a7b255a40da9dc29e9216a733018d8940cc9560728a2e3f488263ec890e3d89031a9bc5327376a6b2dc8e31a99c43a1306a63a098ce176ddc720889db5861c0ce8616a5f0788269a96cbf6362640f3d8a1be07289d30e4838e274a40da94c126a94496f1b986b653741db25b81d9a93cbfaa936a57021a991a94ca569808335a93cbea2ce6537261a535a92c31e1306a470bba81da90c1028e26a3f2628d31993cab626640cb10d80c9330cf2e3f64a6b0728cc22748915243cea686f8f6a3eca64e24349133808e06321875a994838e29a8a6e2bc8fbe2446a3b2558aba2bc8fb286f8f62a8c649b2aea499a8dca6a2bc478f357878e3836a3322b91b707291b5a8bcf623eca3dd994cea686f8f6a3eca651a8ac25e33a483720d8fe5a89c82ea706a2336aa969997c74e99763e30d1a3e1a87c72e93563b336aa6568eca2c68a5649327aa491a86c74226b6a170a689a1a74c176a746a13655877663d6a0f007803e0ac6a0b16c84c1a81c742a6b6a033d48fb9a7fdefa26f8a4688069fb321a969a7dc6e61b8949da7ccb0e18269ef5f48e125f669eb02382c1a79c53e7c269e313084b22ffa205a77c432a4e4fab3ea8ed1a76c9b29059ef9a75c08e10450073e39005a4ae92a54169d30998276071893e24369cf31f87559e6c7729e669cb119a7811edc7b61ee9ef5a71e1be89c47c31f09f25a70c1ee32e8fe5217c826250885da6fc0be11269bb2de8b768af695728289ea303a955a6dc78e1f669b330da169669c95a66963978e58721a6bcaca0638375a6ac35693069a705f83753dfc7fe3dfa2fb250a2f93dbcc863db699b0a4a285247c91e28565c725d8ce93dbe5c63a58f6d6c6c7826c64f7f3dfa999a68c7fea66699f1ad93ada66ca262b08999a65cd628f0644f07288ae9136993156a8d9a63d04e0cd698b2de8811928c2ee9286987187871da5eccba24c644f0e4a44ea5e698331288c1a5fe10a2379d55a5ec94a243697732e883908ece6a08e695b8d2a959a5ccd1e341696f10c84b1a5acd5e380696707185b9a58c8ae89968c336aa8c288b695f34b9ef9a56cde63788d1e31c695704888a13dfcf6a3df6953a54995a1dc9995a54c7621df99e5a53c086a34694b1b99525a51cbc611269432c78b32359a12da4fc59212d693b1a986963558609a4dde921919fe997ac11e97a693321f887a131a4ab025a4a9a4bc816204a20201f8b6e131692b1ff9509a49e68e2046923023841da47c08ea37691b2d984c5a45c282182691391c97a5a43e1da2ab690b30d84eda41c3ee0fd857da40c9ea27b86a18fec87a8fe491b2468aada3fcb7e10768fb27a89ee1a76817a05877e1e093a9a3dc6e61b894a5a3cc6961a982f618268ef2e0808a20768eb9c49e221a1c61679c46831a1868228568e72788aada38cb762de89bda37cb7e88168db05681b5a35cf7a3e568d32e1841d90cccb290c68cf32e81ee24c49272b8882e249660f05985c94d7cbca4d76433101a60e2a888b6) (ReplayFast.packedGroup 6 0x7bba50e2dc9ee635d8bde3f68f2e01a9de20149bbe048ab6501ac06a3b54e537b49ea62e2c4f28f348073f68f2e01440037b49ea631484f2ad5a9d2021841213c9ed27a98c52ad5a9d2021a5567bb8b527619bbe113800238c8b722e29ee67b888520148f363f88d762f74053016885220189920b0803271540037b49ea67619bbe77880028809ee1000c05211384f27b49ea6314ab56a7480866968f3a394830e00088527b99ec72dca50d696c05213c9ed27a98c52ad5a9d2021a5567bb8b523b588526969ee5761ded27a98c5213c807a9f99ee62d0ab56a74a5567bbab7e11384a27b18b9e35d8bd23f58ec69da9d86ae0c23e9176b7f13cab7b01e8411a61c5fa2ce5ed3149850e7b440ef2e780a7029a985000c0ee000809e081a45e7616b7713c8b86943ab73ad5a9d17cecb9ea615ccf01fa4e93e9cfa62f65ccb35c9cbf72f817e061965d730cd7235e9f3972ec4f2ad9ab6aadbab767298b7eadc8e32025807a72e84fe7789ee26ef82223739eee265ab7a4225cbf506818e4ce5cbbadaab6eaddab6672e8dce7335cbbadaab6e729ab76adc807a6e0809672e84f2ad98b7e38c9c76265a666113ab7e422822e72f8cce3359cca7308b9635b8cc1adfcd0aadecdd696e5ca7ade9ca613d9ca1adec52213f9ea5addeb7614a84fe7b66b7772c84fa7296b7313ca8dead96b6fadaab667b49caa1449ef63759caa1429eaa1449ef637384f22df8e32779a8de7c3a5ba0259efe265908a05f81865956b6b13c81b9ad9c4f2ad581baa746b57ad585321469ed1ad5deea13f9f09a74dcaa73185027296173046a171687ce1e6874f6707c900d274cf663a789d19fbe7ee60764f32948d4e93c6637ad594bd96ec09698d5c5b1d4a5b91e9c7a62aa9c599ccc1e69cc48e720988aea7488e5ad8c1526e76b5f0a6899dad6cd26292a361ad5cf723d8a2f9a85cac6a856a33060aa3239aa4c9ad4c02606c436f2b1829a0db6b4f304ab2dad2ca528d86407060836a1cba405ad1cace2ab5f3786f987561ac8461ff895e72f986a7cd56cb362a36a2f296c9ad0ca5aa296b3f0a9a301ac4c2e60eea282ac49769944c796296a511acec5327106b3730f88c18e7ca528e76b330b8a2918f1c3468f16b2f29488a1a48cb86a486b2728588760ce6b230fe83f21a56af32e98c26ac94fcf3b1a1fa8708afe3f3698710b8fa62f46693256a52994ec1f2167a5ed865e62249d56cb619a4920a480ce89a56c35dea22d450e1da30da69144fd14244fa53a26ba1965b58e1a5b68d468e48c868a685da8ef96c65b096ca8be895a3d88fb28ab6197865a53b2af8a3694e86e61d696d65ae834a8c3873e3a08f0a1ac96b6894aa865b696ce368a986408653b1ec830a94eaadf03487d994eeade5b58d2694e6adf38497725b6653b292918694e69c70828311055c15606c476b1da876263968cb185a0f1a17dcaa0829bc1039cf3a39480e5a10cae6a17657b95e9ea9961c51a7d6657b7b4850a72a40bb21c80ba210491b0fc83f617043a30e8891993dcd4e92f4fbf8be8a2e2ae8fbd931e4c695fa57a80d64c77e19fd61409f61895ca2a0b3aaae88dc6429615fa72928ace90b542f121846e7d2542b187864a7e9542725787fe21a49532098952072a4c5508c9caa718e81504cac689554031d28abe8754cc30148b4621489962018cc22f653ef5ed97ba38797a94f4cd4e1a753b788ca3d201d82c14ccc7961f353031e1aadd423eaf20ec508b42293ee423933289f87864c08d4e0bb8a5a8daa4be4ddc6a61a7a1ea3cc844200681320cd530342293ee4c093b61b793754ede27e3538c0a93d53531d487cd4ccd08e50a942642293ee384a8c9423d3324d4908e50a942642293ee5dd8e1250b508f42393324d482e642293ee0ef8a5a8a4833a01d82c21e4a5ed4ccd3b64f487760b7835642393321ad838a50a8e9ea10a13e87c942d423d3b61ac9301422e236509908e4228e1a387942e50a8d468e4a3be8a68c8650885da50489465008a2e8be8fbf3ef8af188dd4262af933136de23636da4a5a10e842423908a8a6504f413a9d98c6cb6636247c30bf83ab0eaa31a0ed47b71ed87c1a86c5de3bc8ece9dc68e31cdaa193b7cede3f368033518e0d9dee8e226f9efa291a4612a6c9862628a962a6a8017b7cc1e9de5a33233884e200463718b86367b046fb1c19f261be87127b65a2f68c99d23879a2d1c1c6fa1c19edda0bc0c611280c22854883220ab21836e82e4fc4657009801604c4653157a7e518adef61149ecd188c62a194a0da195862279e462b18aab2e7f786367e96b2f189865a7f0462b7829e0e18a9e29836c65279a86327a24653197865218ba0d9acad48e38494897a0c0260058129019eb2a019806e7a06b2b783806a7f25c4f0539c4e3b8c1ce3998ee1ac9c42e00284d5aafcaaa0ed5c4b32c977a712633b0f1aabe8ce6b232db8c15ac7caba258a3ddac6ccba3386b170b9833aa29ab13093ab0f0d683a5a8ccf6286f8346)))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c67a32fa24e26b8e86870872e2aea4e23f887d2384985e0d2a37a3a0a21686f8f0a3eda1f23f48af26099892272901e9068de93a1ccbe89389ae1f7867a3c18cbe89389ae1f483be8708dea3a18fa70d1818261e8e9e885a75a18fa3793c1c67a2ae8cbe89389ae1f498ca28c8f067bb91d20ef8fa62bc51d332fa24e1f789ad3c1ccbe893a55e26b4e879579825394cd3e368a1f23a18df919ec67a6309302394467b32f98c64c0983a47591d247695da62d9ee26164397368877a34f968e84f903637e8f1a8878f123c185f60b7839619e86ae9dc539f92f8c0aa968c6e3288cdd4c0ccbe1f4982257687d24c096d21e182ee32f98c60d1a55e1cb87da61683c6368877e4e798823c6903e85b872217c84ca1a78d3637e8c8617181c60e38e9e885983d620c3463a4983f8de98a1608c9ae893a386302a62d5b5c1e213a85c1535ccf684e54cb1e187d929ac1caaa0aa7a29a54b73528be636554b33528d4242b51af46b9f921189f4d46bc45611ea01142bccea9408ce542acb8289e4fa732f96da3eca1be91c9861393e2b20c447d332f87d226ba24e393a41e3e998b6576a32e9168d0a9b098593e9c7d226b8cbe38686d65354e4f32fa24e9c387ee3938e1a47891d9393ccbe893a70e1fb91d24764deb32f9bbe5b547d31ec8dea03487d232f84da1ac9ea5136cace260a70e349a372362a1ca1fb8b6e024aa0e2808d4a350aaa22cea34a1364deb1f7872e1f48cbe37a94d642b90aa7a9944652d91da0d2a1f27b494c937ac6b21f444bf12f93a51f4c7d246b91aa32f9eee37a91da60d94b228d95be608a26a9b047d337a87d23938fa655d4e4f1ec878a393aadd533c60a1a74e4f1e28cbeaa19ea687093a239398814e8c3c21f64e4faa18e4d44fd3a62599895393cabe9519d8670a93a137ac7d260e96d239394ceaa18de9393c78a1ecaadd1f4ce4e60e87b244faa8603494ce62d8cbe631985a1df87d21cb988e576513f37a94cd393ccbe44f8e4e60f94d662faa861b998c960fce4e32f8e1260f9ea6957872e950985e2af877eaab583faa194ca61583569198e9e885a55e1cb95d62afa3091f4c7861f44e4f32f983e7a9a55e2ad872e9508e4e0d183724048e8235ca1be914583f957872e60f8e4e62ba30289acd0a91d58af3dc8f8286f8e9693595e291995c1626c95a89a583f28794d652d944636883561df94129b08e821878f0a85b513f32f9eee46a91ae476913e60d51db2b38a4a349a3c944fd4b2610a83a1ec89922ad80d256fa2f2aa24fa744f94753b8c3c61f74cbfa6d8cb632f4e4f2648fa532fccbe387a4ae477a392476a3a636a8e0a1d6a96a60f8e4e5af985e5b583560b7868a0b14e072da8e05393ccbe3b8989aa0f8cbe26b8e1e47691de393a1b9626d8ba387a9b53b8ccbe351a4ae321a35e872a36a8d894ca294988a8ef989e6268ee262b635f349a35d32fccbe630a46a3944cbf47591d292b8cbe351a36a53386d626ba25290469b7a0f89ad927c3c692768033268c4d9e8c11a0f4676b0ac89b19d2c02e010830684b668f50b9bf994bc3c61f643870e18fb22728af1946c3c6a6d4e07351a8029468e05944cd4694462631ffa2613b8caba3b8589b3cea52e256989998be32e576655393a8dd990be70e3498ace9a3a42d8cec9768ce64e34798e1247761c395095d97c3e21e91c4fe33f891d97c0c03a010836294d5eff25aa4e17bbd82660e5ee71cf86997b8e1f20d2873e7b4cf1a3a494117a9e55a5335de32c68c15509cac25095d8b99984163775d879568e122af93a662a986270ac962a145bbf5b68e125b45a5b0b28fed623cac6aa25883954985d609d83e38498413f8d1d238491e13f6cace36aa62d3e9c29e0a595d53cecf3a25398253ced88e25198813cbcaba2bc4ee3a8ba2f93b5cacaaab44db1368dd9394c6b660e4e4f89387a21aa983d1a2c93e3384053027885203aa5da2f740037b480020148689330c08a70a4bdb2dba461137c14e23e8ee213740a72e78472029405301480021408b8a7bf405300085027b480527aa40e7027805a2d5884e68c821a039405301480021409f06000851a314a9d213c9ec5014c002146850213c8052214884a72a9bc27c0825a06e4807293a2bd1a2c5027aa406b1939ec1014c052000851a1409ed201a9eaa1339ca901ac0027b4868a012805a1138b56146850213c9eaa6f0a556128806a7c39eca35d8b9e3e9a1c11a2c00214685027b484f22018b9e7aa9caa7b28086128a5567c3864e187a50e7799ef22c3828284e868a0b082b22938339201c44e2d5800214685027b484f23939eaa72a806a0219bc29559f0e35d8cc22f688067794e4f1138e52000a1c23b58fe2393844e00085027b49eaa7b2ab6e12882069e89bc13b5c44e2d58bd5394cb569d2406b13c9eaa72a9d8a01eab81014c00214085167bd40037b49ea631484f2000ab767bb8412023864e77840037b49ea63949ee22d58002211844e31484f2ad5a9d2021a556) (ReplayFast.packedGroup 6 0x7fd852275f538735ea0c14c6c59e1f3530308a85ed299c73e5a382a629951e70839b81478e84a4784e3f13682b9276cc0a337485f250882625f8ac21ff8e3e3e189da3d58f423da885d478ca4a90b51d701082c1474cf7a26851cf6f784667d251b32ba81e696d8fee46c8a9e0d789ee284a82e2c58bbe472c4ee17151b3079a5b616e85ca0d7a3e546bc2e685c51ab3028ce944fd03a3daa2f943bd3a68d395e142ac94aa8c4f3b7ad9f1537ac2e607983a5239dc1a9cd485f21780ce2394cbf0bf8d4e8fb4c2f353a4b928fca3e8b64bc798ca5552e0c3f20fb84b521acac65db48632b281820d1886285647d330b8bc503cca221ff894220980f119ec34640444bf024a3f9036ccbe1f484be296886a8daa32a3538b8219e9842036a49eab140db21a80da12fa45a8cb467b12f87d221aa36a3538d8a296a32a2e0867a38689ae0f1833a042a49e3dd978a03687da1d68f3a37aa70e1fba4ea8fe91da33891aa46c8c863944f3b1f48b8219e8e1a26b83c61f6875a3b8872e12f886a3628bf68da8d4e296a32a0cea7b29f9810a8a482929278f765e28d4a03689920b0803e010a3caa96a34a29f8dd63ce91aeac58cd231384ca42a984a5b2984d42aca1e25f8abe2b48da20d287223c48f1a3de8e923e4899e935837a23296c53cec86a1f484be296a32a19e8e1a26b8b820f1a292036833a04289920b0803e010a36aa96978a3538a0a24f8f3a90f98527b89831407c73e0d298a687c4b8312f87d221aa36a353a45a3dd8b821ab93852e0c86a12fa45a3dd87d28da8d4e2e090aa40787ee9c391cd42ac86a12fa45a3dd87d28da8d4e1ab91a9407d1da37ac6ae60d4b832e0867a03684be21a8d8a32f82a64078de92e0c4be21a8d8a30187d28da867a25589662e09885407c67a036886a12f8d8a30187d28da8d4e94a8fb23c2901e60aa1f2612501f19e80da94a8fb23c282a624d886a12f87d28da8d4e1ff982e87c984d37acc0644f989624d87fe62a486b03684be19e8cbe3428d2621a8dea4e998be0a9a48644f895625990aa62c4deb19e80da12f8d2621a8dea4229856349873e0d2901e8de989d407cabe3a0a2163c28fb687c8fd260da27e6224deb19e80da34282a6921886a24f84be19e87d2207a53e4e5895a4e4486b12f8d26342867a1f48cbe407886a01080224798dea473501f12f8d26342867a1f48cbe007803e47891ca37ac2c23868dea26b872e0f1a85a407486b12f87d2296886a52da22930cc2a6921486b12f8d2634280da19e8cbe21a88b630c89ae38698be62c98aa0a9aafd30cc7d230c8c3f0b98fed30cc4be3498d0a036867a32f8c3262f8e866184c3321a8a7e36c8c3237987d20f1872e3128c3e2a28a962c584be3498d0a0368a5a19e87da3388cde1d690ee3608c0a0a494caa0b85c2093833a0b28f0640796cd3c1c346935a1ce0e2486b36c84be19e87d221a8e1a26b83c637a8dce37487da3c190ee9588db212f87d24e78ca23dd8c4e13a859e164ab066b49c562ab8266263976943bc3c62c58a5a92ca292619a232a27832a28182e2a0b810a5da8ca25b5501f1f4867a38689ae0f180da0a9a3023dc8f823c28e9693596ba87c94ca5ad4f072baab42263a5d13a1ca1e9b04deb1f4867a3868ee226b486b12f8d2634280da19e8cbe62f82a68c08be23ed886a37498aa03684be19e87d232f8ee28cba4bea55a692625486b32f867a0368d0a12f8d2662f886a0a9a3023e08e962878db237a8aae0d08c6e379872e4084deb32f8db219e80da1f484be296898ea2996da935872e31b8de521ac2a68c08be23ed8a1e2af8ae262c8af225198a9036c4be3c18d0a036867a32f95e238689ae1f483c643c90ee47695d62ad95ce3a1a74289ea4be2f295ca3dd895a1ff886a033a3d237a4e872968a12353a49e3a14f071f480da19e8cbe5788e1a26b83c643c84be43b91da575a36a36298669248bca301829203395ca62695cd036c7d212f8a5a036a45a4618e873dd8deb1ab95bd036cdea12f87d229694b643c90ee88a8c6e34291da575931a5708e86327a43e25a95ce572939e3dd8cde0368bca5094e8719e90f212f90ee47695d62ad8a1e32f95e238689ae4c687d2574890eab8957537ac4be1f490f243b8d0a47695d64c68a0a9d0a27a92f8bca5728f760369426573481f296a27a3018a0a362889220788a112fc67a3a18e1237a8cbe89389ae1f484be951a33a25698913a1ccbe89389ae1f484be0f18cbe6328e8640744bf37a8cbe19ea54a12f4e8732fa24e53289ad37accbe89389ae19e87d23a184be0f18ee2870872e3c198ca6188a320d291d237a86b69a7869a60982928a198bd474ccbe89389ae1f4867a3a184be3c198ca0f187da1e2901f1ad9eed3c1c67a3848cbe89389ae3a184be1f4a33a6248a2e8708ee2617834a2af872e0f18af23ec8fb63c2a21687c837250498260a4a28662e4e8732f867a9518cbe19e8aba3a1872e8708f06632986228c834a3f8caf2860a379)) (q (ReplayFast.packedGroup 6 0x4ac903244a89560b1911940cd2ca29a91ae07282de4ac91d647f895640caa9e0b18c864a08c064abcc7e33751ff91c8e9e84fa1f24b651d7008803a06b80da05f874271b51af439917e7b888f540fe83e2194f9700e80420d8866e2198f9646b875a40f51af5dc91ad46fc7ca5dc51af3e5803a0108362219823a19b8a6a40f518b5b49f8a7d984fe738503f1fb80221fd8986010803a2c4a70e3738dd21d48dc288182c206b8aae281a2921f289fe0364f9700b866e00e8202219804208e866629687ee0088b2a362a32a9c3875213b82c28a483361f2a7b216e4f432808d8d3cfd1be190942929ac7761de917d219ca66366823a19b907a219915a0b9a19644287ee9c39ee24974867499895629687ee1fc877629a924a301889e494910a03390a908ec66e2968a66366803a00b823a41e91f2a18982e45682020f49a9d08ec66e08e88661e1920e41a8d9a255875a008804200e802e85791f629a8f41219c23a19b8d9a008804200e802e3cf920e41a8956aa3a15eab8921e47d91461df8a6908ec66e2cc80423e5aae22198b1e00b918a112906a4838d9a008804200e802e080914608e877e962921d08ec1ca2559daaa9e846e11882393e5c66e3668022010803a00b875a1e1920e41a89563e58a120b9a27a4518a6a47d4f9719b878641a920e1d68d9a008804200e802e988921e36891fa2748f431e49145274caba22b89562b5835607289d2a8e89c23e24f3f2cc8042219466f2998d9a4ab92ca3cf866e94b875a0f18022010803a00b9bf653291f603d8a2e2538f420b282e64518f4792d98753d0c3c61fb80228a4a70e47548670bb8d4e533466f3668a664ab83c61f68d9a29992ae19b98261e586ae469466f19b88666fd9281219cd9a29992ae4b28f3e219866e3668a2e253879223da4b661e48f71fb91fd219d8263d0466f19b834a4ac91ae3d0466f3cf875a3668a664ab92ca19b8da221980ce264802201082c2287897e0f18d9a8a498660b2a74260f8bca23d93993d0c6ae43a486726483c60088042219466f2648d9a29992ae0f18022010866e219c2c20ca466f3668a664ab8f3e047866e962928d19bc99221983c62f2875a008804219b82ca0b0a291219c3c600880429d082c2619466f25380ce287897e0f1976e2198f423d18d362f8a36a34287de8c0872e0a4a292a168a0619b8d9e3749f0119bcf0a19b871d3cfcd9a29992ae0f19826532982a48348f734f88262b588663cf8f5240f8f9623d8df960ac6ae4655827296a4be284a49d4b2d2ca44a8ac645952831fba70e4a0539b0f1832aa16811e45752cb2af8ab644652b30d5834a43952af4ac92661fba70e497897e442834a4b28f62494aaaa4aba2f94b2d266253a75649752b72aa8dd94acdbf649252af3678da2321a4a649d4a674ac92ae29986d636690d24ad92ca3c392d94b2d16636888ae0d58ad62b0a2663a7a15aa6a920e4258d4e8e19bf68da8bca4a18d0a03c52b7299929d4acca661b590d22baa8621aa920d46bc3ba46b52af299917147fe70e45b4a6729991fe3868f0e45f51ff4ab87620d58e1a49e92b23c391fd4acc2c60b282de988921e353a4be1b491a54abc6d629990a60d587621fb927a9c38e1a43390e20b1a2a60b787a242c4a672ba86d6386813e47f913a438927aa18a52a4878fb23ed875e3c2a21629952ab0b9a621495c7ee9c3983e4224f2f2518f2d48cc97696651ff1fba70e4b251671fba70e4af511b1fb8022010803a00ba70e21650c72928d4e84b4d9b4468d9a495916643187ee4ab8e1e2af92b29c3927a4aaa3de0a68fb6885a2b648c51674ab8d9a49587ee446939a4ac982647f8e1a4ada6229c382e64aaa84645958274e692b22968d9a49589861fca8429b2539b3668e1e495529329389b149fcdaa7c04d9b4ab927e47f8d9a89492b638492b149fcd9a1ad92b1421e67a186a895366e84a4aa983a47f8d9a0bba32a4318d0a28a908648c4d9b48c983a47f8d9a2789186342a84a4aa92ae28790879b09119366e84a4aa983a47f92ae4219166609984a89492b61fb8b32010a862431923218283561df93d236687ca4e6508760e91fe353a84a4aa982a60d911a29492ae42182a649f896624d87fe4a4582760e91fe2cc80421829826459878a613c2fe4f4584ba128022475584312baae960ed2ae60e86b2431583b60e92b648ca84a4aaa2de98891660b283561dd983f49e82c560ee84a4aa911a7b8923160dc3c29cc58330d1a5e661e582f353982b2ba82fe84b582796292b61fb8022010a70e4aa923244682c21df9ee20a991fe1e19df1608cace26c576f28ba3755b6d4c633856d73068b5a316a1e29cd56d35b48522142a0395b4dd2613d9d095b3c742a694c972a1a891324cc922bf8c955b2c6e651b56c75a296bb10c86e256e56b74e58375575cabea1455d38638de5573c6e21b994ad572e632ab955772b3a2f68af87ee2ce541f005801a0d85397063817e507539309781b94e1cd724e18d7a) (ReplayFast.packedGroup 6 0x3d8e12a0f913908dc0f608d86820e086f60f1aaf50e0c68208d80f6366869a1c08abe28c9bf60e08e1245f928e487a472253a4b51c0c23630f80f51a6e51a1a6879a94b469b6fd86b60d28a32008804200e802e45191f6253873e1a6a69e48182922938a651a0c70603d82360e0c78694b42370e082364a7438308d8d9a0e08f4e1c0875a5dc86811c0c95628c91122af8af23eca40e45846f738491391a0ce124a9438342082373668382295a15e1a0835608d8a32384aa3a3cb909e3eca87e40c42370d588ae44a9096465818225281ca46d8e6a08d46831a08f4e41846831a08f4e45c46831bd8382295802200e81b236688ae03d80de2b58b3226180421fc802e28c8aba3cb8fb23eda2161a090e62ba87021c283428998f4a216470b254879a96b4703368977644e46830d281828de9a6e69a870a3c89cae1c086061a09cb51bdcd9a22b80f62b583be4ac90e645c8a323cb8fb63d2a21645ba37a899872e368933245f438303d8d9a00e802e25e83820ef92b208086f6439906245791720608a3a3d2916d1bdc02200e81b222b87ee1bd894a07291b671c9dd63ec88da060910e3f491291bdc8ae425907e28c8e123cb909e3eca1be3d8a472242906a321878d0e0c97a36687ee00e802e1bd8f520e082023e2909641f89468bf4f531bd899225e80f63d48f5e439915e06098693d7ead603d4f534189096384977642746f725e8d9a3d48f5e366803a00b83820808f8a41790962af8a322518e122bc909e3ec86f640ce1be91c90693e2c94a7644f5f366897a3d28f53008803a06c92be448908a251a3113d2cd9a1fb8a4e2b389b20a48f4e418894a3d24f4fab880f53d2d2b243991720608f4d254e28a254474381aa03e1479f6d03dc74203d4a671fb98211bac3ba0b98a6508ec3ba0b9978903dc23a03d80de36692d244c834a1cd8f4a4b186ea4268956a1a81824a846eb1fb9bf696490da1ba919d3d2d2d23a886aa48586f6a1c4ea32918a6b1fb80220108ace9da4a671eaa5a928fc3ba9cc49530b9a941244cc7e036490f22b89422b2a9ae0638f5d1bdc9861fc8a4ea10423b03d80de08e86f5219ca4e60846f703d80de36686f61d0c0f63878e164b6a46a1c1c6b648346f74b491764a2a87228b83564a88f2e3eca1be91aa15a485423b08e92d25afa87108ece1e38596be4b640f703d96be037a82103dd15a0d580f641e80de49b8d9a4998a32a8e925103dd266037a87203780f6366926e5af915a08e924a2098a3236a92523cb8fb286f8f6291ca47aa7e91f108ed18e49ba6fa1bd90bd03dc0de49b8d9a1fb80f641e926628ca592492894ea1c92522aea4ee4948daa1fba592492882686f8f6291e8c86a5a823903dc0dea089266037926e366895628c80f62bc8fb286fa46a08ed1f291c96be45640f72af9109037c0f63518ae6037823a2998d9a8a9a4ae1d68c861c19266434a25295a920e45ca74a0b4835629489524a1470703d80de2998d9a92b8c8636a8d46a0f891204f91590b2c34a2afa2ae05f87429a842bf7c987067c540f70108b32182823a0088b1203d90d2459899228a829e0af912a0d286b21cfa36e4838d0a35388fe8ca8d8a8b8841d03dcd9a08e80de2198d9a037895608e87ee9c380f64338ab6428834a0a9873e3a840f736680de2558a664b280f6a14910903dc9561fba70e29a80422cc860a2558a362438022010803a00ba852a13aa764398a3e0b282d203d87924f44a3f342a3de3ee8e7a28d87ee1b78a3e56590ea861910d29ac022010803a00ba852216486743892da25595d644e40df08e8d9a03792ca21990e242792da44ea85225392324a34867a0f886523fd086187a679219ca6641e823a29990be4998d9a442886648c9249219c7ee253a70e21940df08e8a661fb80de49990be41e910a49e92329c3886649248bb3ec8f2d219d25e0a688ba24d40df29a88fe037886636692ca008804200e802e3d28f521e487864514f53008804200e802e4e890e6451a27e457894ea144f4b41a906241787860bfa27e2ba834a1f390c641f872e422894e0a68ea3886a52929ac6b221948ff03790963e59171037c86636680de3d28a6a4b28d3e0b3877e0d58da22b5916625f8a2a9198e9e3a88eae3e28f5241088fe37e4a6b1df835629a4f4b1df83564838a6b28da37e86f92ca3ec8a69037c0de5324a6b49e8af1037c8661e1838208e83ca9198ea23d28e9e84fa216353877e0d58da21f3872e1c8871e13285f21a7869627ba32a36580de17182523738ce1037cbca10c92ca366802200b85b2334a27e04d826a05d837644a90ea44380de5db486708e905608e886642c8a6a4298f970f0aad529ac77a08e90d20d582de1fb927a9c382c6433486708e90d236687ee1e19836429835689f87ce430872e28b894e42892ca2bc8fb6885a70e0dc82a6433423b219823a0ef984aa16466f9c382c108ec23a40f8a6a19b8f964ac802e00e820236691ae0b79032495909540cd1ae0b78a6a))) (q (ReplayFast.packedGroup 5 0x26f4383908935e07742370d1838d08cc232037923908cc23608c879a0e080de3669246216923248a485b2518fbe321a4ad0e0cd9a08d82320e0879a0378ad61fb8e1a48992320f0a70e48a923628b868237c9a5a217479b037922d1c0c11e8664383037915236680de08d82321c092263c383811c0d23248a8a2e48b8f2e3ec8fb686fa2161e690b61c091011e6e52e1e1875a47aa3e2440470b2bc8fb23eda1be88587030a5aa1e8f1468328ba2fa3d888b908cc2361c0802e00e82021a080de36687ee1fc870a25e8a52301889e0338232072915108cc9561e6916223d8aba28790e62bc81823f28e6e08c479b1fba70e255885a94a879a3ec8fca44489c639b8c8608c817e4ab91c5216d11a42a92991e6d0aa255a52a3ec8fca2718e6e321a4ca06192ae43c470b1fba70e255a59a1c281ca775922e48d87fe48a470b1fb802200e916223d915e1ff81b275c90e51c0c70208d47072d28f991c0c13e03787ee9c3923648b8aba3668682255870242da3de3eda2160a7a40644047030379246ab88e1a489469b294889d1a0c0de41c4387302a38d0e0ce1a49142cb1d6987508dc0de49040f72af834625581ca24589c60e140df08d80f60378d9a0b2838243686824b8a46686f8fb24b48a363cb92a11a0c38243692a21a692d10e0d2d21a08382485a2524b891321df8da21a083561c092c625fa52a3ecaaaa4a847032af87ee2b38a4e26c873e0a4a4d63c1a216272a4810e0d2d20d587760b7a4720b18e9e4b1a13e2b391320e0a1f24b842cb03d82360379176ab8823603780f65dd92e23688d9a2b5802201090da44c834a1ac92161e282ca5e3a28a0ac8aaa0a59c5a477a6d24a888ae2b2a65e0638e826978f210b2c78a44c83c24b4909a25582ca4d491dd1a6ca363cb8fb286fa46a91c92151a0c956253909a6fd92890e0cae61a042370e0929e0e08702425912a0d2823643480f63668ad6008803a22b8aca060894a06c87061a68ea24b692be368897e963836d1c1d096434802200b812e25e92860359b951c0c0f608d8382434929e1a692da1c091721c1877a60d920d1c1c3c2434912a00880421c182b64af829a1e49df11c1ca6a27b8fed1c0c38203d8236434869a4b6912a2b2a4661bdcbce3a7469b89486ce483438308d80f63668a320e086f61c09772894875a1a68f5a86f8fb23cb86ce47e47031bd8abe38492a6251a8511bde83ea1b469b008804200e802e5dda2521b391451a0d77649f4383) (ReplayFast.packedGroup 0 0x1e6c2b2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(3,246989877151181639122422788),(20,1108698586738673324548),(25,6909078241572869),(26,16789605992469),(38,14315832778760),(41,8260456304143),(46,15833585258121),(49,26757124263),(50,6978139837763719),(52,7470928281763884),(54,88108),(55,54101563),(57,3840672102620681),(59,4229353627995663),(60,2093335735418264137),(61,3876957330356753),(62,3753831812229313169),(78,13766483845257),(79,66974367),(81,2473829706062095981060),(82,3908838338076685),(85,20841568900),(88,3500503850672786564),(90,16453806429839),(100,4829585862192536068),(101,16655527532197),(103,30646816933),(109,26217619597),(110,45162637),(112,156453),(116,3501489495608205956),(118,27835835019),(119,1876493624525753364),(120,6836920374337156),(124,6836922119429764),(125,31998184587),(126,1792762621682012202116),(140,54101624),(141,19662099986958),(142,27019522705),(146,7857888732201615),(163,23932512403),(174,55652501),(175,3429362633680124987),(177,1750392832935080982),(178,19679414073878),(190,3501489495608204420),(192,16930540704391),(202,21515020424),(207,4511883240118245018),(218,19524392069132),(219,9998206727893516),(223,6061620504050189),(224,1124773307194290624302100),(225,65360501),(226,19662099985430),(227,19662099985422),(228,19662099983374),(229,10352940700941853),(232,1182643179880373492203151),(233,11016497343630),(234,6768477522702486),(235,13078217176206),(236,13078217174158),(237,13078081645710),(247,20075359784997),(257,34279888073),(260,23129574020),(261,32928518309),(262,15691170269828),(263,30645766788),(264,923491852253352173572),(265,20210784423430),(266,20217230544935),(267,20217226874374),(274,15829951401606),(303,31327619733),(307,25411275405),(308,31735521445),(309,20492642702858),(310,65383064),(311,1025706676258529615366),(312,1125715986284492532292740),(315,31452124810),(346,62215821),(374,33484826825),(383,47802002),(384,63532211),(385,32528492178),(386,63530642),(387,33201940107),(392,16792832002196),(394,6626090876424741),(397,16789606000149),(404,16317833628297),(405,13766481745545),(411,17137495516292),(414,4087236379032089),(416,7572182309449),(417,8315763772377620),(418,62511185),(421,25549431974),(422,8776878598490248),(442,34267280017),(445,19734853335577),(446,6697972817491507),(448,13833189533841),(449,567737355584178609475618),(450,1781861442788683168281),(451,11561949483036),(464,3753621256268700202),(474,8738247345995295),(475,13215379258935),(483,34288009911),(486,4403268461768287364),(489,34273575071),(493,25550733377),(496,6768480745239704),(500,2272956331818542517910),(512,11406618723912196),(513,16797136160921),(514,28493287044),(515,60140233),(516,30657319109),(517,28506688132),(518,30654171780),(519,33474843289),(522,22726395913),(524,8178677567555720),(525,16386294096526),(526,2198916836179791387780),(528,15833181032070),(536,1389399799974607377),(537,28639834772),(538,9998210889430041),(539,4439755275993715350),(544,8741766837915785),(545,28494066265),(549,7332188635869841),(550,15970888681608),(553,8988879797453986),(556,256661320673644413977103364),(560,31461054090),(569,10386267629963785),(571,5119505434087799316),(575,32795871380),(579,997550031683802380826),(580,121388),(582,62473870),(583,2273262788112292355734),(585,16933634019990),(586,16383207118022),(587,14321487285390),(588,16383207117966),(589,6677218756628),(590,16383071587470),(603,13218607067712),(614,11970670340647492),(615,11969020535539732),(616,11970670340647444),(618,187185),(619,25814925356),(620,15147331848340),(621,32805040788),(622,16796599290004),(623,16797136160916),(628,1127001570016834108945),(630,33482725545),(639,4259257241962576941),(643,13696692466830),(655,24603603601),(656,8736602387934743),(669,7786519121491432474),(678,4295746193206367394),(700,24202299093072),(704,7011619336587609122),(715,61695643),(719,1967305861525428264),(736,60904099),(738,51726893),(740,16860746438821),(748,8213862748890262),(753,8635318493599909),(758,31325260429),(759,24755145314344),(760,213845),(764,4494115958587740834),(779,33476931241),(780,7984500744221),(782,8425243860378778),(785,33733826186),(793,6561083451713542157),(796,8530935482505890),(800,19662508932637),(804,49156775502),(805,61962395),(815,33468273311),(816,4511425704496552077),(830,41280851924197894279029089185571615894),(833,17212950832818),(866,65399016),(877,8989158037357730),(887,64084156),(890,11016497345169),(894,13449173917031486),(896,34291182830),(897,4602449396163509410),(898,34291178686),(899,34290130110),(907,20555726346280),(908,30646815381),(909,51728549),(910,24474638501),(911,65351829),(912,208749),(913,20280848437264),(914,203529),(915,10033596720490504),(916,4475982734716445),(917,8353980144229003),(918,201485),(919,8353980144233101),(920,199439),(921,207631),(924,4494186326662677666),(925,1750498175462418449),(926,215833),(927,33616402108),(929,7984500733469),(932,219933),(933,221981),(934,2092665923309941780),(937,33472999065),(938,8735306825245),(939,221983),(941,201509),(942,20149464254508),(945,199463),(947,203559),(949,2713465319602713),(950,5478632319866641933),(951,1913118077396995599),(952,25953383057),(953,217901),(960,215861),(961,1749582213826227220),(962,211771),(963,130809),(967,222011),(968,7444245549811274778),(969,39487557129),(971,24202298039885),(972,64317077),(973,207685),(974,13080634409022),(975,32798500004),(976,33484291800),(977,896327513968417192470),(981,213837),(982,19662107328025),(985,1792762621681474276484),(986,217935),(987,10043980758424078),(989,23129511976),(990,215893),(991,2183831177381321289),(993,7444104811786046486),(995,201581),(996,7732475925962986522),(997,50675345),(999,199535),(1000,204673),(1001,2291246793586653713),(1002,188199),(1003,208769),(1007,3876957477182025),(1008,220001),(1009,15965241806889),(1011,13689750181400079),(1012,24202299085329),(1014,17552105896098),(1015,203625),(1016,458919687152864287011857),(1017,16383070511758),(1023,32930355365),(1024,1750498381620848652),(1025,188269),(1026,2995972832769036),(1027,1792762621681473227908),(1028,4087236378506265),(1029,203637),(1030,1659510221278818836),(1031,4474745380420116),(1032,4087445900507674),(1033,2236333623835939931298),(1034,1968078748044876128906),(1035,211839),(1041,5639276526051854),(1042,4494186877094560930),(1043,7755433907398793),(1058,28491950096),(1059,1177662016856293062292118),(1067,4422058226711889058),(1073,8776193013542550),(1083,8948669620967437),(1103,26334344288841),(1104,4511953608862423211),(1113,33471381588),(1120,15971963998916),(1121,33484288183),(1122,6696735056362541),(1130,33482186921),(1132,3483476473101237905),(1134,66967784),(1135,34276211361),(1136,8389986461243046),(1138,8389986461228170),(1139,1736990112672209195556),(1140,14820604479842836),(1142,33476150434),(1144,33476147362),(1145,2887238926039522824),(1188,15146924716692),(1194,17556937981593),(1197,32811104411),(1212,156459),(1216,5479231485656453133),(1222,25953392271),(1228,66945724),(1236,50691245),(1244,3716886976109236240),(1245,595950478896637908510649488),(1249,8600951756747309),(1250,23123227661),(1251,2093475991198667276),(1252,28096676493),(1253,8946743038458381),(1255,17137232331929),(1260,6413458584386061),(1261,8775501783052946),(1268,17136699139222),(1275,17068244104232),(1280,3417358248720916),(1284,19527755643418),(1287,41498245),(1288,19597013317151),(1289,2093335253306581512),(1291,6626091413295625),(1316,605513308098220364005706884),(1324,4494292636231894178),(1325,65392344),(1326,4186388964260782212),(1327,23376050819604),(1328,7294181519731857),(1329,62212749),(1330,50687648),(1332,17065555548201),(1333,32931145365),(1373,4404043690497125026),(1393,1163827537165161588665478),(1394,8213106028531877),(1395,17477335579769),(1396,4259611841992947874),(1397,6676542143001),(1422,17488083451932),(1424,7261737586039324),(1443,11056284949048861),(1453,1343497416145286859078170),(1454,8949428622258716),(1455,130719),(1456,17554933384354),(1457,8953897546480668),(1458,17475181277724),(1459,5119330199421596689),(1461,3912961640909321),(1462,31998429837),(1498,3500503712831706249),(1500,130750),(1501,66945695),(1502,8989020060222626),(1503,161565),(1504,17554119163042),(1505,7331702757995153),(1548,1173118641306393655828),(1552,61164169),(1553,30654171797),(1554,65373845),(1555,17136699139231),(1561,33193800340),(1563,23123008132),(1564,3811453721503374023194),(1565,19662099986966),(1566,19670830431773),(1567,8812889621500057),(1641,1958964513591634729536),(1671,17471690283073),(1675,8953900640042062),(1676,5840507096467247620),(1684,29973614633),(1685,20899189512232),(1699,16247770136621),(1700,31998186126),(1713,16034767653517),(1715,8953893373379096),(1724,15349720893485),(1727,31197055017),(1734,6767923448282655),(1745,32798492693),(1746,16247776430125),(1756,16387094944909),(1757,16309645560461),(1767,16305880372356),(1769,539357039721086848620578),(1773,11839114384521),(1785,17131724417160),(1791,185137),(1796,4458087161577702562),(1798,151333),(1810,4601920599122347170),(1811,2002345645007969798),(1812,31456581261),(1813,23124581002),(1814,33612202669),(1815,13078217174155),(1816,61196988),(1833,5992634760847917),(1838,22859030573),(1839,17061789063693),(1840,32810025081),(1842,17061788277261),(1843,31862131337),(1868,8175715634696237),(1890,25278107813),(1901,3752000702277491721),(1912,8742454443479208),(1952,11565311006345),(1969,31317904013),(1975,20493045356047),(1976,8738797547037),(1977,4263367760689690),(1982,16797136956052),(1983,31998186697),(1984,17209723291294),(1987,57594899999),(1990,6128983214411520585),(1997,28389473532438),(1998,4229353627995654),(2025,4494185912330713250),(2047,8601227446249517),(2064,8175716446294061),(2079,4403832713892646957),(2099,3806589404092940),(2101,16380515141742),(2102,3609645009848277568),(2106,16798737560114),(2124,20036262538),(2125,10280714513697284),(2126,32528492181),(2127,213819),(2128,31586339477),(2129,8811378329066123),(2130,33340059743),(2131,19670830431770),(2132,8738251655381528),(2133,17068247822456),(2134,19662508932634),(2136,25543124622),(2137,25028545501227),(2138,31452124827),(2139,11056284949046301),(2141,8174200023962150),(2142,54366879),(2143,54367433),(2144,181021),(2146,174877),(2148,181077),(2150,13833189533832),(2151,25549431977),(2152,65392839),(2153,32805857988),(2154,4511425704489727115),(2155,65383081),(2156,12529533252161),(2157,17075369240229),(2158,17552105897122),(2159,211743),(2161,4474334490777649165),(2162,33484826837),(2163,147229),(2164,10104245042033684),(2165,1659615777616837140),(2166,53303467),(2167,203557),(2169,26486067365),(2170,64317074),(2171,203589),(2172,21594976841245),(2173,207629),(2174,199467),(2175,31317905573),(2176,52529829),(2177,30646815364),(2178,14321487285439),(2179,153383),(2180,40815056936),(2181,213789),(2183,219935),(2184,156455),(2185,20280848439336),(2186,8777776389260450),(2187,130806),(2188,17135753573012),(2189,1588262009264945686),(2190,34291176167),(2191,17137095488148),(2192,130623),(2193,174879),(2194,2092913033848825864),(2196,66945719),(2197,3242811717335577),(2198,5660817894048296474),(2199,61922921),(2200,850138490570293909512),(2201,7516303142908367898),(2203,1478266332063900906001),(2204,19662509981206),(2205,33482186953),(2206,65400009),(2207,65376951),(2208,11016496292491),(2209,14661852410516),(2211,1750639124755791386),(2212,17132664728724),(2213,8988677133927586),(2214,17556951106722),(2215,4511919250467030178),(2216,7048439730082438),(2217,66974398),(2218,6836922120737924),(2219,24202295917081),(2221,9998692604721684),(2222,47802005),(2223,16797136956100),(2224,10315903189158404),(2225,34289608370),(2226,23125371533),(2227,8989294401258658),(2228,16661983364258),(2229,66952849),(2233,17070924280404),(2234,8777913827689634),(2235,25546005615),(2237,64083676),(2238,22967089928777),(2240,23380216818196),(2241,26759229106),(2242,9998691925767193),(2243,19528694905369),(2245,2180108357854895044646),(2246,33484298981),(2247,17136699133078),(2248,65395941),(2249,33484295896),(2250,65398935),(2252,2300843185038520583330),(2253,45665790493),(2254,27028435601),(2255,33484299964),(2256,66974903),(2257,26749511816),(2258,17279518606498),(2260,14864921996309),(2261,13834129842830),(2262,4367839247170372770),(2264,34290919640),(2265,15147331820165),(2266,33484826777),(2267,2092772301059929108),(2268,65383060),(2270,9997661133616145),(2272,34291162769),(2273,33481125529),(2274,14868009003144),(2276,66972910),(2277,5174429134292276250),(2278,2143214869714853450252),(2279,8777841881485974),(2280,8742729321386152),(2281,17556680574114),(2282,4439367835580984991),(2283,66940575),(2284,8988467476915362),(2285,5921439235773062),(2286,4403621339513583778),(2287,66972879),(2288,4439684908055106198),(2290,8777705787065506),(2291,51730597),(2292,17135753573000),(2293,13078217176217),(2294,63530635),(2298,23130348164),(2300,16380784890510),(2301,469962029316103769843634822),(2302,31327619716),(2303,31865277077),(2304,66968766),(2305,5119507912283400209),(2306,1006502200585045155844),(2309,32935873156),(2313,8353980147661466),(2314,19657938711054),(2316,17551302427810),(2317,20440225412),(2318,187241),(2320,2236207380934359090338),(2321,2309849960698871880324),(2322,11839786261130),(2323,1425851497592925201),(2325,20440223364),(2326,65398953),(2327,11839114910340),(2328,30654171789),(2329,19670831480345),(2330,130743),(2331,33485057203),(2332,38401764895),(2335,8949357888171032),(2337,7984500744212),(2338,44911245),(2339,14864923570824),(2340,33193800328),(2341,8705686429578363),(2342,24202298038801),(2344,13837221048980),(2345,34291184366),(2346,55675557),(2347,66974446),(2348,11635106588817),(2351,33484788377),(2352,16937521868457),(2353,8316453934626861),(2355,5569593227885592),(2356,34291182799),(2357,9999035523676692),(2358,13837216852104),(2359,1968078748045682224273),(2361,14868010840712),(2362,31862131332),(2364,33472999081),(2365,33468273305),(2366,27022149768),(2367,4601179244536607380),(2369,22725857415),(2370,31186571940),(2371,30646815373),(2372,8989152121275545),(2373,16036109831814),(2375,1921998826287517700668),(2376,8947708620717080),(2377,34280152771),(2378,47270111824),(2380,25278370980),(2381,17209723291290),(2382,3500820992538517124),(2387,17483233011770),(2388,8812890154961540),(2389,32928516740),(2390,4584394785862998040),(2391,50690231),(2392,32928516757),(2393,16383071587487),(2395,4402139599398264877),(2396,4401504215877573157),(2397,12942121703469),(2398,5992634760847405),(2399,8316453904472613),(2400,25278367884),(2401,3068225480511735821),(2404,27029230225),(2405,8596687921633829),(2407,2310066204542041142410),(2408,64059565),(2409,19662099986969),(2412,12528158519831),(2413,25945781393),(2414,16797136145029),(2415,4583128831501838390),(2416,8951423499020342),(2417,31736304273),(2418,19364385929),(2419,22989052553),(2421,14585606481978),(2422,185097),(2423,496791068624948602080260),(2424,8313688345028621),(2425,5173551107811849236),(2426,13834129842828),(2427,25543392915),(2428,5174429134292280346),(2429,33350342356),(2430,8947292136814616),(2431,1755508912484799240746),(2432,15969947823752),(2433,7472646132669576),(2434,31998448297),(2435,16243072505901),(2436,17479216169535),(2437,3500750621911618697),(2438,8177439543233672),(2439,8388202041261710),(2441,8600134121500818),(2442,60661929),(2444,15147331832453),(2445,3876132708717076),(2446,8319482835574927),(2447,22989052548),(2448,19364911748),(2449,26478714509),(2450,4403688948722071564),(2451,23380216818244),(2452,33468270233),(2453,65653461),(2454,8953906156130998),(2456,28493292685),(2457,31854776485),(2458,1644828443986346923021),(2459,3212555566740691498),(2460,6274107029609003),(2461,8326480935450),(2463,2309849961116699009165),(2464,8315766739854381),(2465,28493289092),(2466,17066889340444),(2467,3392558813812904486),(2468,24202297252425),(2469,4512023977606600875),(2470,4403828036941666852),(2471,2183160609359280660),(2473,4402210514662088747),(2474,2309849960698873192589),(2475,458919686058983091085837),(2476,32127669901),(2477,8735636004035085),(2478,23129574029),(2479,19342580237),(2480,7983292773917),(2481,5922058382938758),(2483,3697732239499279),(2484,51206285),(2485,6625946055496231),(2486,17555202871440),(2487,19767827082),(2488,4401293109648187437),(2489,45172365),(2490,30659676804),(2491,17065018716215),(2492,31854514341),(2493,23128775306),(2495,61180553),(2496,8326480935436),(2497,7505286945907333),(2498,31058927306),(2499,65383108),(2500,16241730312213),(2501,23933771797),(2502,37558921),(2503,32931145362),(2504,969825588630150713860),(2505,5857215541300956164),(2506,25028546304044),(2507,1839195711235432463),(2508,24603868817),(2509,10280714513697289),(2510,28103232137),(2511,10280714513697293),(2512,33484820633),(2513,16386416255625),(2515,7261197359677480),(2516,5921849250959390),(2519,3842183266588712),(2520,20217629527567),(2521,20218434833926),(2523,3284542377976165928),(2524,20218434833935),(2525,12674015933009960),(2526,8601302889474189),(2527,4582423495455047223),(2528,20218434833929),(2529,8950047236444176),(2530,33065617046),(2531,2346201177255962234911),(2532,17477312729116),(2533,29980978239),(2534,8774124707282998),(2535,3826102565609973824),(2536,6767034683175561),(2537,58554541),(2538,20493045356042),(2539,15829951401609),(2540,31320526473),(2541,31737101994),(2542,17474106177552),(2543,17488070850576),(2544,17471012902940),(2545,25953392295),(2546,8949353721130012),(2547,17479206464540),(2548,12524022166582),(2549,4204719950711295108),(2550,16448426692230),(2551,8951423489310236),(2552,15346091498121),(2553,31317904009),(2554,13215790082697),(2555,8953895520862760),(2556,15349719308333),(2557,6063270977096205),(2558,6063482661833860),(2559,5922471102452356),(2560,8989226488927402),(2561,16455143608968),(2562,31733954748),(2563,8738935488675898),(2564,17488083451962),(2565,8949356799213072),(2566,8953901445326912),(2567,16929599869590),(2569,16662251275426),(2570,22725862023),(2572,31865277060),(2573,31865277069),(2575,130753),(2577,5849894108701),(2581,19528694905364),(2583,5639138527158799),(2584,17140997254809),(2585,17003294591124),(2586,1750392832666121228),(2588,17488084303969),(2589,34279884433),(2590,8953899153146392),(2592,6146150981033273356),(2593,50682528),(2594,33464601736),(2595,4257178474545162252),(2598,6870854209380365),(2599,28361962132),(2600,17074032578728),(2601,3897947000169374865),(2602,4400730155536113676),(2603,11842744554628),(2604,4258024414541537325),(2605,8989294794986146),(2606,7048441742037636),(2607,1951464305409727768332826),(2608,17553045420194),(2609,34276210871),(2610,8601228507404325),(2611,27971654801),(2612,32927468164),(2613,6147208857128571930),(2614,11842739051140),(2615,31854774916),(2616,13217241003549),(2617,8811240487490714),(2618,16241730332780),(2619,32939018893),(2620,16937521868454),(2621,22588486240),(2622,29175148210),(2623,31853726340),(2624,29173310630),(2625,25278367372),(2626,31854777994),(2627,4511425704489997978),(2628,2642466474879393484831),(2629,63530645),(2630,16317296232584),(2631,31854774933),(2632,32927468181),(2633,28506688188),(2634,7469542059308056),(2635,28506688169),(2636,14596633365161),(2637,8598065540819006),(2638,13081306016914),(2639,15968599102116),(2641,2051487103507484191878),(2642,13214572396608),(2643,32927468173),(2644,17480542092831),(2646,2125490606561956027042),(2647,15766344805012),(2648,7516303142908893722),(2649,25546017807),(2650,34291178679),(2651,24606230664),(2652,17212950555314),(2653,3754291408354745476),(2654,27971654798),(2655,1921998830070982023740),(2656,27702154890),(2657,2162420403674221986963),(2658,31865278661),(2659,3970782154280478853),(2660,11773214268036),(2661,4169151857939541654),(2662,14661852410389),(2663,6767925744926736),(2664,11971017158466121),(2665,5119330268141073425),(2666,10071468409634321),(2667,9997661137811994),(2668,31854778011),(2670,16317309628629),(2671,15829951401615),(2672,54365329),(2673,2584130318511991168525),(2674,20218437193225),(2675,62226621),(2677,23129574037),(2678,7755433907398788),(2679,13081306803346),(2680,11842476380292),(2681,8314513383508493),(2682,28497488530),(2683,8950047230427176),(2684,60122770),(2685,13216728019520),(2687,16797136145044),(2688,6363240901217127446),(2689,9997661003594266),(2690,16455137828488),(2691,42807445),(2692,3825820401687100959),(2693,11970669802961433),(2694,2001853407536631311),(2696,66968759),(2697,54366865),(2698,16248977302157),(2701,19662509981198),(2702,1750498319345136657),(2703,17075373451475),(2704,7612422758410375),(2705,16929599869593),(2706,8174410238603925),(2707,8530729728574626),(2708,8176613290488468),(2709,22994559117),(2710,17144362927266),(2711,1921961886897453207684),(2712,8530866498274466),(2713,31199154824),(2714,31317904021),(2715,1894190812847936004),(2716,65398985),(2717,7984500744217),(2719,17144231348952),(2721,65383095),(2724,3391923838998821388),(2725,31854512772),(2726,13012050987653),(2728,20843670148),(2729,34289604821),(2731,3241230900935193),(2732,8530867040388258),(2733,33333784641),(2734,31181586473),(2735,17274131786894),(2736,66974415),(2738,64318643),(2739,7755433902696084),(2740,55388804),(2741,50675871),(2742,4113346208074904209),(2744,50675353),(2745,31316855428),(2747,1995748864155709680783),(2748,5378642594998538279),(2750,49371811),(2752,55624285),(2753,21247109770),(2754,16386830994574),(2755,11016496293518),(2756,3771846210603000457),(2757,1996020206171370369681),(2758,61972687),(2759,24202295128593),(2760,49901219),(2761,1163855207281271471420054),(2762,4584393823790316568),(2763,8776879538801800),(2764,17132664727699),(2765,32132142730),(2766,2180107296821870860808),(2767,23380216818205),(2769,8811377389573274),(2770,34290919625),(2771,8775229331034760),(2772,19364384388),(2774,66974421),(2775,6128138514196347417),(2776,16305880898180),(2778,37820973),(2780,16240655538221),(2782,23129574025)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35588,get4 s35588 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35588 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae83c60c7829225f83561df8a6268781f62ada8d68c041f71d480da26482ba0f1877e29883561f2a3064cd9a2e0e3a9aa071966a32e81f6ac291c968bcda22b68e9e8999659298ca621df83560f18da21f289921cb83160c79a3268b8f7286f8f0a40b838e0e29a5b1c881c627584ca8bb8df968cc282a4582c22c98016020808e13b918968bc2920d587ca1cb9a1e8c089a22728a260e296823a793d284fa25a57f5a1f0d587ca1cb8d0a344861e1c7a08a7098f1a192a21e7ea838e0fb8e32a75a1420858b0e2c48bf24ce59ef0f187520368da22b691be25f872e0a98ac60d29ee262ea8563a08e8a885a1be3c28f223c08f7a3ed99ee1df838a1c789ca187a6c167bc3be1d480da1f2872e68796f25d799ee0bb8d4e4f48f328da5a1f0ef8a1e2bca30226788c6342973e0ef8a5a46196e967bd6f25d782ee35393d2296a3861a9a36a17c8336342866212a84025aa4197065aa9a2c3a205632c3be56258bb3448a2662ea6c24f598c738493dd62fddfe3739df962ec17e9c058b762d852614c9b8562ddbee1489b9962cc22e0859db562bdd6a1499ce160ac2ce28d8f451bfc0329b746fb1be9eb21919ded1bec63a18f9dd90afc2be1be982a1bf9ed562adfc662a864a191a1063cc9e7d62adfc6185a0c9629c3c60428329628cb526e94f633d89879423c3be0b9908e8f5589f0f1811aab684b22dc84c1626c602ab28cfe8da58978a6ab49624c96294a82a63eda216901588f0cd832a0b983d1142d1627e6a0461429d35601c7d21a847331d28732586476b1da96f61d7970d5fee16aa434ea356686ee580490b458890a3a89f915fbe146715490f60195b65fb890e5fe588b622a0961859fa1622c64a1879f81621dd1e1879d39620cacea5741fb0bf879e07e587f27d8c3a8ba4bf32fc8d8961ac74a0a9985f504985386294bd5e8d93e58094f657598e51afc6be527a1b252a46bf1af97961b397d51afc6be86c97a160fd99e67b8e1a67c583b3468d0515ccb7e15c8e314bcc50208590824bc85e1221e2e62218a1e28a956560dc2960a9978e520582f3c2872560ac6fa7c458271ac9935608ce822729f355e3d27e53b578b7529d6e1c49d195dbde92791871279e56d3004a455565c34a99d520b9949209533cf1a3a4a37950ad4b62ce53ff0a9829654853a3005a4354e6d6821b895b14d7c29e58b52cba6e8cde2dbcb6e2daa2bd49fc77649f968d4acc6467ea52af0d29ee54a9c01a04c52a32af8fd14a7c08eab9528f15f928b95d80d94a1c58293180d9436cb7e2dd90d94a0e60e036527f7c38f1911ddc1611da0a528eca5a46148172058a3a204527b0e782520f449fb27d89fa1a7526f2fb9231495c7c656852472d58c6548ec55e0364c673068c6548cc3f6262898648c52376bb84826db523330da35948bc46a9d8455715580d948ac4b61228f75489c1764754b472e58b461258d762f4520f032804510ac46219a8ba610a509b2379099471d1c66b5920e6ad92161869b21485c98a2638609483c982263a9e901fc07ea0c51ff2d3845e2e78bd547ec25a16151f768b9a222519a41427c85242751df027821603a457b15e9391475c58603651c719186166ad9b22262a91546dc082ab451af277a8e5467cba69dc91973ea8c8d45fc84e234936e30393fd45dc4fa757517313c850238c9c7d150d1721509cfe1459d21150c542146a03545cdd36811851282a5163458852214c84fe7dd51634579cee13d9d15457c5021499cd1451c52214c9b01446c64aa3250e743999c1288ca227c650eb257895a50c50e76879a21436d0da6d19e0e1929e89436db4618e864278a4df30f78df284450c3309a78288384d542dcd5670450b3a2a9d2942adca695e50a72b1a255427c05aa9b509b016a7212d8c06e2d840f32b080f1394c77a3944dbb36ea801032c102032509728aab5d421cb5668c50831409edd41fc246991506328aaa1505aca9605a4567159a9b1417c5766dd505705ca98140fe5260375033a1d80dd138c91a1384fef293987d3f2e932a4b4fbf1b6a9f53e6c7726c64f8b02382b13d8e1ce8de4f5f1e1a7b13d4cd4a2eda7413d1cabe3d14f4f0b78f053d2c072917458f983858d3a8c53e142a045163c58e0364e6f01c815a09681ad2d8cb628b083dd39ac08aa0da61a93a4df32d6a135366c28a87a4b2f2cb8c3930fc52614c9ca12f3e08a7ea8522750447311ca17612584927004473118847211b9c1d122c48a115846211c9f95122cbce11e848a8054bcf7d084967d44a6b7819c7a78885320364a67067841228ecb0a271c01613b4953727861e72149172d6a73518bddfa7c7862e7af490b74b9ce61499d7523dc2fea4e48db177a22210a48bb779a2ba7bc489f48092063868e1e64e99368a6a4ae35199123218cb217699222518fbe641485f0b080460ba902908cc17ea2640df037923a037885e4898e1e08c485f08c80de48e8e12a0f9245216c02200b812e00e81b242f9252442907a89b9249) (ReplayFast.packedGroup 6 0xa79e616d0cbf23738dc237487ca1d480da6fb9b236d09b229589b756fbc7521f28bf23738dc23749bee70a852671cdaf66c85c2b1f287522fc8dce6fb8bce1859fe5709c52214c9fe56fbe5626c69bee707e0de1869e8d6fbc532750861a7234bf307d91020bd87ca1d49bee2fc877a7005c130d5a39691c4bcf7ea8bce14984f6837856a8135c031f285f683880da192864e7ea9e6e850857283785321409d42714a04d2fcc7521f281f60bd91026fb9c021f290fa43d9c12838864a1938d727ea9e6e580a14238ca9d62c38bf1704d0fa43d87ca18786161869fea7a4a14238ca9d62c38b722fca12635e9601700d5be1df957a0f0931e57f85d2566a45a6fdce125805bef6fb988a57f8e125808d8a916a1fd6fbc77a17da089440c2f657986b61ab961a567961691681f637390fe4408e1258689fb3468d22302aab10bdc7520bd87ca27e9bbf86784156e6c61a7505b77794861a82249fb1d49b7657091021f289fa0bd8dce3708dd21a5ab2207d9b226e6a7166e9861637d9b36824a6969a05ba71d49f9a6b88df67819f9e9a58bbe7d6851a735a1469aa9b960f18c3a8a782b96e6db82867959d6e0c6de174944e0f193216c8d2b26e09f8a6be9fe614c9b2262ba1da0569b962ab5b771f282f63738dc237481f61d4a19e6d19b766e0841627e9f8a6be9fe614c9b2262ba1da0568aae4ac9b979aa83c2ac15b836e086168225b8314986168375b771df9b826dd9ad56e0d3d20bb82fe55c86de50f5ad756d958e0ef9ad56ddc77e6dbc6e21b995720ef94416d1c7520365b23140a5fd6c6cb869435ab7005a14695591614acd5e24ac9e6d578c6161869e110bdc7ca57882f658681f66ad877e563a19e0ef95b66b5c6de51a5ad382e861e8225ab71f287526ada0e2185861a7fa9a9e7a45ab71f28752187864a1939e6e7ea9a9f867a9d50bdc75203682f607d976f38496150bdc7ca1a587520bd87ca1a581f65db8d728388df6166a0f55dbc1f61f28752185861e1a596ca7fa8df6166a0015b2e19e29942f70bd96ca35ca6a55b2c4f614084fe5b2861e1c4a12a5e294c67fa56cb83a8d727f0890b129a1fd0bdc2f635ca05d0bdc616187861a7df976e38ca91e35e8b7281f41f746f87ca0bd890a07d946e1ac960657886e65a255e38ca93d107dc90a0bd91be587875257887ca0f1933e5b296061a582ee1a789ea07d88fe0cd8432ade56cb0f1933e6ad86b6174968a91695b907dc90a0bd91be587875257887ca07d967e2b3a2be8f3988a174a19e56e490b0bd91be587890aa45a2ba07d8d02355967e2b3aa86376968a1b9946e0ef83c60c583220ab9686564933e8af835628ca4ea59889266a7490b0bd91be5b2967e242968a5b1946e0a79a1e2949686593966268bc7fe2568935687d18691b8d8d5b1ca3a626490b46f875257882f65b2967e17c961e2898d125b183be0f19a1e564933e0d59a2e598890a6a7ea3a59c56cb8dc8ace5a29efa29396c92a3c60217f8b2600c84ed29eca7a2a38dd90bdd1be587875257887ca3748dc237382f610095ba6a7852613d9b026979ad66b45a5f8769216ab28d9a33d9a5d6c0c3fe191861668c8f329a05a9f578840256e961e1f29a9e6ad9ad386796056a7c7ca485aaca3cc8d9a33d96ba8769a5f2ab8a0293056bb1919e361439e5d0bdd1be697968a3738dc237487525789ad23cc8ffe87a803200682f66a79f9a87686e67d6946e14683c606b9cd50bdc7521f291be3739a5e5a29a6a3748dc26b4a1ea0bd801a00c8d9a3ff921657896ba1a98a022aba1da45881ae0f196c55aed68a5ae9a696b4c7ca5a29a6a5ae869569ac6b65815a5f37391be587875257887ca3498d2259f9a5e581aaca17d9ad66ad85321499ad238ca50e7219d420a79a696adc5f66ada0896b5c5f66ada0dd6b4c5f67ea9ab71ac9a6b1dd946e0ef9591697d1be349967e3708dd2587875257887ca07d9a5e56e84161009a6a8769a9e174933e0f186de51b5a9f6b79e066b8a71669bcd9a2ab5a6b46f875257887ca3748dc23738d2659f961e07d9a5e56e84021058d1a3489a6a69b9ade7819ae27e686de9c5851a51ba1ea73583c6006a44569bd13a44d85d2458933e097aa6169adf5a12485d24589bd2095933d697cd1a353a4c168cde4278d8526780490b46f96ca46f8d12081961e1d495e20ef9686564877658181f60bb8cba06e9662061896294a8fb62f8a64ea6887fa5938a568669efe25a91829f9a1da2428dce75e5a2f46f87ca1d481ba59881867499d6e3738ffe62b5a1f46f83c69ee8d121cb96866328da234e83561df871e3c48f1a84f8f7a8879036a6a838e37e966a0718c866a49646a6896595b1d1be1b9946e472ce1251941f746f87ca26487520ae83160c883be07d82823cca93a46196c60369a321df91c907dc9920ae83c60c582921f291be4f481f65a1933e5a28d12921896259841f726482ba0c587ca4f483be07d91cb6328a63384958d07dc7520368da22b68992)) (q (ReplayFast.packedGroup 6 0x6e583c60f0825630ea536a8395a651c569387687ca51e877e37d96926c39b0a7fe8aae14c816e6e594a55a4cc4216684ee1a593a20ef83c660b969151edae27e29ade7e08df61c49f9e9a59f591c5db4627f947a613988a7e8a91635c8d025b1871637656c71d48ace0ae9a6e0f196c67159cbe735584f51e89fe6d187ca1d4984e3758ace0ae83c606e91629a6861e69b84ee2c98c42a459fbe37d9fa969bc0169a1584f51e89fe6d187163768dae36ca916613861e7eea68214c9c52736584f7ff9c529a6547b27f9b461f2864a100984e51e9a6e14985226b99a4e46d9a996b9c7523759ffe7609ad70569c5569bd47a1d4988a6d3a9160a08b266938dd62b39ffe27182c1693da4e376547b36b947aa4585266225a4f1d48dc6450890e965584f2ba8a062809b7a6d4a76e13d8df61a99b2e1669b7d1c5c7ca5a887162788aea2809afa6c58d8e1df8d7237d96ae603db0e3329afd5a8db1248594d31879ae51c5cdc66d189fe1f28752450890e462877e27f890e37187524509b461cb8df61c59f9e7359fa235c8cca3629ad672f818e0f0973d1c5c71613f9f7e7de8d723328d8a7dc9ad672f849606383c25a8490f37187525fb47173149cd273d9cf21c4a6721c58d728ae828260394d20aeaa869898a4632e890d603c4963329ce9534c3be5b196ad51ecdae371a91644654773758dc645052eb0c78aef01d82b127fc75203694762bb8dce3708dd21f2875227f94762bb8dce3708dd21d495e24baa5e229a53434859a6d4bac7522bb8dd23708dce51d95e21df877a1cb947a4ba93422fc9b6e5349ad6510aa860a795ad4d0c29605f92ee0ef9341578e88e578864669d55e319194a737d94a54bac7521f28dd23708dce27f86e21b7840229a8df64ba95e269d94a5578c3be53482a605f908a3499355534c3be4c4818656052eb1008dce3708dd21f287524ba8aea52994d20bd8bf26b592e63668cf60bf8d4e17483b6a3c85b27e754d30a9817e4bd930aaa19089529dcee69c9cd673ca69645752eb4ba943e05f85d2735547b0f183c269386e21b78402522947a50f8a6aaa182a652049ff4ac918a27f921661354772bb8da21f287521ec872e05d94764ac95e287a803200681ae0f183c209594d26039a4e0d5871e3c68e92887a46651094a62af8375603c4027e284926f854d33dd80d234994d151dc75203694761d48aee373980e18586466d09a32056a6b206b801a87a8df679d5b4313284f65ae54771df87522bb872e0f183c269386de51d84026035a4f55c834a51c584f366a90d603c77e2bb8dce37d980e613861a9a0a6b27ef584f7829e261c4a6b268c582f1b886de174982e0ef930a61392f560bd2ea4d593465a9c2ee4f45473342947240486e65a98d265ab580f3738dc237487ca1d483fa4858d9a33da1ea00c801a01081ae0f183c2095825e090980e2ab9ab26949a4e0c39471603e1da1718cea2daa825569c6e21b78496124948a6fa91032f9a2292bbcda21d4872e23f85f244080da5698aee57781765aac34a192864e7819e220da850260b8e81577c64a1938a692bbd102569875203688fe4858dd63718aee4e6c64a1939e066ac9c7a45084fe7804aef3718dd644095a61d487ca0d288fe4858da22b6872e05d857a192864e6a99e126ac836a786877e3958e824e686de6038aae22a81ba3c883c22bb96a94e6d10256987ca1d480da4e68dd69de864a1939e061cb81760da8e9623f92166ac8e566a98dc60d28da22b695de2b18a7622a8aae603c28a0d883c206e55df5778492174980e6eb55a71d487ca4e680da23f95be7fa9e2a37d82a60a5a0025699b167e892161d48dd637191427df84fe73da77a57784921749bf2603c25642255df60396c652855bf1919e66148852613d9c9e7a7856a791539b4e68d72a4d539b1b88f7637d8d7235e939a8009ff633295a77ffa6b29a6539b1919e9a7a89e6633285267a751031f2875220480da4408e124e6510356d9ad6100877e784864e7fa50fb59e8e1259d50f72c28b0e205e3da13b48131d48bf235387ca8ca86a6204859a16582f668789e6876893a29496c6aa1a45a20590fa1d487b203481f61f294625199456510945a51784021ff868237d9fe1204cbf20bd9a1e29487521ec96c6aa180d243d860a2c3a45a20490fa51894665159442516840268b87fe1939fed43ec6de56995ae56c95aa0a79a2d43dcbf235387ca8ca86a60bd83fa01085fa3628bb64128bf68b48a7e2a08b3aa098c4d2fcc2f6ab2a2ba2fc96c6687a37229490f651295fa57f95ee0a79a2e57c50f71ac86ae91694412fcc2f617f801a00c87522a38e3a07d87ca2fc86b61ac961a577946a1de918a0f181ad2fcc2f617f801a00c87522a38e3a07d87ca57995be58081be462877e1b9957a0ef94490bdc1f646f87520bd91022fc8dce6d0877e1de957a43d90fa56f83be0f0931e57f9b76174959a27e9bf56ddc77a51290fa43d8df638496023498d1a348a8269f782ba) (ReplayFast.packedGroup 6 0x1cb8e3e400829641b50030daa2163ed900241bd5163849511400c6e64f6ab1e65e4e3f1c583be13683c26d191be29ac17e631a6b51c5c75203680d646f872e38f87160a9998e54283be0f199865c1908a2af834605f83763a0a21686f8fb661e8e124a898de662a4f2659471703591be1cb87160ae831e0ef83c61318a6a4009013663a5d6662500362e99925c3a6b64f68a1e0d190022598c0e65a4a6b03587160ae831e27fcc0a131471746f87164048a6a17e99966638a1e27f50131c591be9538a2627f4a6b1c5998a27f8a1e664471738f80d646f87ca1d4872e784871629a901205d9e2637d998e41ca70266647176aa87523758dce3719e2a35c939a1c591be54585fa5444e3f03591be1d4830a0a582ba41b998e28a89fe1b9999a38f907340489d927fc7521cb89fe6d09a3287690726ae98ae6a68dd2370934141ccac6148836a3a2864a474506f41b89fe6d09a321549a9a149864a7a749ff1d48dd63738dc623f92166a6852213d89fe15a9a66450506f17e80d61f2875278486b21b98df66399e264048cca942501341b9e0517ec7ca1d485fa7819e1237d9e26404906f29a9e229ac850278050130358e3f373a45917ec75217e8dd63738dc623f921668789e245089fe13d9a9927fc64a79145fb03587ca1d49b4268c855223fa32a6878a8ea7789ea17ea4c1154c0d61f287523748dc2697861627f40d715480d61cb959e1d48f7646f97be38f901213697ba38497b5404c0d6154959e1cb87523dd91be5ef8e3e52682965ec906e5e490121b997b941bc552035872e56787523dd91be5ef8e3e1ac9499404ca2a2b190124d883c25ed96960b3a4d63a2a21689f8e7a3de8fb65eb8312425884e8ab501305f836a3a2a2163de8fb64188d0a4618a525ed92a25eb4e3f0ef83c65ed96964d88abe0d1817e0dd8e82885a1be3ed987a38492a25e497ba89f97ad154c0d61d4901215480da10086de1b8944e54484da0ae9692542455340480d61d4906e154847a03686de1b884926e0951213682ba54282a66eb825671e455311e8176154875203684fe14c947637d8e3e11890de1424e3f1548df640480d61d48dd63738dc61b896a238f980e4504e3f5a89f7e1b7939a38f951141bd012035875203685d21b792f9404c55203587521cb83be0f1901246880da17493224d2907241b93d60d18abe0dd8e823a2a1be3de987a38493aa4f68a5a47691864228d0aacf51a30f180d61d49389437df561669ff9404c3c6035875203688ee9af95a523bc7521c5c3c606e455303591be1d4961e61885520f193de17490ed154d1be0358752618961e5b19ae643740d7154871607d834a46f87521cb91a25238f7646994ae0a580d60f0981a5ac95ce1ac8abe5758a360b388ee60797a63a284da3538e7a3de98120c490124258d0a21385da5fc40d752b82964e095ce1ac981e5e984da89f98125fc813a40480d61929bad469c34a0ef83c660696b24e091a62af83763a0a21686f8fb691c8fd25e997f289f981e28c8af25ffc9625ff548f46885521c581f60d291be1f2872e52383be0f19b46174840250d935a6ad908a0a9a6762879e1250ea6c2a058a5a34291856adc5d20f191be8dc86e250e582f2ec8c15523d1a215487161d480da437c1f646f86de43782a6558a3724e950df46f81f610086de174930e0f0948e55a90e243787526aa88ee12584924e98e8a7879bae1368f7a2f98bf609595628c0a34a29a8dd64e651a3154871646f87ca1d491a26b7827a0a0898e00a847a1b884621249ae60f1831e0c89a526f39ab660ba9456b9c2ba13693a56b7d1a209e82821c581f646f87ca1cb9ade0aa84da6bf5adf0d298120aea67650483be6078e825ac93d286fa911468c71646f91a20f182ba1369afe0ae84da46f93a71b786e255b51a3154871607d91be1d491a24699ab64e593a56adc5d203651a74e0817e3dd51a34ba85521c581f60d291be6ad9ade4e097fe6b991a2604989260651a31c591be46891a647682ae6bfd5ce6075ae746891a60a482c2476981e6068a3225890016b7c47a1249b856adc75206e45531c581f646f87521cb85516a6c64a79958af62b86461859e4962be716781584f00c801a06b582f4f494395b1c40257386de55b84da55882ba5a4c2a6781455343b83c60d29692036a9ae0638e8e5698ee6097a2ca5b185521b795695b1d4ae0a586e6781981e19284da4049811154c4027e4855257386de2568c5255ba27654f569355386de5ff50ef06e95a64e590ed569dcd6185864a1919d1e74e8f32720547b8608f2d51dc7ca6be9af61d49ce24629476709490f37591b6243547362b9d2527fe68227f8df62f3cbce82249ff27f85266d8a0ee6d7a69527fdb366cca6968244717368872e27f82926d187163738f320bd9472185a682132834a1c98f1a3a4836a148853e82354731d487ca6d187163748dc237389fe3cc9c721df877a51e82f60d2872e37d96929a091621c491b66b69f7a6ada6aa))) (q (q (ReplayFast.packedGroup 6 0x1d4872e374a2ca5aa9ffd039dae27e68162485838a1d48dda3cca1ea781984e330829609582420979f8e6f59d9a0399f91058c0ae0c487ca1d49b46058817a0a283ea3748dc21859c721c491c66b6861a5fb9a310fac61e7ff428b1f2831202b9b46058817a0358dce37188fe2438a022b8a7e234180de12c84c60fc8bb68b4417b462861618787127d69f7e3739161058db4602ba68237388fe6228162243a67299a9d01058db2613d9ae902bc75287680d605e828a2a382a23748dc237380ae056816e4e898ae03683ea45181622ab43eb437a88d02bc75205e828a2a382a23738dc237483f60e2831203591be1f284ee2ca8c4202b98ae03683ea149a7121a143eb0369c720fa9e0a78985f637d94fa27e86e665143eb0a982961869fbe37d956253e84da0b5c6b655b40af1d484ee2ca817a0a28a8e0a88dce3708dd287680d61f282920ae898202b82d60fa8aaeac19b960f080da1d4859605e828a2a382a237383f60e291be1c585524e590ee149861675147173738dc2374838a0c491be1f2875271c87261c59cee7ee85f64ec47273738dc2374838a46f87526e990ed1c5c53262d9cda71994a617d82164f043eb2a380da05883ea8b29a750fac3ea14986166d843eb1859b350b5ca8e87692ea09f8aae9f880da092c1625699a761499a95058c1626c185326b84163185853e6d840af3108b2a0fd84b2172807609280ae0588aad0a8c8fe0ae93a22b3a90a3118dd90a2c17a03587ca1d4a19e94284326d1828a0b582a23758ace0ae87162c99c520fa47170aea19e182803200681be0fad5de56fa6990b5cdae8f68c450a8cdda30d8cca470428b1d48dd23709a5d05ec75203683c60ef83120e2834a03591be1cb817a0a297624d68abe05f83768858fb64a891525cc428b05e83c60c4838a0d280d646f87ca1cb82a262e94123a0a1be91c828a6509a4210c82ee8c7428b0c4838a0d2872e0a894123a0a1be91c8e8a3de8f0a0f191be62e82a605e83f603587ca1d4a3020b5a19e0bb828aa778dd60a0984e57742d7487939e651428b87684ca1cba19e10c82ee17c9216a7786a61c9828a92542a305e83c60e2831203591be0a88e82885a1be3eda4720b587162b383e91c5d08a64e92a210c882a67f43eb05e875287683f603591be2608a4e0fa831e0aa82ae12c84c6941843a10c8b6e9fe921e2a3816e13aa34a2ab8b3a280a9710faca4e0e28abe05e83f603591be1f287528dc89b26209efa1fb8dc23738d1e697a19e6518a322bca8261a242d703591be1f29a3a6508ace293a19e10c82eea7784b20068282049a9d90a8c17a0f1838a0c480d646f87521cb82a250d9a3a05f8ace293836a0a49efa3708dce41390dd0a8c3c60d291be1cb8abe5ad417b0f183be13283120e2834a03587ca1d4872e2b68da267b87161df9c121c88f1a84f8f1e3f08e9288790360e3987607189ca27389d60b582da37e8c868fc8a8e2f383ea05e93ba05f861a0da417ba6b8abe9358af20dd8a760a888fa05e87ea30888b11c5c34a1c585f217da19e5bc93462af817e0dda2163ed92a238496e65bd812630484c51c5cda2132834a1c98f1a3a4a9ae1c58a8e2f3877a5bc93462afa9a51c5e1da0fda19e10c82ee48590f61a9a93a2808d62010828a8d28aae2b397350e2c0d61f281f62fc87160ef838a63282ee10c86a63538a610e2c72e0c481f60bd85f22fc8da203587ca0d5877e1c78f1a84fa21e40d838e0e281c62758e3e37e47172fc80d610c872e0c481f60bd85f240085fa1c587ca2048a6a56348132fc82f61f28d4e2048cf6a3c50031c58bf20bd80d61f2946a353881233da4c138fcc868fc47171c591ca07d471707d8e122fc80d61f2871629ac3c2942843230384b223d802a006812d1c5c72e0c481f60bd85f256285fb36883561dfa5f291943130c4871617e961a29a961517ec312513875257081f613696120ae829e17e4a6b0c48e1207d47170c48bf207d80d65858e1293d96190c4c0d646f872e1c59b4638f900229a83120f1914e8858fb641b93de4a8996e454c12693e506f384906d453e4d60da817e4d2506f41b914e45491da5c3506f9358e82885a1be3eda1ae61e93da63992a265a843220ac12612c431329a90022af8e3e1c580d646f872e136906e46190725c38a3693582ceaab87823a298e639e831210c8829461d1be40087161368e1241bd5161b9999929ad0021c591be0a482968dc8a6a0f1906d29ac7160a4a3724008e3e6d18ace03591be1d483ca2939efa3708dce4138a6a437c7ca5699162697a712149861a736504f0a49efa613a67e8d9a1ea06b98ae9c4815a14085266b650036d187162b391be1f2875240082920a5999654383c6293837e7be8dc237381ba5789471400ce3e1c580d646f87521cb90022b39996543970a0f18a4e0df836a3a0a1be61e98e210c84b2049831e41350731369511400c7160c284da1b9999138fc7160ef84da38f99921b9950d38fc7160ef84da0f091be) (ReplayFast.packedGroup 6 0x2b87ca1d4a666a37843200688f6a4e82ee0f24313943984ea7c430b7999c9e14094c67a7430302b87ca1d483020c283120ff8ffe065864e81e43ff0c4a19e299861a81343130c4a19ea758a6678f4313065854678f430b02b87ca1d4830a1348662151850d0c2c0ae1f287520c48ffe0ff87ca19383090c4c0ae1f2a19e0c484ce6e6454738c8b0ea4544d313f851a794857282d43ff13f864e82e430b82e9d6e14094c684a43030c087521f280ae05e872e0ff830a0f184d266495125c3961a0a586de93597ba3a0a19e10ca1be065a96690a44d31b98e12543430b1d487ca02b817a8f3872e4c8830a4f6834699d908a2b385520f243ff1f2817a0f093da38493d50c0c7521f280ae05e91be1cb877e0c083fe0f082fe8f384d21b986e24b992ee62ea19e10c908a3ff86a62b389ea8af44d350c930a4ce95d61b7893e4df843223d801aa3784d288143ff1cb875246f80ae1f2817a1df83028f3830a0ff975e522958e57586de5aba19e10c819616e81ee964974e253972d0ffc77e1b9a4cd0c2c72e1d491be02b87ca05e83ca0c0e3ce0ef83c64d5931262e857a42241af0c081ae02b83ee1d4830a0f0906a4ee8e120ff93bd0c2c30a1df80ae0fb875245296f238496f60ffc162105a1fe362430b02b83ee47a93aa0f194da1b986de63981625e441af0c08bf21d480ae8f3830a06b854663883fe9c398de1c4d89263545472fc875202ba3ce1df854653c8e1253da70e53b989253945472fc875202ba3ce0ef99ee21996ed06bcbf205f82060c0875202b8e3a1f2a562a9a8d8a0ff877e06b83be5bc8e125bd43ff9f498e50c2c0ae1d4830a151a562a9a8d8a0ff45470c291ea2fc829605f875202b8e3a0fb838a174979205883ff1b998e50e2de4a720861e6c69e650c2cbf205f872e0a5836a3a38ee60c282060c0875202b8e3a0ff87ca06b838a7928712151438b1d487ca02b8e3a0818bf205f830a06b82960c0853e1c4838a5319c8514fc75214f9a662549a6271f8df63748dc29a59c9914fc20606e438b1c4850279c41af958808e15c93a206ba8ae5e2861e6219d021409d450c0cbf21d480ae38e87ca1cb830205f838a368834a14f82960da8e823c28722198850f95885726b4850214346637949c8e14094c67a3453f2fc872e0c0817e0e2834a1d480ae8f3853e0ef94f22af8e120dd94f6885a70e3ed94ee4a8a52a538895685e94e914fcbf21cb838a0d28da2081875202ba3ce1f283ca67b853e64c857b2b38553293854f2f1a2bd14fcabe38483763a0a21686f902e3ed853e5bba70e5bd453f2af838e61d89ca2758af237e893e0878c865b69d250e2c38a53683be63896de2af83460dd8e82885a1be3ed98762728af225898d50e2c2960daa2163ed98e2ac798d50c0cbf21cb83024ea83c60f094da638838a5b743030c0853e15383be0f092f5153cbf21d480ae8f3872e15383c667b93ba4228e129c393bd153c34a36894f22af8e120dd94f63a08e8a9c38f0a3de94ee60d854b85b861e8c0453f2fc83021d480ae38ea3ce0fb872e0c282960da8e8286fa466152914a5bc8e1214f96f5152c75202b8e3a8f383ee0f0906a4ee8e124ef853f9c381620ae841613389510c0cbf21d480ae38e87ca1cb83120c083be0f093aa4bd93ba368834a2af87225dfa30d0c0cbf21cb83025b793aa0f194da638838b2afaaad0c0c7ca1d480ae38e83122fca3ce1cb8da20d287223c58f1a3b98e92504838a14c850a1438dd6a4789be5bb908a0c083c653b450f837861e84a450b02b87ca1d48dce9589c1d0e2c0ae0ff87ca1d4872e1529ad23148dd23709b210c4c4fe1469ad2373a0b50c0c34a36882969198e9e84f872213f9e529589ad105ec30224286963ff81790c0cd4e3628d963ff89ee4f4417b353a32a1a941639168dce27e40e714280e614fa585039dcd61439cfd035ccca13140af1d480da03980ae05880d6192864e1c59e05039c0ae0398dc63738dd605892167e89b5269395bd02bc0e637380ae05e84f60c09b2e56f890e95c4303192817b0398dce3758c52058921617c83fa0c4838a0d280d611387ca1d487b21cb817a1c9817615e836a3a08e8a3a38f023b9866215387ea6ac9aae6a99e129de9e1a395871aa0d855278585fe1828b5e2cc8d560c0804601280726eb822e21385ea3bca1ee2008acaa2f47eb058871603547270398dc63738dd6058921602b80d61d4828a4e687170a0a2ba4baa96d05ec0e63718dce375816248580ae1d4829205e939a0a2dcf613f9f7d05ec64e0398dce05892160fe80d61f287526c58e5615485fe1828b3235583020118072a5b40e705880ae1d480e6458817a0a283ea1939ffe87a868700c855300681bd0a2cf320a243eb68c8502788428ba458282340a6622b38dd905ec4f6149864a6c0a081039c16202b80e65ae864a3cc9ffd039c16217c80ae0e283121f2872e7e29f9a7d6851a1c695a623b817a0398dc236b9ffea4596a905ec16217c80ae0e28312)) (q (ReplayFast.packedGroup 6 0x58ace989838a291a4e915cc57268f999a9b0968915cc6e615c50e3384955d437e5fa51a50d35d68e125d550cf13c874e0a9aa92783a7f6793509b32e80dea09506f4188f7286fa5a65d2973a03c972941ada2a40d9a3603c9a01409d616409967540dd54a684965e40d973d413d98a58690625445037418a246969502759a958a5a183569198da23a7965a402cad6a5850032568f453f0c9724094fafa1e90d13c5e56e3c59d6613fa0753c5c52a13e9d193c0cbee8d24ee7532866605ea55d15cc57251b4ed3098984233a4d033b4863e3404ed379386127924e8f09a85a63384e5780d865a78d4e3f13f84fa722864e7594e332a8a70a8d2462738f8e3280da0321899e3538fdd1e1869c8138cc5127938d03186a085330cc3e6cf9a821449b1d30fcc3e6ca852a69e4c3f13f84fa6a245431508c3e33084fe45d4cc330fa07214a9d1530fc52e14c85027414a6b5318a6aa3743eb68c9b420fa9e052fcd6b238496ad23dcdc623d48b30aeaa0e22c48f703984f223f8bf2485939a23d4bf319295bd2f3c982ad14b5f03980d929ac07a09949bb25c892d243e83e1ec87daab5875a1e1890e54386b2638490f243956a1ac9941243c39657f86b251943970e586b26458ed65bc439752194f20e586b638a8fae3b4490b007803e0b048f70a29fa123bd13e37e48b38d2a29d219ca5a52da22aa96a36920ac02a00482c1204c002056837d200c2a62b1a8828cd42fb0a9829654241f307c82f91c9c08202188fd1c5ca4e06b46630bba19e10ca93a1a9828261945532ab850b69bab05104c412a7598a5000c002143850a7c2454f01c81bd143c0027ba450b13d9ebd0ffc75206b89e22608dc2955941e2ab437f0df8c3e7af8522731437f7aaa9e672a430b02b87d90b5c0aeab540e745880e507dc79242340af1d480da0ff82d60f183be07d817a1998bf21d491be1cb80ae143837e0c2987a0d18e9e88594120dd8abe661437f05f837e422934a0a98f4d02bc3fe1d480ae05e866638e87ca17da08a7009b1a142853275043ff0b583c60ef81f605e86662fc91be0ff850e1dd975a5d8935a14fd8925d0450f66393de665989265f43ff05e86660b583be2fc83c607d877a1e0830b5c1934a5c298925c042f701ea7e69558d890b5c2d607d875205e86662fc80ae38e83ee1f286b20bd9ee21de85f643386b6822955e7008dce27e84150bdc7521f280ae05e866638e8bf21ec81f603482ba1ac950a0a982f67949e6e1879e926c6850a14c9c8d0bdc17a1998bf207d875202b8e3a1ec80d20ae82d61ac950a0a9878251f83c24be817e0c2853d0b5d1be05e86662fc81f602b83ee1ab86621ac94ae55b90e205841f705e875202ba3ce46fa70e06b8a4e07d86b20b541f71d480ae06b8a4e8f3a70e05e86662fc872e03681f687c834a1ac8f1a1ad8e92a6b954907dc1f61ac950d07dce121ac951106bcace8f3854d05ec752036875202ba3ce46f872e06b81f605e98ea0d282f6958aa6a362994699d993a0ffa1a50bdc34a0bd850e64ea67650499463a28f7a1548d0a8c09941154cd8a87f8c1264394be647450f8f38ace9c3838a2f199460ffca4e1b994f90bde3ce0a9829664e94fa2b38a4e2f1838905ec1f61d480ae8f382f63ff85460e287260f1817a0a9908a05f83fe154871505ec75202b82f61c983c60c4a3ce3ff85460e2819607d91be1cb817a62e998e68e908a0d28a3239d9a1505ec7521f280ae05e81f646f943a05f850e71f47271d480ae8f382f63ff85460e287ca05e81f646f93a6198981e666956e68f9a42688834a575818e4028962682a59250e46631b99562289857355892ae545438b2b389bd0bdc1f602b91be1f287521a582f615c86620e2a8fa2008dd23739b1a2f18726134480307d875202ba3ce46f89ba1c9830a13f87eb792861e79947270a98296558438b0bb838a0cd466301e84a210445731d487ca6a780ad0e2c9ea1a742f71d487ca02b96ca0bd9b1a0c081ba0f1a2c90bdc7521f280ae5b28696242838a12882f60a4a56215c87ea16e861e816857b14ca0310bdc75202b838a113a3ce0bd830237386620a5861a815a05a740a0524269c090c0c302791861a817438b105a9d699985ba0c0c64e1879e3906bc0ae1f2875206b83023ff9bbd0c0c30208183fe0e242f70bd817e71f861a740438b0e2830208187521f280ae1c582f605f857a5b287251fada9e2544727740871b18785b91c5c196151831216e864e198de4278d853271f45bb8129d1a14ca0810e2c30202b87520e285ba05f84fe14682f63ff8662193a0c5198c30208183fd16ec38a0c082060ff855308180ae1d485523ff83121939d3a1409d81154c7ca02b855215ee19e13345531869d461409d1d0e2c30208180ae1d485520bd817e0c2a56215c81ba6218502751861e760430b02b87520e2850215e9e72725861e6c6830915ecdce5318951154c2061d480ae1518312143c3fe134c4d213f851a79744d3720850272543ff) (ReplayFast.packedGroup 6 0x2acdde0fd89c6440a60e956400f0b1800e31b82723108cde5168aba02a8ace8bd8d26a0f90dd02ad45a25c945e22b897651588262f2893e518838219380f1003c99a3b9834e31d800e1f784ee37380162a3a2060a8400f0d38c763148ee60b1944a266a83e51b8d3e51690a251183f602b83c250f82de1e08e1251a91e25188a1e02a800e34691022518fc2517434f0b1899a51690a2511827225d8972515945e47a834e02b8682377a60e3218cde4a089c50d3c99a09c91ea0b18976a0f90a20fd84ee0098016059826604d87de05890dd09cc99a33885a60d3826e09c815a153434f02b90f10b1c3f63b98a361c291ca47483c296c934631d8c6ea0f939a342938a0d391129f0965e8ba85da253965225c82c50d3cee6266870a47291d20f093464e6938a342a83e96c8a361ec8aba43b80d21b1834e0d48af23eca1be91c961d0d4c95a251964ea8996710d3cc5228d878234f8e120d3967a003895a251964aa89966d0d3ce1228d80aa4d08d8902acd3e1e08c6e31d8c520fd800e24f895a02aaa26443a2ea0b1ce323788a7e06289e6363418b32e892902ac0de39c9641003c97e2ae8ad22bc82c63ec8fb629b8a720d3835286f902e3e18f5623a839237e88221f988e206281c602a8c862e889061ff8fe6445800d1b1cd0aa0f9592384958e1b1a45a55c50ef26693464e68d0a43ba9094e2e83e28d83f657c960655e93a6384938a58091e257e53a7a0f96063eca1be91995e54e6e83e472870a28d83f63b986b257ca7ca58091e257e938a3ed8be20a7a3014e2e6923cb95eea8995f54d8cd1a426494f2b4965e58f9662478894e2098d3eac096562bc897ea80534747491ca1c2899a3b98dde34290f224f897625c825e03680de98390723378bca4a089c636c8de62b392ae1b3aa764d0d67a1b18c0a56b52af57c95ee57d80f257e49c73778b860fd8b3a2fb89c610652832c989c695550f326683f61ec8ce233a915231085a6718921e09aa7e698380d243c926f4528b39487cc4247ac15a13b51d31f791cb02b899a1f6859e47285a229aca6a337a7e69228265472c99a1c28ee62a382a237386e61ac86de580959a3028cde2fcc59a12d470b266870a31b8bf202b9c52a4280260058166a37826609b89763358136a4f87d92fcc70a266a90a05ba5b6a0f87ce1f7875a16489de472893e335826260a84721308bf1472c70a277899a1f385a21f7a90a00c80263b9816e96d8306059803a005856a876a83e1ec826aa5e8ce69f991ca996860e4528cf20ad88fd472e7e631b83f6472813649b8bee8b4884245280d2297a7f228551cb9f9aa4e2238876262914a28591c79fc80d1277c99aa42816600e8016009856a31b8c760fda2ea89e89de3358c0a04d8269277cd9636289de27891bf36f8dca45051777539d261479ce13e5da123849a151c2cf962af8a3645d80ae468893e1c251a333885a69ac826d45dcf9645d8abe28d8709418e60e0344f973e58ace4688dda347a65626690621cba1da2af8a360fd909a338893e2bc8fb688591be0d0a30946fcace37680ae260a5b62ab83fe6a380d9469c01605b93a246ba9d9468c99a41880ae2b38db23118dc271493a2a7f918b0df80d9418cace3778de634b8c46005815a88192813e5cf9637780ae4188cde41bc5a21f650633e58dde0ae80ae2668ee60b591860a69dfa77980da14c852671d9ec67764f972af8a363b98d0a41b8c42338893e2bc8fb62f890623e591871ac96ed41bc99a461a83e0fda16a96d906d461cd0a0a6a48624f8ce2169918602b9c5209b5187342829a921917724f8ce241cc5a21f3506f5d6973645b8e125d5910233a8cde97189722b0cc865c986825d142cb0b390623dc87ce86f82c9288cac22885027ac08af23eca1be45d906e9214f5b0fd9099286ce125c4499b1d48c7e37783f63b987ce1f7875a0f0a83e16884e63388cde24f825e25d8972718a58203791022668ace4528b3a2fb95ca28690265e89186a3d8aba2bc8fb286fa47e3d6957a57596dd3d6cf5a60a95e5413c6b655950271ada6ed404d5163849071266c3f61d48c7e37784e61f385a233780de4408bca338893ea0f875a3428a4222191624049026ac08af29218fb23eda1be2f8899a41b904e1b3a92a540506f91cab2a1b3829a5635027462902655580f2551502741b9025462d7ea1b19535404d012221917655686c66025177ac08af23eca1be91c90d1458d176461916264ca5be64d518757c96ea645982a539516303c916145dd5ee64294e260a96e5458d92664b8e1264a4a4303787527188bcaa0f8c7e3778d0a27e8bee8d29c5a2ac91610b4c2de0b4a522290516345891761ad888641a8af23eca1be91c86b252251771ad9992544961a60a970d458d7a245898da63498de03c98d5458c8869f3a6c297051533388baa33a514f097aa2a2ea8ce1452cace36b8d1e37851477cf9f4213e9f4944fd13e80284f6803513f147850680150f71fc89ba03750ef4e88032)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9454f391a76114ec846918853a13e9fca21288527f3825a6f7453b7da884a21487420969bd10a8c00e053809603682b631da0420a8851e13d853a211a462819884a21487420969c0d14ecee6053809603480da0a884f6147800e81082b614e8976339854e44f80c616b87d60958e6a226454f1208b4e08191fe3f58ec69d89dae08f9c0e015838914ec14e0038ee602580d2036a0420a8848213d851e2d382b631d8206918a06601b853a339854e44f838a47f9c0e3f5823e3b1a76276b454f5e685ae5dc91b281897f2150c7825a7453b0979ed90a8c0960d3800e3b9814e02580d203682d205a805681082a22d382b631d8206339845e0e2913e14bcbbe11284df004802606f445f2118856214a46282f438b0288b9e97742d309587dd0a8c45e123913e05a825609687d616b8ce505adc161419c05034c14e1f780d21f3409700380964a240d312d84c616ba745025c00e02a87de05380962e1a206005807a31b816a3728dbe006800e0f08362034416b2a288c225c8ce605a8269034cb8688180220fb87b246b8bc603482a22628cc22ab42a350a8d31025dd8a0538dde0a8809693a8976048a60aa8282690a8cddea4782a1014c05a01442a33b99d8a0e287ce14b853a128800e1ec87de0348f160538d8a22183c23778c7611383ee081a83e10e85ae8d2a2d23398cee24f897238e8d0634d8d0236284de17a82a22bd8ef23bd97a285290163e882d23458e2a25fa52a0c08fb213f84fa3e18b9a756453b1fc87f60378972882452f3779d8a05384c2043a8dd145c7f643d44df14584fe14aa06e70384de819451714584fa7449b8a1379d0d145db927549d5a137c8522d2849a2f583076ff85e90a8cd6e0a884fe14aa06d0a8e64a13e9d11073db92758a9ca73e419f12981cd053c2a205387de03683c29f983ee718800e3b9819e881a50e8f38bee3028c0e004801a008808e15083068b4914a29784de3c58516395852e1449c8242c9b8e0c38d72557452f1939e4d145ce3e38e8301137c98a09aa71e33c862630f8a1607b8841053c00e0539289073cbb6a6f414f0a8800e1ec82061f7824209580da71882b633284de1459f867f69f627f39bde7688492027814e23e85ea0738e663be45170e5851613d86468b29e4d145e0367039dae11e809e01585ea3bc8e4a03a8846213a46281944df18e83fe1459f5a7e79d9a6f58c26027873a137451713e9f7a6f49d96124809e23e85ea3bc8eea3928e6207381420019c56038830e78043ff1d084fa7e4439781a84f682843937ac9eda13d9ef50e0c7f21fd892a03742a30a8834f09787dd0ade4c60ad834e13e852e7dd434f7e685167d642b7931a57e14ea8b10a8ccd600380ab15080d9003c2b602b82a209c80aa00342c71b382c502ac2a20ad899a4e4921e338400f0ad80ae2f2899a1ec80aa03482a23778d0a0f0800e3b9a60e9f98e8e25d89720d386b20b1434f556954655580f254d42b700387de1cb890d0a8c99a3b98c6e0ad87de13b8dce005aa962a382a10adc99aa0f800e3b987b202b83c21f3875a27782b50b2d55a55195665558f7e54d42c757f99320b296f1062c7f21fd80de25c818902ac99a02aa83e0fd91e20038ee61ec87ce1d687920adc2b60b1873e1ce95d90b1d85a1d396150adc2b6543961665d8ed65c242b70ad95fe0e599410adc6b241340ab003872e02b890d003c00e02a899a3b98a8e02b906e1f6859e29a82a1003c0aa02b906e26680aa02b8dce46889763748dc28768cde2da800e2c5839246984ed003c0aa3738cde26680ae374a1da00382b6ab583fd0adc0aa37080ae37391a225d8cde0038d260fd8972037a29ea2880aa26680ae37391a21f6859212c8e6e462400f2f280aa02b8dce468897225d893e342800e0b18ee60b587da1d682b6346a83e0d342b702a899a02b8b6a37391a20ae82d625c80de3748dc23b98a8e87683f634c8b3a302841613a80da62b837e06f801a0d8862e6a385266af8aad02ac99a1ec80aa2b382b6377838241c8cde71887de034825e9839d8a4a08c0a34c43932c68be634c438326687b233885a6487826a09b8ed2418434f2218abe2bc8fb286f91620d3902651f42b702a8ace2668ee631d8dcaa42801600c82b62a3a20618840ab02a8de615a80aa37987de0f0899a31d8de200382c60fd8ee61eca1daa428026005803200e816e0c191ae0e0897625c8cd60988392a99841a4e891a6034a7f22ab9d321d390ce6ce92365284383266a1da379a90a05b91ae1f783c20098ee600c8306059803a0058de20fd87b2a97a97a0e0812298a839331b8c768b4a22a210898a452a2064718cf90e0cde631d841a04d83528b4898a45291c62ab435332b8bea33940ab26683f636b8db23118026005803200e815a02aa2d20d48cd6a938bee04daa5d0d4c0aa1f7899a3118dae31d8f5a36f8ee600c860633982621f385921308a663cf434f91c987a54540ab2668c46056803a36c8dae36a82c602a827341c8cdd) (ReplayFast.packedGroup 6 0x22798f51f9c6b655747d71f598261aca5bd1f5d0e2558478387c95611b1ce1a59f466720b89b918cd352615462304484b1153ce1a5d6439b24e80dd07ac39a38681e90e6d9da38499dd07ad9de3879a3d05ec17e0da40d707a839a5cd80d615399121e28179153c39a5cd80d60ef86b255040d70359a0e3e5839a5cd929a4a5854e550908e1e2991288f8292683ab025959972035901e685454f0e697361ac991211cc78a1f6439b0359a1665c8da20e6965602b927e95799110e6d6560359a1665c8da249f94ca64441eb07a99b505ec66605e87cd035c0d60e641eb07a9a0d0f0c17e71d439ba0f99b507ac0d63869a15035da0e3878f0e68440c71a386921f4400325c81ea145800218c85060f086c603187e60e6847298580d607a897209a81761d08c5214589326a48fe620e8a7e2a888b62798a0a02289b24368b3a8ef8de2342a22a33d8d021f184eaa5299e111cc3f61e0801e25c826a31f81bd0e6c3ee531a61609a40c71b1850618c854e32e897207a83c29878fe60e680c61f5847218847d725c81ea1458fe628289e624c88b62a59a922ba8b6660b87d636347e70ac92ea02082691f5c91a440457f95d857e3dd4783095928d1d0ccaa20d454f07a89721e7854d11cc48a11c870b01ea8fd1b3c086ab946c725cab19197d3fe4d7945118de22a37746330ee8505189e22a8f2462318886d61aa9495188d7961ac949d153ccba9874003000875632e854d15ccfbe1b586d252a445b116a7ed153cc7e25c8ce114bce1a38792dd141ccba07a897224c8fe62a98a0d13ac50638499be66b84ea676450766c99de67084eb256938d117e9ee5f5445b3878e1660644131a1a66105ad13e114845a05a43ff0ff8412147852275944139b8a0b10ffdfde7e8852a73d43c728b8f450e5c7420f185060e543c70ff9fcd09dccf2359424b94c80d9025c00e3b88003092875200383c6025827603680026b5837d0b1c2c60b2852644642c7185861e9a6427700383c61f680960928752a9a841233785ae62740971d480da00383c60928752a478c6e37380963718fee69b84ee71590a9092c00e0f194ca0928c6e1d48dce00382c6714845e6d1875209d83c699984ea09da6660f1852e15384f6792865e825454f9999ead0b1c24a1d48dce003827699982c623f44eb18d9dda18c9dfd0b1db46092875200382760f1a6662a390a9092c00e09d87520f1824a33782c69ac8a6646242cb7369f8214c9fb90b1c24a33782ca003875209d83c610487da0ca85ae09680e648a424b00383c6532800e1d4827687f82ca25c80de0259b4615382c623f85720fd9b460f1875209da1fe3708dd20caa89e09297fa13aa8a2acc976915cc3c609683290b1c00e1d4827687f9b460b1854f2a3845e03943eb2c39de10b2c00e09d80960f18cea45491a20b28c162c3875287f87da0ca98663d783ea0bb86a218286862d743eb1d4a1fe03686020b142cb1d4a1fe88c989a03682c70faa68109dc3c692c40978ce800f003809631f8752162a53237781aaa348096003875231f858a06aa5323778b860fb82764538242145a34a716a6ea2b38ab2a8a93521d6825e3388c862f283c234284f23b9820611391aa303aaca2218d3233c854e32e8a4215c862241a82c60b246233849036256894667d454f22182ba1ec8dee9348d0217b8ef63e88e26388854e18886e618987fe68b895a18fa109189d5029b09455188c6e6541a6c2516454f153853a595997255097361cfaaad153c6b6641453b1a0895a5549982575966509de886025c09603640d399ca66d025c096034800e3b98276373aaca039a6828b283eb18683e909dc276034800e3b9853a8b2a2ba99c828b0a29889150cc769c3a2ea02485da93a453b02580d20038ee614e845e23f453b0398dd623d427702580d200380ae09d90a90a2c616187828909dc09609d8dce0038ee68b2868617f830114bdf5e817865e78e4277034800e3b980e609da682117c68617f4277034800e039a2ca1869a31034c09600380d209da666117427702580d202b800e1f6852e01e8276099845e33585aa130452f02580d2003a8de117c0aeadc80d9034c09602b8086133a50e5318b723378cea09687da16ba9e1025c09603482a3021814fa37a55637740d30a8853a3b9814e02580d2117854e339854214b8fc5153c25e7aa445f025834e14e82a2053809603480da1509bd600382b631d8c528108176339845e9b4a6e632ea826452a83622697de5fa97e283397e5150c2567aa453b0a8814e0038096036a0421ec8206189853a095825a08f87d63399d9616b914611a854d14ec626003814e036a0420a887b20819bd2188814e0038ee602580d2036a04218982a26f4849a0ad8c7614e9146031834e3398e6a16b889a5dc91b21509f65189c00e05380963b980d2036a0420ad8c760a8853a1ec820613e82d26f7849a1889146189862f0979eb1189c0c633985ae39a977246c9fc622685435fc85425e646231268e46)) (q (ReplayFast.packedGroup 6 0x55848eb0b983ba9374897994a86240a453bab0a4ae321853a432989654c482724b80dd208c3ba37a481f2b5987108dc81e3868236207999225f8ada0d28da22b182a68ad8e823c888aa3a28f7a2089a2a85f8825208c236207999225f8ada0d28da22b182a68ad8e823c888ae686481f08d87322748ac61ec9a426668a1e0a9834a8ad8e8a8858f7a3ed899e2bc87fa24f881e50e86d655b90e647d9a2e2259a09207ca0e688469f0d1834a5c3432f164869d08dc81e23a832e2748e1a29787720d187b21d2a84620894123428e8228ea1be3c2902e1eb98e261d82363689a59297ca5e1ec8b5e1b4a7512d7cd4e2968c0aa918d9233da91688c8a6b9e8a389297ce1a5c29ee25bc48a305f9d21207c8ea0cb89d22078a6a2878a5e0d18b5ea11a6c26478d0a61a88a12d7e84663a4a5f1aa96f9207cd4e28ea27a342881e0d18b5e287874a2978a392d7da060a9874a3a6481f5d882a65d09a2e62497324d689762074b4f046a3892a5cd4a3508c712a2c1e2483432f274832e23a436b06083691c1cb961f887050cbc32e0818a8a2a88a9638689912a8ca8a0b98a5a353879e28ea27a4dd4a972b18a9628782a6624997e9b0a856342a2163628fb63018fd267c4a971aa9941264c6aa1b4979d0cbc9920cb82e62968aea2a58d4e1e78a3a89e869e1a9a1ea48587d31f481fe8584a9738693ba7b893d52a2cc0a92fa45a2e08a0a3508d224e78a7342687f695980dd29bc18e505432f0cb8a1e1d289924f7834a4088d0a28e86aa4f0499326480fb0ee81e614580f90dad8520da48eb2748a6e38686d629c8d4e89e88e929cc6d629b950e7b894f129bc6d6545956a0d287362878a5e0d2aa7229b4a5f3429021228ea7264347d73018a5217688a23398d1a2ee90ad08ec2e62ba8a5a0eea8a608e835a530432f50d82a61d299960cb97621f58a690cbd2da4b58a5a26482e60ee81e60e9a2820d6976a0cba6622974a6f553986a54f4a6b5d8a84665040fb0b98a5a8a4890aac580f908ec2e62968d4e88c93b608e898e0a098051f0c79e1f049d336a8f0e5af8a6a0a98a6e2878a720d1a8468d089d24ef4a7328782a65c393560d28e765cf4a6b3c396be29b874a36aa3820a98a1e2b1a46a29aa846935992a51e991929ad70e5d38a6a5cf489720b889529bcf0e5af8daa5d7a8468d0993d29ad47aa154a5f0b983ba8a083a60d6976a0994a43303a5c5283c962060a86922dc8b690049df3e38c59209da1a52f9a01077c82625081dd1d7d93e1d79991274ce7664649c732d8ce126ecfb63cb47a70f587a5266ca7e31349333838e0a284aabd24acb4a03b458316086ce16242e300a82e2571490f160a94e162490703991d523dc7c67bd48eb5439536551834a61a48b732c80dd20dc86e1f448230d1941260890211f9ccc6037a2951f5ca3a34283462b18372508a36d1e8cae68e1a652a1887a23818a391bce2d6671437700383761bc8376003a8190ddd6be0038376a0686f31bc8e1607a9a391bcda363869a3d0ddc00e0dd908a1f5a46a1f986f268d97561da80d625898291f9c83655647d70dd908a00395226759716035896289098290ddc37691a87d655792c268d97561da80d624c98291f5ce1e1bc95590ddc00e54899d65c580d691aa2d6a8499c625198290bec34a1cd837507dc82264c400f00382fa448911e1f5958607d82fa1f947d703582fa0039676025908a2588aba447912258483561f5967a2198db231b8ee657e890e9f782de91c85f659fa28e3a78eae3688d3e913a13e4108dfa1ca966632184ca202c8b631347d70be9676384890518cc07620281310cec2ea0ce42fb0beaae200342fb035809642282fa5c19986a0f998e3e986310bec09642280d606082fa2b287d65d4a83e434873e0dd8e8288588f63ed96ee4a8a27e5c947d70358096422800ea0f87d63b982fa23a899a24aa471266c09642281822b2993a4809206368877e219873e2748b0a2c98c6e0dd9922a98a21625a8fb63f4990523ac09642282fa23a892b3a7a2161cfa3791f5cee6025908a0be99321f59a39246c972a3347d71cf8f611e0cc7a2fe8ce91bdc012ad446333b998dd0bec3460d29705003c00e5188ee61ac95f9003c0d61bd878254287d6003908a060ab1e3eda2160be86b20da98de1d3878a18c47d71bd87825428a3603597060d182fa39d89991e0c0d60d287d62469776003908a3b994ee1e0873e533491b520a83e5588da23b9978d1f5c6f6035800e422896257546f71f5955a661891a55680d62b297523b999321bda471221ca7e2a88de11f5c7d61f9d0fa24147d722180d63b9892a1f597765dc875a26e87e653b49bb46182ce3d18962266c096422492b3b9892a556494f0d2aa0524cd2c6256894667ea432689492b1ac9931246c6b21b7993232f9809243d11e448a511241e83e59f48f786f8f0a91ca1f25d648eb43488ea91ca5bd23ad93691c9755238c07204b489f0d296cd226c7921f348375578e1e5484823) (ReplayFast.packedGroup 5 0x484458748f924224c8a71078cabe1e880921ec85861ba8a8a28fa46a1cd834a2b5876238692e24b78b4e0a482ae0aa83723c181e288589ca3ed8af224fa97647d4b4f2938b4e2b7c6d26074ad70248e1a5d94a8b024858691a8a7338699991bac5860248236386a46a68f45870248e1a25386ea0248ace1e88a4e1ec903232da22e4b28a0a3568d521aa9212a30a3a65de9576229875646e8976139a3a21618dbaa7688be0aa8a89274c6aa5bd494f1aa99451bac7a202482361ec92c64b080d607d86ea5d58e1a3209a3e86f8cb688ba2d63eca3a66898ce23cb897628b99f91bac6ea07a491b0b9a4dd22ac09266487360d2943208d9a361e889d25d78ade29ca46a6908da26868aca2538e823a5a1be2d7a27268a89ce24688aa29d494f02487a208d9a366868aca664894e8ad98c20a48ad52d7e1be20789ce89c4ad731f92d24b38ace293988226c9efa347aab29bfa38929cc0921aa993d274c34a29392ce4b482e628f97860ee81e637a86ea64f8976ac49a1a9c18a86690a9da0998aca0a481760de82fb0be8e81161e36698c85851e8c7a202486d66b349932c48b3229c47a391a87a124ccd5e8e48ca63268daa3f6a9ce8a747a302486d685447731ea8cb60798931153c7f21fd839914ecd26954a70d03ecd2628e409303e853a2928ace349a3729c3a2f68c987ee024854e3538a3a29785da93a88b1153e3720a4854e1dcab5a386940248687491dcc54ead6874a38691791d2e70e1fb91d9153cd26916899114ec0fa08d877238689d214e87a2353a4be1b4981114ec54e1dc853a38686d6558453b0358abe8a9aac21d2875a037aaae14e454f15387732748d4e5d4a46a68e87722b5955a92f86d26024ad71d2aaae2b0caca03549d32b58e1a3c389d1153c0d6153916a45ba4aeab098962b04ad71aa99312aac0de25c83812a8c0de2b890c5297ca4a34aaa7d0becf0a87c40fb03e82360be8e1a45986aa297920a4768a5e1ec86aa2a881f5297c4da1b595591f4c7d287a492f34893610bec0fa08d82fa349a70e1fbab5a13686aa28e892d276e70e1fba3723498ace8bd854227642fb422813e0359a3a6638aca06082fa88586d63ed95623f499fe301a386274c6aa64e40fb03e82362748d2613683ba0798dea8d58aaa3fb49d31ec86aa07d86d638692be4ae823a55640fb2ba823604f80fa2608ace349a37213683ba0798dea2aa8fee3788dda0478e5e099492f3498ace292921a8f240fb1b580fa))) (ReplayFast.packedGroup 4 0x52f072809268687c602481ca664873608d9a421d98da20d288aa8de8e823c2871e17c872240ba1be1e882ee08187b21b4981610ca19e1a8879e34d975e0f48dfaa8da9aa7b28c26467423702481ca08d9a36664873622a92d24b387b224c993e5af975e2189a19078c092072999264f875e5a341cb02482361ec8abe07881ca662908a03587360d289628de81ea3a0a21686f8fb62bc89ca89c96be5d541cb386852e024894e5af81c914bc1ca024a3ae29c834a14b8092072a3ae38687a21ba9a0a9288add1bac0920788e1a50e87322af8fd23eda2168de9a2114bc092072a3ae14b87b21e8a872161c2e60ab82aa1e78f66110a939072c0921ec81e20f48abe1e8873216181ca48f92425c398e6386a1d6666829293f41cb1e887b207883d2293876288b8a128d487621ec858688b809207883d21da8ae62b38daa7c08d5218086ea37fa6561a78abe8ad8e8286f89d2282a15aa8d92124ef81c6072977aac299291bae1ba1ba9f151d8c092161876a1e887322b387b207883d22938abe1eb8e1a651976617da1d67c58292ab3458702487b2161a46a024873238680921a787b207883d21e8976650ea99a1d880923c189ca39d9a211bac5f6)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,14246310650506),(3,55673428),(20,2165426927223971337),(31,31865277065),(36,33451704861),(37,98961),(42,16243074618508),(43,50690721),(49,2051487105161052909223),(50,13629179370631),(52,6274522591290413),(53,55617612),(55,105667),(57,16240656586797),(60,4088545417140809),(62,33476144793),(83,25278106244),(88,17137237578402),(90,3392699688736281125),(94,9996490889242641),(98,99985),(101,13012051252901),(103,16036109568655),(107,29046954149),(114,16131588637),(115,1390574301065611674935820),(119,3665026476184084),(120,11060416186712605),(122,8953901445333588),(124,3501489495608206468),(125,14594346625078),(126,3501243204868056196),(140,13419637127693),(141,34257011229),(142,2300445528026483864209),(146,25277581356),(156,16248985712811),(157,8953906156915894),(162,4401787758904895021),(168,25278106253),(173,16243074091053),(175,6697973893906491),(177,4403829002241860141),(178,4257672155267357220),(180,13288130026121),(181,50690719),(184,1163827537165161588667027),(189,33465387657),(190,19602112015901),(192,16791487719466),(193,24816333901840),(194,50691261),(196,12323915112589),(203,8667955133763222),(206,14864921989255),(211,14388324016781),(212,60661961),(218,1533938094539286545),(221,17070924277789),(223,16239850231853),(224,62496963),(226,970258039749507813892),(228,6626366317426733),(229,7331291516149805),(230,16382399448718),(240,2887520675360417809),(241,1750216430038301206),(250,17075106320552),(255,8597928099768365),(260,28499323533),(266,20218437722663),(278,17488077161000),(279,8953898754670632),(284,25952075935),(285,4185964470067024423),(290,31182112809),(308,8313701097821716),(311,45161095),(312,2198664035711895280772),(314,615307422216498193293934604),(321,27825094289),(322,28495656597),(323,16240655489578),(325,51192462),(331,24593334813),(334,8813233755754628),(335,2345587212233700030993),(336,2301023505218334704789),(337,24070146709),(338,1608502944170603514182164),(339,62490254),(340,2309849960841426320533),(341,25412061740),(345,31859234459),(348,17068244152385),(350,3212551775088563213),(351,6626366855387176),(352,8319548729414824),(353,3843905248154170005),(355,31724750988),(366,4403828449258527274),(382,4472546355854873),(392,11635914781317),(393,4493834206994072738),(395,3771635239927183396),(396,7472853365891209),(397,4493904851952564386),(407,14594338750485),(408,13081306808473),(409,14252096430734),(417,45164173),(423,17063668103707),(431,8738942889308200),(433,8951412080804380),(435,31316855437),(444,4601143920423902272),(445,37821063),(446,25276006548),(447,38609037),(449,1108862198616331407394),(450,31853726345),(452,3282039261772659217),(453,28633549465),(454,4403828449241487914),(457,32795859589),(464,31058633358),(466,65383074),(474,8738252460687935),(476,66928273),(480,30790488749),(489,8985233625788560),(496,13218743137432),(500,305126673677212346584837996182),(501,4494254905074730120),(505,17556010027170),(506,16791481901076),(512,4263158238950412),(514,8812479994764970),(516,16239850231341),(517,16661567330475),(519,7444245411029359130),(520,21381067409),(521,14320815146638),(522,55650951),(525,1163855207281272557227670),(534,3609753870108008512),(535,917636171643910927750276),(537,17142607594649),(545,64067260),(549,1177920686343361721344650),(550,50690207),(551,9998691795745297),(552,3391636861497915921),(554,8259239164432),(556,4259647027438760085),(557,66946750),(558,12528432734228),(566,1839724165220814887),(568,7047339142615686),(570,7507624618439313),(571,1173570164624385675838),(573,25274909244),(577,31720032396),(578,55658133),(579,8636414236644520),(581,10281332988987913),(582,3843903804776723089),(586,4229349467246095),(587,33484562082),(596,8597238757468172),(612,26626311327),(614,8812479994772138),(622,28600344550989),(625,66967760),(630,17143149449890),(631,27021411928108),(638,8777776648245922),(639,33464600712),(643,1750392626507691025),(646,8947704453690398),(648,23380213668425),(654,33484271257),(656,31728161425),(663,33484819157),(664,8736599026449436),(665,23130362021),(666,1995713574849786491540),(667,5073152697966605),(670,64084191),(675,24474638507),(677,8777914221419170),(680,17139789295254),(682,62490257),(688,28478580765),(699,20440229001),(715,8425243860378803),(721,24754744250929),(728,2678969353654309),(731,16042431721685),(755,17209721459866),(764,16455138366116),(793,6561154026616150029),(832,25279670320),(870,64317083),(878,17555203658922),(892,1381111266239533025348100),(916,8742152990237),(931,8317828453439624),(936,8738253788441628),(953,98999),(960,8847319684960930),(965,8597928905074733),(978,11839114910345),(979,1749582217047980564),(980,33480855193),(982,32543459499),(994,22185847442),(998,13218600484383),(1003,17488084283416),(1007,25813921913),(1010,28509047465),(1024,896255068865249950230),(1026,14680278366460442),(1028,8951488185660440),(1039,66953411),(1045,54105771),(1047,31853726349),(1052,32128727211),(1055,28103220877),(1056,20493046666767),(1057,11407237869474308),(1061,11969020128410137),(1062,32543459490),(1063,7225763712521),(1065,5849485163033),(1066,11704364767277),(1069,4457805617201508002),(1072,2001149307240846345),(1081,17488083483724),(1082,8735636010080841),(1088,8777776390046882),(1094,16799274424357),(1106,63810236),(1108,61984464),(1111,3068227619003849228),(1116,1078270508649607589013516),(1117,3429361667555219980),(1119,2151642612653684169225),(1125,20287171644494),(1131,17209454072986),(1133,55388813),(1135,8636487529224363),(1141,16240656586796),(1143,4758337853920645636),(1150,4258763493333869193),(1157,108211),(1159,32123213453),(1161,16240656537613),(1162,15966047651884),(1163,20217631886863),(1164,16317849118379),(1166,31854512684),(1169,12814753950095373),(1173,13216700977180),(1179,4223477353479239842),(1182,14388190593679),(1185,16243074091068),(1186,12942391724172),(1187,25277581452),(1191,31316855445),(1192,24202294082065),(1193,7048439057683078),(1195,1959072887303124839452),(1196,13080634402878),(1212,3838469593898505),(1332,14523743398436),(1381,8326480950813),(1449,17136699139225),(1460,39922311),(1499,17077400604),(1535,4581576867613790225),(1550,17213354010290),(1551,17481641007176),(1555,23124058253),(1559,1533938094539289620),(1567,1178151740606210692957338),(1569,16791479803916),(1570,32795871280),(1571,7613039084904584),(1572,6677217950225),(1573,17556939572386),(1574,33468016281),(1576,553570310213950513895458),(1578,13081976536124),(1579,23933823024),(1580,7328126363509257),(1583,6660861335754772),(1585,8946742381016080),(1675,6677217972756),(1690,17479207809564),(1691,55650955),(1717,23130352269),(1734,32928516749),(1796,2199942180328199199)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181a103ac156337404f01380e9055c486610815502cc0b204a831a1f7415705580960558ce225d89723198bca35f8dde3498d0a1f18a8935fc4862dca3a28e48cb31f19639319cc0e05580961f18ce22fb815625c8aaa1218b722f283ee377a34a3798d0a2b38a8b589962258a80f2218458b32c9b927109c463b89c366fe8c1a2d58a8a4018c65055c15602a858a35f87ce3be85924c584923ae4f474df9382384937935fcf463018486880858a05580aa3d5a2023bd85963d28d7d3d5cf566e49c4270d87c623793e53d1c58a121815602a8f463384f5f3bd85960378f653d1cb720fb8f460378f5e21e8f623bd859635f8f670889cfa11987c616797821174f631f193253d7cb728808c162ed8d7e3d28f5712487c64d94f4b0889cfa11992553d1cb7223c896a8808c162ed8d7e32c84924c54d7f6e49c426fe9c3611887c623797c5162cc0a1624abb6e4822a026458b05580aa338858a1f3893e3be932e4ce933635f8aba3848af24cf8fb2894977686f93224c7a4724c44efb1678ef532cc2227589d5e32c9cf93bdced66e4820e6e8458b0558486303a2021f18bee2dc8bca0fb9626588910a4c9963635ca34a3798ace21887fe509822275440ab16280a93b8eb3a6e44ed7085822271b415733781566108485055ccde055848692284860218ce2091aae612985c1055c486021a9920558ed306c81521704ecb12684668094ebb1189bf93a6c96a037aa4d138dc0e7119bfa1778ef23ba8ece87eaaf110adc466fe842a708415712180863a681ba06c8156009803200e81523ac844e12183ee94581fa138878612483d26f14eb70859bc53acc4961249c3d3a6c486021a99206c80260548e9a33785c694587864954e9b12184a63374e6f7039c424209ba118be06e70fa11e4bc9dc9121c48639b858e398858e388848739b9f8618b84867054e6f18b858e39b8e9a11e84627d24e9b3378d163384e7339c9bde1269fd139cc48211f9c3d39bc62e39b84926f74e6f11e862d399d1ce11f84526fe4e630959ef518bcce2163862e3989c1601c92860568e65398ce623384e2301c8e2139ada568064e6318b9286163815a3989c4601c8e6709681b1398c62e1638e62097825a6f14e6318b9286163815a39884f206c804a01c808a6f79c4237c8c1a2d68eb9398c0daa368072397dbde1499c4138fcb962e9a02538ecb9635e87c62f49bfe1774e3380783de3ad8eee8844e273068eb90e6c7f20e64d2b2148d2918bccde163862e3384e0b8469fd608b805603a88462138bda8444e0708b82167714dff0909ecd277c2421f740e31ea81c2038462f18b89de0388e5537acba6465a781038ce5e03685260384cb33068cbd277c0a21ea84f20709f8682b805637c8eb23b1a765070c4f237a89de37f9dd27f68cb201581c237c4dffa728eca3b18eb63ba891632c9da137ae1227f5a9ca0159c1a37c49df13c8dea7f29fda2d58c1aa7289de3b24deb13c92860158df23ac8eb63b18eeea729a56167a10118bc62e1ea8e3a395809f4a1815a38f9fca768805a0274d6f38c9f4918bc4f218b8de21ea92860568e061ea815a35ba09e37f81b2364c0821919e4d35bcd9237a8592389462f4a1862e1659f4918bc4f21ea92860158df23ad8eee35b8e0a80340e318b81b9027c09e08587c617a8ef239280e20c39c567834e5f06e825e7cc4e574e49ef538fc0da14986467159e8538ec24606e4e33803852680a4de38039f4a80a9da63788915389ddc276c9dbe0f781c26954e2398f9285383c4f24a185968039f4a80a89163ad8eee382da56167a019381df867f29da2085805a32c809e3bc8e4a038830e7839eb2020825e06c4dff0979d8e37a9ef5364c056844a09e7708b5a1f18d9137ac3de378ceb63bb8cb1364c2161084d6f1659285359c20e9b349ab2e19099178c21e9cb85e226aa729345c0b612a8d15355cb7e0fb926d1bbd65e1bb962534dc87a8804d2b0168b4a477a5da9dd4d1701c825a9f54b632338b6133ec05a9c988a5330c24698e4cbfa728faa2a24cb308585e1323cec610a4b7b2dea461322d9ba67587fe66a4c8372c85227ac4c7b01c94b930fc2829984bfb024817e06393e52faeaee0ec4bd7874a4292f1d85e5474ba3237a10d249cd260ae436b0a6836914bc96a14b89252e6c1020ca4a6b2938a6a8a14b83705a0a2213a09d103c40e0364b5f705820a76c40931b680912d3cc260288adf2e9842e3ea8c8929bc17e29b4ac32b18ac12b5c5324c04a8b2e98c8d29cc6daa67483b0e0883915cc7b215c4a3f14c915d264c7f226449d31589ad5253cd4260e493308f8f4922acac642548a70169085218c00e58b47ab022a3f91e8e4ae3268ca6ab080de88a4767295ab251d8cd267e943a32b883a11d7d03e229473746d8e5d1ccc56e06e471f0fda5391bad046a178216479452f2828d5691042370a4a855078cd5288b41cb1ea9781024c09207288aa66487360d282366908da214b81e23c68e928de9a19) (ReplayFast.packedGroup 6 0x40c97c5236c45633889768e88096050e392116408b022846a11580ea024814233486722ae93664cc8f4519cc6ce11a4143050808a11a8b721158e6603a809219c80aa23687ce1678ed61e58f45236d18e1169366421a4323d7467311a9ac615680863b44143022846a11580ea0249c420508cd2026867202a8ee22ae90c64d985e21f3859e6e8467303a80920219ac613c855a138c5de3baa1fa9908e6d050dc462e9814202a8ee2a8688da6e886721679c31050dac613c855a138408b022846a0508cd21b3819b3a380a9050e0aa11580ea0248ce20509d2206680965f14143091a48a170408b705846a115808a05087ce334a0a270585b676c821a32d8f45050ccd21b390dd022c0a282aa0ae306808a826814202a9d221679db20828f4637b8add038c58e0388ce1239e0aa2d6a0ae338824606f9db213c88e69dc408b3068df62b74057015a0aa05681ba06c84f20228df25b5a09e3afa0ae3cd8cd2229a0a111ac4563b0846a0258d9339980ea02497d2463845a7188daa5f1a23a305a43225d97ca251a11911ac45611a8ec271090ee1f3858e4a181ba364a63d43bc58e4a1815a03a80924d9822e06c81ba8468cd20704ec3115846a11d8ec21f3508f015a4093b0c45611d9286163809698f804a0228a0e06e8d9316881c3163808a0704a0f6f78e5e70d8b5a84d8ec23908c6a31688ce3069c3a3349c4511dd28639980ea024918e1169c623f68daa5e097c65f3a23a30584764d98976433447702497d2283834a4fb446b4a1858e11a87ce1f79f86364a63e09790cd11ae0aa39980ea02497d2463845a3779c623f68daa5f197cea3ba23a8278c16233a0a225d908d119c47611a846670f50e380384926fe50cf1688ce1115c45643390e26fea00e125984280950e3433849280350cf11590ce43650df03a809282a9c168289d2208988d64f950db118846e7054457115a00e11e9f49115c4561189f85013c0a201350d32e18ddd433c07aa348ddd432dcfa11b9b9121fc87e19550c771088d66e450c3802846e70350b367099ba38499bd32accaa18d50af4fd93fa38493f1425cfe602497ce5f497c6423d8924d950878e49c628e8506f2228655365cf523658a5204e506b9a3906350b84566f74857868ab4d212c84a21540a735e80a5215c85670d484b212884e70f504f185864679a4f037188f01117cfbe15c86de54a445b116845d40dd0328469036757504724e89791a6c93a1a6897940dc8d28445033a5f88d62339d513b7c08692281ba06ca03613c81523078ede76c4b4f168978103acb4e39980ea405ccae32e8ca2405502b0f39ef5405c0de18d4f772ea8c0a3dd8f85401c0527054b4f2d380ea401902a4058cb637780969ef8f86a34a94e169807a2d7cb5e748502b4018b4e03a901632ea55e3778fc634289aa2f28c0e129914a33d92ae803902719aa085405d0063f080e9401c0ea32d8fa53fbc21a76c4b4f3778e6603a892e2d34fe79e495a13e1cf863774fd3163825a12e4c6744e8e1a4424b4f03a8cb63198dde03a8fa6025a7be3f1870e17480da243859a1698da61568b4d3f1ccba0258cea25e87ce1f787922c081260f24fc33d287cd3eac03a06c43270c9831a2854c677188dde39980ea32d909a3468c660258fa758e8f633d88e1e38696893d8d68232cce165a14c673999c6203a909a3778d1a32da7be3198cb21c34e670fb83f64a14cb33d88e65319c0ea3348cb241c928612b8c661f34cb303a8cb632c4f972ea86ceab980aa0088f753e1d2862439d893ddc3f631086351c3d5b61c395b93adceb606c4f67009801604d4f572149621363c3ee32e80de32887ce16880aaa538d8a3d58d8d3d8ccd21b398422ae4f572fda2e9399d286163859a056a5ca3994f4b16892852aec7e22ae4ebb0918ce93adc07212c4da7369845211a9fd1369df4a120a02526ac3ee26a4d7f7cb9ece9b39d8d34de10e770a6ce8074c7b754820e7704c6716d878d315cd7a8714b4f315820e2d34c57756846a73e4b4f772846a7694b03a0187cd1f8c22e0889d551e3ce0670e821e6e846ef3ad9d8d121cc7a13143e301ea7fd066c8de235a09e34da0a103ac48603a819a3378c0a377a922ab98d02006a1e9068c03a2aa81b1066c3e203a84863388cde34da09e066a0aa0689d2223795aa59786ca57ca8c69f096590f8c19a03a86ee3378ce282a84860689d220f888de21ea09d1bbc6ee56a43e32dca2028e8a09e8e488de58e90e6385965d068c19a33786ce121419b1218cde33880ea82aa0ae306844e30384ae129a202705a00e82783e22e987e22d5819a1f787ce1d681a274880aa23784ca597965a3849662315878e5dd8fea57c960e5608b023699c11068c25e050419b03a84863378c0e129a00e12b9c161138ce282b819a82a4143021a48a06e81b280d84f205090c1066e2028278c1a0669d22237965e5898e1e596419b922a0362d38dee37a963a23c88f60978979055e8724b6926638592d1001c19a)) (q (ReplayFast.packedGroup 6 0x16380ea024a73a10b845631e855a0838182772858b35e99bd156dd5a71b8d7a24a44574f993f635ea11e2e89d5910be0aa8299d22315a09d062c08a236409b0f580aa3378c4233a80ea0248e6625e885a32a408b019804a3028c0e16384ae026840a0228cd203a8092399844e880897a23c818a162907a4fc93f63848f024fea96a29c418b82a9c16062a0ad022c58e03a80924378aba377a416022409b012806616384ae30380ea11380da0268cd22fe897a7579b9275882a323c818b3068de9026c58e12b80ea02490de2aea3ce022d0364f9406703a8092012844e1158206290818a13c8066156a2020228cea330825a085862e19ca6ce6e8408b0128456290818a019a20215684f208180ea024844e12b808a33482a20909ef617b8ef23bb8ece3e3809a7cc80a20f7e75e10b409b7109c0e70d809a3078b562338c5d0a8c4560628066156804a302808a33484ae290a20213c820603a8092399844e1458dde3c08de62b3a1b603885ee3bc8eea3b3a1fa39b80a206ac42e1098af62bf866a2cfa0d1038e0aa7059db280da0a28278fce3ca88a5022cce209185c1019c4560128686115818a13c804a290820603a80921138bda019823e09182a217b8ef2877a1ee392808a0288e0a2459fce2299fc9019c456062804a2908bda4a181aa06984f208180ea0248e661138516038811a09682563388c4239885ee3bca1de2fb844e3c0a29e0ae806637c9eb1038ca422f6820603a809211380e233482a217b8ef28778e4a02280a238289167689fce7f288ce178408b0229bdd0a8e0aa7e19c16828a09e2138b61038cce20a880e271083de6f742a37e188e6705418b0a88456012818a1a1cfd233a418b1159286062815a399804a1a1921e98580da113830e0388e56338445703a8092012844e11586ee28384f21568baa9c680a702985de3bc8eea3b3a1fa30c8fce7739dca9ea8b9e002842d30ce06e48b9dad2eac08603a80929908adf02184e22b7867319c862d2b7e0aa3b78b9e8294a0f11582a21bb48db13080491bbc4b6012445703a8092012844e11584ae02181ba13c855a138a64201281ba1568c0e3028bfe2fb85c233480862f280ea0248e663778faa342a34a06c8de600c8ace0b0a1b634c8cf288b90b23408cba38193ea4f880f242244e31389c15115c46a11546bf3fba0a1115c4b201243df2d68cd21ea9c4670d8e260f7438b1bb9ef50c3ce5e70541c36f98a129d0408b0f79c35012c04a0708cea0c386be0c381c2337808a0128a0e04e9e82294a5ca363858d0c3c1c2337808a1158e6603a8092463830e3268ca618d430f3378c860c341c3022804a11588da0e281c1283c7ce2968d8e3d248db022804a1158e6603a8092338838a01546bf09887dd0f1c2de0f1438b025984211a40573018bca015408b0e28cde32d808911dc07aa34408b0e28cde115808a11640a782aa00e8299db22d080a511ace22163438b01284560e28cb611680966108f86973858d0e2c04a338888a421804a3388456116809641b9842025a5ca163408b41c8f85012c08a0128e66405430f3778d2633a809242597ce97189720a997c25f1a6365f2421782a9c16829a09e016cb42214805a0e2404b0128cea0228c861158e6603a80923778d0a085a5c602589725f0918e11697d65f197ca3f68f7e5f34217022804a115830e6fea02611a821635e937d085e00e08582227699cfa054808606c446b80380ea024928611a82161699da50c3c04a46e86be115804a11d80ea399830e3d18dde1f3a94e3be80a91afc0ea39984560228fc20c346738898f2511de0aa705a0a62d080a235e9f390c3c0925f4918e4d9845a3f697c662497cd022ccde012c30e115808a0128cd280880ea0249bfa803822e3e584690c3c4560129bfa803808a334a02208b830d11ae00e80a8d6e4239f490c3cbaa3348e663779c62305830e0258476a538add0c3d37a4198f4690c9371022c04a8039bfa115808a11a830e02586710c3c08a025830d11acd6e0368e0e378430f012a02e338a02a8039bfa11580ea0248dde11aa92278c830e1af8f464bba3924218a1286646bf30682160889da673e907e6b1a01e13c8b562cf446b80a8d6e5b59f49022cce22f2845639980ea024808a301805711a8972015408b1158476116814237790862848d5ea48a19a1af404b115808a0128f964a19072070c0ea024918e3dd404b0228c062f2845603a8092338804a25c8096015404b012808a11581c211580ea0248e6611a8673338893e30180ea3778d26342a94e38d800e25e88f21628c324de41c303a8092399846a03a8dde349a92200382a6793404b338808a3018bca11580ea024858e012897209787de015d7c25f197ca3778d2634280f25f3404b1158056338858e1ea928606ea63e01281c22839c41015c58e4a1815a3389c167e1805623981aa39540577e19286015858d11ad18e36d8dde3499095022c08a11a8b7211586722368cd20258adf03a80923648e36) (ReplayFast.packedGroup 6 0x2740e3129888a01ea8b9027d0ae01bc1aa76240570128cde0fc806e0388aaa02780562ff815d027c06e33880e2091825e25d89722aa804a3378d161ea8bb62f280ea02483f2718805630290b23778c965748d0a2b38216922815a0fc85920eb809e1398b3a33da0d637d98a9085d9d266c80f2677409f11380da715830e92c809e40a405701283f233780ea0248ce27188bb60388976305805601ba48a0978d16085a7328f4902a7ac847e6f1421701b804a0fc8cde3389c622ed80e225d8c162aaa51613781ab1398635038c0e201b804a3379c62068c59615383f2057c5925e040e301b815a0128cde3388d1624f8bb603a83f20388c0a303815637795d206c8d0a29f8ace25e8082165893a8d183d60e28455038ccde718806e01280ea0248cde3388596153815a3458bb60fc81ba1bd81b2139a51602090b62ce898a038838a0f583d20bb8aea21b9be630540e34fc93fa3778d1a038406f0128cde3388bb60fc92861298b720578aaa25d806e305415f337804a4a184a60218b7205781a22ed83f28b3a96a1bda515057d286021a642337804a4a184a62dc80863388d162ed80ea02483f215385c6057838a0f4879e066eb52945415f4fc93fa01b80e338493f501bd5d28d2899a18d404f8e18f52112404b012844e03a8092013a02a80380e235a806e057a02612d81aa02a9cfa4c68532769819a3b641ab8098b4212d84c21f387de803844e06a406f0388d6a013a02a80380ea024804a113806e1639cfa14c815e809819a2b58eda8089da67b3927a39a419b2d08199057c0e23028049038c04e80aa00e03a8092012844e05780e202a858e73e8532085a0262d0931a35e9da63b6819b3bc8eee3f78f8e2f78bd2211819a9ca421780aa00e73e853216380ea024844e12b9bfa08885ee3bb8f8e028a316237819a808887a80741ab095aa56802821614085b638ea02d038c15e013a02a03a8092012844e06a80e233a8cde09684b6a9587ce16d8217803a00a1409da638b9081038c04e803804a11384ae7d28d6e1f380e21ea8e3106ac04e6fe815e80aa00e012844e12c87de1f381aa09782423389da64bc85a280241ab0128086013a02a803844ea95a00a4bca642769415f013a00e80a80ea024804a057806e02a858e73e84ae8098cde1698d7a769820e4fd8a4206699bd01bc04e80aa00e03a8092012844e01ba0262d086ee922a00a1408c1e2cf406f0578072013a02a80380ea024804a11384ae2ff8c0e7d28d6e2d681aa0818422206806e80741ab012815e12b8469057c04a130804e6fea02a80380ea024804a113815e1639cfa088853230385ee3bb8f8e028819b237a202807415f012804e6fe84b2021815e0548dfe06c415f013a02a803804a1139da64bca48a80240ef0988ce9028cc622be8c69016e6ea379404f0138096013804a016858e02a80a212b8271028c04aa2280a2337805a02a907201340a73bd8b5d028c05a02a80a24c6804d028c04a303804e016858e1f384ae02a80ea024844e88080a23bd80a617b8ef23b380da016804a163804e1f380aa03a809239990ce334854e12b8f0239f83dd029cef617a8ef23b385a215640a382a9c167489db2028820a0298cd225e82a282b406713c82f5016c04a11380ea024806603b84ae01387de095805903bc066013804a03b84b5051c2a67834067012a88a01940ef12b92861f7815a095a5c9019c04e01982d2013806603b8cde3f1804903bc04a12b8e21038d0ce4a140a782aa0a28278b8233e406703a8092012844e0198cea12ea48a02982062908246880821617a862e3bc8eea3b3a1fa3c98e6d029e48a02181ba06c84f20548add026ca2e400408ba2d8e01019c04a3038bda01380ea0248e661138dde325809606e84f29e984b2021a48a06c8faa13887de1f381520578f020288bce1e4a1b669b83ca8d180663349045019c0e21e385ee3bc8ece06a405b06ea48a9c684f2029404f03a804a113806602a858e0228206290805a35a8c0a46a8cde880804e098824e7bd80ee026a11e773892a844409b14c8d7d013c20608585a601340632d28bd1016c08a081806616380ea024804a113805a12b8cea098824e9ce842e03b8d7e0248532063858a847405b012809a130404f01680920668d3617b80623bc8eee3928e5a10a804e214a11e0519dc910adc3e3599ba1066cee214c818e847909e844405b7569d5e6e4805a754418b3918189026c04a019808a290858e880819a3348aaa02680aa25c905608180ea0248e6611385ea3bc8ece15680da0f7c44e3778c963c0a7a62f3a1b610a80a2a7283de848455b0628ee214ca9ca848418b6e4a9ca758409b16380ea0248e6682a9d2282788de42c8dde3c08fdaa5aa1b640998f1022c066012808a0268189115c0924fc92fe422829a921409b163844e115a45a2e18cde02a85a631080ea0248e6603b809a8ba907a0609251026e27a92f8099115ccde02a8cea169845503bdd5a7579c6e35e8b4203b4457))) (q (q (ReplayFast.packedGroup 6 0x5a8c3647084ee0059e8219580b221c8a56285860e1c3817e018412f00c81aa3d1804a1278169045c03206a8ce60128c7e036816a0fd845a4788116081897225d856a3f980922b0812e5f197d25f097ce5f280ce0638a2e898412f024858e5f1411700c81aa05a845a0fd91e2425403305a804a00c86520458206025a48a9bc844e3028589045c04a00c816a157865204582020684117012816a00c855e335aa5604587b2194862e036812e113818a156a7bd04bc2023d141171948cd618ba6f2302842900cc04a31f8031041c22a0839dc500cc04a33583820a8846605a8c360fd81062fb8c0e4c684ee009801600c883a21080960128c3613b801600980da15aa7f20fd8b662ce92321f7812e0c98cf233f8f3d041c04a33583820a8846605a8c360fd844a219804a0368c36025815a19aa7f29bf83f613a8876223aa4e045810645280b22858cf20ff8452003870e3d1817e115a6c672c4453732845113ac09619584ed112c09630d9e8213b42a30a8846605a804a33583823018c0a0128c7e30d83f62198f6613b42a3119804a05a83f631481563358c7e9bf80da0a88bee303a2d2452844a046810e1af8fa610b80920dd9d5242c8c8a1ff84ea35c99ad1afc04a1a1cc7e8fa444b0fd804a055a2d24528c7e036815a3e9842e0249d5675490b242b896232242a30128c7e0368466116844a0a8842e114dd2273e845273746736a48742305444b116804a31f816a112815b0569bb519adaee6ce85226a144670128c7e05a846641a804a3358c36068856a09a816613b41a3036816a01281a21ec8cd630281ba18b84b30629316063936d068cc060128cd630283f647882be5f181a2a6297ce94797c1119c4b2119462f18b866a82887e270e466b089822a7054467012906a33584660258c7e3d180da18a870e05f862f74887e26e4462b0258271127cc3615a84ee05980a5119d06a12c8459073cc7e06e849d018dd227589cfa0189d3e3238fd505ac16a0128466012816a073a88a12b45e33028c0604c446701e814d07fc46607fa00d163c18e06244e301284af31fa6650e9e09e234a0a107fc4663b29bf9073c1fe0e981fe02581cd115dc8a7548996759420343690e1073c16a073807a012814f31f814d018dd627549d5a38f8d7a01841cf07384c208041cf080844e11581fe1ec804a05a84ae3038cd615d8c7e88080da13885ea3bc8ece9ef81ce156d39672f8e1229b44e37059d22828917e8274203156804a05a85c211581fe2df8c7e036841a004801601e84e23d1870e16f879205f820274888f216344e3119a39a138a009163dd6273e9d066e48c2632f45772ae9c167488226828455b0128cd605a845631f80da9f9855a3d1870e2ae88a1156c55a0364457012816a093c57606e41ff012816a0fb824e07f8aaa0e241ff012816a09385c20fb8c7e8e480da8e980de07f83d272e424f05a804a1708456081857e113808616284ae0938ce5162cc7e0368fa610b8092062dd220629cf9021cc7e021986d15fc04a31f80da2df905e106845a01e842e432455b43690c243284e313fa00d115c04a05a85c21158c7e03685be13884ae1568ce5138c5be012816a1708c7e03684e2156d27a72e44e3012846a127cc7e0368fa610b80927489b921f890ad11ac086ad84457012905e116844b31f80da3e9842e0249d2217490ad10bcfa6024818e42c442b42b80923e942d30968ce505ac2d24a3816a170823e12c43df66a894267243af09083910e9c79616f408b5de80890b4c16a4a385c20548eb505ac2d24a3816a27785c10e2e3a68e4430f31f80490b4c2d201242f72dda3190b4c2724a342a3095862a7ac41a311682be30197d25f1895a5f0416b01285c205a857e0a88aaa07b82463398b6631b8c7e03683969d382be92b81a25b042bf0248fe50a8c16a15f804a09ccc7e06e42172f991028ee41ab369a00e9b5a0a505ac04a1708c7e036a576054816a08f9bb505ad06205a9f49068d1923879199066e22a8ee407f06691925fd91e2257894a5fa980220bab2e294807e460419b38697fd03ae43a31640e309783a5016ceb2829849e705405739c9f86705848e829404b012805a01585ae1f3405b0158096016409f16a87cd016c04a015a7c6015805a337804a12980aa021a55e066405b01292869f180570158cb601640537059db2827a0a635e8051016c05601285ae16680aa32e80de0fc809e33a805a09780e210c80ea0248dde27ea812ab282bd057e2ea9d0405b01280e2015859a4a180aa02184a232e80de16c809e33a8bbe03a80920fc8dde27e8b8626a90ae06ca34a016914a0e2897a69baa520f540e30128056038804a015859a4a190d2021841d027c04a015809e129859a4a1409f015804a02780e316680a9027c056012859a1b3928501bc78e1af9c15015c04a3378ce201580aa1638b7216581a2153809e25d804a16384a62ed8b7230580aa0fc806d027c04a02a858e12985962ed80ea02483f203880a6) (ReplayFast.packedGroup 6 0x30d85922ce8cf65a940b30128cd601b818a0128cca15381462d9803201483f231f8c6e0c380da44082162a180c228ea6660f587c202c40c300c83f20128cca1538b6631b82162a18c7e03681460c3818a014a51600480c20b4886605385920f583b602c41bf9f1928d062c04a05180320148c7e06e8ee62d98c7e9458012009841aa42928d051c05200c83f201284aa0518cca3358c0a153806e05ac38a10a414700c84aa129805201287ce16487964a38cd63028c0e01b8c7e2de80da04583960518122213940e3849405048c122705414750290ea506405305a851601280520a8905e00c83f20628146339825a015838a0c1414705a85160a8805200c83f20128bb62d9814691aa2ce9458e0200480263548c7206f4147062804a2d9805205a867233580322ed85160a8905e0fc83060258c7e8b480da45284027e19fda7689fce17388fa3e9841205199c5062c16a145804a00c83f20e2816a01280520a8905e00c83f20e48ce625d825a2de80560d38c7e47880da3f9818a024a11604597da37d859283e434f0a8816a0d38ce50e4c16a145804a01482a200c830f2d98bb60fc8c7e31ba22a8b4a34a8ba8d06137a51619f9b710c1c096116419b88a888505ac19a00c859a32d804a33280520a8905e31f8096036816a116419b00c85ae166804a3328bbe30a851601482a241783f231d8c7e025a33206680da27b8a5a2a183b60af416b05a80550a8c2a215380320fc804a0e2830d062cfe602497c65f087fe5f3408b015818a02283921ef83050c3c096014830e11484664a380da74ca7f219a849e116842e112449f01291be36244679998049115cc6e01f44530c380da02582a2153805200c83f20128bb6335826a09ba7e69ec928e19aa7f22d98c3642d8452305811e22388768ea83cd114cb6630d90b6219a27a3d9a909112dd221209cdd0b4d28e036841a879801201ea51601681490a8c05200c804a333826a166870a4a3418b4019db1022e10276f8d2a70c40530628032014808a12a82d1022c04a014808a53184c5022c0520c3818a145844e08180320fc804a2ed84a62d98c0a3038cd60258bda0988c360228b3a164914a06882a28459dc2842a09e83e88fa17a8df63ba8f9e324426303680322ed8bda09881150f7c3de2568946668426300c83f2012838a8b4914a0a881a30248f61048dc0e13d9bdd045dfca068a09d014c30e062851600c804a025805212884aa0488ce60989cce23d804a036a57630d8032045843a0eac04a31d80320fc8b3a01f914a1124053012818a0c380960368516113820609a8cd625d84c6880805205281160ea444b0a8842e75443ab0128c3688080320fc843a1648d5601f87c60a8a116843a0fa35e839b37d99e9052c0520e6814a35e87c60c183910a8cc8a0a883a766c8e1266b43932d28bde2f488522e59c45052dd52845814a81942f38d285fe253418b00c859a0128cca0bc818a13142f30128032333859a31f80da531a57612882690afc3ce0e4407f88a8d8900cc07e32d8031083c06222280a507fc20e44941ab33180de0fd8b4d056c28617f4107294883101fc04a31f807d018c062041815901fc04a01f82be07f407f012803203682f295d8cca06a81fe01f84b6025804a31d8cce169818e0fd80da3328c2a0e9a2ea9d0813a32ba22a17643a73d1870e05f80610e6e06e13f9d5907fc1fe012803233284c212b41ff00c804a33284ba07f80da01f8cce30a8c7602582f295d9d3218b83f64198f464db91e28ba908a1f5a9264da884a94742f301f81d702581b9057d7c25fc8e1a5fa407f0128c7e00c815e169804a01f82be24c928d01fc0da00c8cba0378cae0128c2a01f81d6087c3ee0bc41d701280da01f803233281fe05785b6333821e08181d604ba3ce9bd839a0e987be17a842e3bc9cfa7569b923b38f250e9c3a6748439b83f9d4e234a0f90a8c12e1ff81ea322407f012803233281fe32e815e1698cce4a3839612e845a9d3807e0eba785057c04a31f815e012803230a8cce0638cae0fb82a20bce22a8cf42a3057804a0a882bf01ea8dd0a8c15e012803215f8cca130421f012842a0938575057c04a00c8cca12d815d083c09249842030bcab0d068c4f6819418f1fc87f620940630189c6d062c04a31f80da4a381ba05ac2560e4415f00c804a33281aa0578cba037804a31d8c2a0fd845a8ba8cce33285a232e8cae88a819a3618a8627b8a5a3f983aa0f380929d39f29057c04a00c8cca06a8c7e0368cce0e58cba0afa74d00cc04a05a811600c415b76c821282841170fd838a90087f61678399018dd220879d5500cc06205a804a04580321578b7e130807a881412f42c90e63858e1a686411705a804a9bc806300c84b601840b33209029018c03206a804a31f80da31d816a30d83f6045809601880b213b803a0579e8102cc04a18a80961ec8c7e12784b1018c116025803206a8ce60128c7e036862a9fc866a04b804a05a8c3613b887e3d180da00c804a)) (q (ReplayFast.packedGroup 6 0xf892fa62495050f8c73e00c800e0a982ba076875202b8472051930e7b892f5076c77202581da0f8809210683e61ac83b50f9cc7e0f084da0f943ab02495d60ea43e70a586b202498ce63b81f60d2873e61798f10f8c09202583ae04581da537952e42e94fe10683e687c8e5231f89ea3528d423c48c860f08cde5478f7a8c8951a360957652f95210eac6b263341db100809602483aaa04a87210695d631f893e33891520f88216327812e25683a6076878200088b200fa9860a343e3251812d0eac0961008d4e0f8841a31f83c20ea441b02489ae1d584131d380310f8e372a8383e10eac0920ea995605a95d50eac29602483aa0a58a36024841268b994e9b08d0a91686de5f1441325f8abe2b48092652983e0d28da28c395d63a08e8a3c88f7a23188a90f8d1e20f88755100c09602483ae35383e702480960eb811653f834a1cf80321d58c7e0f0951a0f88bc654843e331f83c28dca70e29798450f0cc0697143b76408e1263f43af54a8e1254b43ab6709a2e66c439b55b877a53d4397113845d0afc5320af407faad807d0e4c63a413438b14c9245029c00e02943832cd89910ddcdae253434f21782b103fc0fe8fd430f150a371089c22645f42f30bb889508ee65208e42e326382e10b4ca0261f42bf45c8a3d0a8cace14e42734858b2d053c092053426395da90a983425b3048855093c2ee9e2421f2af818a0878af2926823f25693e1087d3e64a8999d085d9d238499cd083d6bea0441f30b98bea8f541ef44a809249941cf63e809257f41bf20799c9067d5920249721066c4f242aa90a0df418f5c68092562418b287a79d05ad9a6035415f024951e1ac98f1054c4f21ec8755053cea21ae86c256d414b0d18bd5051c1ba0f080d9050c89e04ee1ce61e412393c97c5045c2928dc865d041c2ee20d86a1030cd4e0bb86a102fc3565824053984805102dcd0a349a6c242240b30d182ce28a886a0a68e4d029d7160249585027d3c60249321022d34e0249311021d3e2024932901fc96e85540731b9971d01bc3465bf40636f09f061239ea9016d69a9e397a9014c0529df9901014cf9a014405797b81f1014c76e5b8404f0899c69012c37621840330148032013804a16580624a38072054823e6e7405300c804e01485b2015aa22012806e4178596016807e1168c7e03684027e185d20eb842901fc032015804a014806e417804e165805a31f80da06e8242079a3d20af4057012805201b905e00c804e16a859601685b202f83f2a6fa5162c18b1e2f080565e081424788c7ea0d80da0458106057406f0138032165928e018c4e2014c04e00c804a165805201884a24a38072ad84063013803216c85aa0168062014843a16583f2012806e1318b6633583825e081cd01bc44e00c84a60128b7e01380320fca40231f8c6e11a815610a812e0368b3a355818633ba4aa7419d5a7549d6235e83e63098705018c9fe01280320fc843a1298456008814d016c032027804d014c032013859601681ee03785aa0fc804a01497822dfa919014c0320138596016809e07b80de10e85aa16c804a31f8c6e03680521318ce6021a3ce25d82521ed83a9014c032013809e165805207b80de0128c7e10c85b20678c0e098928d016c23e128928d014c03201381ee037843a0fc804a3028455013c04a022804a00c83f2014804e016806e0188c7e01f80da116812e1748186748406f01f8429016c052012827200c805a018806d016c04a022806201380b201480a6a0f805a3d1406f06f870a012406300c804e02c80520fc804a01b84a231f807e03680b61f3842a04b818606e87ce0189d3245d9d223338d7a175839a75840b731f859206e928d01bc03201380b201483f20128c7e01b807e10a81ba029407f32d854e0e2406f01b824e131406f31b8c7e02980da10e844e1318b021f3854e33985923558fca052404f00c805202c80c201b80b601f804e8ed407f012803201480b2030806e1c28122153928e30d83f20bd807e8ba8d95048c0b6166a7da8e1a3b60f8928d045c1228108852045406f012806e022c05209c406f02980b201b8ce624f854e0308d6a01480320fc804a31d8c7e31b84ae47880da8ba80564a3908a74ca7424de859202292ee0a7893501bc0c202c805200c804a2ef85ae3338cb6063806e1f3a7860158c2a08740c302c805200c83f201280c2128813a153814605a8a9606e416b92fa27a121414701280320fc805202c80c204e854e10e84a24a38c3601f413b36284a210d83f2333859a06394b24a3a4be89e88e1030c04a00c83f201480b210e80c2339854e31d8c6e276819a8cc89e6294a98a1a640c300c843a10c80520fc804a333859a0638c2a31d8c7e8b4821e0bc984e4a340b301480320fc804a2ed8b660518cca335854e06280b2305816a083806e417856a9ec888e21d85c61a3869231fa2d2036898a6bc8a1502cc04a332854e0518b6600c8bb601483f230180b202d813a9ec85e228e807a01c928e) (ReplayFast.packedGroup 6 0xbe83560db96025a091325a2a68a34fa14e3688e9e3aba13e2f890421ca8dfa132863e321a532243a3023378b860038bee2b3a9590dbda6a384836d057c15e66443e35648a6256243db1d4a5a10ead13a02792d90e8ca4e38da632a3488050cec1020ce437763886b6664412329481210dbc6b657f4333587976e58642fb00d801e06ca905051c6b24ee406301881466ee849a7ae4237605805656d4147018848211f9bc9050cf3287a818a0cd40b71869ead027c00e02da83e050875200c809e38498921cf997d027c1421d4803202780b600398921cf9979050c14203680b608d800d050c0daa0f809e02d800e6249a2200380b6027a83e0518abe65e81423b99919051c056051429b286970d051c146384853d08dc17e076c74e9c0414701598925cf409f0768ee6626837605187ce06e809d051c1da3b9989a0dd8a5a52d800e0a980b608180ae1d481460369a6e242984a91288668b4a1420df41db00382a601580b608183ca0aea886051c20605141bbabe8c7e3778d224268cde302858216784e61538865062c02a4a9409f0278031042cfba39e8fb68858fb286f83460a682ce90aa9c60db40b7a0f80b606e800e02d818a02593de0a9810a4ea98324f3410b89f93ca04293cd06ec09606e418b01580964d240b700380b6a0f80960d2873e99d943a7b88ee605e40b70768a5a0038a1e025873e02d818a00ca36a91680ae9248632619420f9a4a19228841db0ae800e287805602583ca025a8860a980b69b0a45a362864a87f9dd905ae92211d8329027c74e03640871929dd9015c086076809208380560278086076809248883aa658409f02480560768086384809e657922205a409f08d809e02181da0249892655423702181da024994d027c056076808637b809d04fc682085409f0249222027410b0a99a2d027c092a04810a027408702181da024813e49a8e125af927104fc13e015809202181da9e685f61cf833213c834a2af9272368a1f23948f123c68f1e31f8f7a3a482fa08da3710bec09241483da0fc83fa2af8ad2496890a25f8a1e0a9a3022678a7678b9e720de8d0e2328c222e998a1021d6be021421f037903e0e8854d021c0560218a4e26081da0d282e62ba8abe024816aa1c873e087842a0be83a6203812e258a37a3a0a2163c28fb62bc89c228c99ea368a1f220783b6085a99614b42fb1cf834a4a88fb6885a37a04b421f01581da021816aa1c88e905acace349a70e8bd87ee21940875af8086076816a07a989204b416b02181da0d280560248a5a05a8ea61cf818a63d80d667782fa8de418b1cf8c060d28abe287a6c20a994123428e8a88585da3de8fb6282899e94a87fa24f889105ac08608181da0d28abe024818a1cf816a02494128858fb6087416b05a8fe203540875af80850eaca5a1e8a361021c1da0cc8c7e0d280562af809202181ea10a873e0a983ba141812e085894607783a697a89768d5817633881c63db8379077e63689781dd021c1da0cc8c7e0d280562af8ad202480863018ea60f0908a4fe93ae25f8da2394a1f23218f1a3368f924f9896a22b93e9021c1da0158092062810a42293fa02182a60ea93ae87c8f123de94be4f943ab02d8a390ccc756a388031042ca5a0ee82e6923833204282f2a29835a20842f301087ee19b423b0b983ba8a08aea0bca86208e41dbab8805506ed8c64f6417b4ef8e124f0415f1cf8031048cd4a8f04057015812205e807d048c1da015817a057812235181da01581b905ec12207680561e9412305e829628d81220768092015842aa04834a39d812d05ec12202480560eb412301581da048817a057c3aa0f8896205743e302486b24eb417b04880920158abe54b94de045901e53f412307680560f582fe353841a31f81ba0f881222928aa22978ace349817a8dc4123024811635382ba6a8812265583e69218d0a91686de5ea43e72598956652a39e654412328d80920d295d61b78e76259812266743e328d809202780b60e6e45a1b7936506ec0920458abe4bf94fea158e8a8858f7a3ed92a254685da3428d268c0952105ee3268bd88b1015d7760e6805606e817a1ac875231f8dde00c873e63a8e126398d261c4800d05ec1ba01582960e681da036874e05e803288580ae3ed86b2ac783e2136991a384991d0f8c2ba05141bb0e6805607681ba1d480321cf86b24ea41bb01586b2036874e00c80ae01582960e681da4f08e124ef84da0ae81ba4ec9c750e6c78a4d480da1d3803202b847105ec74e05e40575dd83e240483e20768abe1cf8032015839a4c3875213680da55b889e28c84010e6c73e00c81da2af8da2384875203684da4c2839a53d889e5df968d015c73e00c83e20768abe015930e0f9956e1d48a32036889e100e2163eda49a55340570bf878a1cf80320f881da2af8e120f98fae435930a2b3875202b80da717889e8858fb64a8953a0158a468d9a63206643e70bf878a2608aea2928d4e4f4a27e1a987d287243e3076800e)))) (q (q (q (ReplayFast.packedGroup 6 0x98382f600d840608484b205780da14d852a00382ba78183660a79441084c49a957849e084848a126815e036849e05da7c695d421305780da127849a05da5769f1815e03684b214d849e14a849a05da5769838c3600d846e0258cd630183e67e4914a05780da12c853614a849a127817695da60e30da83e13b8166766821212a446f05780da12c8536127852a7d0815e03684b214d852a126849e05da60e95d8c3602584ee11b86566f544b3126803112bc4ae74784fa74044af14a851280c44ab0a6a7be027937a1b293b9127c49a0579d89126c0ae127809612684a305780da02b84b212884aa12b44b38aeaaca01a44af02b9abe6b0815e03680b67ab861e7b08dce3708dd29aa837d12ac526191864a18598be8ae9f1e3739f21128deaa191861622e449f05780da999a6ba299ab71126c0ae532448f01aa1ea02d41d705781d5098e7da098419b0669f5e1879f7d0c1c3063d144875b4a2a1008c02224641f300881f1120c0228cc41cb00881c911fc0221614473008863511ac022189446700888b103fc02203f445f00888650c3c0220c3445700889f9114c0228ba41fb00881f9058c022058444f00898950b4c0220b4444b0089781111c02242d434f008834d10ec0224e74437008a2a910bc0221c7441b00896c1101c0221d84403008aab10fec0228a743f30089c490f9c022a9343e3008a3b10f6c022a3043bf008a4310eac022a2941d300881d10e7c0228d2438300890490bcc0225da42df00897790afc0228b342b7008900d0a2c0222ce40470088045098e516337410b1ab86e263f40870f4806b021864601a40b7042864602d40870219dfd093cfbe15c97d508cc23256886ae57a42331b486aa566421f11e84926f341ff07f94d26c441ff185864a6d941ef185864a75241db872a36a0ae41b72788f41066c64a185a05d055c13a140851a62140e7039813a18682be78d413b15e9d01039c4d2140851a1869d1d037c0e618680dd034c0d2193861a83c4123039861e8319d8213fa081039e08e75184fe81640df1349e41034de9e1879e71026c2ca823852275140430b1988900fdfb21879ff100ec28a034402f008812288a401f026802e05591ee039926a00e910601591560b7801e4968a1e0a9803e49ca2a61d6a2363c1403f44182a6015915660c924d007c01e00b809a441803a015915605591ee039926a0fb83fa349ab5a037813a49c401f00b809a441803a015915605591ee039926a00f801e0fc83fa0ac81160f3804277a8676777415700b809a039926a00e83ee00f801e0fea65244182b204580560f3810b77a861677640e700b80e602686e642e40e700b809a00e8e1249c824e1ad91ed037c9b60a4a4d61cb8f3d026c03a3878e1a02491363c3912d010c02e42e80421b99269010c02e441803e00782b242e90a68dc925900ec02e07f40370fd83eea41928900bc02e02b815e03683ee00da6e6066402f05780da0fd83ee0078036025a5766e782b5008c09a0378ae22cc89862cd8b122b380220558daa1f988b60879f01008c0de00b8cba153815e02581b6036809a00882621c587de1f3839e0f240230268ace0378ae21fb80221fd8986373a426201aaa226f402f057809606d8022010803a00ba7fa039409b03787f62cc8b362c481da10187e636aa402a5a875aa0f81ee042809201591f2494924a45682de026410b04291323879109076c10a05583aa07691323849129076c156057800e02580da027823204292d205781da0364157055810b1fc80dea70838207b810a0e080deab092760249139042ce1a04283824568056442410b0bc8a360e087ee386907a9c3925e494a49a04291090bcc3820bc90be02490a10e0c15e00e80da0bc8b2a0e083ca13b9cb9098c03a09840e705780da0088b1288180e50bec15e0368dde6c682b50bcc2fa008802e0bc98660ca85e29d042fb0be92aa0ef81ee0158c650bec3d205780de2b8a8620088b320108b1202b860688182f20be8031093cd5e09343c766e809259643a71b897d10e4c74e1ce874658243775a6809255c411f111839229382ee3588b1a0dd86a61a8a9160cda2861f283a62ba83d22938ace047a9d90e9cd620bb8b1a1a8a9162938ace2608376a65a9d90e4cd622c68b160dd82ee29389820e4871611186a20e9a9962ec8a1648a883e2058b222c78a4e2b3898295d82b62de880626c8dbe0aa94910e9c0da9fc9b4a15a9af10e4cc7e2b3a80a31f8a4e26082ee3588bb22858bba33743770bb8ace06e413f04f83a50dbc78619841bb29381b90d5e5ba1e641bb0aba98d057c0961d4889a057875231f8dde34687cea2181ba0f242fb0e4863e1849e090a6d33a0279431057c7520f687ce1d6a55e1e4835631f82fa0db815e00ca83e0278ace4528d2e379909a36c8cde3388e9a24f873e639829a0f199690dbc752957835600c836e1cf83750dbc75200ca83e9578e121cf86b663a43571d487ce1e4a55ea0f875a00c83da34283320f88c7e) (ReplayFast.packedGroup 6 0x5c801603687de373849aaa5830a1e184de1448bee48c82ea9094227036809672e41f329381f1074cc36069410f005aa9503fc10e03f81d102ac2fa02a40230ee8021057c15e15541a706980d9088cdaa00783e29958cf61f9421b007834d082d9ae0249649013c21a01341ff13b9239064c05656840e737381fe037c0e6138801614b84b2373846e06480dd039c20a314852e12c8b8611b80e5082c4e2005820a064c192069421f58d8056678419337484e200584e60068c4a97d81ae46b819205f420b31481ff10583ee115419b6919a4a2ab41930b5836103ac2a6a0640a31b686b600ed8fa01595e9002d3f20159325001c05e001800a00eab6a0959ead00ec0060178f3e07f803a0b28566127a42500fc396093400b017800a00188fe3cf803e028803a0b2826a05984ed00fc05e002803e6f6988a08b84920019fc223f801eada81ee00e82ca30d80ea7eba3fe0c39cc903ac8d208984c64db400b0179bda0029d9e3cf88fe00180a207b820a03a9bda62282ca1248cd61318d8a83a937d03acf3e23f8006028800a09980ae001817e3cf40a327487369a0400b001800a1c98246130400b6228006002816613b82c5002c03a1c98539001cf3e00181ee0bd819a62288fe01789127ee80da00286d21249bda03a85e608180a103aceea87e90829c69d9d002cf3e0bd819a6229fc22449fba2d4800a7d189127ee80ea3fa8e4287e8efe42085de76787ba16a9fa9002c9127ee8c1e03a8fea3908ec687e8efe13585de00286aa10940eb244a1667ee40a31569ead001c912489805e2449fba0369fc223f988a0019fbe0289fb603a81923908efe17982060889eae1569bd9064cc1a7f08b5223f8c5e0e288d67eb84be00f40eb1f19889028c9127ee8c1a2d480ea2d1400701780067f09fb635d988a12580da36287c62fc97d5001d88a01789127ee80da7f088fe1f18d72334803e235822a0288ff63fe8e423e8a1f63bf8e2a00185ee01584927aba7ea6f6405f0c581ee0878912446861619288fe825805e2d680da11ea73e3afa1f60948476108841e024819276e44770889f221569c2d107cb5a11ea73e3afa1f601780da10880921ee80067c8a0e2235927a83942532d6847a9cf8ebe87d805e081842202480060649f222359dba094a0e50c5c64a185821e3cf8912446988a0bd819a11e83163078b5a31643172d68fea3fca1fa87790829cd9dba9c69c2d087c616192821e1c9988a14984f683c8686817421f185864a087a0950bac2ea19286166da42eb6c5861e6ba41ef07b858d087c52207b41c30d180921cb987a3a7a21684f941287c81c20a480da655854e8dca80d070c72e036a4d6153416b6be86166d6410715b81c205a80da041aaca00787a215c41c30368d22041856e007821e155a92211d841e070801294587a21eb892e16f4243024872e9b0806e408421f0368d0a15b8d260b48106ab28242284831a0c582ea9d098ae945821d0b4c5860b880925ea8e865f34243041aaca036801e1e887ae01484824ac80da041801e1e887ae3488dd23498a5a15b850a20a82429d08a0211482d2a51821216f44836d586166bd42430368d2620a856e041a5160c7801e1e887ae0f4891224b848216f82420948e8d174e92211d8335173e71e535ab31172dac21859ac916dc2fe056458f736861e73d455b0c783d5118c972672421b0868559013ddb608b804d087c462087458b0f480b5161c0f2568458348581fd15fccfea45457b2b8891d15dc576786864e7fc4577191864a7a5457301487ae3ce423f836896208f456b03c96310b8c0f25f4427303c99c9054c2720a240f30b8815203c86aa0248f0e38696050b8c56a054c1521b58571054e46a05481a2041c9120078d4e2968ea6117a36a9d094b62c28db20848ca2202a7b62a68ce20b8a1ea041457303c8092386a46a51b456f007816103cc7b205f891215b86aa0738d4e024801e1d2a27a59d96461b5946628ea3861178d0a3708bca0848ca220283c603c966915bc6aa1ec81ce91a856e0248cb115bc0925a0456b1aa80921ec81ce3879601158c01e10e42ab0aa8045120c7ae17243532948c0625d83c20d48c7631b8481157ca1e40289b9137c4ee164801613784b5156d8b276d820a74b454f656809258542f308082f1146c5ba831851a74e40e309180e113cc0923869661065c6c6218415f13c8195036c15e036454713c8715150c4f2912453f16080d914ec4f261b453713caa6914bc4f26c6431313c8311145c4f215141af13c81ad144c4f22a3450713c914113ed1fa03644ef13ca90913ac4f2762441713c8415139c4f231144e313ca555137c4f2a3744cb13ca91d130c4f291744bb13ca66512cc4f2958449f13ca1d911bc4f23ff440b13c8b91101c40a036436715b80d90bdc562036421313980d9069c4f213b417f13c875500dc1a6036400f003821205780daa0f870e05f8305003c49a05d8036127815e036a60e95d8c36117849a127815e0368176)) (q (ReplayFast.packedGroup 6 0x5a8c1606c80da007a2d6230ab3697da96aa0a805201f416b244801e0efa13225dab3633840033708dd22da800a244801e05a8a9e2a4816eac181ca002816a37089122a78a92374816eac191d609f83420a480da007872e0688fa604b821e015819a2fb8c0e66a81f6060808a00099ca07781ad07dc0da20081afa0682120fe419b002816a37089122a78a92374816eac180da054c1a208781523e9418b2da801e072416b0028f3224480da475818a2818a0207d8ae62baa7961eb8169062cdc23748b6a007819a06b818a2f3aa3e2ab418b0368fa6068800a0a4801e06299e207e86b607341fb06880da007800a0a48fa606299e23128f322da891207e822b2fb83a507ec4660bb81f70cb86a106bcb6a27d8bae09d833e111419b3708dd22da801e06689f60cf82dd014c2ae0aa400b03c8009012c09208a8e1e59d400b0368052056891207e8daaaa9800a08a804a67580d62188056021a3821c083de1ad857607d8cd2a5a400b0368052056800a58d821e1a799be021822e1c08259002c05216080da056891207e8daa88eaaa62b988fe0078bca1b982a6589963251481ae021800a8eb896218085762c38b2633f886e0fc897906be3821c081ad0a9c0da1cb82a68cd8f823a58286153805693596fd0a1cd12289a6c107ec05224480da00781a23e9a8120d281fa2ff8bee303839e376812e2b3a81a096c2a61cba67609641fb036803e01480da1168fa6068a8120d2815a1cb89b6a0682a607e80861c0812e1b8825b617820907ec21e054c0560e940532da801e0148cf63748dc218081fa2b9a23a054a96907ec0da0148b6a33d8d32182828607e85f21cb825a068a8120a7c26a01c86e617e99e909ac3ae549425b0148b6a33d86020368d9a34c860a0a187c207ecdd24a48a4e9bf8335014cb6a03681fa0688fa63748dc2a04834a09a825a34ca81a33c829a16280520bbaa461c083e90a6c72e99d821d09ac0da3e981a202d80da0f38056a52821d096c98224480da0079292293825a2ba828e0b9816e06e8bb20cd80460408881096ca4e01482ee29a811e2208335014c0521eb92b107ec912271891207e91d62da801e36a8cd238082120b741fb3748daa00781fa97d8c9a1d78e021eaa86507ecb6a007841900ac01e004802a07e85fd095c37e204854105be14605b42530ac81e9093c24e09482ba07a425310c8621093c01e0b080462e681e905bc16e47541eb0f58069001c7ae01481ea00186167fa415b23f815a16d82ee08b42430a999d506bd6362188d122a241a703481a614c81d1023c0e602381ad026c09a62b41a7069895108fc3ce017c1ea0179ec108bc3ce01a422b59e809267642270fd87a1026c09aa3a82ca14c861aa23409b149861602641eb192861e08941d31fa864e186a09506bc51a19384d278d413b0489886140871a04e41a7193861a752408f039808e06984d2140864e76041a7039808e16e864e71f408f13f8532820864e790861e8168282143808e2e28f8a0b08322869419f0b7819b06a8e0105bc16e86a419310b8201062c092a048dce1cb80562af818a3848da25c7877e9358f063a0a21627289d640b8fb637e8af23218689062c0560248dce1cb8d0a06799ea9a78a32090893e07a8ce234b81873479099013c056024971e63f804e3d3417b09986ea03c802505cd7d202495b1059c7e6337414f2fe93260619625051ca7e2a0a23a04cc2be36e82de380410b053810a5f586b65e540fb0f4809f06497d1009c0264fe408b00993fa024933d013c04e1da971e1dd98fd013c76a657402700980923869335009c09e422804e00993f237b842a00283d24c9808a0a980fa4eb98324f940fb2968ea68f48c2e06293b5027c04e0098dee10a80fa4f193ae00293263aa8089013c02641d8dee10a874a00992fe37b842a0e68026342800a00992fe422804e1cb934e19e9325013c0264bf908a0a793f22ad8dee10a804e342809e4d382cea9da24a1b7893e0339366096823e4f9409f0098009013cdde24484124c9402700980da0138ee610492e61ac931d013c02602b809e532804d027c49a007802637b8e1202781624ce409f3b9809e136817a1ac9309013c1464c1402701380260078749013c04e50c8ee61ad93b9013c02629380da06b8e123b9933a1288411009c0260a68e12009933650c80da10480ae12686b60db93b9009c0da0138132424802610441334cd804f036809e41693221ce8032009c43a12640171d380d9003c1a602ba55e18a800e00c801603680261908f15009c40a18484ad005c62a069800e02b928d003c1a600380ae226400f06980ae003810e074400fa0f822e35a862a036a7f20258c360fd87ce08a8d7a1e181d274c8026005816605c816e3358dbe3728bce2ab898a48c83e62fb813200384aa013819908bc62a036a7f206980960f28c360fd8032074817205b822a1178dbe3729cbe2ab9a7e1479a7108ac0da18a803219083fd089daea00141a70898c36069816e) (ReplayFast.packedGroup 6 0xaaba11684c62bb82820178d2e3478401006c02a244801e36aaaa634b8212067400b00a80da155800a008822608b400b00e801a00a80da0f38556002aaba91a802a15580da9428459006c02a155aaca006403b00a80da0f3855602d40373e981a203a402b05f802a371803604381fd00dc02a3758dce0c28582141878614482e900ac036075802a039803a0268ee6ab2403700aa45a126402b02b87da167849a127801e075809600a87861e485a21448cde3388bfe2fb8c0e0e7897a2b8893a27c803614d808d00dc0420268dd2154402b2b3809607580ae1f6849a007878616885123378bfe2fb839e37680de0958099006c05a00089121608a7a03b801a00a88fe1808b1a33f8cea3378cba02e832601a402b8ae8035006c0da006823e8ae822d006c0ee0168002036801a03084b600a8aee01d819100ac01e05681ea16480fd006c0ee24481220168002036810623f81ea17f802a006a5c604d410724496d21218076971812903bc0da01680021318109030c05a00080da24484b603080ee0f540c3036831e04688fe0f485fe1648596858405b03680228a98daa168a4a5009c01e059402304180060168022015872e04540230018142197809e58c813a030809e0509632001805a008802605296222598386a9d414b93c86b257a40c30508006030805904ec17e24483c204e9a2e588414300186d60249466386946d027c19659d405b15b80061cb809e05c8376161805a2af80f2aab949d027c10615b80060ae872e02780f21b79451041c006136409f0278105045c09200c95260a586de1ac817263ea45a93c8c2e66a8a4a675809266e8dce0da802646a81de118410702481420f3810601a8d0a04584da7769de611e82d1050c09203041070f386f9027c10638d809200c84ce045a70e05097ce527809e5a682e22b18a1e05283ce0d190a60b380b271d81c6779875a9ab80ce099a2a6009414302486de00883ce77984961249df66109ba9041c00600c40c300886de027403b249800715880061268105001c0c200e800608e83ba17340c3158800600e82e6296aaca3a9814102aceba241403b00e8096296801e04188220ea827e0a3403b00e8a5a52d8006158801e126817e0418d263748dce11a988e02a815500eca5a52d8562126810600ea7ae1e796a500ec56212680060418d2605780c200e8231057c00600787a1041c00605f810504ec4f2589403b024805600e99e61539ee267541232a192b5001c5621268a3a296801e8d881b68da8d8a8ca8d42048929e84e83822a1813a208800504ee36a3508a3a2968562362a32a048929e04e8912352801e2fd9576117815769ba132084890504ec562126817d048c336610860223f40d33478d2e0a240bf02f80d1023c0e6069815e02340e30b981e60eea2820bc8265035c122055813a187853214640bf07485020c0405b03c805902aca5a0b985d1029c0a6a0f8331029d0fe0298162029a45a3028d1a348800e3378f5a02a40a75678ee61ab95e501bc21e1b98023514805654940030028292036872e0088daa00080f267896368d0804d000c0225af800100dc31e017400300280022448022aa99a6e0ae8a7a16080da03c804a00d83d2017a2ba0a0857ea4582ee1d9824e0fa404b012834a01b404b02f957d00dc0da00282920088002244aaa636a80362898dda2ac8d122688be23ed872e99d80f258c96263cba2d658a40371cb804a02980d667588629a789461bc40230028292036872e0688fa6a04834a008803629f8acea06812e99d8fa60d281a267a99e25c78da2624877e022a5e6096855e0e38216071866500dc02203681a2a048fa60d280020028292244872e3768d9e36ba91600d99ea678971e2b68abe1dfa4d63c1805e3a089ce27582da0f4a1be3c2902e3c882060e3872237e890271340370368022000800a2448dda36ba91608f81a200d80e2a0688060aba3f9038c1a2a0482863e940831cba67500dc0da008800200289123768daea45823e068a8123e9834a007872e00d81762009152a06839e2938b6d00dc0da3e9891207b812e060808a33891d63a385a60c7826d008c0da068a8123e9834a08780220688fa61cb8ace99da819008c0da3e98056068821e24480020078dda008822a0e740230368fa601581a20878bfe0e940030028912036801e1cb8dd2370800205d82f602091b605a81a23e9a8120d280362ba821e851880210da81a2698bb20fe80223348c4e84c8aa603840232ba91b602089120078ce230eaaa2008a13100dc0da002800246d80823708dd23cc80360f485ca85181b100dc0da05a81a2a048fa60d2800a00081762da8d0a0a48912007872e04b8aca0de8e8a3de80363388186a06a3368c099e100dc00a0008036ac180da05a91b602082f63708dd22448cd209784fa25c824625d821a09e816e116a8a2694a59d05bc00a3cc80da2fb816ea0787ae171416fa5b827505ac0020628dd200291b62b98dc2851ab062aba23a0208b6a))) (q (ReplayFast.packedGroup 6 0x8805a36a80b2013844e0a8403b00d80da00180f2000800a6108cde678803e0138cba00e403f15a818e0d1808100ec0020029842337803a0104007000800a61091ba000800a6108cde32e8036036805e00180f20128fa6000800a6108cde321872e010803e085a81a022a67603d971d017c002002984233a893e00d80da00480f20148fa609a95d6a044053000800a61091b9006c03603699ca66a83c607799d5002c00a004c0360368f0e008400b00291ba0028cde33a800200d83660368012009804225c892200640430098cde33a801e00f8cae32883fa0e7880e25e403f00d80da0688cde3218cea25d812e00f99e26738682082403f068a81204f818e09c99e6a5499aa3688d3a23b402700d80da2b381a2a048fa63378c8633a80020d9801e087805600a99e625d89723688d3a04ba20266a99ca8be8f6a40e8dfa1d68cae32880e2079a1620348355004c0360368fa6068a8120d2800a33aa81a25f8ac6004821e015802a8cd99e625c8f7236881be04b401300d80da068a812009a81a0218fa5002c03603680022dc800a1298bb64a7aae63058012098a4da00f400b0008b7200d801e018800a97d8d3286d8cf210680da068802601480761ad8041014c0da068a812a0680263e986a20bf8085002c0620008036036801e1cb80520688d1e2b3a812017806a1018bee034807e01b800a17ca91629a829d002c0360368ace3e981a2002872ea4086961d68ca21708ce249e812ea76a4e62b2829209a901a01c406f068801e01b82e6293847e0cd407f03681a201f80a2087407f03680760688fa61ad99ea070971d01dc1a20ed81cd01acace00083a200f405301880022dc8daa88e80523058dd2017405336aa23a0008b72007844a0188036036800a1018c0e1d7a46a2b38222034a39204c88be27aa9da01f8a0a007a492014927a03240630188036036806a0688fa6009a81aa04834a01d80870d28ac61cb837299d8e823a299ea678971e3c28f7a368877e1524077068a81a0a68fa501ac0020078b720028daa3768cb605140630008b720078acea7f8dda4a78bee0e7405f0008a4630395c9013c0f2675403700080e6002817e00d808e02f8002025831100dc17e0008036025873100dc002039800a14580d5009c02200d400301d805e0248912036800a0098022116800233a91d613e825e0184027024804e021806a000891200291d6aa98c3e8b1800a024891247580760138cea02aaa2a00984fa9818b8d021c076013809224480da002808608b80060008cea47584fa0978329021c04e23f805e02480da00780862c381ca0088151021c0760248912036800a180860a8eb80220008cea02a91d6097820101dc04e024891201d808601a800246e40870178092036802202e4077013809203681ea0218006000802a02480da01381ea00180c101acd46076405f013809201780020018c02036801e0088d4607681ca08b405f131809a02480da01783d60f4831a044810202489120078cde12d85ae16c82b5017c09a0138092036806a01780760a082520b081260139cc23628092244801e33784b616b81f29b680b5026c092244800a13e8ce9013c09202680ae0818002244800a33a91d613e825e13180c6aae8305010c72e678804e01040c7024809a030c00203040af024809a00080ae030c91246e40af026809200080ae131809a02480da02e40af026809203680ae02ec45a02480da000aaba00a83d102bc09a02480da3e981a202b8002244800a007872e04991d63378cea00a84b605d8bbe02da702a0680d2327897902dc09203681a2a048fa6000971e67a8eaa94298fd02bc092026800224480da02b81a23e98ceaa04826a24f95d61b999e102bc09203683d60268002244800a4758cde08882ba1bf848d026c092036801e1e88021024c17e075817e02b800a42a405b678800654940470248056090404303c963500ec222aa9402b00e81a200a872ea068fa60879596a04402b00281a2087802a151ab6a2418dce4e1402b0688fa601599e62b382e606e8a4e2608aea00789123378ceaa048c8639481ce047802a0e8840e0e783fa30e835e0d68046a90843ea92833900acfa601581a2679a8123218e520738ace0b981ba29389822ba801e00a84b6131843e16c81260ad80c61a4857900ac01e116848a16c879e11082b5006c3d205e400b0378042002800600a8556000848a1668019010c02a036800a001845a002800600a855601680c202684b6122823600a80da0268556030805a00280420b980b612d83ba12280fa387817102dc5a616883b1026c0c202e8b06026805a00a8556037848a02d40df030805a00a855612d40c3166804102ec1aa01040b7002800600a80da1cb837616180f20d197d699d97cd026c042310802a244801e034aaa5016c02a00280061558001010c00a001802a1558002006400b00296be002802a036802200ec1a201b401b00a8912337400b00a800a0ae801a03683ce155891200784da) (ReplayFast.packedGroup 4 0x600080120034003005800a0fb83f60004017005800d004c0120e4401700481a23e9873ea04400b2448cb68e4801a46e81e23568a7e005828a0848131001c0222f980060078026003874e002402700980222f98006007803600240270048022301801e589962258c800e1d28032218400b244800a000402300480220e4800d008c91200940070088006009ccde0078029001c022001801e3028be6009800b084800900accae3288009008c912001c0123c3801e0198b8a00184ba5318b7e1328c0a1d28c6e10e845200a800e0278746589865e008814e14a83527969bb23d59e55008c0126989c9269987fe58885da980802d001c01e001845600840371d1800d00cc20e1969a2d000c002092402b0008411009c00214f402300084e9006c0020f640170009c61004c00200c801200580a5004c00200c873a036400f0008031002c00211c400737780030008912003817d000c0520048006000800a6108cea00d80da0688fa600a8026015804625d89720064007000800a01e80ce00d80da007872e001818e15a80f200e8d6a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3814:=zb 53 3 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3817:=zb 53 5 (by decide)
  intro h16 h26 h28 h64 h78 h87 h88 h90 h92 h93 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35588 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 54 0 (by decide)),(zp false [17,54,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u26 Z894 26),(zp true [7,35,41] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1754,(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨Z2669,(zp false [3,18,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z175,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(zp false [29,30,54] [] 0 0 (by decide)),Z175⟩,⟨Z1099,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1099,Z1099⟩,⟨Z2012,(zp true [26,31,62] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z348,(zp true [26,41] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3258 u128 128),(zp false [9,17,20] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1470,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2505 49),(zp false [17,53] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 5 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨(R u87 Z979 87),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1833,(zp true [21,26,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z194,(zp true [14,21] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1115,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1115,Z1115⟩,⟨Z2050,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,24,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z381,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z381,Z381⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨bk43.2.2.1.1.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3328,(zp false [9,20,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z618,(zp true [7,14,19] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1527,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1527,Z1527⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3652,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1002,(zp true [11,14,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1879,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1879,Z1879⟩,⟨(R u126 Z2778 126),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z262,(zp true [19,21] [16] 1 0 (by decide)),Z262,Z262⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3080,(zp false [5,53,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1398,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1398,Z1398⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3451,(zp false [9,29,33] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z724,(zp true [7,19,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1591,(zp true [19,21,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3715,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1939 u102 102),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u87 Z2831 87),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [21,35] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u126 Z3191 126),(zp false [6,29,33] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [41,59] [16] 1 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u28 Z1420 28),(zp true [14,21,35] [] 0 0 (by decide)),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3496,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨Z811,(zp true [7,26,62] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u28 Z1636 28),(zp true [19,31,35] [] 0 0 (by decide)),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3762,(zp false [17,24,57] [] 0 0 (by decide)),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 9 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨(R Z930 u90 90),(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1778 u102 102),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2674,(zp false [3,20,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z181,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(zp false [29,33,53] [] 0 0 (by decide)),Z181⟩,⟨Z1103,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1103,Z1103⟩,⟨Z2020,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨(R u26 Z2962 26),(zp false [5,20,51] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z357,(zp true [26,59] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3270 64),(zp false [9,17,30] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3593,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [31] [16,32] 1 0 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z990,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1853,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1853,Z1853⟩,⟨Z2734,(zp false [3,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1121,(zp true [11,38,41] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z2056,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2056,Z2056⟩,⟨bk107.2.2.2.1.1,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z388,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z388,Z388⟩,⟨(R u26 Z1324 26),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3359,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [7,14,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u126 Z1560 126),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.2.2.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3670,(zp false [17,18,51] [] 0 0 (by decide)),Z3670,Z3670⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨(R u28 Z1006 28),(zp true [11,19,21] [] 0 0 (by decide)),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1884,(zp true [21,35,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [5,9,33] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z268,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),Z268,Z268⟩,⟨(R u87 Z1185 87),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2155,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z2155,Z2155⟩,⟨(R Z3102 u92 92),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z459,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z459,Z459⟩,⟨Z1404,(zp true [14,19,26] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk109.2.1.1.1.2,(zp false [5,30] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3456,(zp false [9,30,57] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,21,35] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2575,(zp false [3,5,29] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3721,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(zp false [24,29,53] [] 0 0 (by decide)),Z158⟩,⟨(R Z1064 u23 23),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1956,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z1956,Z1956⟩,⟨(R u120 Z2872 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z328,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z328,Z328⟩,⟨Z1213,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨bk43.1.2.1.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z3203 126),(zp false [6,29,54] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,18] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3506,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2650 u56 56),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3767,(zp false [17,29,51] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z934 u90 90),(zp true [7,38,41] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1784,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨bk49.2.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z186,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [29,53,54] [] 0 0 (by decide)),Z186⟩,⟨Z1107,(zp true [11,31,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2032,(zp true [26,38,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u126 Z2983 126),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z365,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),Z365,Z365⟩,⟨(R u26 Z1312 26),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [9,17,53] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z604,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z604,Z604⟩,⟨Z1490,(zp true [14,31,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk113.1.1.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3613,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u28 Z994 28),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1861,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1861,Z1861⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1129,(zp true [11,41,62] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2064,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2064,Z2064⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z397,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z397,Z397⟩,⟨(R u26 Z1332 26),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk45.1.2.2.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3382,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1575,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk49.1.2.1.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3680,(zp false [17,20,29] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z1018,(zp true [11,19,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1888,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1888,Z1888⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z273,(zp true [19,62] [16] 1 0 (by decide)),Z273,Z273⟩,⟨(R u87 Z1189 87),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2178,(zp true [31,35,38] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z476 26),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1410 u92 92),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3463,(zp false [9,54,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z764,(zp true [7,21,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u87 Z1616 87),(zp true [19,26,59] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3737,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,(zp true [11,62] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z162⟩,⟨(R u87 Z1071 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1964,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1964,Z1964⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [5,17,30] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z332 87),(zp true [21,62] [16] 1 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u28 (R u26 Z1428 26) 28),(zp true [14,26,31] [] 0 0 (by decide)),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3524,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,31,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,35,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2654 u56 56),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3799,(zp false [17,30,33] [] 0 0 (by decide)),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 6 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨(R u87 Z967 87),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,26,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z190,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨Z1111,(zp true [11,35,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2046,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨(R Z2996 u90 90),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk43.2.1.2.2.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3320,(zp false [9,18,29] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1520 26),(zp true [14,35,62] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3635,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u28 Z998 28),(zp true [11,14,19] [] 0 0 (by decide)),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1870,(zp true [21,31,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u126 Z2769 126),(zp false [5,6,39] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1139,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨(R u120 Z2085 120),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u93 93) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u64 (R u28 Z3065 28) 64),(zp false [5,33,39] [] 0 0 (by decide)),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨(R Z404 u88 88),(zp true [31,62] [16] 1 0 (by decide)),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1365 28),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3432,(zp false [9,24,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,19,38] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1582,(zp true [19,21,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3707,(zp false [17,20,51] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,21,26] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1913,(zp true [21,38,62] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u120 Z2821 120),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1193 87),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2203,(zp true [31,35,62] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [38,59] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1416 26) 28),(zp true [14,19,62] [] 0 0 (by decide)),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2329,(zp false [9,17] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3488,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩,⟨⟨Z775,(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),Z775,Z775⟩,⟨Z1625,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3758,(zp false [17,24,39] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z166,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [24,53,57] [] 0 0 (by decide)),Z166⟩,⟨Z1095,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1095,Z1095⟩,⟨Z1996,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1996,Z1996⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(zp true [26,31] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3216 64),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,11,21] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u28 Z1432 28),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R Z2457 u16 16),(zp false [17,29] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3547,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2663,(zp false [3,17,57] [] 0 0 (by decide)),Z2663,Z2663⟩,⟨Z3813,(zp false [17,39,57] [] 0 0 (by decide)),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 54 1 (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.1⟩,⟨Z906,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z906,Z906⟩,⟨Z1755,(zp true [19,38,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u120 Z2671 120),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z176,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(zp false [29,30,57] [] 0 0 (by decide)),Z176⟩,⟨Z1100,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1100,Z1100⟩,⟨Z2015,(zp true [26,35,41] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2942,(zp false [5,20,29] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z353,(zp true [26,41] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1304 u90 90),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z559,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z559,Z559⟩,⟨Z1471,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨bk113.1.1.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3575,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 63 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u65 Z34 65)⟩,⟨(R u87 Z980 87),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1837,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1116,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1116,Z1116⟩,⟨Z2051,(zp true [26,59,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z383,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z383,Z383⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3339,(zp false [9,20,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,14,26] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u26 Z1530 26),(zp true [14,38,41] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk49.1.2.2.1.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3653,(zp false [17,18,24] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.2.2⟩,⟨(R u28 Z1003 28),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1880,(zp true [21,35,38] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2787,(zp false [5,9,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z263,(zp true [19,21] [32] 0 1 (by decide)),Z263,Z263⟩,⟨(R Z1144 u88 88),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3099 u128 128),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1399,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1399,Z1399⟩,⟨bk109.1.2.2.1.2,(zp false [5,29] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3452,(zp false [9,29,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3716,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1944,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1944,Z1944⟩,⟨(R u87 Z2833 87),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z300,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z300,Z300⟩,⟨(R (R u87 Z1198 87) u88 88),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 Z3193 126),(zp false [6,29,39] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [41,59] [32] 0 1 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u28 Z1421 28),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3498,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨Z820,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z820,Z820⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3763,(zp false [17,29,30] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 57 2 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.1⟩,⟨(R Z931 u90 90),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1779 u102 102),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2678,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z182,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),(zp false [29,33,54] [] 0 0 (by decide)),Z182⟩,⟨Z1104,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1104,Z1104⟩,⟨Z2021,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z2021,Z2021⟩,⟨(R Z2967 u62 62),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z359,(zp true [26,59] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2241 107),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3271 64),(zp false [9,17,33] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z592,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1480,(zp true [14,31,41] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3594,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,11] [32] 0 1 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u28 Z991 28),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1856,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1856,Z1856⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1126,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨Z2058,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2058,Z2058⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z390,(zp true [31,38] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u26 Z1325 26),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3372,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(zp true [14,41,59] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,30] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3672,(zp false [17,18,53] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.1⟩,⟨(R u28 Z1007 28),(zp true [11,19,26] [] 0 0 (by decide)),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1885,(zp true [21,35,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [5,9,53] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z270,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z270,Z270⟩,⟨(R u87 Z1186 87),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2175,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z2175,Z2175⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [6,17,20] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1407 u92 92),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3458,(zp false [9,39,57] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z750,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),Z750,Z750⟩,⟨(R u87 Z1607 87),(zp true [19,26,31] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3722,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,59] [16] 1 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z159⟩,⟨(R Z1065 u23 23),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1959,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1959,Z1959⟩,⟨(R u120 Z2878 120),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u87 Z329 87),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1215,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z3204 126),(zp false [6,33,39] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u28 (R u26 Z1425 26) 28),(zp true [14,21,59] [] 0 0 (by decide)),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3517,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R Z1675 u88 88) u128 128),(zp true [19,31,59] [] 0 0 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R Z2651 u56 56),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3793,(zp false [17,29,53] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z957 u23 23),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,26,31] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z187,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(zp false [30,51,57] [] 0 0 (by decide)),Z187⟩,⟨Z1108,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1108,Z1108⟩,⟨Z2038,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨(R u126 Z2984 126),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z366,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),Z366,Z366⟩,⟨(R u26 Z1313 26),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk43.2.1.2.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(zp false [9,17,54] [] 0 0 (by decide)),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨Z609,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1491,(zp true [14,35,41] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk113.1.2.1.1.1,(zp false [20,24] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3620,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [7,19] [32] 0 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z995,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z995,Z995⟩,⟨Z1862,(zp true [21,31,35] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2759 u62 62),(zp false [5,6,17] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1130,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z2067,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2067,Z2067⟩,⟨Z3047,(zp false [5,29,57] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z400 u88 88),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1360,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(zp false [5,9] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3388,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z688,(zp true [7,19,31] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1576,(zp true [14,59,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3682,(zp false [17,20,30] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨Z1019,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1889,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1889,Z1889⟩,⟨(R u120 Z2818 120),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z276,(zp true [19,62] [32] 0 1 (by decide)),Z276,Z276⟩,⟨(R u87 Z1190 87),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2197,(zp true [31,35,41] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk45.2.2.1.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u26 Z478 26),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1411 u92 92),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp false [9,17] [40] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3464,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨Z772,(zp true [7,21,62] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1617,(zp true [19,26,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3739,(zp false [17,24,29] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z163,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [24,39,57] [] 0 0 (by decide)),Z163⟩,⟨(R u87 Z1072 87),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1965,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1965,Z1965⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [5,17,39] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [21,62] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u28 (R u26 Z1429 26) 28),(zp true [14,26,35] [] 0 0 (by decide)),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3531,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,35,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u120 Z2659 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3800,(zp false [17,30,53] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 62 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z968 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,26,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z191,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1112,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1112,Z1112⟩,⟨Z2047,(zp true [26,41,59] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2999,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3322,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1522,Z1522⟩,⟨bk113.1.1.1.1.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3639,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [7,31] [16] 1 0 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z999,(zp true [11,14,21] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1873,(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z247,(zp true [14,59] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1140,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R u120 Z2094 120),(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u102 102) u112 112),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u28 Z3067 28),(zp false [5,39,53] [] 0 0 (by decide)),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z405 u88 88),(zp true [31,62] [32] 0 1 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(zp false [5,17] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,(zp false [9,24,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,19,41] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1584,(zp true [19,21,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3708,(zp false [17,20,53] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [21,31] [16] 1 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1194 87),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2204,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z2204,Z2204⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [38,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R u26 Z1417 26) 28),(zp true [14,21,26] [] 0 0 (by decide)),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3489,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨Z776,(zp true [7,26,41] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u28 Z1626 28),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨bk113.2.1.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3759,(zp false [17,24,51] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [24,54,57] [] 0 0 (by decide)),Z167⟩,⟨Z1096,(zp true [11,26,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1999,(zp true [26,31,41] [] 0 0 (by decide)),Z1999,Z1999⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z342 87),(zp true [26,35] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1255 26),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,38,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3220 64),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,11,26] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u28 Z1433 28),(zp true [14,26,59] [] 0 0 (by decide)),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,30] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3548,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,31,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2665 120),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3814,(zp false [17,51,57] [] 0 0 (by decide)),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 3 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z921,(zp true [7,35,59] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1756,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨(R u120 Z2672 120),(zp false [3,20,24] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z178,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [29,33,39] [] 0 0 (by decide)),Z178⟩,⟨Z1101,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1101,Z1101⟩,⟨Z2017,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2946,(zp false [5,20,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z354,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z354,Z354⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨bk107.1.2.1.2.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3261 u128 128),(zp false [9,17,24] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z565,(zp true [7,11,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1472,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1472,Z1472⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3589,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,(zb 63 3 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z35⟩,⟨Z986,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1849,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1117,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1117,Z1117⟩,⟨Z2053,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z384,(zp true [31,35] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3353,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u26 Z1531 26),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3654,(zp false [17,18,29] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.1⟩,⟨(R u28 Z1004 28),(zp true [11,14,59] [] 0 0 (by decide)),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1882,(zp true [21,35,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [5,9,29] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z266,(zp true [19,26] [32] 0 1 (by decide)),Z266,Z266⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1400,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk109.2.1.1.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3454,(zp false [9,29,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(zp true [19,21,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3718,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,(zp true [11,41] [16] 1 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z139⟩,⟨Z1042,(zp true [11,21,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1950,(zp true [21,59,62] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u120 Z2867 120),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z309,(zp true [21,41] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R (R u87 Z1199 87) u88 88),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3201 126),(zp false [6,29,51] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,(zp true [41,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u28 Z1422 28),(zp true [14,21,38] [] 0 0 (by decide)),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3500,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1654,(zp true [19,31,38] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨Z2628,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,⟨Z3764,(zp false [17,29,33] [] 0 0 (by decide)),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 2 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z932,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z932,Z932⟩,⟨(R Z1780 u102 102),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z184,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [29,39,53] [] 0 0 (by decide)),Z184⟩,⟨Z1105,(zp true [11,31,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2026,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z2026,Z2026⟩,⟨(R u126 Z2973 126),(zp false [5,20,57] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z360,(zp true [26,62] [16] 1 0 (by decide)),Z360,Z360⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2242,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),Z2242,Z2242⟩,⟨(R u64 Z3274 64),(zp false [9,17,39] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z596,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1481,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1481,Z1481⟩,⟨bk113.1.1.2.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3595,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(zp false [20,24,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z992,Z992⟩,⟨Z1858,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1858,Z1858⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1127,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1127,Z1127⟩,⟨Z2060,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z2060,Z2060⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z392,(zp true [31,41] [16] 1 0 (by decide)),Z392,Z392⟩,⟨(R u26 Z1326 26),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.2.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3373,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,14,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1572,(zp true [14,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3674,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,(zp true [7,59] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z1008,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1008,Z1008⟩,⟨Z1886,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1886,Z1886⟩,⟨(R u120 Z2815 120),(zp false [5,9,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z271,(zp true [19,59] [16] 1 0 (by decide)),Z271,Z271⟩,⟨(R u87 Z1187 87),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2176,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2176,Z2176⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z472,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z472,Z472⟩,⟨(R Z1408 u92 92),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [5,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3460,(zp false [9,51,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z756,(zp true [7,21,41] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1608,(zp true [19,26,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.1.2.1.1,(zp false [3,5,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3733,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(zp true [11,59] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z160⟩,⟨Z1067,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1067,Z1067⟩,⟨Z1961,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z1961,Z1961⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,17,24] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z330,(zp true [21,59] [16] 1 0 (by decide)),Z330,Z330⟩,⟨(R Z1222 u23 23),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),(zp true [31,41,59] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u28 (R u26 Z1426 26) 28),(zp true [14,21,62] [] 0 0 (by decide)),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3519,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3519,Z3519⟩⟩,⟨⟨Z830,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z830,Z830⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [19,31,62] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2652,(zp false [3,17,24] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3794,(zp false [17,29,54] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 7 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z958 u23 23),(zp true [7,41,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1807,(zp true [21,26,35] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z188,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(zp false [30,53,57] [] 0 0 (by decide)),Z188⟩,⟨Z1109,(zp true [11,31,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2043,(zp true [26,38,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2986,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z369,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z369,Z369⟩,⟨(R u26 Z1314 26),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk43.2.1.2.1.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1492,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1492,Z1492⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3632,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z996,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1863,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1863,Z1863⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1131,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨(R u120 Z2081 120),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z3052,(zp false [5,30,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z402 u88 88),(zp true [31,59] [16] 1 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1362 28),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3392,(zp false [9,24,29] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1578,(zp true [19,21,26] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.1.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3684,(zp false [17,20,33] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.2.1⟩,⟨Z1025,(zp true [11,19,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1890,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1890,Z1890⟩,⟨(R u120 Z2819 120),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z285,(zp true [21,26] [16] 1 0 (by decide)),Z285,Z285⟩,⟨(R u87 Z1191 87),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2201,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2201,Z2201⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [6,18,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z489,(zp true [38,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨bk109.2.1.2.1.1,(zp false [9,17] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3465,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z773,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z773,Z773⟩,⟨(R u87 Z1618 87),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3741,(zp false [17,24,30] [] 0 0 (by decide)),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(zp false [24,51,57] [] 0 0 (by decide)),Z164⟩,⟨(R u87 Z1084 87),(zp true [11,26,38] [] 0 0 (by decide)),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1967,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [5,17,51] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z335,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z335,Z335⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk107.2.1.1.1.1,(zp true [31,59,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u28 Z1430 28),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,24] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3545,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u120 Z2660 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3810,(zp false [17,30,57] [] 0 0 (by decide)),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 3 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z969 87),(zp true [7,59,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z192,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨Z1113,(zp true [11,35,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2048,(zp true [26,41,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3326,(zp false [9,20,24] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1524 26),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2521 113),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u28 Z1000 28),(zp true [11,14,26] [] 0 0 (by decide)),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1875,(zp true [21,31,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2773 120),(zp false [5,9,17] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z255,(zp true [14,62] [16] 1 0 (by decide)),Z255,Z255⟩,⟨Z1141,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨(R (R Z2097 u102 102) u112 112),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u93 93) u102 102),(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,⟨(R u64 (R u28 Z3070 28) 64),(zp false [5,39,57] [] 0 0 (by decide)),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1386,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1386,Z1386⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3434,(zp false [9,24,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z696,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z696,Z696⟩,⟨Z1585,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨bk113.1.2.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3710,(zp false [17,20,54] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.1⟩,⟨(R Z1038 u88 88),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [21,31] [32] 0 1 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2205,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z2205,Z2205⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,24,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u28 Z1418 28),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3491,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3491,Z3491⟩⟩,⟨⟨Z808,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z808,Z808⟩,⟨(R u28 Z1630 28),(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3760,(zp false [17,24,53] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [29,30,33] [] 0 0 (by decide)),Z172⟩,⟨Z1097,(zp true [11,26,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2006,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨bk113.2.2.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1296,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1296,Z1296⟩,⟨bk107.1.2.2.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3237,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1467,(zp true [14,26,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk49.1.1.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3550,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1731,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1731,Z1731⟩,⟨(R u120 Z2666 120),(zp false [3,18,29] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3816,(zp false [17,53,54] [] 0 0 (by decide)),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 54 5 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨Z922,(zp true [7,35,62] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1771,(zp true [19,41,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u120 Z2673 120),(zp false [3,20,29] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z179,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [29,33,51] [] 0 0 (by decide)),Z179⟩,⟨Z1102,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1102,Z1102⟩,⟨Z2018,(zp true [26,35,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u26 Z2956 26),(zp false [5,20,33] [] 0 0 (by decide)),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z356,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z356,Z356⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93) u102 102),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3262 u128 128),(zp false [9,17,29] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u28 Z579 28),(zp true [7,11,62] [] 0 0 (by decide)),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1473,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1473,Z1473⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3591,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 63 5 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z989,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z989,Z989⟩,⟨Z1850,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1850,Z1850⟩,⟨Z2731,(zp false [3,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1120,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1120,Z1120⟩,⟨Z2054,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u102 102),Z2054,Z2054⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z386,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z386,Z386⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨bk107.2.1.2.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3357,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u26 Z1536 26),(zp true [14,38,59] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk49.1.2.1.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3656,(zp false [17,18,39] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.2⟩,⟨Z1005,(zp true [11,14,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1883,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1883,Z1883⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [5,9,30] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z267,(zp true [19,31] [32] 0 1 (by decide)),Z267,Z267⟩,⟨(R Z1147 u88 88),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z455,(zp true [35,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1403,(zp true [14,19,21] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,30] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3455,(zp false [9,30,53] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,21,31] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,(zp true [19,21,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2574,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩,⟨Z3719,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(zp true [11,41] [32] 0 1 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),Z141⟩,⟨(R Z1063 u23 23),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1955,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1955,Z1955⟩,⟨(R u120 Z2869 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z323 u23 23),(zp true [21,41] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1212,Z1212⟩,⟨bk43.1.2.2.1.1,(zp true [31,38,59] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u126 Z3202 126),(zp false [6,29,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u28 Z1423 28),(zp true [14,21,41] [] 0 0 (by decide)),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3501,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u93 93) u102 102),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp true [19,31,41] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2648,(zp false [3,17,18] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3765,(zp false [17,29,39] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 8 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z933 u90 90),(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1782 u102 102),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z185,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [29,51,53] [] 0 0 (by decide)),Z185⟩,⟨Z1106,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨Z2028,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2028,Z2028⟩,⟨(R u126 Z2978 126),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z363,(zp true [26,62] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u112 112),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3283 64),(zp false [9,17,51] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z602,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1489,(zp true [14,31,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3596,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [20,24,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1859,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1128,(zp true [11,41,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2062,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z2062,Z2062⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z394,(zp true [31,41] [32] 0 1 (by decide)),Z394,Z394⟩,⟨(R u26 Z1327 26),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2294 u112 112),(zp false [5,9] [40] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3378,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,19,21] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1573,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3675,(zp false [17,20,24] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨(R u28 Z1009 28),(zp true [11,19,31] [] 0 0 (by decide)),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1887,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1887,Z1887⟩,⟨(R u120 Z2816 120),(zp false [5,9,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z272,(zp true [19,59] [32] 0 1 (by decide)),Z272,Z272⟩,⟨(R u87 Z1188 87),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z2177,Z2177⟩,⟨Z3105,(zp false [6,17,24] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1409 u92 92),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3462,(zp false [9,53,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z758,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨(R u87 Z1615 87),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3735,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,62] [16] 1 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z161⟩,⟨(R Z1068 u23 23),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z1962,Z1962⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [5,17,29] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,(zp true [21,59] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [59,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3521,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2653 u56 56),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3795,(zp false [17,29,57] [] 0 0 (by decide)),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z959 u23 23),(zp true [7,41,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z189,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(zp false [51,53,57] [] 0 0 (by decide)),Z189⟩,⟨Z1110,(zp true [11,31,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2044,(zp true [26,38,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u126 Z2989 126),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z372,(R (R (zp true [28,37] [32] 0 1 (by decide)) u93 93) u102 102),Z372,Z372⟩,⟨(R u26 Z1315 26),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3318,(zp false [9,18,24] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z613,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z613,Z613⟩,⟨Z1519,(zp true [14,35,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3633,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(zp false [20,29,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u28 Z997 28),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1869,(zp true [21,31,38] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [5,6,29] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1138,(zp true [11,59,62] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z2082,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z2082,Z2082⟩,⟨(R u64 Z3063 64),(zp false [5,30,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z403 u88 88),(zp true [31,59] [32] 0 1 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1364 28),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3399,(zp false [9,24,30] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1579,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3688,(zp false [17,20,39] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z1031,(zp true [11,19,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk45.1.1.2.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [21,26] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1192 87),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2202,(zp true [31,35,59] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [6,20,29] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z500,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z500,Z500⟩,⟨(R u28 (R u26 Z1415 26) 28),(zp true [14,19,59] [] 0 0 (by decide)),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u109 Z2328 109),(zp false [9,17] [46] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨Z774,(zp true [7,26,31] [] 0 0 (by decide)),Z774,Z774⟩,⟨(R Z1621 u93 93),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.2.1.2.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3756,(zp false [17,24,33] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z165,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(zp false [24,53,54] [] 0 0 (by decide)),Z165⟩,⟨(R Z1093 u93 93),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1969,(zp true [26,31,35] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2893,(zp false [5,17,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z336 87),(zp true [26,31] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1227 u56 56),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3211,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,19] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u28 Z1431 28),(zp true [14,26,41] [] 0 0 (by decide)),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u64 Z2449 64),(zp false [17,29] [40] 1 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3546,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,31,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2661 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3811,(zp false [17,33,57] [] 0 0 (by decide)),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 4 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.2⟩,⟨Z970,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨bk107.1.2.1.1.1,(zp true [21,26,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z193,(zp true [14,21] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1114,(zp true [11,35,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2049,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z380,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z380,Z380⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨bk43.2.1.1.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3327,(zp false [9,20,30] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1525 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2522,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2522,Z2522⟩,⟨Z3651,(zp false [17,18,20] [] 0 0 (by decide)),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,35] [32] 0 1 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1001,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1001,Z1001⟩,⟨Z1876,(zp true [21,31,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [5,9,20] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z261,(zp true [14,62] [32] 0 1 (by decide)),Z261,Z261⟩,⟨(R Z1142 u88 88),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u93 93) u102 102),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 (R u28 Z3071 28) 64),(zp false [5,51,57] [] 0 0 (by decide)),(R u64 (R u28 Z3071 28) 64),(R u64 (R u28 Z3071 28) 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1397,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3439,(zp false [9,29,30] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,19,59] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1588,(zp true [19,21,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp false [54,57] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3712,(zp false [17,20,57] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.2⟩,⟨(R Z1039 u92 92),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk109.1.2.1.1.1,(zp true [21,41,62] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u87 Z2828 87),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [21,35] [16] 1 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2206,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z2206,Z2206⟩,⟨(R u126 Z3189 126),(zp false [6,29,30] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 Z1419 28),(zp true [14,21,31] [] 0 0 (by decide)),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3495,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩,⟨⟨Z809,(zp true [7,26,59] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R u64 Z1634 64),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3761,(zp false [17,24,54] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z173,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(zp false [29,30,39] [] 0 0 (by decide)),Z173⟩,⟨Z1098,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1098,Z1098⟩,⟨Z2008,(zp true [26,31,59] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u87 Z346 87),(zp true [26,38] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨bk107.2.1.1.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3255,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1468,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1468,Z1468⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3551,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z3551,Z3551⟩⟩,⟨⟨Z883,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z883,Z883⟩,⟨Z1742,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨(R u120 Z2667 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3817,(zp false [17,53,57] [] 0 0 (by decide)),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
