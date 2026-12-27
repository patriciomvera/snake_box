import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s38324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 8707691955289546227748) (lf 90117)) (node (lf 57727112241189) (lf 1080987066810892384) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 7600923344060025405484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1908841) (lf 7231889365801174908940) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 3473789) (lf 8560118005998136262698) (lf 92918464454791)) (node (lf 97318390292645) (lf 7600923328666862616592) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 7600959383852160712768) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203907735787) (lf 1071960074937548814) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 927848735823216664) (lf 936852088934760504) (lf 26939175854093)) (node (lf 62125695639569) (lf 864774696439644184) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 1044957720103157796) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800691) (lf 1153055654958497812) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560971784) (lf 107215269134382) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543159) (lf 1008893184392658974) (lf 4362543159) (lf 4362543159)) (node (lf 778271) (lf 846777894142672904) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 17181376568) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1153055656032239652) (lf 1597587)) (node (lf 57728185999369) (lf 8264825971336519286800) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118384) (lf 8855446056262632734764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175145161) (lf 8707664920497642422284) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767399558) (lf 711647910458277904) (lf 6789203556619568693296) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 8855446040869469945872) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 1080973869248512072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946225) (lf 107762072190996) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697059469) (lf 107212987531294) (lf 140750240579646) (lf 114908697059469)) (node (lf 1080969475564863656) (lf 9371873814539030609944) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898621072) (lf 140752455336016) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17249001657) (lf 96768163708966) (lf 17249001657) (lf 17249001657))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 8855211866882985787432) (lf 106115288604825) (lf 106115288604825)) (node (lf 843843) (lf 9003074032256896827400) (lf 843843) (lf 843843)) (node (lf 3326223) (lf 134153572876356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 8781478932684030279718) (lf 10000375941)) (node (lf 128105521225897) (lf 6715371526736136437776) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953940559313576148996) (lf 109956263641134) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 8707718963693170966540) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121270329483274) (lf 900799095143686160) (lf 140750106263600) (lf 9887797121270329483274)) (node (lf 61026184060943) (lf 6715371531134182948888) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967751) (lf 9372026966613175435342) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107185) (lf 6567806583544469602324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 927848736896958504) (lf 140753461805166) (lf 12013707411)) (node (lf 7852154901) (lf 7379472335485979164702) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 90169080578056) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 114360618450986) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 1080969471201902627) (lf 1368227) (lf 1368227)) (node (lf 137451705696434) (lf 7379562412976084877352) (lf 137451705696434) (lf 137451705696434)) (node (lf 8929278100447367282850) (lf 97865930522636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 6494001601647080685604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 6567833617236861780010) (lf 13355835527)) (node (lf 11611234443) (lf 819734300642885648) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 130851414065166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81605370723237347941498886) (lf 711652308504789016) (lf 1153055656837546032) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 819738698689396760) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523155985) (lf 1004417076045676564) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014928) (lf 8707691946493453205524) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893319) (lf 94568939356204) (lf 1153052362060709992) (lf 10268893319)) (node (lf 135802505339063) (lf 7600878300367170224158) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007699) (lf 8560027915313891016712) (lf 1007699) (lf 1007699)) (node (lf 141304358887615) (lf 17181311024) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88858040197222780681601030) (lf 113262784528460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 864785690750468140) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 7010501415318493364236) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 6789194542823244169252) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1044938478649671716) (lf 1138821)) (node (lf 31338833174537) (lf 1144037463741677664) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047669808) (lf 900814488574951468) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807456308923179341512744) (lf 9002776796880513089548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84122371432581) (lf 3383707) (lf 882808892466692138) (lf 84122371432581)) (node (lf 95119232770189) (lf 900799095412162576) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 927847081589702720) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203907735759) (lf 8781505941087655018510) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398543) (lf 1080971123154092056) (lf 8781505964177399201848) (lf 44533509398543)) (node (lf 91882494649641645491159056) (lf 9371810764144247308312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912858284177) (lf 1044957720237375526) (lf 114912858284177) (lf 114912858284177)) (node (lf 2089207) (lf 97867541135396) (lf 2089207) (lf 2089207))) (node (node (lf 101165338640532) (lf 123156241842222) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558553) (lf 8855364983772758523934) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826975) (lf 855787292420718600) (lf 1826975) (lf 1826975)) (node (lf 3514795) (lf 15570796648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 846773498109362214) (lf 1409359877)) (node (lf 101716705222823) (lf 6346391609265000529936) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231119024) (lf 900819985864507438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8855486620552901755048) (lf 7231952416195958210572) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 774708755769425936) (lf 7010591507102250238000) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 6346391613663047041048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 9371873840927309676616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 134150351650836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316510998665) (lf 1080953531370700830) (lf 1071964476071067716) (lf 97316510998665)) (node (lf 8855301943827363070096) (lf 6346436652957855711262) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1999044) (lf 6124949611188743929864) (lf 1999044) (lf 1999044)) (node (lf 17248886969) (lf 104464745218086) (lf 17248886969) (lf 17248886969))) (node (node (lf 10551960982613777399822) (lf 1080971125167358006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864792845495894168) (lf 900812289283047464) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 130855843250256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 1044938478783889446) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 8264898028930557345808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026930679425286276) (lf 1144024264971190318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194667) (lf 8781713105571002810380) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731940485) (lf 927848735286345744) (lf 1153029268558086192) (lf 9731940485)) (node (lf 34637770743823) (lf 7600815246673852039192) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 1004399483054063624) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363505) (lf 1153014973027663892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 1080956277062393896) (lf 9003074061943710777406) (lf 10268876947)) (node (lf 7852040213) (lf 8855211861385427648542) (lf 7852040213) (lf 7852040213)) (node (lf 1826967) (lf 97865662087176) (lf 1826967) (lf 1826967)) (node (lf 208915397443676) (lf 134151828045866) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3020234789) (lf 1144019869408149568) (lf 3020234789) (lf 3020234789)) (node (lf 12953559213) (lf 8855301938875533361192) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 107761535320076) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3457393) (lf 7231916403891613597738) (lf 1122313)) (node (lf 26941055131685) (lf 1008885487811018768) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 8855337975369133785142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 846767998940528654) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 878296495538143256) (lf 1153022671622438962) (lf 113809185431687)) (node (lf 62125695688745) (lf 927825091356901400) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 14966734898) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818463007429755056) (lf 1098981673104474132) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546503) (lf 927836086473351212) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322675) (lf 7379562407478526738462) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007643) (lf 8560036922513145774088) (lf 1007643) (lf 1007643)) (node (lf 9445881521099197104318) (lf 114361155321906) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100616656707719) (lf 131948912148515) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 1008900880973807660) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 1153011673955860492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 8560081973902582349860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 140750106165284) (lf 1138823)) (node (lf 26940786647049) (lf 6198790635077291409424) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 9371846803936382615596) (lf 141300197744829) (lf 141300197744829)) (node (lf 16175145191) (lf 846773496364531724) (lf 16175145191) (lf 16175145191))) (node (node (lf 92919001391241) (lf 3506559) (lf 1071960076816597034) (lf 92919001391241)) (node (lf 103915728511141) (lf 9371846788543219826704) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 1144046262788374758) (lf 1153049057485979662) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398537) (lf 878296495940796446) (lf 1153049060304551992) (lf 44533509398537)) (node (lf 106114751766673) (lf 8855337958876459368472) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 1004403883919212594) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880247) (lf 107763145932836) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595987) (lf 139648916504622) (lf 2080595987) (lf 2080595987)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348696) (lf 1062952875280138248) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227913) (lf 2097340) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8707655927592038826022) (lf 2483134469)) (node (lf 128105521160359) (lf 7379409277394614468624) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 1080963973643681838) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 1153022669072302092) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 107212047761424) (lf 9002839867066505691184) (lf 11476787339)) (node (lf 26941189349415) (lf 7379409281792660979736) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1008919572671742028) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992464) (lf 6567779561946705330196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 792713258540826760) (lf 774711505823563816) (lf 1071971073140834384) (lf 792713258540826760)) (node (lf 12282388627) (lf 756691603917439006) (lf 12282388627) (lf 12282388627)) (node (lf 16376168596) (lf 846753704886501384) (lf 16376168596) (lf 16376168596)) (node (lf 140753999036600) (lf 130853024677926) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 122056462221454) (lf 900827140743299136) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685041835) (lf 1080956277062221864) (lf 12685041835) (lf 12685041835)) (node (lf 1990887) (lf 6789068428839538032652) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 130857453863016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1153025969352065062) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 6715389541134645952528) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 1008919572671741998) (lf 15503794375) (lf 15503794375)) (node (lf 62129722466349) (lf 90169483231246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 1080943082922598416) (lf 1153035865627951152) (lf 1171471)) (node (lf 61027123585063) (lf 6715389545532692463640) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 1004393985764278284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856689) (lf 9002803822876323872788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 107213926809644) (lf 8781695128555888640080) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 900806791724908574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254830006422) (lf 127552476479496) (lf 135254830006422) (lf 135254830006422)) (node (lf 69826975227967) (lf 12617908272) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 774711505958748292) (lf 927851487487967304) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 927833887450169384) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 130851279847436) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 6789167521225479897124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 1153018273038991402) (lf 22541666230281)) (node (lf 59926403964965) (lf 7379517363785671557136) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 1080963973643862070) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324303) (lf 7010528438015769264142) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 711647915559436422) (lf 107212584632344) (lf 1153025970157371442) (lf 711647915559436422)) (node (lf 35737416605737) (lf 7084369463003828371480) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 15839518828) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 8707745989688981749780) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 8855301933377975222302) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 846770197561163784) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 17181327410) (lf 17249067233) (lf 17249067233))) (node (node (lf 1035927981128999074) (lf 139651063988300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140200686117023) (lf 7379517379178834346028) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040927463) (lf 846767998806310924) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 6789203550022498926628) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3539273) (lf 1153049058962374692) (lf 1204363)) (node (lf 57727112224777) (lf 7084234350616960499728) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 1144008871808434220) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175145189) (lf 8707655913298387664908) (lf 16175145189) (lf 16175145189))) (node (node (lf 6198790635083801870468) (lf 13086605347) (lf 8781713122063677227050) (lf 6198790635083801870468)) (node (lf 130304812916909) (lf 1143993478645645328) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983758) (lf 96766955749396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750792) (lf 878301993499017246) (lf 1153055657374416952) (lf 10035389090457605750792)) (node (lf 132504104607913) (lf 1080947480969445400) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 122608298721342) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17249001717) (lf 130852890460196) (lf 17249001717) (lf 17249001717))) (node (node (lf 1212556) (lf 900827140072210486) (lf 1212556) (lf 1212556)) (node (lf 12953526455) (lf 7379472340983537303592) (lf 12953526455) (lf 12953526455)) (node (lf 17181712606) (lf 1153029265873731592) (lf 17181712606) (lf 17181712606)) (node (lf 3244301) (lf 17181425726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 846777896155938854) (lf 9463472261)) (node (lf 101716168319113) (lf 8855148803294062952464) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 927847081589604398) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1044938477039058956) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 878301992559493136) (lf 936852088397889584) (lf 42334217707533)) (node (lf 34637904994343) (lf 8855148807692109463576) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 1144037459110920268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312604388730732592) (lf 9002749779680795328532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936845489248256136) (lf 864783498371137576) (lf 140753059151976) (lf 936845489248256136)) (node (lf 3825623061) (lf 9371702681051725103134) (lf 3825623061) (lf 3825623061)) (node (lf 680007) (lf 846754804398145544) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 97867943788586) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 927847087293972544) (lf 303139) (lf 303139)) (node (lf 16845889715) (lf 7600878305864728363048) (lf 16845889715) (lf 16845889715)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 134156257230956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 8781713119864653971494) (lf 11208302727)) (node (lf 10994736874783114616866) (lf 7600833256674315042832) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15503777927) (lf 7379562420672666271798) (lf 15503777927) (lf 15503777927)) (node (lf 132507057873069) (lf 12617629710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789794827) (lf 1143993478645571600) (lf 8781713125362212110384) (lf 43432789794827)) (node (lf 91277957943850287122137102) (lf 7600833261072361553944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1044957718492545036) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 8707664924895688933396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 864785697394393132) (lf 1153052360450097232) (lf 3691192343)) (node (lf 101717107957911) (lf 1144001175226794014) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 127555160834096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1026915284114751620) (lf 1080973869248479299) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 8855446054063609479208) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8781415881189735350308) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 846777896424374314) (lf 79790579942186610048679940)) (node (lf 59926672416781) (lf 8855256889685120040976) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 8855446061760190873654) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029808201775) (lf 1153018271159943182) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 927828394321764486) (lf 878307490654584856) (lf 9003074055346641010738) (lf 927828394321764486)) (node (lf 62126769446957) (lf 8264961083723387158552) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 1004399484933111844) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 1153049057888632852) (lf 958565) (lf 958565))) (node (node (lf 10330573011789929414664) (lf 1144021519279570988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761933) (lf 8560081958509419560968) (lf 761933) (lf 761933)) (node (lf 17248952513) (lf 114361557975096) (lf 17248952513) (lf 17248952513))) (node (node (lf 1384489) (lf 1080977167783411779) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 8855256905078282829868) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577847527) (lf 6567806579146423091212) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 1153019372147982372) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 9002839860469435924516) (lf 90119)) (node (lf 31339370061863) (lf 1080987063388209219) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 8265006130714777223212) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 62129453998121) (lf 8560054939110678544396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110510650499207) (lf 3506557) (lf 8707691958588081111082) (lf 110510650499207)) (node (lf 97318390292621) (lf 8265006115321614434320) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 8265042170506912530496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090831) (lf 1098981672701820942) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898509) (lf 1008895936929988632) (lf 1062952878501363768) (lf 44531361898509)) (node (lf 62126769446929) (lf 7600923333064909127704) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 1099000915631702052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 91270471270436) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462601) (lf 109964249595950) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 1080950779504328734) (lf 3825655849) (lf 3825655849)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 12752224318) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 6494019617145101828134) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 8855121781696298680336) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545776) (lf 9371954890327439704108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175145129) (lf 9002812825677532119052) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767399556) (lf 878288798419763216) (lf 8707664940288851722288) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 9371954874934276915216) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 1144024264971223112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 114359142055956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97316511015049) (lf 927848736225869854) (lf 936856487249707076) (lf 97316511015049)) (node (lf 1080961228892078224) (lf 8855446045267516456984) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 680003) (lf 140753059438696) (lf 680003) (lf 680003)) (node (lf 17248985321) (lf 97867675353126) (lf 17248985321) (lf 17248985321))) (node (node (lf 34636696870935) (lf 1008906378532118582) (lf 34636696870935) (lf 34636696870935)) (node (lf 12953526441) (lf 9371720700947792756776) (lf 12953526441) (lf 12953526441)) (node (lf 106994141370981130044981282) (lf 1153051256106614792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 17181474884) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 1153022670817132582) (lf 11074117765)) (node (lf 128104984289417) (lf 7084306408210998558736) (lf 128104984289417) (lf 128104984289417)) (node (lf 15369576645) (lf 927851479636181038) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 8707745985290935238668) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121270329483268) (lf 79169938022416) (lf 8707718983484380266544) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 7084306412609045069848) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 9372026976508780085344) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 6789167512429386874900) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 1008898686447255592) (lf 140753864458356) (lf 12013723795)) (node (lf 3825508373) (lf 774706002426953758) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038938879508502) (lf 91268592222216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711434936395595868) (lf 127554758180906) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 137451705696426) (lf 864783492532666408) (lf 137451705696426) (lf 137451705696426)) (node (lf 1876069) (lf 101164465455116) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 6789149506826970382372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 6789194546121779052586) (lf 11208417415)) (node (lf 15772000427) (lf 864770297587679248) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 9371810780636921724982) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302050988) (lf 17181032462) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 87420906365067) (lf 878288798956634136) (lf 846777896961245234) (lf 87420906365067)) (node (lf 62125695688749) (lf 864774695634190360) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 14966620196) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464107210014896) (lf 9002839851673342902292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282175639) (lf 107213927055404) (lf 9003083094431732973676) (lf 12282175639)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 679963) (lf 1153011673687425032) (lf 679963) (lf 679963)) (node (lf 140204310388927) (lf 101167015591986) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952419553314) (lf 123156241842252) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672799) (lf 900814488306303020) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 846773497975144484) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1062952877159186468) (lf 1204357)) (node (lf 57728185999399) (lf 1144046257687216240) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926222979120) (lf 7600959372857044434988) (lf 175926222979120) (lf 175926222979120)) (node (lf 13282128667113555558440) (lf 1153014972490792972) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92918464454789) (lf 3408255) (lf 936852087995236394) (lf 92918464454789)) (node (lf 130303739125925) (lf 7600959357463881646096) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1008911876090331200) (lf 1663051) (lf 1663051)) (node (lf 140203773485263) (lf 8707800029585975410702) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 1144003925751349272) (lf 1153025970560024632) (lf 26939175837705)) (node (lf 106114751766697) (lf 900803493458673688) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 1004403883784994864) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023655) (lf 101166076067876) (lf 2023655) (lf 2023655))) (node (node (lf 828746454143238280) (lf 123158389325870) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 9371873817837565493278) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 882808890184990728) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 15839232108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 7010555472807673069606) (lf 2483101701)) (node (lf 97318121824393) (lf 711647909048991760) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 100060658843694) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925227) (lf 8560117989505461846028) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 774698305241579536) (lf 7674674293757002055728) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 711652307095502872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8855446071655795523656) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 17181081620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697043081) (lf 1080971123556745246) (lf 140750643232836) (lf 114908697043081)) (node (lf 1466419) (lf 756691601904173086) (lf 1466419) (lf 1466419)) (node (lf 1605780) (lf 6272523563778688778248) (lf 1605780) (lf 1605780)) (node (lf 140753999134952) (lf 114360350015526) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551960982613777367054) (lf 1144014371850010678) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819341491) (lf 92364077383720) (lf 12819341491) (lf 12819341491)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 134154378182736) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 1071960076548161574) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 8855193839290336739344) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 123151745384494) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 9003074034455920082956) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 1008895936393117712) (lf 8560226095687728234544) (lf 11611021453)) (node (lf 61027123585067) (lf 8264898033328603856920) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 1044957718224109576) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 6567833605142233874452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 1144006675268616232) (lf 1153052359242137662) (lf 1220755)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 101164197019656) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595868) (lf 17181261866) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 9371810772940340330536) (lf 1581245) (lf 1581245)) (node (lf 7047258149) (lf 114358605185036) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1153012775078117412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 8560081977201117233194) (lf 13745036271623)) (node (lf 26941055131661) (lf 1080943082922688528) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 9371846809433940754486) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574799) (lf 7010510423617259749390) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 83565971005464) (lf 1098981675117740082) (lf 113810124972175)) (node (lf 35737416622097) (lf 1008889885857529880) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412305) (lf 14966784056) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 140750106034196) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282224791) (lf 1008900885470511148) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 864777994974527518) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1153012773199069192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881518900173848766) (lf 127555295051826) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127005875314855) (lf 131948912148547) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 1080958476085477420) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 6272640659568023879692) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 8707655926492527198244) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 8707718976887310499876) (lf 1204359)) (node (lf 57727649128485) (lf 6346364587667236257808) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 927836086473424940) (lf 106115691389105) (lf 106115691389105)) (node (lf 132506789404873) (lf 7010555458514021908492) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187435657) (lf 3539327) (lf 140750106214442) (lf 110511187435657)) (node (lf 97318390243469) (lf 927820693310636048) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 8855365002464456196160) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796814) (lf 90169885884436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035244958226898321416) (lf 89620801241118) (lf 8781713129760258621496) (lf 10035244958226898321416)) (node (lf 132504104607917) (lf 9371846792941266337816) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 1099000916571226162) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 114360215797796) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595979) (lf 139651063988270) (lf 2080595979) (lf 2080595979)) (node (lf 35737953443865) (lf 774711497971826728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348688) (lf 1071960074534895624) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 129755123646526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 8781442903887011250214) (lf 4630618117)) (node (lf 101716705222821) (lf 711647911062257680) (lf 101716705222821) (lf 101716705222821)) (node (lf 614467) (lf 1144014369366392878) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 855787292689154060) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 819734300642795536) (lf 1153022671488221232) (lf 13624270987)) (node (lf 34637904994347) (lf 711652309108768792) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 1080977167783411788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 6789140490831622602772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 936828446616682632) (lf 878296496611885096) (lf 1098992670905106512) (lf 936828446616682632)) (node (lf 16308953267) (lf 7600815249972386922526) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 8559919828922833928200) (lf 729159) (lf 729159)) (node (lf 140753864818872) (lf 134151559610406) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 122058542669974) (lf 105564055633984) (lf 122058542669974) (lf 122058542669974)) (node (lf 16845873331) (lf 1144006672784932904) (lf 16845873331) (lf 16845873331)) (node (lf 1892547) (lf 8707529812508821061644) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 134155988795496) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 8560226090190170095654) (lf 2617368583)) (node (lf 25841543503883) (lf 7084324422609508073488) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490512007) (lf 1080987063388209198) (lf 13490512007) (lf 13490512007)) (node (lf 7315693645) (lf 91268994875406) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603766799) (lf 1080943082922860560) (lf 8707908134668730171440) (lf 25840603766799)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1004403881369075724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 1153018271562596372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220741) (lf 819749701120606252) (lf 1153049061915164752) (lf 1220741)) (node (lf 93696104730989123407757334) (lf 86866519244830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 129751499767816) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 104465416306736) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026915284316102818) (lf 1008916278633300040) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211759) (lf 1008898681950797864) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778560549) (lf 134149814779916) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 846770199440212004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 6789203553321033809962) (lf 40133852274697)) (node (lf 59926403964941) (lf 819734302119346192) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 1144014369366573110) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324271) (lf 846773496498749454) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7600770206283894702214) (lf 819744752580083736) (lf 8707746006181656166450) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 7379517368183718068248) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388905489) (lf 16376389748) (lf 44535388905489) (lf 44535388905489)) (node (lf 1126035163149394098) (lf 1153029266679037972) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 31337759301641) (lf 1080958476085649452) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 9371810767442782191646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16779034826) (lf 6789194527430081380360) (lf 16779034826) (lf 16779034826)) (node (lf 17249067201) (lf 12617973816) (lf 17249067201) (lf 17249067201))) (node (node (lf 1035920284480454790) (lf 1008919577168183374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12819292319) (lf 819749695282135084) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 8560036924712169029644) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 846774597486788644) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 8781713118765142343716) (lf 1335435)) (node (lf 31339370061833) (lf 7379382255796850196496) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 8265069181109560524844) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789388489) (lf 9002803818478277361676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379382255801213173892) (lf 734170311808974864) (lf 9003074050948594499626) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 8265069165716397735952) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 9372026958916594040896) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 97866467393556) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 864780749256523806) (lf 882809993186279486) (lf 10035389090457605734408)) (node (lf 132503030800529) (lf 1143997876692156440) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322158224) (lf 122609506680912) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577896681) (lf 134151425392676) (lf 16577896681) (lf 16577896681))) (node (node (lf 1540244) (lf 107214598144054) (lf 1540244) (lf 1540244)) (node (lf 101717107875993) (lf 774711499985092648) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589668560) (lf 8560226073697495678984) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293453) (lf 114362363281476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7010591501604692099110) (lf 10000343173)) (node (lf 128105521160357) (lf 9371657637358869921808) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 1008911876090232878) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 1062952875548573708) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652990688889487364) (lf 864780748316999696) (lf 1044938479454978096) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 9371657641756916432920) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1144046255204073548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107241) (lf 1153011674492731412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936845489248239752) (lf 900827139132686376) (lf 1071986466303623276) (lf 936845489248239752)) (node (lf 7852204083) (lf 774706000413687838) (lf 7852204083) (lf 7852204083)) (node (lf 778263) (lf 81372987424776) (lf 778263) (lf 778263)) (node (lf 17114816747) (lf 101166478721066) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 927848738507571264) (lf 319523) (lf 319523)) (node (lf 16845889707) (lf 8264961092519480180776) (lf 16845889707) (lf 16845889707)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 17181802604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 9003074048749571244070) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 864791189114060854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823917) (lf 114358739402766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794823) (lf 1144021517400522768) (lf 9003074054247129382960) (lf 43432789794823)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 140752454778892) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419314353) (lf 9002812830075578630164) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691241495) (lf 878307491996762156) (lf 8781713156148537688168) (lf 3691241495)) (node (lf 135802102669491) (lf 7084369466302363254814) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007709) (lf 6493992579054663139336) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 129754184122416) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 9371954888128416448552) (lf 69823350956079) (lf 69823350956079)) (node (lf 15638241445) (lf 6567779557548658819084) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 9002776810074652622884) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 7010591503803715354666) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 9371765723749927010320) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9371954895824997842998) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 846777894545326094) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394254614662) (lf 900827138058944536) (lf 1153051258925187122) (lf 927828394254614662)) (node (lf 62125695672337) (lf 8855256894083166552088) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 1004400584444756004) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007283) (lf 8781713109969049321492) (lf 2007283) (lf 2007283))) (node (node (lf 10330573028832560988180) (lf 100066497314862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 8855337962174994251806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 8707655911099364409352) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 127555697705016) (lf 17248821441) (lf 17248821441))) (node (node (lf 26940786663461) (lf 1144027565989544014) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019871287656606) (lf 9371765739143089799212) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16040911047) (lf 6789167508031340363788) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 846777896021721124) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1153022670682914852) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1080987068958376032) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028280) (lf 8855301941074556616748) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040712) (lf 8707628891700623392780) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110511187370119) (lf 3539325) (lf 9002839863767970807850) (lf 110511187370119)) (node (lf 130304007577771) (lf 8855301925681393827856) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044945627757707400) (lf 8855337980866691924032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735783) (lf 140750105985038) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 1008913529116033048) (lf 1071960077756121144) (lf 26939175854089)) (node (lf 91882494649641645491191848) (lf 8265006119719660945432) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085573321) (lf 140752454975524) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 93469494558756) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094446217) (lf 13086851118) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 1144001175227039774) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 13154877508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3359055) (lf 6789167522324991524902) (lf 1089541)) (node (lf 101716168335525) (lf 9371630615761105649680) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 9372026947921477763116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789159081) (lf 846777894411108364) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739467) (lf 756683906732064784) (lf 9002812845468741419056) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9372026932528314974224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 8265069196502723313736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 127553281785876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059465) (lf 1008895937332641822) (lf 1044942878306795588) (lf 114908697059465)) (node (lf 1080969475564863632) (lf 9371954879332323426328) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 942163) (lf 140753327874156) (lf 942163) (lf 942163)) (node (lf 17248985273) (lf 101166210285606) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960965571011592206) (lf 1008913531129298998) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526425) (lf 819747494782418984) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 78074720927756) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 127557308317776) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 882808892198256678) (lf 13221601413)) (node (lf 128105521160329) (lf 7379454313390888255504) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495621) (lf 1008916274136809518) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 1153035863212032012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 107212048007184) (lf 1153025970023153712) (lf 9731940491)) (node (lf 25841409253391) (lf 7379454317788934766616) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 14966390792) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 8707628896098669903892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97866602414227) (lf 1008913530189774888) (lf 1153049060707205182) (lf 97866602414227)) (node (lf 7852204069) (lf 7600833264370896437278) (lf 7852204069) (lf 7852204069)) (node (lf 1827015) (lf 93467615510536) (lf 1827015) (lf 1827015)) (node (lf 208915397509228) (lf 129753781469226) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1466531) (lf 1080969471201927232) (lf 1466531) (lf 1466531)) (node (lf 137451571396778) (lf 7600923341861002149928) (lf 137451571396778) (lf 137451571396778)) (node (lf 7315726437) (lf 12617613324) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 846768000416923684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 846773498377797674) (lf 13356032135)) (node (lf 1053936882281627786) (lf 900799095143514128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 900819986133090358) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 6125057700878335901710) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113809185431691) (lf 756694357796782104) (lf 8707691962986127622194) (lf 113809185431691)) (node (lf 35737416622121) (lf 900803493190025240) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 14966669354) (lf 62127843434569) (lf 62127843434569)) (node (lf 8892402629997261095088) (lf 1153022669609173012) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 927836086473162787) (lf 1153052362329145452) (lf 10671546515)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 6494001586253917896712) (lf 1007691) (lf 1007691)) (node (lf 9445881521099734106334) (lf 12617924658) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811084653856798556166) (lf 123151745384515) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 94563100639276) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547813) (lf 8781388846397831544844) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 7010555471708161441828) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1071960076413943844) (lf 1335429)) (node (lf 57727112241161) (lf 1144046259834699888) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421881) (lf 8265042159511796252716) (lf 106115691421881) (lf 106115691421881)) (node (lf 13282160193960348811304) (lf 6567833600744187363340) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110510650499205) (lf 3441023) (lf 1044938479052324906) (lf 110510650499205)) (node (lf 103915460059277) (lf 8265042144118633463824) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 1080969471202000960) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452495) (lf 8781587005880947834894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 8707746009480191049784) (lf 44531361882121)) (node (lf 97318390276241) (lf 7600959361861928157208) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 1044957720908464176) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023607) (lf 12617809956) (lf 2023607) (lf 2023607))) (node (node (lf 101165338640520) (lf 131952334995502) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543145) (lf 8855446048566051340318) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517712) (lf 936852085713534984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 15973449838) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 7674638259462424887334) (lf 4630585349)) (node (lf 128104984289447) (lf 6715326490739862650896) (lf 128104984289447) (lf 128104984289447)) (node (lf 1597507) (lf 927841584031383598) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 8560118009296671146032) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 9371954905720602493000) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 6272631656766815633428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559501) (lf 1144003926154002462) (lf 1044949475376562256) (lf 114910844559501)) (node (lf 3691405331) (lf 6715371534432717832222) (lf 3691405331) (lf 3691405331)) (node (lf 1998996) (lf 6493884492663606050824) (lf 1998996) (lf 1998996)) (node (lf 140753999134904) (lf 127554489745446) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 86441664369572064459407374) (lf 1144021519950659638) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819341483) (lf 927833887449923624) (lf 12819341483) (lf 12819341483)) (node (lf 1876131) (lf 6493920523659648335884) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 17181573200) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3228003) (lf 140750106181670) (lf 1105927)) (node (lf 8560118005452542083208) (lf 9371702673355143708688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 131948912148526) (lf 5302198343) (lf 5302198343)) (node (lf 7584194637) (lf 1153051256375050252) (lf 7584194637) (lf 7584194637))) (node (node (lf 11610988677) (lf 1008885487811190800) (lf 8707800048277673082928) (lf 11610988677)) (node (lf 61026049810447) (lf 9371702677753190219800) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 140752454746120) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 6789194534027151147028) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876933) (lf 1144021519011135528) (lf 9003074065242245660740) (lf 10268876933)) (node (lf 31339772796967) (lf 819741997224280094) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 12617580552) (lf 1630359) (lf 1630359)) (node (lf 208914994790492) (lf 97868346441776) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 95119098552453) (lf 109964249628744) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 900812289551695912) (lf 1548461) (lf 1548461)) (node (lf 7852630117) (lf 127552744914956) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 6494019616045590200356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 8707655929791062081578) (lf 13745036271621)) (node (lf 59926672416811) (lf 1143993478645399568) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 927841584031563830) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574767) (lf 6789167509130851991566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124955787) (lf 89620398587928) (lf 140750106279986) (lf 113810124955787)) (node (lf 62126769446959) (lf 1080947480969199640) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434513) (lf 1827004) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 8707718968091217477652) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 7600923336363444011038) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 6494019600652427411464) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 129754318340146) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005875298439) (lf 131954482479180) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691372703) (lf 1144008871808188460) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 6494001588452941152268) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 9002803831672416895012) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1153025969217847332) (lf 1335431)) (node (lf 31338833158153) (lf 684626311284719632) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744825) (lf 1008900880974053420) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261177481) (lf 89619861889040) (lf 8707718980185845383210) (lf 110512261177481)) (node (lf 130304007577765) (lf 1008885487811264528) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053955576127045770) (lf 9371873836529263165504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144046262788374734) (lf 91269397528596) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035389073414974177288) (lf 107212987285534) (lf 9003074058645175894072) (lf 10035389073414974177288)) (node (lf 132503030833297) (lf 927825091357147160) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 1004417078461595704) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114783927) (lf 127554355527716) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684796045) (lf 864791194952532022) (lf 12684796045) (lf 12684796045)) (node (lf 106115288719529) (lf 6715389554328785485864) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457315920) (lf 140750105935880) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 130854635290686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1153018272770555942) (lf 4630683653)) (node (lf 97318121808009) (lf 7600770206279531741200) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 900825483422728238) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 882808890453426188) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 855787295105073200) (lf 13624500363)) (node (lf 26941189349391) (lf 7600770210677578252312) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 1144027563506122828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510795824) (lf 846766899831537684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638247921714299016) (lf 107213658374184) (lf 140751448539216) (lf 7674638247921714299016)) (node (lf 1089971177395601554) (lf 8264898036627138740254) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 8707493781512778776584) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 17181229094) (lf 2056315) (lf 2056315))) (node (node (lf 122058542669966) (lf 107215269232704) (lf 122058542669966) (lf 122058542669966)) (node (lf 16845873323) (lf 7084369471799921393704) (lf 16845873323) (lf 16845873323)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 17181769832) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 1153035864956862502) (lf 9597689991)) (node (lf 58827026571307) (lf 7379472327789397770256) (lf 58827026571307) (lf 58827026571307)) (node (lf 15503843527) (lf 1144037459110920238) (lf 15503843527) (lf 15503843527)) (node (lf 7315497005) (lf 93468018163726) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 1080971122617221136) (lf 8781695110963702595632) (lf 43432789811215)) (node (lf 61027123585039) (lf 7379472332187444281368) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 1004407179904008204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347121) (lf 6789203541226405904404) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 878301994438541356) (lf 8781713142954398154832) (lf 1237015)) (node (lf 105015777091763) (lf 1008893184392413214) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288921) (lf 134149546344456) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 107763951239216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 1008916280780783688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 1080956277062467624) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906709733) (lf 17181016076) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 7010528450110397169700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 8707664936990316838954) (lf 40134926016521)) (node (lf 26941055082509) (lf 7600878292670588829712) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 8265069186607118663734) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076637231) (lf 7010555459613533536270) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 927820697673220230) (lf 878301993096364056) (lf 8707908135768241799218) (lf 927820697673220230)) (node (lf 62125695672361) (lf 819738700165857304) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 2097375) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 1153035863748902932) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 1080971124496269356) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 900806791993557022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 846773496096096264) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 104465953177656) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8486322021408760414342) (lf 1008919579315667022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 7600878308063751618604) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 8707610877302113878028) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 8707664933691781955620) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 9003074047650059616292) (lf 1597579)) (node (lf 57728186064937) (lf 684626313297985552) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728433) (lf 8855364991469339918380) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789388457) (lf 1153018271025725452) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454313395251101828) (lf 684626312694005776) (lf 1153051258388316202) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 8855364976076177129488) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 927851479636213832) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 101165002326036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 878307491057238046) (lf 936853188714823742) (lf 79724190736521)) (node (lf 132504104607889) (lf 8265069170114444247064) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 129757338894444) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577896633) (lf 17181212708) (lf 16577896633) (lf 16577896633))) (node (node (lf 1540236) (lf 927848737836482614) (lf 1540236) (lf 1540236)) (node (lf 12416639145) (lf 7600833269868454576168) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 1153035862943596552) (lf 843877) (lf 843877)) (node (lf 3211535) (lf 127556503011396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 128104447385737) (lf 6346436645261274316816) (lf 128104447385737) (lf 128104447385737)) (node (lf 55530505183301) (lf 1080969471201902638) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943819) (lf 1071960074803331084) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 864770297789153296) (lf 1062952877964492848) (lf 9887797105876965343236)) (node (lf 61026184060967) (lf 6346436649659320827928) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 8855446074954330406990) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419363565) (lf 8707610881700160389140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422724115) (lf 92369916100648) (lf 1099008064067895404) (lf 3422724115)) (node (lf 3422855189) (lf 6715389548831227346974) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 8707529810309797806088) (lf 974919) (lf 974919)) (node (lf 2089211) (lf 12617859114) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 16845791403) (lf 8855256902879259574312) (lf 16845791403) (lf 16845791403)) (node (lf 1990851) (lf 93467883945996) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 1153051258119880742) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 8855211853688846254096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 7600923349557583544374) (lf 1646665) (lf 1646665)) (node (lf 131957302051044) (lf 127552879132686) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 43433863667727) (lf 711652306357305368) (lf 1153051258790969392) (lf 43433863667727)) (node (lf 26941189365801) (lf 8855211858086892765208) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412365) (lf 14966439950) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 1153019371074240532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 900814494413422636) (lf 9003074085033454960744) (lf 10268893331)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 6789140484234552836104) (lf 761883) (lf 761883)) (node (lf 141304358985967) (lf 130853695766576) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 30239724216359) (lf 1144024267454660680) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 9372026945722454507560) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443613413) (lf 6789140486433576091660) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 1153014974101405732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 7231952432688632627242) (lf 79791760605869319544422404)) (node (lf 11068532859376786292772) (lf 7379562399781945344016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128106595131529) (lf 9372026953419035902006) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 882808890587643918) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 89620398833688) (lf 1153055656971763762) (lf 1187857)) (node (lf 35737416572945) (lf 9371765728147973521432) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 1004403882979688484) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 9003074038853966594068) (lf 2007269) (lf 2007269))) (node (node (lf 84628054252196339615170568) (lf 107214597963822) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653868811560468630) (lf 9371846796239801221150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1153018270757289992) (lf 778319) (lf 778319)) (node (lf 1157564758318907584) (lf 129754720993336) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 31338833174565) (lf 1144027568137027662) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 846770197829599244) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 7674674287159932289060) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 936852087592583204) (lf 1106053)) (node (lf 57727649128487) (lf 1144037461594194016) (lf 57727649128487) (lf 57727649128487)) (node (lf 175926223028272) (lf 9371810775139363586092) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282160193960349040680) (lf 8781415867995595816972) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261111943) (lf 3359103) (lf 1153022671085568042) (lf 110512261111943)) (node (lf 103915460059301) (lf 9371810759746200797200) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044949476249747592) (lf 9371846814931498893376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192058063) (lf 8707718964792682594318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 1080953530968047640) (lf 140750106329144) (lf 44531361898505)) (node (lf 91882494582086001678942224) (lf 8855301930079440338968) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 1004399485067329574) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023667) (lf 96768029491236) (lf 2023667) (lf 2023667))) (node (node (lf 84122707067016) (lf 113262784528430) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953558569) (lf 8265069173412979130398) (lf 35737953558569) (lf 35737953558569)) (node (lf 2089183) (lf 1153022668803866632) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 13960183888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3408207) (lf 6789194543922755797030) (lf 872488965)) (node (lf 92919941079177) (lf 6198817656675055681552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151792) (lf 864791188308672558) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638012073) (lf 7010591487311040937996) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885787659) (lf 774698303698001936) (lf 846777896827027504) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 6198817661073102192664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 8855365006862502707272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856716849) (lf 129752305074196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559503) (lf 1008913529518686238) (lf 1062957276816310340) (lf 114910844559503)) (node (lf 1080969475564830864) (lf 9372026936926361485336) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16443285653) (lf 76974940848136) (lf 16443285653) (lf 16443285653)) (node (lf 16443580601) (lf 12617826342) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960982613777399830) (lf 1080963977066709046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416524441) (lf 864783491727212584) (lf 12416524441) (lf 12416524441)) (node (lf 1925349) (lf 846754804666581004) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 129756331606096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 936852087726800934) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 756683907336044560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125907571875973) (lf 1080973869248479278) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 927820693310562320) (lf 8707746005082144538672) (lf 11610988683)) (node (lf 61026049810471) (lf 756688305382555672) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717255) (lf 1004392885984198664) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419363537) (lf 9002776801278559600660) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 1080956277062172707) (lf 8781713133058793504830) (lf 1220629)) (node (lf 7852204053) (lf 8264916051025648255006) (lf 7852204053) (lf 7852204053)) (node (lf 2023647) (lf 96766150443016) (lf 2023647) (lf 2023647)) (node (lf 208915397509212) (lf 130853293113386) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 137451705614506) (lf 8265006128515753967656) (lf 137451705614506) (lf 137451705614506)) (node (lf 7852597349) (lf 104463000387596) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7674593222366639472676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7010555475006696325162) (lf 7305658333200028598407)) (node (lf 1417261) (lf 79169937850384) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 8265042165009354391606) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957302001836) (lf 6567788565847425204238) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 9002839868166017318962) (lf 87420906365063)) (node (lf 26941189333009) (lf 83567984361496) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523123217) (lf 14966718512) (lf 44535523123217) (lf 44535523123217)) (node (lf 9445818464106941382832) (lf 1062952876085444628) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 927836092177694764) (lf 1153055660864077932) (lf 12282159251)) (node (lf 105015642841255) (lf 9371765731446508404766) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 846767998537875464) (lf 614427) (lf 614427)) (node (lf 9445881521099733975230) (lf 104465550524466) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120682653817520134) (lf 123158389325900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 927836086473179180) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 7674638258362913259556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1098981674178215972) (lf 1597573)) (node (lf 31339370061861) (lf 5829855753602429288464) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 8855337969871575646252) (lf 106115691421873) (lf 106115691421873)) (node (lf 13282160193960214593576) (lf 6789194529629104635916) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110511187370117) (lf 3473791) (lf 1062952877561839658) (lf 110511187370117)) (node (lf 130303739125901) (lf 8855337954478412857360) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 1144019866924712000) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762366017742) (lf 1153035863346249742) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398541) (lf 774708756708950046) (lf 8707908139066776682552) (lf 44533509398541)) (node (lf 132503030833321) (lf 8265042148516679974936) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 140752455073840) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114783987) (lf 104464611000356) (lf 17114783987) (lf 17114783987))) (node (node (lf 101165338624136) (lf 131954482479150) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362543129) (lf 9371954882630858309662) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 1044938476770623496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 16376103028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8560081975002093977638) (lf 1409392645)) (node (lf 101716168335497) (lf 7084261372214724771856) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 1008906378532012078) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 9002839847275296391180) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 79169333870608) (lf 8707691961886615994416) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 7084261376612771282968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556239) (lf 9372026963314640552008) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129454063665) (lf 6493992585651732906004) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844559497) (lf 1144021518340046878) (lf 1062963873886077008) (lf 114910844559497)) (node (lf 7717969971) (lf 7379454321087469649950) (lf 7717969971) (lf 7717969971)) (node (lf 16376168596) (lf 6789032397843495747592) (lf 16376168596) (lf 16376168596)) (node (lf 135256306679992) (lf 129753513033766) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 105014031999119) (lf 900825489529700416) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845889725) (lf 1008898681950552104) (lf 16845889725) (lf 16845889725)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8781505954281794551846) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 774698303832293392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 139646433067054) (lf 13893181639) (lf 13893181639)) (node (lf 7584194605) (lf 6124985643284297842702) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 1008913528579162128) (lf 8781587024572645507120) (lf 774698310208405636)) (node (lf 34637770711055) (lf 774702701878804504) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 14966423564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 8707655917696434176020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253525) (lf 94568939110444) (lf 8707908152260916215888) (lf 1253525)) (node (lf 34638441930791) (lf 864777994169073694) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 114358336749576) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 101166881374256) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 927851485340483656) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 8265042157312772997160) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 129751768203276) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 6567806592340562624548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 9002803834970951778346) (lf 40133852209157)) (node (lf 24741897609229) (lf 7084369458605781860368) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 1008906378532192310) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856700463) (lf 846770197963816974) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124955783) (lf 83567380381720) (lf 8707718984583891894322) (lf 113810124955783)) (node (lf 62125695688721) (lf 1143997876691910680) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395977) (lf 14966980688) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 1153025968144105492) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 1080958476085461027) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8265006123018195828766) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 6789167505832317108232) (lf 2056415) (lf 2056415)) (node (lf 17249067249) (lf 134152364916786) (lf 17249067249) (lf 17249067249))) (node (node (lf 819747502366670982) (lf 139648916504652) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140200686117047) (lf 7084369473998944649260) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927719) (lf 6789149493632830849036) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 1153018272636338212) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 8560226089090658467876) (lf 1597575)) (node (lf 57728185999397) (lf 6715299469142098378768) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744817) (lf 1080958476085723180) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257833) (lf 8560081960708442816524) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261243017) (lf 107213658325027) (lf 8707746001783609655338) (lf 110512261243017)) (node (lf 103915728511117) (lf 1080943082922934288) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 8855446067257749012544) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788341966) (lf 93468420816916) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10035389090457605750796) (lf 819744752982736926) (lf 1153051259327840312) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 1008889885857775640) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 1099000916973879352) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 129753378816036) (lf 16577781943) (lf 16577781943))) (node (node (lf 12617678988) (lf 878307492667850806) (lf 12617678988) (lf 12617678988)) (node (lf 106115288719513) (lf 7084324435803647606824) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101313232) (lf 1153025967338799112) (lf 15101313232) (lf 15101313232)) (node (lf 3195149) (lf 134153170223166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8707664934791293583398) (lf 4630814725)) (node (lf 128104984289445) (lf 8264852992934283558928) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 105558217064494) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 936852085981970444) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 819734301515366416) (lf 882808892869345328) (lf 1155085)) (node (lf 61026184060971) (lf 8264852997332330070040) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 1080987063388209228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 8707601874500905631764) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936845489248256140) (lf 819747502097350696) (lf 1071984267280367720) (lf 936845489248256140)) (node (lf 3825623077) (lf 8855193846986918133790) (lf 3825623077) (lf 3825623077)) (node (lf 729111) (lf 78074452492296) (lf 729111) (lf 729111)) (node (lf 1040507) (lf 96768432144426) (lf 1040507) (lf 1040507))) (node (node (lf 999903581552427150) (lf 927847081589604387) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819259563) (lf 819747496258879528) (lf 12819259563) (lf 12819259563)) (node (lf 1990891) (lf 1153002877862707212) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 130857722298476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 1153049059096592422) (lf 10134560903)) (node (lf 10994466657705893576714) (lf 774698305845559312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893165191) (lf 1144046255204073518) (lf 13893165191) (lf 13893165191)) (node (lf 110016382146554406048989228) (lf 96766553096206) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43433863553039) (lf 1144003925214478352) (lf 1153049059767681072) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 774702703892070424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 846774596413046804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 864785690750451747) (lf 1153051260938453072) (lf 2080579607)) (node (lf 101717107957927) (lf 1080950779504082974) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 17180983304) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 114361021104176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026913085091496068) (lf 1080973869248479267) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956087) (lf 8265069178910537269288) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8707628904894762926116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 9002812842170206535722) (lf 40134926082057)) (node (lf 59926672416805) (lf 8264961079325340647440) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 8855364996966898057270) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291535) (lf 8707655914397899292686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927828394321764490) (lf 864780748853870616) (lf 8781713126461723738162) (lf 927828394321764490)) (node (lf 35737416605713) (lf 7600878297068635340824) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 1004393987374891044) (lf 53331750395921) (lf 53331750395921)) (node (lf 958579) (lf 8707908119275567382548) (lf 958579) (lf 958579))) (node (node (lf 10330428896601853558792) (lf 1144008874291871788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 7600959365160463040542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 7674638242969750470664) (lf 794717) (lf 794717)) (node (lf 17248952545) (lf 107764488110136) (lf 17248952545) (lf 17248952545))) (node (node (lf 1035927981061849222) (lf 1080977167783411747) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114325151) (lf 8264961094718503436332) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 6494019602851450667020) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 9002812838871671652388) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 1153051257985663012) (lf 1335443)) (node (lf 57727649128457) (lf 7600743184681767469072) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 9371873825534146887724) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241449) (lf 6789203536828359393292) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793297612932) (lf 878285499884830736) (lf 1153055656434892842) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 9371873810140984098832) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1008916274136842312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 12617678868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015053) (lf 900827138461597726) (lf 1062953978281427006) (lf 97316511015053)) (node (lf 864788446778294416) (lf 8855364980474223640600) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1080987069898670224) (lf 17181696188) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249001705) (lf 93469628776486) (lf 17249001705) (lf 17249001705))) (node (node (lf 12617678988) (lf 1008906378532012067) (lf 12617678988) (lf 12617678988)) (node (lf 12416639129) (lf 8264916056523206393896) (lf 12416639129) (lf 12416639129)) (node (lf 827459) (lf 1153049057083326472) (lf 827459) (lf 827459)) (node (lf 3293455) (lf 129755526299716) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 8707691956389057855526) (lf 13221568645)) (node (lf 101716705222793) (lf 756683905322778640) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681079912863791333380) (lf 1144019866924613678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 140750105968652) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 1071960077219250224) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 756688303369289752) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 9371954909019137376334) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 6494019607249497178132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 107213658619944) (lf 140753327587436) (lf 10134659219)) (node (lf 7852154917) (lf 7084324430306089467934) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 1153002877594271752) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 107763548586026) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 104466222563498) (lf 9371765736944066543656) (lf 104466222563498) (lf 104466222563498)) (node (lf 1990819) (lf 96766418878476) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 17181868148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 1153052357631524902) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 9371720687753653223440) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 129751902421006) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81604190059559036492267526) (lf 734173610880778264) (lf 1153052358302613552) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 9371720692151699734552) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 14966489108) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 846777894947979284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671562903) (lf 900827139401121836) (lf 1153051262549065832) (lf 10671562903)) (node (lf 105015777091735) (lf 819741998700740638) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 846766899026231304) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 134152230699056) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 56628540203047) (lf 1144024269602144328) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638307647519) (lf 819749693805674540) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676933) (lf 846766899294666764) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 6567833613938326896676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 7674674290458467172394) (lf 84122371432583)) (node (lf 11068532859376786243596) (lf 864770298393133072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 128107132035209) (lf 900825483691229248) (lf 128107132035209) (lf 128107132035209)) (node (lf 110621361574202983892762670) (lf 1044938477173276686) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9346855575561) (lf 107212584878104) (lf 855787295641944120) (lf 9346855575561)) (node (lf 62126769446953) (lf 7379562404179991855128) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 1004417077119418404) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 1153051256911921172) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 105564055535662) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 927828389892030494) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 8707664918298619166728) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 134152767569976) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 1080987063388209187) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 864785691555921964) (lf 35738356228145) (lf 35738356228145)) (node (lf 15503777959) (lf 7010528436916257636364) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 8560118002699601379364) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p38324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1022915d22f1746161c9158b9f0ee21662915d22f17464a2c1fe922b245e2e8c9288f910e4a1dbc7b983ff06423d42915d22f174649449158b2907ee3e0a915d22f174648ac945d237172d48ae9178ba324a23e0c91583f517294a2634086850b814a1e3368756a50b222441e52398afe48e21f6c58907da492a91cc7b9110e48e291ec57f2479469e0b491a6a507038c0d847f7900e1fda940c40524ff211493ec847100549ee3108730a483160c9205279907a49de4448886a4eb15fc38283d70ea949ce0a3819aa4e316240d983c102ca05ac19a526b87c22e4a917c6fb24a224c4935922f165216241f481b5036605940b5833507820efc3a091fca4df109c3928420a45f49449179267829e066a917d26b24ce2e7c2bb87370afe494437a8abd0aaa164441e883f111221fc443887d24da1d0c5ca83e7073210943bc922ea4db15fc38283e30ea949ae9338b9f0aee1bf437d857f24a21bd44988933172e486c92c925710fa2e54594887f0e1a16241f9816b107e15442c88553173211448cc85c10ae6190c1e1526987e6492a933c58324ce49045cb52678b0649442cc819b0e4a053c55e838f1ee549962ae8746a4a70ea439852518dea49442c485830b0e2ca45cf8ba324ae494a92ac5550b2149469288b290b020f2c5cb9255172a0e041ea922b173e16643b88ba30e6e1c14931c75524c3221c44487fb080949561e58b9724a22ca437a925517460fd4907876f17422e4c19083d905da3d4a92acb970e6e495c5cf919f24be221c444887b24aa486a92fcba1172e0f742c0925d8eae19b45c9525b86063d4a92bc3dd0b0248f62bb921b247a21f429a887f107e1642928c6fb0dea24c492b816502d60cd45ca925524a624c492881b524b22e8c39e8573078e02cc8c252598e0a0f5c91e52578dea06cc92892558af22e6a929c3cb172d49461e883f707e62e8c5ca87052479493e0a68149004549365ca8b29249705ac0d952498b061662923c44f090d49168cb8746a48721fc43e52418ef6166291fc3a5246948f62bf873724361d5491dc87d10fe222a91cc1a70a821d5291bc73d0e12161c3b983eb0ecd48d60af8188a32f465c43e52338e12161c30885c10e761a043b2523182c60622917cba10c9a2e6a916c6fd0c761702915c5770dea0f549158381080948ae2c087fb0ffa222443f87b910fa45f42b48746a45316041bf839f172a0f5420287fb0ffa222443f87b910fa45f42ae8569244f053c912c52d0dea1d1a911c8470f814886202921f8f72487644487faa4371cdc3a3521986420bb47b0521782be06ca90ac4930ae5484e2c18596839700dc0e552118eee1dc45d08ba30cd61cdc3ab47cf80f61f3c43b878ca41f1cf48ffc7150ecd17fe0e0920f06ca15442ff91fea41f07040f891e98e1647a23dac8470f6948362ee8664a37717f431f91bb03ed482e2db865ea41318c416680a904b5481e078920580ba1542901c70d2403189c39751ff80ca07ca8fec0b104c947ee3ec87c4a3f307143768334a3ef07143788334901f20ec40751f5a3aa1f128f9c1c50b520cd28f8c0a7017547be2298022888310bc22051ed838a004c19a516d8c6245b28f5c69b0cb947a62ff8550a3cf18cc32f479790f21e5a8f2c5db2389478e2db86908eff1dfc00243098fd60c228b7c1bf22dd1ede0bf878b8f161eda0ebc1bf0bb6075a8f0c1bf03ad477e0328550a3bb17c431451db837e010c14e81d0a3b3017c0f947ed8f2e21e43f651d78bca074e0df81d2a3ab21dc3e747d3837e012c2f381d68f071e0c3e951d3886e018426685fb08b5474632e86358c6a18dc2b951cf860a1fae3e788770fd507b62e0802303da17040118717239b05b41bd51cb8fd60c1a0ecc1bf0bca1bb40ec800b066947263e887db90f21f6a8dec223037e47240ea85a50b4e46f28e4c007001207cc2d78264a38f18e413251c5837e07628e1c4350096179c22451c1837e176c0e947d990ee1f628dfc6390cc146f60f991bb802209928dcc85d0f3720ec3cd51b78f322036439880ca36b06fc0e8485b837e012c2f381d48f93216c43987c8909b1e0c42685a2a36702c4333c63f04c90a8e15186638cc6169c33351b1837a014c16281e481f322243dc40f781ee004407c4a8f951e46cc8d884f109b62a72547d1b523622a3c26f8a8aa36b46d465084e1194d46d627c84ed193946ce27f84f309ce32ca8d8ca93152e139454451af80a217b40f251ad816a15ca8d5c0b30ae5205e4358816a353160c2898596a34f039c0d851a586060bac57651a38b0615428d0c20703f635828cfc5830eee16625acc58516b1467631f86928c831904132519b878a46663a0873f0b8118f60df85e703b11836069860c8c7718f431d85728c1f123c2b9863b09ad183655580d715691676307859d0c19465e43f883ea32b123425051939e2208cc7aa51919b7208cc6df482d8cd6224425987898f1220b229dc5410a761d528c7c5830a0a2d6622784d48d2f0fac5ac46958d2e16bc34a518d8f7222243d6518b873e06328c4c755230f1f044238890a30b099432091838c8615ca8c0c5eb0c6219f28bfc165036d45f61ea917b82b6069a8bcc57b0a0215542ca51778aea15ec27b91758aaa16328b9c0af0ae545c62dd85a722df011c0ec516d837a0b2c12c516b82820cd28b4c1b90395) (ReplayFast.packedGroup 6 0x199a972c15702f54b8e0fd8f4ea5c30f645f652df80e205fa8bdc58107c645ea907c587241d4b761108d62a5b703745f052d982364b5e40387aaa5ab05dc3d2d2390f4920964448824a5a70bfc17e8a5ca38f07440508d7300e201d456a41818386471a0bbc1810a6e05da968c3e1250d4b3e93b8864a5531cac954928ea59b1fc43fd52cb82f64b2691c87fe86a714dc29a8352a58f2124961c805081521a64358868a573153c39647b98e2a1ee495152af85ca0f6c20452a18ff6102294cc3db16754a1e0ee8352a4d7141c5ac47e990d61fa2908c581242149a62c082eb01a64a842035263a4861ff23dcc73d07ea1ee491551898afe462292fc57f24c548ae2c4816b036d1f0623a855086eb15ec2bb87370f810dce1b9854f06e946268c481a6a4431624934520f87ea483a90cc1a72367487c2044ba3a43a101a5d0c08900fe008a5cfc5890362469c0718125249e061a5cbc039019d1fc644487f0906722244198542972b1c3c38985c0972715a49364b2990ea21042c84805900e201251ec88f105721ac415482d80e605fa3e0c75524f216423dcd1b3078513362c483f7036507463dc8b9f24822e5c90c8ba3099a2ca41ee81d124561f045ca870d0e5e497c3bb8ba10b06165c4168a3d06520c0c7a792b90e1a058c8c592310aa211fc0a6805b013913363e08b950e1a1ee45cf924124be1ddc2c1921902d613340d847c1a4322e8c3dc8b9f24822e5c92f873724ea221c44487fb07ae1ddc5d085830b2e20b451e8303080d1ee690c8ba324be1ee43bc8ba10e6e48ac2bb9299107a222444387c116522e4c5cdc57f07ca4a1a5ccc34702f12af61f383cb08411f0691587b90aee4a6441e8889110e48645d1873724d60fb45ca458d8aa613ec2c647b9a4422ca49618abd02ae155492f8b9724322e8c1ee87c1172a1c342c581d10afe48ac397877d0e6e15dc36c86210db64a645cc883d1082222443a87b9110e20540d5875501a214f45cd8a3d014213f40398d4e9737180409c806917364abc23552c580e611aa961d22116522e5c90c8ba307ba1f045ca81d1257f053c91852218b1249a491044cd97262e5c5d18ba1064219b41768f5d0aa2133434a5221972e48845ca525f83a248ac92f8b95256f1c34396525fa57e2ca495b9241173e486492f8ba2a57f4adc0e883ed172a4afc55e83851f014b0608f819ca57f4adc95ec15f24a14ade95b8b96a577143c26a52b783a24adc7c052b9871e2af295bc1d124561cb4386838117294ad639b926ca56701cc0bc526b8afe1c1493552518b124942958c55309fa163a928c3e9036521163fd88031112211c3dc884524a2069a92ad25502ae21240d387c3900e1f0a945cf731f1e0d1478641d1a4322e8c2bf922b03a20e645ca870524822e7c39b8577253220f4444888724d749ac3aa525f87c61f023f9c8750fe549760bd925b908248e643a87b092631c2c38385c08f8348645d1857f245624c4936888711222224423883d0f824a642ae917aa453222491c5221a4322e8c91587370aee49d493c9298a42348840d3493390fe21f43a441d1972e0dfc90c8ba312662ca41ee81d124222e7c2c187770b2e2e8439b882d147a0c0c20487fb1112221c92f5211a4322e8c1ee837f0afe48a455e81570aaa10145cec7fb1006222442387b9108a069c2ae8590926348645d1857f245615a42ad917b250a4a620e8cb9712662ca490c8ba307ba3e645ce922b1f7e24c41aa8f7106820cfc7558f1d008e07425cec3a9172e48645d1837f073e2e5439b926092672e5c1bf921917461624499928b173e1ddc5d08597173a06cc0b58b9507ae20b451e832924b52e7690c8ba30e6e1ddc5d0857f07a220b451e830308121fec444888724b920b626c8777174248645d1857f0a1a46a45ce8b9917364844226848d105949861eb9260a43b4874443528b8b122e5c94592b1036605ac1d452b186fe0f4490c8ba307e62e5439b92b0a5172e5c2c4837f02be0e7c0d98b9507a2101490c8ba324561fec4018889108e221c42292750ab64a62499cb9724322e8c499928aa56348645d19261a4c249d2945c589251606ca499c93307e60ea2499cb97126224cc5c992b1147a0c7c1758f60a56316240af81b10366469c071924f030e022408e8023032e0eac0a2528b9f3205ac1eb8b94a433486494552af89ea13bc5d0862117314a1694287b8a55b131434952ab8e761ce42e052a98e721bca953c5d50c5149f63e0927d080d4a9616690bea547161c39e83f70ed9493607584d0a43348643b88b9f0ede1c2492692a3253d4a662bd85910aaa4a62951c3d10af62e841fe83f707ea2ca45ca8b930642056c1768f5d080e3d443fd83ad11123cdc3dc82cd03554a86401922303514a7e2c3873d0ed94a762ea865ea49b48643b785870ec22e841fe8b9306420bb47a983d907a64932919c64d0e9948669199218a537211c422521997420ff490c8b92a4671c24915872b0b0e1cf43b285f10cd21d9c39689311266188430c86890d861b145cc923317262e74379835503e24a6c2cd8b9ea53711342a984e30afa15dc2c8905521a220f415d8889104a12e294ccabd252f053c296518da31a05ea94ac5870e7a1d9a949c1690147114c2a840a18142001c051529187121012947c61924654a361c48408a4a314dc2c8522f85da)) (q (ReplayFast.packedGroup 6 0x4b4a42cc5852575215e2bd92b08397174c0e5484f838646ea425c2052341211e10691ae8d2f0fa434b41a98b0206a20f0c1bb03c116562bd859483cb06ec0f241e38376078a12dc1bd04b5095e0de825684bb06f412e4259837a096212fc1bd04bd10fe217843e896b15f425a45938af6164a3aac57f0ea906b62c081ac834b16040d241ab8b0206aa3abc57f0ead1d4e2bf87528eb715fc3ad44bb8afa12ea25cc57d097112ce2be84b2896f15f425b4787908e1e1a3d4c8470f511e0643987808f2321cc3c8483590f220d2405c87910151f1e43c87c6907721e442c47e590d61f923d3c86b0f4d150e43a85428dd721fc375456b90fe15aa40ec87f10391f8e43f87e28fcf22243f347f98ff2218a41cc7f910ad20463fc88108f3f20ec3cf479390761e4a3bfc8770efd20de43b885e8dd721c437545a3909e168a41ac84b0b4515ae41c856a8a8720d42a14787906e150a002c78700091e063c08004a40717b40f3c1bb03cd16362bd858ca3fb056c0d3c581034d47662aa858f8af6163a3acc57f0eb145f62c0917ca38f0e7c91851bd8b12485a8d3c1bd2411462e0e191fca2ff0e74901516b83824762855c589234d342e2fe919c8c83070c32041d5837e07520fac1c103e907de0e081f683e707040f941f1838207c20f7c1c103dd125621c8494889310d422444d18b0a13422cdc5830b35116e21b845a84cb070c13244d38b0a134a267c585099d13562c284d489af161426b476d8b0e1db23b2c5870ec91da62c38768866b071419a4b29838a45aa43ec163231506c62c481b0836b16240da47678b0e1d9a3b5c5870ed520561f9922a900f0a048de45998b1245fa2cbc023249e05740c345918b22467c0e88c0515a6165c529830106524c4a2cbc5830b324c642bf85830b2e13648d4850d17fe2ff4600855700ee180c97747b18c421cba3d5c147033116469498ad3102a2b4c0e883910b2106de2c481b68b232b4c0e88a5300e2300c2aa857b165216446c380a10c421cc43868bef02b24cec0bf459198062ca456981d114a601c42aa857b0ede301c2bb8591107e2104424887f10ea201c43e87b10f5605fc0aa854102ae05641ba8b3f17de0f442c481b701a2342c5fe84fd262a0462685c70d0ede301c601857726492ca656981d114a601c42aa8c05065245e418085011082342c8e390ab1ae621d423a87b102fe05540ac85510e1a2fba40acc0303a248945fe8077102a30141c88b291f014cee3d88875108215dc2c84b298aaa15ec3b78c070aee2ca42aa81550a82055c1ba8b3f07a206ce2c481b2902b01dc2aa857b09f6180c2ca884110ea20543d8846b0a7e0e440bf522583a2256499d86210a2a4894398854b0e1a1c2c243848117de020c42d838b03ea401488882012085489660185550af607443b78c070aee1cdc2c8883f108221fc43a887d0f620e449a39224a677074499d8391180a2ffc331864d222d4c6e98d817aa677301460181d107221df49a685550af615dc2c8883f108221fc43a881d0f6215dc2aa817f268e01a4296852b0e464cea9a7c6630c9a3df29a6c15702b22cfc9258beea69711442a853458b12469c062811d004605940d85293980615dc1bf8ad30aaa15ec0e88591108221d440a87b107521c349498bfd00ee05dc0bf81470a7e14ac21d8469265713bc5ff529398062b4c2aa85770af6164442088750f6220fc43f881d06fe07449a2932b14a601c40bb817f028e05540ab852d0a562cfc3928bff088a162494984f70aa202642378d9ca6570dfc2aa93470a5a14ac3928bff08764d2c034847102fe05540ab932b0aa14d2e37d85150c4225644ad9341090e30042a28451091a1374916849f0c8e1b829a2cc030aaa15dc2bd8591108221d43d8837f03a230149a28a53065201c4180850102ee05fc0a381550a5a4c9c392851f21a14d1660285550aee15ec2c8884110ea1ec441f887f103a0dfc9a3852d0a564d143928bff0cc611ec9a4c4f50c9a455a9a3c95912b6051c0a9814b02f605540ab8b3f0b12469c99853458aee14b4295872726772ffc21d934109ea4cea9a1c1a50ace12d299cd3411802121421d933917fd4d062278509090d4cfe331933d8c9a3eea99dcc0126731934246849ea66f2fbc99ac15922eb15542bd817f24b645d2999c7b710914cc69418022a497161c1fc924aa6171364283930b17fd4cbe064815303314cb60cd819d02a6052c994532b8b122cfa994c0c500452ca60bf8b290f614c9e2c2844f0aa14c963a787370efa1d1c31086f50e5d4c8e397846d8c0211b2990c737180d4bbe226848d0cd611ac97784b2a5071624941447788ee154298fc5830cd630042828596a63b160c3bb85110b354c6e0ac8beea6331dc46035317910620864238820a62b0b9c5f040e781c6039c011531397fe198c988c64d1eb54c3e0af84cca61b15ec2c8530ba32a3002984c58102ae069a983c4e325d14c1691c817ea607487420153018ff6101a97fc87510294bf692d8176a5f71ec443a87ff08094be629a925ea5ef057c0498186a5eb136c60a4887911215fc4438754a5e71c347ab87c123154bc6386839f0e6149362c4844f0a1249328ffc58907f247fa977c82510254bb624684a4a5d74b2c20552198b024862974c44d08d54b9e384872c8f0b001441d8784a4ab160492a46678386) (q (ReplayFast.packedGroup 6 0x1e2c2c88817a33e300a2c8c5770b1e210491c883f248616445698623266e4d545f7870d0e5e1cc437a876f26421d1a3c5cad30f0a294c0398bfd08da4c7460185770b1e20fc4209239103a20f441285910c4a01a49c6878b028e054c97991c504a22ffc9a786df26f6149c399478b95a61e14529807317fa4c7460185770b221894295819917fe10ec05b930b269d11b6236857917fd11b6919881712ae2f840a98147249211b4602878515a62ffc3318f410c9a026c02d878b1f714ac60ab80d502f220a691c882897c31e149ce819892af205c924921308da48cc6028ad317fe198c7a0864d08ea11ec7dc852b028e1e2e3b88719180e468c39b81550e8605e43c58884902f48cc602878514a62b4c601858f1082212491c92d7102e10ec295814702f22f844ab4817a5622ffa236d2330dea4e8c5fe852d0a52051c0a9843b08da484c9248771180e1cdc40b8b3f0f0a3d0428e809b02d24c7e07781b0902f1644569815726c205e45f787b3073a1c3440b932288db300c2c7933710824e6c97f846ca4674c7c601857724654e5605580cea63f3014569878514a601cc5fe8bff0c9a198c909850524921dc4603931f272948ce569878514a601cc5fe93a31806163c41f9243180a48cc5ff53a3980a164456986f50a5a14a40a381530876110c5ff866322fe47142bc864d17de3c5c6788159070a0cfc0bd8f8b1eda1ebc1d9881d0ae6122c24f53a18a9e06ca9cfd2ff08d54e769ad8f40a7371ccc39787090ef94e662b28742a72f19ac9cac6951f6d4e4e21d9391828e14aa9c7c53f02fd4e3637e84430a514e2e38a83f90ed94e2602a809aa70f0fdc94a5385911a05642a153838ece1d941e88669035612dc9c0c82b0f7d4dfe3368756a6fb1cdc3a9537b8b22189c97984850a961cc29bcc5650ea54dde2b48754a6eb45cc0675373888a120a9b8c7ad22f703e493b8b93972645ea9b7c5c1091e1a0c267536d87820efc3a0918a907718b42e286090cae20ec429536b905612da9b4c3bd0ae54d9e06983e503564d968c38754a6c700ec04d5361a4da4d543c58892a6bf02c433348298f7a20a443b535d87c64d04936535b8072033c008809aa6b318ec2658494a6af113c268535582b20e140bf534f8f0a294c2c8806925a2121c21d844b089e3004246919501fe12d299bc59115a60dfc1ce9336a68f113425a4f9b8c0e20d44294be181a204641778be08f0b1e1426c934726563e6a9a3cf9b0f0a2ffc60284f123522ff20b3c16d02cd4d06448933da44606aa995c7770b354b6e41e80f903493e6e60185910f0a4cf460286231f36300496d932b17f94cf627d84e917fa3004989c09526254cc62a08178a627189c9a052db812a4d027cdc78509ba2ffa413ca3d09651f2e8558121018a032496d4799897228f43ab47898f1221b23c2c7850f321434600851717fe144c2c88ad30cc63e6c413815502b2055c5f78b3f073a1f2c0b98f41024a06c2413cc050c9a15e45fe844d0aae12349988771104e301c0bc866b26261eb2998d33d1809209e226848d0ee2301c33584b3104e209440e8865093e118c3584f9b8f321e1428b8ad3028e4cc43e581751f363d02998c147266a492296dc1b1245b05940114f698e6e1d523cccc031ed21e628f8c64d0d691e6656987851f56210491c85550f3201a4092895702f11e663cc8ad30aaa25644ad815302963eac420923925e64d1c1c28bef23e22cfc916815702f148b64ad895902a6052c56985550f0a3eac4209239268e0e145f791f1167e164438692db107a209407c8173245a2ff45ff8c050cc64ac43268fbb0876118c29487231f5d48b6284862722fe30042938485089648b28f8d0ab02d64cc27d5c5550b291e663c287991f3704ac0cc4f699806051c2c89355028e1e627a0cbff180a198c3268d528f3314ac3c28199025a1e624abc15502ae06c459f47cb97fe4d3c6024785a6ae3a8c3c280fd0b2207e4569895702a60e145f7870d1f561bf429391c51f363c4c19b81cb006e3da47c387cb076206543cd8f4123e2372a7d5c37f1f5614a439783450bb2471478952db8c460c6c96d872ea6af1644569878502ea051c6a79355812a022c9a9c52b0a5a178c22453518cde12e23c2d2130f094d3624684b4a687159c25a533b8b9645a23c2c78518054ce60b28144a66b1c94296478595a616447bc839d17de05642aa85770b1e210491c817b028e14b43928fac8b471e142d153258e2a1d9a98dc5d9089147360f491cc8c7b012c31e5319907a165298ac48d09654c4e41284b2a5e71644569837f073a4c6a977c04908914b6e37e91c504a14b4e33683e10eb14b463138488a5771cdc5cd479995a62ffc2ba91d9108248e441f881d107a20942aa859108761e645fe91c325623014311850f04a230041bf844d091a4d1c259849f0a5a19a432387250dc54ac62ba91d9107e490c40e864d2527127c947c5650e911e662c885150c4e11bc99c8c048f031e043cc52318e1a1cba916d2db10ed48962278480a42f0e2c99a520989a230028ddc03b235f00fc29551a182da461602d8550973b19347d3416782ce008a444c4df0c9a127c2598825103521fe0b192f290f31bec91648778afa4d0a43ac57b173921162bd884490e7070c8c248718e0a4b42435c76f251d183e2c2860e90c7010c31e485f85e2) (ReplayFast.packedGroup 6 0x20ac94d84b30a66163aa58c14f0a5614b42f1932f0332031422480932616061aa57ce111fc609ec85e54ad8c72178414586609f633edc7ae86ab1f6152ae0a7852aa1cf21a44214d65863a109a6accd650426081c10f8d589acb439c10c82011ac952a6a5490c0a1cf439c6ad54a9a02209d471f4f6b8076027a791cf091e4608047b5549fa952527c6fe82711bbd527e139949ea95338ec805826f211d529e08f812d09a152962f081d4a94713ec27789eca9434b5c424549f84f63f4aa4ec0432369526e13c9094a93309a4136826b1fe24394a0f8e1ea92f3f6c80e826d1fd952566f3901d04f23fb2a49c33f1e01524619b8f1ca91f09c475350e7841a3f0283acf75066e3c3a7fbc23523693f3e7e78ff704e209bc7104ff79fea09cc6ed4fcfa0ea3f3c13d8df89db73b6c7fb90a304d23fd27fbc26d04e23f7a76dd07520c209dc7e74ed58bc245ba758ced51db63fdc1a38eb09db70d141a18eda9dab439c76a83491fe152362f081d2a917522c27b85011631522e51184f514394aae25b87698ab2163a389c7690ed61c4c95554898aea163aa43c57509ea163aa42c0ef01da008aa41c1051cc500160028440a90307040df824aa8ff011c025852aa8fb16cc2dc8692a8f707dc38985fd0ed9022e045824b008604ea9f4d3e92619508ea11883ea8f3051ca1d54778aca12ca9b6d36d036951d639b9366a8e747a40fb54718a9a05a4268849100453cc615d8f30a8df0f84413546d8082011429548278cf6113424688270eb5039ea2380e6902f0f0c40b83be81cf039c0da546b972a1daaa34c1b3288e05a40da81990a5602ac0228022a8cf022c0408022a83f010ca0f5465815603d29f8c4f927e1518e17d8f5aa84f13f4a1354618c7a092aa2fc74301724ed2a2ec5552619516e1e58426a68b04dc09c80c92689516604a8138a8af20e43e654558a9a1212a29c2771fa951462e5916923ea0792a1ac0952869513e7b28e9f067a3c32a26d28523b1512e3828374a6530324994544982ca4942a23c16503655116304944380f61e4c42a53a18e7a4e82a20c4dd287f123425b522d82d248b23bac77524914e869d083f10ecd50f632687488feb488c3fa543b8796066a958c44d256150e639d876ca86f19543a454358c4a1454244542fa85e50dca1a9064a86f09a413a8dfca86b09bc708542f9fc650bc7e9543384d209dc847543184e242f2a17c26b1bbd50b609f816ea857011ca14c5e5238946360ab918d2611509e0399174a56301cc95854258ab64c322fac75924f2163a239c4730aa117ce2fa85f30aa1508e40e84a4a82350447c7542189ea221e443858ea83f178415091c4a83b49748bb541b82b205eaa0ccf83082a3e42a0bc6ef16511bb63768b28a82b0f0432083bea827002413254119eca0cfc786540f851e0602a06c2630b811fde3fb8892a817369469b810b1cad50262278507090d501e2808592a80b0f540ad940390ea10129dcc09707364ee2a00c44502a614aa9ffc3990e1a4f82443c88710794ff606e9382a7f701c40bb53f98c4212029fbc00901354fd69218746800b204400253f387ce108a9f8c64d09494fbe1f28acea7db0e140bd53eb815a09929f4d17b10794f9e27b84fd18114f9621c8572a7c7212496b8118a7c31de493d53df87ca4f4a9eec689099d4f6e8c38758a7b30bbc9ebc0d302314f561ef93d381a606aa9e8d2ab0ec94f3e32180b504c94f361c881d097271fd43f99223111a2e4a9e5c5e12793010c8e253c78bba18cc2e053c58e7a0f02919c0d5246612da9e1c0d503494f060ea800703e54efe0389216a77b20443e652098c461cca603c68d0d1617022cbc5df089111b6236814f0b2d2b4e07681b08b2f11b42cb852b0a5a178c924921315a611ec601c725031d300622d855097ff03549a345438a8622325f7d33703492cfe94d930c8b2f165c236895b829e256a529c14f26a5256e296852b0bc62b4a2cbc46d029e14b437a852b180615dc2228bff0b2e063c0c493b100d211ec238854902be294c5fe8b3f09ee066439a87472412256696b88848b2f11b40a78bff0a5611146018597012611ec238818314a613dc0cc80cf015e02ac0d884d1167e300406a8e5a8b2f11b40a7852d12b2256c0c3854902c605840af8bef0b2e2cfc933819922e61cf41d78725180e0f8c7cc53bb8a96121a9dcc16303194ede22784cea76b159425253998c9a4e6424f53b3a536164a9d8c093031d4ebe2a78186a75b113498a53ab8c460e9c39840e981d2008a9d4c76f274f1c2439853a5a50a163a9d1c7090ec91bce19986f2a73b1c147b4539b8c3e17029bdc15f0361482652980b7019e045405780ab24113cae7d28f2b04023c4a9b5c54f03194d864158842a69f057c0c653378a7e12d2991c4dd2629482606a9208a64302dc0cb530b82c2165a979c66b097212dc29f92338ace06927a0c44f0a3d301639b866b0ea614f425c4b9f82be2e7a5fec52b03322f86022937482fb05641c2817c95a706642958957808a112240bc6f116511e2e05b87aa8f0f15fc0ac87050f0e22443a94785a6d6223a236c46d0f16301440b878514a613dc5ff478b89b21e1452985012426300a236cad308da14cc29a85570aaa2ff46019213263a49245ff8505180a1dc46008c07091a19ac39b8591896628f43a9446d88da)))) (q (q (ReplayFast.packedGroup 6 0x15caafdc5df0c6e1972afcc6390cb957de2d7865ca907355ca418f60abeb195461255f381aa12d2af8c055013157be7be95ed9d4e05d46a955a18492568412855eb850603a2a62d4c51dc23adc19b8ed8abd30bbc61755e794420bbc575476b8e2a1daaaf2c29b0cc5578e2ee85df0a6157862d485b70cb9577e33491f0abbb0bbc7a755db891a137433d95d9a9661d62aebc3e11555575626e9488aba717848e240e9815a033a072c0e501d1574613083c2ab9f14fc25d55cd8b4a4782ae5c5e523c1572607c86eaab8f0f7c62a55c5863a1082ae1c4ef09ee286a8cac4dd232957068bd887aab7f19642e055bd80d245d2addc655017212929e9c15727a550760ac941cab7319eca595529aa5206caadbc0eb036154a60da80ab2a5156d64d389a900453d062428f41091156ce39b8886ab63113ca9255af80b2027296cc84909ee4b62ad6c655225d56ae26984d7089e1482ad4c5dd2873530ca1c865cab4f161c39e91ad0785569632a913eab4719543a255a180b207daa2fd243103a15e432a945eab3f1bd494b559da4aa1d52acdc57528b90e561ca8317157956669729597a4b65172acac5690351564e8dd8186ab23032c1e6819cab1f21a4400558d85da0be4567558b8806562693187448f1319bcac287890d69561e27c866f2b0a1e248f855858cde50faac1d263080d5606003800901e155fe2829246a367034c1ec91b30355218642f82f703a120d641a8860aafb123406a81a5270212d2abdc2ff05f20742966d2cd06a155e617b840aaaef0f74908856924bd55d6432886724ee20743aa93b58ab64ed2ab9c14b02a6008aab8c64d0e8955be063819caadb10dc2a8556b8ca21ad2a4bc5750b19425ea4b909704ee09a484d5097a1b609c48375069a0d209e41359096a0d3431c1399068aad305740a25567838a07041bc549b84d6526a033c45300cd559602a80390139558e27c84f509be2a6aab0c759147a50faaafc16301220e6c0c64917922e246401153578a124d5a387c7150e1e0cd2aaec5052425556e32686551691556633584df0d69516628a9458aaaf1434909552982d204fc01147c984f61f229aec15b26b949a61ec9268aa0318e4a9454d187ca54026b9c2171ae54b4e38292d2a86318e4a6853a187ee4e829eac26928611bae0ad93d48a4b14943754ff78e6e49d20e5c03d1fed06e60dc81ca8ddf1bbc2db85b10d261bc43b654778cd651dc3ab5555a4fa06a2aa9c58d09f6210c43486b8aaa3138c22684b2aa9f15cc9acc0b326b1222624685791111532e24694caaa9b1c242a8554b863a55263bc842aa27b440c89e8345201525d6aa4864d0caa25d2aa4c9ed0c9e258aaa3d24324353b8e21c85b9086e16cc2868ee2a2a316e42d5865ca29f453c86586a122a13b8e34884ce9d733ac477183371d71551634884d6aa6335a4506867b131d35a6337866b1325356628a953690973564a98884b1f9208446b455438eaa55062a081a6aa7f01c48ba553d863210aaa9dd539210609dc831553984d209c4857552b8e2a54aa4e8d53909ba13bc4e8553993c2138c4e65537886a10dc0498482aa6b143ca994e0f9c1e38b41368dfaaa6710e421b93dcaa6335646bc8fe903fe40ba9fcc435086e4fe2a97c2372a1d54b621b870d2a57058c2a85529850a1982a93ce9b067e3a4aa92c0e509221342a91c76f274547c627c91f0a44b141c912539b8c2e4e6a3a6c2fb2a411d163a2855b0e99548632786b4a4ab156c2b49254aa3f001c00880ceaa3b5424663551b800e002407d551981aa31429e0c5f70446176c9e0550b8a4e1202a07c1c503860f12664c0ad281d211e0dd8846998f331c664456f8ade161c2c4950b0781545ea2b8606aa2b102490e8758aa2721d420454a580865292a88cce319ce09a4672550f8bb6010c0ea550d80b204caa85c35d07f509663188258aa1317dc0f851f58bee0d740f84d2584f634920f0d1f503c152d6311877c9a1b176c11e803d03a9340613d8ce29997151c2c385830efa1b6c3974cc7998e332c1088d00998f084c6634cf9891a1cdca5a4cc999f2332410c8d0caa0f01640fa4cc7843e331aa82c5fd03e1540e02f81ee8caf18b432b550187ba0f8c61354ff895a4602a7ec05903e5342602c81ee9a0f016467bc5f703e52eb65d68d0719ee084c6844d07840e07ec6804bad99f234341008d0696672ccc5d654fb81fe02eaa7cd4f916720f7c5df54f987ca0f845964b338b0a162406b80d3166553de22e8518a9eb0144a7154f384560164a78c5fd03e553be02881e6a9cb16142c494e4a9db03f407b54eb8d4a53a62f58608a9cf014c16994e2a9cb047407b54e38bde0792a70c69b2985537e3638694975b16142c48b2b01aa2eb2a6ec4971799536e30494d990721f5aa6bc69b0d2953562fe916a9ae7084c10c8d72a36f00cc21f91b70179534e0159168a9a3178414586648f931744a6887c90cad4ab631985fd0d7e4ab2a68c03122d11fb623d91c2817f0c1c3f680bea99f032c0cb54cd8cf61d5aa65c44d09c612d2a64c66f09d212daa63c34306723f7aa62d4c506860ce47fa54c5a0020cf487254c38c661972a60ceab1e3a0d0c7c054bf8cd2135aa5ec5d50bba1caaa5dc55309c6163aa5cc5530b2952de02f947aa96b13a433594b30ea614d429e858f26c212caa59c88f1122) (q (ReplayFast.packedGroup 6 0x49dc07c83e50a764f7abb7c43b0a51377e13c8ddeaedb20f42c9576b8dd64a142c95769aa8e20fabb3d39b04a15d962ed916e8c2b18543985763a4b605e2bb0c3ab06f507b619981ecaebf1cdc3a44b99973205fabacc3e52eb15d761c38408a8ef1d6429e9476a5cf1dbc38492e70e56188c1d4575b8ede483ab97c0dd2e5d5d6639b94cd267a224429b929b2d454cf699e94ccaeaf1bd492b57558aaa0e24a02533d9122037499e57538e6e1d5aba8c0dd26b95d263d6923901f22104ba4574f871621c2b9dc0712e755d361f2866d24aa1d5c448974ba536488cba4d45d0aba4c22ba3c55502ae0f8c38293e924aa15748c457458e0a4622ba1c64f0e915d063108488ae7f1554acc53b3a7662242b9ec72304a1485e03b9216ae770e2c0bf573987ca53329a1c82501f203540d581a90a7e4d0ab9bc15703555cd62aa96a2ae670bac53c566b89ba59aab98c0d90cee168ab3cc0d32cf156c627a93b48c371424ad846138c36184ab48c0432d215cbe1ec81aa8c27184c2e057118dea5c42b96c65509495cae0ab927cae530b7c20357278aee1d22b92c5010b295c8e8d98c48ae3f5c7c53e850119095c867ee901f04e637a2b8fc4fd09f62a12b8ec57724355c6e8cb8748ae330f64530571786060bdc5fc568385ee0bf40e84a1fad06287a979c0d525e50b5e17780d307ca19b416b571188764e62919d71124655c564058852a46713ac919571381aa5c4aab5c2fb2ad55c4e91997118a7e12e2b87c07302311da63df80f9105620f43b484b4ae1b1d943b3866907a24aac0d4855d0ace163c9b084b697df13ac2ba858f107a03e44128beeae1715742c74bef891a03545f75709904a5c1e41e91d8a5571efc07c882b107a4aaa9eec50f27b955462b29550828b0cc40a24d9b9b36405c0ff9052ae0b19ec61e570388aa1542aedc5752bb55c0691c92e4adff13ec27a8c7eadfb09c479e56fba36a1f4c0a98530adf33c740fd8f34adef0f741ec8c56adeb156425956f387b230c2b78c2f9080d5bbe13d8f5aab1b563457682df15b95bb627d883d297146368c692e50aba565ab75c7f90fad5ba622694b9107a20949914b3f967e200ab73c04723695b966ab8f1d03fe3cd2b71c805255d5b860ad83d503555b7e0e281c106f95b7691c969eadb70814a7a56d987fe3d42a2cc31b28b15b5e0e281c3077d5b5602395caada70f64917528782b60f7c94356d18bbe1774294482f905e1f0c0d256cf83923c2ab66cc8707ca30d2b65c07718195b263238e0f04e609e48315351889a4d42902c06124095b1e36a8662ab3315dcacc53998af24e62b62c3d52433056c90c56c385d60462afac3d9080d292e32695f490c32014203485f90be2184abd8a4aad8319543268bf8ad7f15e4326963cad7b0bdc20356bb81ee398ab5cd2c908155ade334968cad6b45cc24a56b38c9e1d12b58c05f01e149f693e81a6a75b136c9d656afa34a28541768a22ad5b59c45fe56ab908a5aa61768406a7af0bac9eb56a7a4fe5a8ab52c23923b5438ea0090e32ae55a8e2bb930cad430be4a9044c18b0e1c540b1929f09821542b4fc14725c95a7632a80b9276a50da949c57925255a6e1818a60ad330bfc205534d89ba4d32b4bc6892d1959ce2469672ad2b0584051567dacfa15cab49c3cd1f214d2e38b934aacff0354246967ead230a24074568f879a067ab46c71507ea4a7ab45d4ab086a52c2a67c3cd299d5a260b180970736062ab43c05f049550de2bc9436a1e315e490d4eefa1e23bbc19e9014ad0b034c06a8ae8ad07037450a568185f255aab3fc1ab270259cab3bc3dd2ced59f639e95a70786190e3218494acf70c0c205567985d6045ab3bc3d915dd59d6334929eace7138425a4bff89e612345ff5671879a066ab37c3d52c7d59b61ac8550acd714f498a5669889e141424151ef886e47bab33c2f717d9599617c840aacc7055c8d98becacc313cc08d565f87b229b2b2ec7a30231596e27c82ef0f11596621d84a2acaf0f7c61f56558dd630d2b29d46d26a555f61928f5a8f771e9c08c4581818e059a2b5c4f90172194425245398b02123406a84e12afa069429c856b0f7559460b387150145593e21d86f50a51593621d849eac971d742b9564984d240428d6d1ad10e5591e1ee83d518f51f3e42380510f9d5916b2282ed05f22fa2b22cc5305be3082b21d64318a60bfc5d7564385ca0bb45ec564185e2102ab1fc5790caa58f620292112c771ff42b48932ac670f74b195639a70250fab1bc0c50192059ab1ac3d907aa30ba8d9c2eb236558ce1ec8c54ac6314245ac558589be0374ac2562f81960c3415250e382ce028a76fcffb21c60cf476f562da3d207d2afbc5a52bed55162d984370b7210e4aa2562b89ae1b1c268562981565892ae3d5c718f5589e0b1837aac4b015407843a1829e52ac1d0818f012e00fc529562387ca3e4ab10c0731aad587e1738f60ac3b011c8f0561b97260f8c1a85619815603c2b0bc4570a39585622b8550ac2750ac8e18528ac23055c9b3560f83de07c403191e8ac1b07cc0318376ac1711ec8dd8448ac13194417d80b91c31581e2098f98810302040f48246ac0b06fc0e182a483db071419881ec89530f3c33144a3894615642545603abf6177c2b987410cb94c6e23c931aac031cf41e155ff81a60bbc08b55fd897e) (ReplayFast.packedGroup 6 0x1d748b998470ae5613623191b6aa57161ca95584b82c24612b5ad6b50ae56126c248f069f9b09cc7e658499e6e09bc6df58478c7612f424a58458dbe0c92c21c66d0cf630725f4cbe317d161061dd91aca67f155ca0d4be3a33e2fac99f8be32f4749042364be397c65e8aa19c70d0aa14f56c20943327aa4192c20cfe3201609b47e9583fa20e40440fe904c841308541048fc4b07b08dc8e0583b8d064edac1cc0290b8e118c2209837ae2a182ac18c185306160d61da91acb0670a440e55831807608fc09195f08bff17fcb07582f857a19f23c2c67b01ae1e143a9582d8cd613b439b91f110ca60ae4129277262a14f43a9582987321c341bb510b8aaa0dd21cbc397157943161c19286a1531de47c8440da1524314207840d21654316854910b08324312854c41b08221074854537f8e6e4dfac13c553304b2cfc20358238aee60862aa930d10922014bce581f8aaa0e3c96396a2b03b1c243b79386a65714f425d450b8a164caac0dc06503e560663848771270d605e384876f2f5921ae43587392a4560561c69698a84b1feca12884524ee4dde29a9376b0270fcc8de581182c202140c6526187124982c07d13f202209c4849530187ba5de4980521987024862c06d2432ebd602e8dd9352adb33e0cb6c8f72b0131d8434a58078bee45aac02c49708c210fac01c35703e1140e34f8502b003394478782c91e09140e2568502a1d70cf41a08f1a8bff0d8c2ff425d8c5e0972807c1b107f53cc68078f5d1e623982807d00f05820b4c790500f9cae0af47294ee99dd23ad480783411fe53ba68758ed7067e3ba2875c349067a43aa081c1031b7d1f7e34f86568f3f03843cf87deafff1f5c3f097fd83ca000c12d4f999f223e642078f60a8370e24a0d57fb81ba056c0d5482d8aae20b2bfcc2db08055fde32682ed0f115fd602a9464ac174a5ca5585e3029e063cb059212afe715749fa57f187ba565417592a0afdf053ca1d561b8e0a586abf6d7ed06860cf487457ed9dca0cdc76e57eb83fe084481a57e99d560cf47b857e7a0223bac19e90ecafcb3654231912aafc7114424257e1803a003c06757df8bc6255abeec48f09ad5f6e009801901e95ee635286ab22c95476a8e960eaf6f19b48275423891a137432694230b25564ebda94a1a942045a8a2d7b72f71414612b91c903c5405600e801b00224cb26cbcd97083244826cbd0c520a2081c10281fb228a365cbde901482a30544ac957d99eba5f5e3b08f60afab013c01380ff00f55f4e2e285ed08ca1aa430457d18b92211c21f880b0fa15f3e78682691e795f362759792af97002407a54afad3630c26efd4af1bbd59f639e85872cf952de29b853f08d551eea3d94b702d206da0b9c5570a7e05cc2354cef99de15cabe4c58927c912de4129277096d5f1e1ee87370eae461c98457c5872e4afabe1c1dd05b159ae93b88250cf659ac3a957c1899e134c22b80f0af7f199c00881f2af7b00f40eb405380a60aec0f257bb9fc23ffc1038fc2af733c1c785821d1e293ace7598341200552bebdc94af04ea38eabdcc27b04ee38426efd00b1bbe52babdbd7b70426083c7bd57b79eb2085c7a74c01a3d23002bdac57509ee164abd9c86510da209494d85930b2a156429984b29e033c0488c834320415c3e27e970ea45f0f4c91753a589ee4e94375537987d20f2ca1d819d0973054ca9444b7897212dc29e9378af1f15340d84a3d8eb228f425d55158cf60f6c1759514905f13acb89883d2f1e20babd8c1ab035214fc2a085670ad212ec51e875aaf5f13acbc392ab107a5c2a827c3e103ba413abd6c73d0ec95eae01385c5093a5ea6231843eaa7b02a412b428b8516574a9d9d3b325a54e5e1d1953ca6270f5c5f2cba31fed2f8e5f283fd2f4e2fac331864d272e3e9c27884df17c62f9c98983212af63d6abd3c51726554e5e5f58be50c9a2fb4bd1850d272e2f9abd2c77124914eae384876f27555e8e1fe8be5149e2fac33183250c9a0c0c7ad57a186064b1ca03579f87ba5e761c78404a31718e48c5579b80b208ac0f9533f8d361dc499f8be4ac1b0dcc2d887112c1914ee1ee853aaf332654bcac1630e1a5e52bcbc38108015e561cf95668a7749dc07c853aae1706ac0d485372e155c4e41280f92e254aae3df92ab105614cc25c482f8b2616542ac882eaf2715dc2c9579189d64e069a1883d27011bce38886f2aacb0474ab2487f99ce21fa413c4db104d51be382946ea8e30594a385271adae49c2bb8c3912a7d56561f29594ae3715dcb8d52df87224b7aba2c55d2435595e1ee866b2ef157ce0ad9744ab2b03e4aca9770a703035427596570b2a15742ac853303524e04af9482f8a6e20baacac0d32b295e3e2ae8592905f035441784b6a467035427596570b260f4441e876d01f220943349232af1b0c0ca03886190c22122bc5d17b2ed95e2630c872ea4530f74914578789d64d0a29dc1a9035615a429d578589fa52e2bc1c2f12e1b0e34205565789d6164c9a1883ca9a35344b2b8c6290ef0374b86485789d603542a98857089a1da641e8769104a21daa02c38128095e0692e8594aeff13a4b50577da42210149fac56927ea1ff2bbdc6230e615de607c92770eae1d642b49540a84b0f743fd880310ea49dc94d94250a755dde39b977587024982bb9c39d0e5d554e3019552aee3))) (q (ReplayFast.packedGroup 6 0x621679e826f1e19170e133916f0b861784c42588788320c7ac42c267307a009c02391b503f2088cc4182731f5e3e7cc3a8f2f0bda0144305885310aa202c3c9843f017201eac41cf451e863cfc78f97ab08c617b4c1b5881868e3ceac3fd87330fb1794133947f238961ee1198732b0eb3ebc2318f9eb0e7099c296916f0bce14a2b8acf8b04e63cf29bac26719ca4dd4c3998790bc261d48b78025009600f4c3d826b1e7e351429691d70cc607e434d86232e2a3d0ac3dd37530e661e4c3a803d0096009467282671b92349cc3d8dd323ae198c0fc869b0c465c546e6587ba6ea61ccc3c826719ca1bd42f0916f0a5961e6c3c8dbd04d236e2c3cc27504d63c12c3bc26b1e7961d613395d319c961ce9ba8ce51e6e36fc133826f1e0e17848b78e99005e198c33298731ebe16dc8e2948d00160d041a38f4d1e9e0e7419a58738d36475ca1481f9009600f43118f551a8e3d64b8ac5c908c61104af1d7150b394dd6672826726ea5444be795e30c6a1992be7d7cf1ea161be22e809aabc70654af15375a83e3396133986d30d261bc6728cf11e8a09a47c58f17032a010c753937528523ee41d983411ed93396133827704da3c146728f3d008606549ba942907663ce474b83411e9161be133986d30d23cdc7ad8ce704e23c1c7a8804330de4dd2c38c3471e9d61be0ca8e9900860ecca148f4d06823d7ac36d86d04f209cc79b586d9e8a09ac7ad58699b7e373c1368dbc93df48844f74cb5812251524f7cc7313e227bcc348b1b07124cbc07383d1196a32e4b53c5552d4e101265ac9ef13e231cc99780e707a242ac996986916360e248d497a724264924aab935319761f2c65a959107560eb462794df1832198cb09866f05be193c7e7958b067e406ac34c9f113de52c2baec2fd2eb960361758d46ae2f42ac99456f387ba5de2602c7c311261efc41580d518094ef62e98441277a06e2b71c05f01e95b069b191af01355a7e03984e70229582e9168550ab7702e432a84a2aacb024409847998cf61e62a94c48d2b754cae2b2932aa8ab0e9c0c652a98e124aa2900c2eb080d403eab2819898fb3da427b888d110e1fcc1a94c7983ba3cd263bc1b1002e007407a4c71875e5f22634c70d06f13186384929497f34c5c3a44bbd8e124e1a5b2c2db08412bee2a08f6883530f940d442e585ca100253cc5f30c5126a6a508592934f0f4420343a1871a102217ad6c114f20e846308bf918f261b44248805134e0dfc17a840a934f5b0453c83a118c22fe463c986d109220145b289a703660f4417a8406934f31c4b608a7907422fe45b28c77177a269c4d4854f02be2bec63e807318d2189c90094550e621df41fb852728d131f61d08c61071e352a638d6c114f20e846308bf918f261b4420923916ca01a4638815502be2bec2aa838f02fd31c6b608a79074231845fc8c7930da212496b8b650362034417a811909ee31c25fccb652d8229e41d08c61134e26a45fc83cd2ce255bc0ce80b7008254a491683d107ee403c17a80d1080e20043d38117186313649094bf9b0d25b0453c83a118c22fe41ed8c3097f31cdc5fc9717080e1ff4921943718e12d96b608a79074231845b28c7d18f261b4424880505ea57d46184c7d96ca31c463b8bbd18fa2bec1d3960a98fb0e8463097a518fa0f740ab838f2f3e58fcabb87ff17f214d491c969f2ce15b061d08c612dc62becb798c792b222fe4b608b6502ae5e9463e83dd18e20e3cb1f56c198e20e8463096e315f626a44d3838f2b222fe461882df0af25b0499780e707a20fdc2018c7d301a1ff2b79d6e315f60e8463085552d462124402838f081656445fc82df18615b8e4d489a7296131de4d389a930de29e463b94b115f531dec378a79074231841c996f316ca30c4c3881b507ee31f4b718c772aae31e42aa96a7255d61c6c378a792de62d944d389a901d6038c63b96e318fa1334997922cadc70e846308c3107261cdc1ed94cd2dc6224ab79c3a118c25bcc0ab83a118c20e4cc378a792b222fe4b1f8c70b0df0e8463082fd30de31e4c388afb072601c420587ff247205dc0a381f901fa0e8463082fd15f60e4c295832707521f4c7f090a703920f345fc587187423184bd28c7d071a1cdc20587fd2486567c3a3857918e161be1d08c6105fa61b44248805080e102c1e8839315f646f4b798b64b0db5ed4638586ba52e1c94b055869af4a31f23d4c7a91005618e29b96a287430e8453c83cb2b2231c433196c11f150e861d0923718f90e86c31986716ca0e8457d85552d4620f4aca8c30b0cf26a44d39378895302e46e743a198e2053c1d08bbd24ce06641e784a923b62fe40e486551e2d2e8606280c9261601fc5d0924f30cb05740c4530ba6160632c31d24118f161862628694ac3b1794b0e87d30a550dce0e281c106e55ea62e497a8b0bf1cf41fb83c2affb17bc31882c72ff9366ec2f8fc7041a366ac2fc1c70432366a0f2c1e529b2181ac2ec3dd02ae59fa435c5d50cb91b8643586e0b0b7450484982c7209952d639694b50e5d6166594931f8de215ca0b0c161263d4bf697e930cb0af0cdc87c5733879a0c92a57c1c503860f1a42fd5a301724c5cb9642f5ae6652ba179c85f08da0bcc5e482fb14850bce17982f5150961567a7833b1e99614e05980f4b0a336fc07f8d46b09f15e4add475d8b0e) (q (ReplayFast.packedGroup 6 0x654133804328523ecc7bd83471d4934ee02382730c8e099c165983d30d10b2e13398a280fb1b6c78e40258b9a011c139826d0efe099c03e846308be0b2c012822b845634ec8ed91b5007a349a69dc2330472351a115cf071b72350420c822b312d0b2e16581951b710b2e16581951b7d0b2ec1981951a4d009603e84630b9a011c136877f004a3a4c69d98331d3100963bf8047004a01f42e6845f08c609cc6dc8f1304ce09b4783822b2fb23c72012c07d08c61734023826d0c8e00941659871059660cc1a38d4a85973d7cc198d54845704a40968d4e80fb1734023827304da1dfc03e822b1e0e476c6df422b80fa1734023822b04e6099c16591db236a60cc0e980071a4e16940f98dbb101f08346a242cb84e6099c8ed82cb1b8e103c18f8321101e36ec2f682c51b4a048c693802d1b79203e1658dc7101e36941668dd10bfa1b2ca8681f2901f180421d95030246049c1ae8d270912372c4078dc285970b0c16582c91b763744a6a8da4845701f430085cd0876011c139877f04ce36e474a8f031e66394411582cd30023c642079505063e0d74094812d027a35047898489101f0884a6e422b8c02203c0f985fd0455203e21d800700220164067812d1e26122424b8c40845708ac78c880f092e3c4c0968f430645479620c83291e871b7c78e480f8b9e10fc2f5869d0c0b203c42a86049e73107478e4f338156047cb58831f07da540a74ac77f0bda3a547998d411b7b08346de4f339d2a1dfc02382731b7201f42e6826702523cccc438f0a9e6709cc6dc80390bda099c10594db23624e547284e958efe011c1398db90b9a08ae01a983880fb173402382730efe01f40168035310208ac139826d046a3ce2115c27304da52746a3407d8b9a011c139826d0efe099c7a185ed00fa3c1c6df8f21008608948f2407d9e8617b42e6804704e6099c74a877f008e09b413985cd1e863ccc2f6822b009e07e42e78db91e0608a409e807d0caa10fa03ec8110f2a01f40ba98389e6717ac2f681f90b9e624c1158f331b7239447818f19023e017ca3284c51e261aa4af198049e6717b41338e958466088c7928dbb008650a47998195068e3a52c49c5ed04ce3c1c6df8e571e4206fc02180ab00be0894a148f4f1ebe0d1c19d93c91d323d342d581410045620e0ca8e98b10336e4c1cc1951d255f6620e9844845708ac6a182231a8108ae11582351e05536e2e787d1312a1f5aa4ec2671e0e36fc01e823923cb50a47a781951ebe0d1c74c4f4383f236f279fce571eba3d4c7ab97d930c13ce61338d411a8e349c11980431a9650a40ca8d55068e34ea6dec5cf1b7a214c40584409b7b173c30545cd808e09b43bf864704ce3c34b8a8f51008617340fc8235046e088c6a68f891e4e35141628e590156047c0674d458bda118c01685cf2fa2211c32894da8b9b191c3bf8dbd1e19170e021859d84ce46d2023cf3d0b3a3cec8f28f3f0b861dfc782864704ce0094023823904663514c3685cd312661a2023cf490b9e11748da81d30016011c01e85a90bb63a5c6a28f432f5620248ea8f388b3b1dfc782864704ce16740128f49236a011c1a38e969b7b099ca4e97148b3b3cf40fc91e51e7e173c3bf8f050c8e099c2ce8025307a60cc1118f491e86351478f85ed310660e4c498dbc8b3b1dfc78291e51e7e173c2e1845d03f2191c133986d1e6e61a49e485db1e861aac2ce88531016624cbd5c035088147963bf8f0519cb099c31e45c38efe3c1413385c30c7a3cfa2e1c6470efe3c1467291e52f5608cc79e8d45087600947a498810b8606546de57aba3ca1dfc78282672f5660f47a157ab8efe3c1413396e719ca35143bf8f0504ce216c79f8e97293a36f4bd5880923aa46d400591d703a63d242d498811e730d0479c833506960d5c78f81e780a217b410681e6b103620474b51e58efe3c14323826730da61a402191b50c8e61b4c348f3d032a1dfc7828ce51a8a3a5c2e691c31e7d1736133877f1e0a191cc36986900863cdca148f490b9a47944078855313a6202c51c5db279162760fc822504763c7c7a185ed08c61aac30451e58052099c3bf8f050c8e61b4c34804328523d242e6844108c647947a14ce58efe3c1432382671a1a3d0c2e2989d30da3cdcc3486ab314207e41138f1f0bda181c42891d500a6395408e8ce4b143099cc4fc03d236962763bf8f053137099c0e558998832625e11f831eb123015c0c180988f1f11ec529809a8eff09c413d8dbd0c8e5bf43c7877f31251e3e138878e9b5304b4192478f8f1e36a47a4548f88ba255a6d4c7251e951e3e13886472dfa09ec6de81950692523a3bfc1c7068604f678582711e75009613391d728561794a1493c903f20094025803d0f1e61b4c48983d044608cc6d48f451d4e3e7cc3a8faf2bde3cbc0de80a7085e17b4028807d0f1a47543bf94ef027a0d2c0ec8f6c9b5309cc74b8f3f1e863cec78f84632f5605d402888110f2a01f23c7c1f904ce36a4c348dcf1b92349cc1e82230466173c6e68dbb1b86118c2f6805102ea01f43c78795312b202c41c843f0ca21822b8ad7151b89523ea478e96adfb5bf47c541e58bda0792c49c1951d2d62466a982731a8962369ba826730fe6234139826f1e2e5b1c78e588f8a961caac46d87f26ea099c782827b1e8a5b1c7a5588b8e561c34c44c7070669) (ReplayFast.packedGroup 6 0x5f2a9dfd3bf157e01cc5d453bf80e201d457253b9a5365e4a794d6a30a6a3da26cbc3d1289525466af82051f8910a61f48d97085225440738007288e3ca281ed41504ca16dc19a4f2987964ca40ce4d9783a20d2c0ee83e90d763ca40e883e906961aec1c181dd1b2e3c92819c6ef0669365e6cb87731b2e107c1f081d107d20d2c35d81dd036a03ac3bc8c1f184a40f434a82e92065365e0e883e906961aec63c49718fe622349ce442983a24af4473838b003607040e289710852253c0ee904307d21064a0a442983a225c4928854f038207449c383e9129e25dc21483e11b2d25c62dd81c10b6a1de43b9897112ee0fa44a786912f6d4e960af8cb4a45f0e2491753658cd660aa9a1c2ed17454c86c2083c4a5eb223c41593aca59b19bc5f150518bda4142964c40925674b2441652a1a3662b3a3c0c30307ae1e04950528782ae46ca92dd1a1237602628f2c1fd21593cfe386839d1e7d477e3868623073a1cc28d8d8611f794646388833306ed1e863d083a724690bf617e970ca0eb5b940e84f3f8eee5dea4afc4ed12bd257629a92cc8f0349dc412866b09da51da05dc781017521fe4ae887f1e7d296683a8f6690ff296490984d92aba4c74bd2887f2482309460e919108da0f749a187fb2eee101c17a93b92d0521febd191df24261364aae91a9263a5e94924858b07fa0c0c8d893b9065221fa8d8c30307fa46c48f2495f87ba257a8f2d77717e9477e909955d23524c74bd292490b16307c92091df08d9464690984d92f4a162c5a48c25182e30748de981326f60bd41e880d117d21c14c21956094b35e9498e91a92aba297452b8a5f14b229562bc84df0c9a1cdcbaf866b305621ea4afc66b180a0354bd8495da48211b49248777181e257452a8303232230224aecf3f24921ddc60797a518221cdc90984d9248211b44ae895f173e14346048b41181615e432683dd091a19ac3ab982b111e206c432882b094a1ad4a1f80b705b655ec0689564a3270bac5f44f3f9e7e464c8cf8c0ea3273cfc6048f3f248211b42c5864d23ca496c5a095571816137c5f4866f05da464c35a8865104a49dc98a853d26fa06d41fb8c10a4b7479479f864d0af21a6c331924108da3eec3b88c1124261434605965710f65d7a8f2cf3f0c9a1a6c331924108da2954181957ca3bf0c0c8d8519389be03443c48be89e7f3cfc9209192a3632fa4a6f8325207a3d728c9d1a90d36198c8c98a5708da162c8d882ed17d146c6326869b2af9464e8d492492aba464c23683030d3646463319190a327304c3b8846d0606306439b866b26022d0c5d183d107ae06cc0b58bf297472e8c3ab51918c9a55f279fd241263a11b42c58c17235255749098a5d183a13648c98b491e7e46428c9c46d15ba055c06a97a5184a1cdc1ee985d035614f49b24f3f983a2974236924b17d20c9461283db3086035c1758f3ea3230bd4bd297771849460e3269164a07b12acc21866f1849403e38283e1104d3ece2ab92b28ed70fe43b5482981aa139c2268157105220b27d0c1c1037e0922600d1df18013dde9f38a5709de29527a1d183078d3ce69db80b32c49184638586110e613cce38587070dd24f1c3734ea582b25d3a750c14726413a562ba93a49ba300b4bd4416f802e00840b7956c9b9340f410990269b8708246b34dbd87be5fea431cf0304263cb23fac2111e051f260ac882c8f43057c0d8900f030d1e462aa81592e751dfe94387f50dd51aeea8181b48c0b2b440ad8aa884bf13dc9df4229a3ae5bea0bac49b0f9104f609e84e325e904f660684dd1811038692d941a81535c249d6407d8baa1aec32f40798b92117c3518605087d011e31986c10cc100963bf804704e601f40708f0d1b7204f40ca8e93004a0eac43140258efe038478682670f42011c1398db900fa09b4783813d004a3c440ca8e9319c618bc6de83b317c203f4094811f025a350472898011e26013c0ba8029015208ac12f8f190fba08a43c880789b7b1dfc0708f0d008e09cc6dc807d027a0654749886386723c223d0c77f01c23c34023826d1e723c1a3cfc5d912ad08ae05482cd095a1e7c12f422983f2088419086c51e29038603e8025008e09cc0708ce51b923ddc133804328523e840ca83471d410386012864704ce5c544318f8480fb0094023827304da1dfc133807d1e1a3e147a8823310b501f603e80e11b92464442d40e1a792476c2f3919280fb01f42e28f071b723c4402287a101c23c4c06781950156394411591e503f208a478185ed058a211c3eb883926a6117430540e18f420384c4c8d409a7715441b2962c81c31aa43d084190b8a11940708e511a76370c7818dc71e3236f41924dc78bd6182442891d5058e211a6e1c2291e6534ee0fc820d1e663c0a070c06901a202a4027810701c11e862e280fd0252047c0968d411ca23c4c054804f0d52038669d8f19059a12b48c087a101c134ee6a08e5108ca34ec781822908320c846dec6c91e3934ee2f6820d0c1253648d8407d80fa36e469d8f148f431fe43d04d3b8e4e17360ca852c80fb36f47aa88631b7d0096023827304da1dfc13385cd004a34ec03e8dbd1b7e628c7ac4dbd846660f48ed8dcc80fb3c1c78a8419048201f41904d3b9a7610ec2954d45868e3c6a69dc77f1a76011c1398db9032a173269dc0250b9a011c1398d3b1b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4cb46953080df068c2de956513a202a442b806f302e52cc49744af8e6e50da037c5bd034655944e880a910ae15f443b981700de12bc4d889b51396265c226855302b60f8c38295d5107a03e4419856323f912be0d1956513a216f425789f113be26b42ba855302b624ec2c744af834655944e884af139a26642ba978a895f16f4ab289d1308252e441e917b12f901bec0b95650d3610b45f7855502ae2ffc44b81f9127e610433b867107ba49542ca974b2e9220f441f8841112214ec914881d25fe567406d84b1095e15740c88701130622644c2926f2cd601bc233843d2e6124fe4f895d5127720f407c972f1325225e0ab889713e2277c4a6857500ee0e4c8ba489782ae155421698410cee19c41ee92550b2a5d2cba4883d107e2104448853b2452207497f959d01b6036425884af0aba06443808e8b127e24ec44b966b24de01bc2d1843d08cd3a2e1c9817f00ee260a6adc21d042e356a5f7d81717de2ffe4e5984113012fbec0b8bef121a61044784befb02e55945f789f113be52e441e88252e1a532a5f7d8412abe54b41cf8935071a33aa43bd2372aca2fbc2a98779063a21dc2ba95d5107a2094a6580dd17fe0f2c21583a511e12ffe3bc83cb1aca4e5c1f38935242e25f243bd73b13e1215e43b8bff0aa65ba4b9d885697ff5594c0b8bef93be61044c14877aaca21da054d56513a216f433480a910ef2484b74891e8153559405489cd0aa627442de85b90b66215c3a7869890af27c4384873d130a1dbc43b482fa9725bcc41e40a9aaca27442de85b90b6602a491b8698815319a4ab284350aea52ac2958147105e26c405488f8905f5e4c41e8841104a48e49d6932311f614cc1c792e4834716f499b94bb1d165c240d186690b7a13ac41787090ede4a541e897af124250fc9b097cc905f19a42de84eb105e248449787371d1d068e5ff81a3302e24ba0d1c57709d6605c4f889932cea4e041ef89ad27fe277c2a9885703462fbab3ac4eb13960f649c04bffae1213ac39b967527025e4c9ae984107ba20f441297cb17fe26044be93ff13055f2e275973bb0822612b3ac73709d6248474794b38cf62452747c575091a52ccc158753107a14d42c74e8d90924b5c08a4e8b9d1a162c28f8017003a03cc2de933709d616e42d5865d1d1e1c2439e97091d1659d449589ed0aea48cab3ac4eb1d664e0441783d12ce93ace32689209d1f16ac2dc865d0b16147c00b801d01e616f42758eb30efa4d2474780d512553a362c5851f002e007407985bd266e16e42d992370d1e3a3406a8921125654c667c892e9d1b13aca988e8cacd73e6c2e485c5093d595e2e48f9aa97752ec2c5851f0b7a4cdc27597cb270e1df47d64eb393da1df475989f0a9775f2c2de9337303a15dc2758593107a52ec4da89cb0e6e595aa5dc5bd266e15dc275981d0b2620f4b9d8841247249dc21a8437300231dca5d85552cd626b40ac838904be20b40bf894d13be01a43118484acd713ac2bb8593107a49dc39b966b1fee25f2c00c9f11fee266a946c3d325195f2e00e80172f954cde2de88c50aea1374c0088d5266e48dc46d9867257a227c8ec883d0e6e59ac4585867918a600446a93370b7a137491b88db114622c4c20c0dd0cf60f9495597b0a66f16f426e848d117e61044519793107a03e441288b101ba4cdcb9758418b7a607446d88bf09ba15d42c99839907a49dcadf8ff7117160062de88c509ba162c2dc85ab0d36147c32e8b9c99f315d467c57b78cf65edab84c0d52e115f6617a8a0d2eee271abe5c3e92f7b03d40da57b78cd6263abd5c3d123795ea6ab2898e835303740d452e98c064ba2a5dd4bb11ea243441e92771fed5dee1c79578ae9f19ec1f08e88ae77007400b80f510295c3606e89929ca7394c72ace55058e3982b84c0d712295456a8a898a9c9b407c726826f21395bf61358dd4adf7424c860826d227d1ea63d48408ad3314aca158528a4570fe49155657acd6260275cc3ed30cd3ace2de85b90b661a6c335868f0a3e4562758ceb91d620cec19f8eb2ac5b20f4aea4c7782be31dab12c3431ec514e60ab8538abc71dc43bb8a0ca97752ec2c988fb09b213a49fc8908ab3314449fc55658a2a4fe2937c44d09c64c1c0bf84690b920e4c7cd525d941226b40b5890093fb0e4cb4c49e1871e26ee92e96a28b7b16f4ab289fc933b1cf4491c58327c92406386926e8b7b1cdc21a85290dea16f43a3857913c116f680189010b7a26ec43d888524ee20147fb8923133955ee386956c92475e7cadf8922aacb1cf42c393e4a70f1c249c392a30ede51f29b6d20f270e05ba801c43529553ae67588eb906720cf4801526f8b0655b24a0c5b3002e25024fac23d2f79261eb7e8f0c92830c5c0f948c987c2512a2dec435295600842de88c9066a267492089f5086a0f2c48083850aaa14a429581472b32248c1f4819d077e49bc141936c919348dc4fe870d2aca248cabd843529561c34ab28923248227d421a923713fa15dc480855502ae517441e852b01f2051c8c6839112820e544c393df119156fe3869564aaf70f944c355658b1205acab653078aa64c1aa86cddd1bf609c471654a1a942163aa6ec3cb077d536e64a866f187d536614891d6a93b196cadf47e18ff21f822e3c5c708c65eaaa3bc3d122154fb60ac93eca7cf040469353c7800e) (q (ReplayFast.packedGroup 6 0x19c6618866b0e6e10d429486f52b2226d4236982b10f6568a2c7d24900dd1586920806e804315840378583004254b42de858f0afa27c4486869b086a16e42d585290cba4924392864d071e3df22c7c5832a5a578c907890d141a566479f89df129a0e4c41488db0a2e166a2b0c56100de00842de858f0e6e0f7448081550b0654b40078017267a23c44c787772b323cfc28b89851306027c49a84db00ee36722c7c73707ba01bc010890102aa16f42c780d5267a06ac3e188931ed214f4b3f89848b1f1cdc1ee890102aa163a2b0c3dd00de008448081550b7a257c2b087370b1f4cf4458456180de16f401085832a5a0f7490984d90cd61cdc3ab888b111e490c43496a10ac25f1cac888e88ac315742c7402180de16f40078021003a005c2b0919f2b6a15f44d683dd0cd61cdc3ab888b2486257c45c959112aa50dc4cd458f80de5644909851712ea1d222b0c06f0ac215f44c989230e6a400c93088f08afb267403745618b7a03741ea83fd00de267400b85b303ee007405480fb00de16f42dc869907f65d3c7448e6b1ad20af416381dd1246283473a8e71129a0c3c320406f815201bc2de8561141215f41fa898b124e26940ad80dd246e26fc39e870913ce1234b9787bf10565614502876f2706136426d93f913a915f6037856114121c242dc85b318c24a7c3b786928ac315842dc874f0b6619c4347857d00de02a449385bd003a005c4c580fb01ba163a2b0c06f0e6e15844df80a9124e16f41f3898b2ea22692338c57d00de15844df87370152249c2de867107a20f9c4c589a501ba056c38293410eb519c60378561137e1de42be83cb0e9e02a449385bd0b7200742d980171aca03cc46780d513161a642c7c3e51d1115f603785bd0cf6262a2b0c06f0152249c21a94ab0a5624140d1c14701b3055c1c7979f2aee1ffc29a9700817713b460240a980de02a406c80bb18ee241205dc0bb00de02a406c88cf0b7a068cc0e8a092b7e269438283892a29068e03780d9017602a446785bd140a4e1c50481a32b7e26920b7c90d303a242206cc0bb015201bc06c816f0ac25e9492e8c77121a0e24be487350606102c3fe924313e2158e2bc943c8ac305bcaf1924882df0364adf85bd18ee05bc181982d11fe266c0d1c3890f0105be3a783fd233e5f6206cc5bd3032236c06c919f11a9036652a88c4817702ec920919f0b7a16e42d985ab138e248c39e89cb0d1e19ac4da865d0c9a3eda05dc06f137e0fa4054801d002e5ef2054c06f0b7a16e42d98017015202ec4df92bd07d248dc1f68905141226944c5869903ee19ec1f0904f128a0e8c1c29108817702ec9209819139502eeadf97a70b7a16e42d9874f0d1e02ec4da89ed13360fa43bd866b22960f844c240bbab7e490449191a92426265c39a89b109b251bc4c040a980de16f405480bb01b25e9cadf89232b2246a4909873512ea1364bdb982b10ca05bc17a898f28de276a0b7d5592d020bb45f140d98b7a01bc05480bb0e9e16e42d99221134a262c34c870507ae19ec3a783fd0b7216ac39b882713aa5594502865d0efa460a05dc9e70e9e5e9cadf89ed3002223c434866b24261364b50959112c502a605d938700de16f42dc85b30b56005c504925d2f4e0d2c506868f03ee137c32e89931ad2193417683d30f1241648a382c52f920eec84c406f8b7a16e42d981a300de02a406c816f303a1a6491085b3002e07dcc0e857509ba55944ef8553132616e400e96e90b1e20f441294cb01a20b341698f311e3e0c54132416f81524e1c0b785bd0b7216cc506868f1ad2264c2d98589002e48844d681f7085a24340af93a52ada25341c381dd20821c8482f442d8aaa48bc93f948682df16f4246816f270e28344e592bd07d206d4486899301a21554a649361290d05bec0e89cb07d20c743bc945a81b3068c03780a90b7a13742ba848d085a158c38295d90e0a10b406c84dd0aea15f433586710aaa05642c78887107a1584419844d02dd19c606c86710aa613742ba858f107a2094a6580d126f623c2338c8f1131e35644c1456381b212c6910897c885b0f4406c84dd0aea06d48de88f101a215542c7883d104a12dca65866b02df5ea44c140d989ba15d433d80d92bb60f440da80d101b712dcbb640d989ba15d429a853d0b1e4d8498a40a9815216f427489d12aca27b2054c0a901774e1c4f840a98b7a16e42d9874f017627b4ab289cd01b226d434c89850cf602a206cd4b9107a209493b89850cf60f6caa894cc817716f44c2866b0aee4ecc2c9899b107a205406884b681530fa49108f95130a0f844cd406f834601bc05480bb130a16f44f684e90cde6104a3e89f101ba1c24b46929f13360f4406c40bb834601bc258816f015203f491b87090b7a51f4b46929f07a202ea06cd2ab2ff502ee32684dd0aea12342168593284620f441f884901f2209440e88052b0a127c4c0889912fa00ccb7896e122fa036c06c8191017512c60b785bd09ba15d40549237138e164c41e80f928fa263cb4680dd2dc20bd20b7c5bd09ba02a40b78a0d3082263a0b7c5bd09ba15d4054816f0b2620f44129585132505be67c85bc815324ac49085bd02de24bc054866f122905be67c892a815302a42de89211256161c3848eb309ba10d421b96e92f66247c358860102de024c24240a98b7216cc49585bd1242) (ReplayFast.packedGroup 6 0x359a8e4c64d192d46360f5837aa30710dc0108d6912fa1a2426b517da73e21028bdc5d90bae14a28bad5830e91452e82482191f89451e3268c12a21355047b44b2b97660f8c595505f87a60f5c62b5059840e014a829c24912560742827c4c50d8e6022820c22729f940be369865c80a717b4029501788ba02827f3c2bd2db53f5e1ae8d089f2b118c7ca45038da6148224bc107092e140a7e3c5ef29ce3aceb75867c9c1f42f4708827320c9375eb648e0f04d6420a6d7d6c9215d368e6d1827504f209ac7eb4da398e2378c1348e0498e309b413b8dd693275b54294498f868a615a4c5c66d23e12616364877c9307055ca3a49818b4a169c348497d802e007407849358a7620f23b1c54b0ec6133a264c585099215ca48ac409243a1d5a478cc8509e62a12418c013003203c22cbc45d0b2d2036386870907f5096e31882c7014e53d48e4825a87770eec2b945039d66118440688310a0522c6c3c984885330a6419246b185d65654069965c87ff0ffc01086b113261d7e34498168d631ac44c5802107fe1d7c4c285071306154c28784d9087210dc00e8017291220f449a89810ef222c448a80f122f6135c4be86c30e1a0e6439848b187fe1de4010875f0a1e22c42838983001e005c95e88f10136588249ac6b113160ffc010875f0a0e260c2a984d9130a522441e92770a1e16147fb897d126a263c48a4935804210e421b801d002e0684b7980f1297d1d7e49a83ff1b5e264c358898b0ebe2604010843708721344068858527f2260ca5c883d24ee14ec7fb891512fa263e0b5957a8ebf0ffc6d789930e6e1ac44c58935004210e421b84d10ebe03ac48a831d099e19a49fc8779130652e441e9277256a1d5c4be83d107320f2c211493587fe1ac44c593f9130613bc4c2475f87fe1d7c9fc89828ebf22c4358898b07fe13f43bc8fac8d630ffc258c50b00410ffe25897a507fd12c61ff84b124822602258c99307fe36d400b801d1b9203c435887a324ee5f2439a927509611ac61ff8db5131e3f1c0108437087216e42d98691099e14144c184d91162005c00e8dc901e2034408b8119016e01cc478819d18e246f21ffc98f004210e42dc84370b66262c80b875f13020ffc3488dc91326133c06880eb0a1224544c1853b2dd90ffe3af8981202e16ac2dc898f1316008421c8437126a2454075924d09ae13444c1866909b23f9c2a994b9130a197441f884110862074921923910d21ac435a937b07ee413c0db88f11f26118c0aa83ff02fd24d64c285ab0b72263c4c590170ebe2604817898309f652e44218869108248e441f9243103a20f407c85530042161421c84370c9a19747d3904109ae19a435886b50c061c2449a904f08c6368c048956d26da23c40aa876102fe0ffc7c9504f8c9a4a4a6d1c437004210e426b89811b461d847c983d507fe25f41ce8d84a083008406884c52dc25a344be502f8aee008421c850926ae54dc06888f102ae517441e80f9034a2614816c569173b1934b8d475fa02e16cc2d585b9131e262c0108439086e40b428484cf0d22261427a8fad0ebe1d84a1c8b9ca05b263c4c58983205a2614a4b883f248615d44c9864d2ebd40b62d585b9131e261432e864d0ee63eea80bc98b1162263c28080210b0a15dcbc9883f24864f944c2873528793f9e0108439086e4f744c7864d13093f267e489c713020bbc45f4fc99f8e263c17588d49f8f0bb418188b08883118c2204fc38da2579252bca5d0c9a295a7e0c0ab02421314b714fb187ba50927cac02d2fa131de1778c768eb715e43ad40f38aae03ca12fc57504bd3cfe1f4945a9dc700dc9de4eb38b9e6012745c779272d01f6319807c9d130a64b634e75823a58a2738c48f307539ae11891f49b9355140104db59dc600826d8c2932a5d190e15094a4816b02d43214dafaa6600826b4d5350041359617582e108d9356627692f289830fd42604cf98aaa50723c4c4df0f1131de06b9586986315e4b964c0589f255aa5ffc55523192fbe0ad961a953b035cb2d49d18aaa4b9230bc70b0c2e1cc24cec4f72b25266e3d187a701f2210cb85499986065b14204855d10064a6ca03473f8e4a4a5a379c73f0de5257e8af901f0432368a0f0c003000207848b4494d808a121c2cb45d18ba245a24a2c27704f236e249fc33d0682408249dc93b127e3f9c1039016927f08040fd90ca9277414c81682131f8d24ae49d892b2f76080c1058fe8927724ec6e4820f042e40ba49dcfc31f8208747e4492b83f608048f249238b1215ca480d4931d75226626e8a9c912f522c5108b2309f22c5a43bc0b10369215eae18a2109e62c3a413cdb11b6a0cec6d747eb8ba2534a3c0d0a31fd60cf4767475b89c254a23accfb10eb21a843528fae8eb33d6c34e8f58860b0cf4b1241e3860a1fac0f1468f9e4e3d4415e8f8c8cef13342a792a28ce30fa42dec0eb0369163e1ed937e8afb13a4bd9977e8ac30f9499e40f389ce4ac2054c435086e1204092848480df19ec1ed8758804301bc92080a9004201bc2de919f125615f4497866b12461cd407992132b2213644908911305621eca1b40f3804202a403785bd233e15f4497892b123a228c181982d12410086037802101e615844ce89ca81e71d3c010806f015216f42dc801d0b66005c2b0858f0eee271c347866b0ce203cc45f80d51cc1))) (q (ReplayFast.packedGroup 6 0x1c0c0c881932e6e5d7c5cc92e50c5a013c01485a29e53565441e8f292d46224429b922327bd4de693a838926054c7e3ad9317286d4bce06b84b486e30abc15296d12bf10dbe1b7837118014ba639b926d0f0f24cc445459187ca03743cc455f8b22157c3c351198aae01dc9745075816a15ca831d37907960fa4b6b44c980c215cc2649852a043162498f833490b3010c0eb468789de52e2338cd952022086489c41cb8ce203ac28788590d0e4084003800d283a4fe418a86c10d92199c0f99063283a072c0218132a0c7418c0cb8039130e41d2831c041007604ca810c50f01d619c4adb854d20c615c46f9940f204119c607581b102be03ac338850f1be64bcc88c9021283a06c40b5854f10b21b2436293f924a5507609c8039026d4fe66f9831b28ce04e297ec2731b0942c6858838f07022b02858cbb5070a2b0a766cecd21620d0485052f38d122162937c55525f9446633880eb0a1e216488c813906361b1436481b10a9e05ac0af9252a233216400680150ce203ac2879119026e0c6c36481b10a9e05ac0af926f013d400697990832a1a09bc80051198ce203acadb816b02be44629f2c6f50b99446609481bf03824464a2c83a90c4224ac4a589392eee24da88cc5ad21d3255c0ca852a90b303acbc78858a04303aca3881b09bb700842c293e4931f40846ed8277131d408619b833b29293f7e81090e91ff20d1487e4ddb9bb63f7c13c8ff49d573efc1a48eaaa0434084802833f22313b1672583411c410c266eb8ec480a70aec1848052a7c701442f69444a7bb42441608e6e9c1f383c8604df3887237ca9dec26b21194936231924c9c1f383c84953a5a1265924860508f886e10e42678020982710dc21c80210a1e133c9af93cf09a1302e2fe90528c6304f460d8c1309de302a115c631045537ce21b9063004134ce1f28b249a5334a410382051a6534a6694821f1be538ee6968ded041a385a707c26b1c7d37f67078dfd211e09ac71d508fa11e37f613c826d1bf93abe9d28eaea12b5be47b04fcd9fba3f347f750638a1e13427e8cfd120c542168508ff104ee439283bc0251ef9418e8318fe0a0cf42548334dd9804a41cc6ec8f5aa0e700947a24dd984d23c5a6dfcdbf128a3c5c13a8dce9b7f3c1cb778dbe9b47368c6ec5061807a3434a1487329d8f09ac7658ed106763b32761c27920c13b067608ec3210a0d048394ec19d823b1c19c90769d830d1c19d8ec09d8b3b1475f82791b5541be8378e0904f2426a7f5c26d1c95375e6eb826b04e63b3a6ebcdad04da36ca6d7cdd71b5d3f36134826d203d384e13482751c1537de7098fee9bb33fac6ec827b1f9937666ec82711bed419e8338fe49fa354ec7e8826d20014e96756826d1d6d4796bf691e51d754e8604b862704a141c683893a11d9a0cf485053a186860cdc76550719fc2531c7574e13a0e209bc70e4de19bc2384a833d0c304e2419a6f4cde91fde09ac7ee4f0184f24002772cf011dca0d141a38eba9dcb3b941a49004a12b4e84809826921294e861369452a64b17949e451f784e23b3a831d53920c53ab67628ebf04ee3ab28f1c26b04da36dca0f8efe9bc3390413b8de0a2db3ebc7cf845f1f4d42b60f084209ecb14049f1917897f3140435c41e183c22fe41f3840f06163d940ce967105261bb494550518cda42b27b2cf731eca0cdc19d83391f1e3c34b6a8e9e9fff16c48f145d3ab2a19b443286b485930efc8fb83c283c33ffc20e91b1264a0c2c5fc8fff083a4e849d293b30dda0d2c2938f8304ce3cf47868f850ba606e43e287d922da3e343918f8903c23c9ca6a8e59059254f20f0c2c303c241429d9cf731e1a0d0c74f53a586161074b0e93a1a5160a4c0ce539f975e2cd41f28bdaa64b3ffc20e83bf23630a0c0ce4fff97f20f3c2124ea18e7a4c923b3c7090ecd2fe692083a517f23ffc185923707322caa5fcc41308320dfc188831306160b6c8d88abf147e2ec45d78bf922f22104424923925ae155492881b502aa03440bd8ea1022d46c67ff8413083e0c44189830b274206d491086bb273e0f845ee8bdb149a140479a8fad05a246c29cfc2f514822eec5df85010cda46c47d653978cda4b4c856d2cf23e13ffe20f9606965753e45958ba49fd33ffc10a821b1fd13ffe85682111ffd4e3e06b8798a70f1124297538389f2193439d5381a65e039a9bfc5772e854db60af8186a6bb20f4bda52dba2ee055c96d53418e7a0f1a7f5cda31fd641b41378e18a67b101c3fd8803266f49dc94d8f28a6471a7c3538f5aa0430cdc19d9020a62b61b4c344fd5a62a4c8c7ea82731bc14c8e13d82711bfd4c56720901304de4252979d50d04e609ec7e852b1ab4e09927f6d2b125e6429419b8feca5e70d1419d8fdea56342c47f0833f21410b961c682e4a55718ec49852958a524bbc29652898aae4bfc91c938f08d149ee1fb93c48caf1a7432b443f8b9e00cc21f483b8d3a20ea69bcd371a9e396c0828f569a6f49ec08481111a6d49ee6a381071cad49be1d4927aa4bb49741ed83dd16a1497662483d916f902f63cb80bca2d3172c10c9168a49b083416387cf804e1f3a914c0251b9e3d141378f16a42f1cdc9ae51fd86be15425fccbb10a0228fa14fc5e1053e45ba39dc5670ad22fe425247398e721cec944946aa3eb5e544d051e5a00a0ce47fc514ba296) (q (ReplayFast.packedGroup 6 0x4bbc0cf54d1a9a22d6c5a783e116e55ede22e851aaf671cdc5d154c9871e5322a30c1572c7d50d604a94350c4a5182bd7c5792f5300a490d92632f3d5e3e20296f30ff5590eb218bc7192e0ba461d51cba3aa472a067c267019d5e26bf29138aeff286457f8075158528fe5328077147d4ace9598404aedb15e4baf576b8c9a2daa5bacb75146601cc55951c9a392322a0f2c5c503c95d9eb868c210c9a3052baec64f0caa32ea905c5a9241547de7a48f5f04d6374a757c0251f6d3ab67578ead04d247daba8c0251d4d5d3e26f982aae7700947c5573184ea3c32abdcf8b2af63c32b96c26706495c363278655196d5c2e1338dbf2b3b5b44ace5709840a3f2a780c2751e0146fe13391bea47748ec9ce570587c24e729edc3e5035219ec9ed57038c9e195458c4de39bc60cfc71057019b72374c914833f07623702b7cc64f0caa3232b77cb0114aa2c0a8dfcddf285e5b448df55f385de0b9c5ec5419a8323dca969c023233257423fbc70525a61fdc86253c387c657ca8bdc87b24ee4aec5314d59a52a45ec39740bb817619ac9e18d590a8220ac447937c97832f04521807714f92f06039807117815bb6b76866d0cd630e2b76d70519255a6e8cc969aadd322343f98870a3bf1de48ef56e3883e3e429f9c3c927e5157e27285570e0a19ac226855ea6df141c9b79326aac319ec27080d72ac1108e18987790845136e06b84daaa930c4caa456db882a105c853518d96760bb45a447178e2e4632b64c167264d54360e7950cad8f073c15756c597220be45a556b9804203ac6f98dc8ad570b7c17b8a3ea797099c134826b1e1a4f2c6e256a985be0bdc53456a185ee0be45525537aa6e2a941758c56a7eb4fd420354898cda5222b4dd40d07855a66294929523861764125568189be5fda747c4dd1d1d1b863b786e0aceb17bcc1746578b8a195a24bc02d092d31c613c8c7088831724220540b8d46502ab35c20d2fa5534e39e94d2a2d300ac8b4443f893a10fab33c045263539c62838e70a6b315b49ac565d8d0a1a0434480210b81217e2bc885eaa6354c4bb34dc7841a371a370d08f0dc14aa63b792a8abfb0f34c1a54ff8b0a57f2a05c2cd29fd366e0348d9a907717ac41d53e7a816614408293e6a98f0c0ca63565ba3de121a970d2e116954dbe2a5871126dd3f1e25682d31f8d18f631e96988d070e3c0bb448f8d06098c247564f8b0a1c5cb8153618cf64d82b24c3ad24514ee69dc880289b7123426d546b886e10e4a3542e587a60b92b20d64f2ae10b961728ff6aa6f0c0ca9b52d188e202727a1d1991e8617027cbc09525a13d9e7cb8f0f067e3d9ab14c38f13a158961ed8b56ac3b3d347af833f1e0d586e1ed96a8ac0f0f6c515499987aa2662afcc4f72f1514ee386853b0f624a52af1c0210a1e423aaedc553261914ee37e978885830b0429d534782ae0e3c90844db89b64d1aa9dd77705e954961ec96aaa6f30f5c9bc4599afb61662a91c6272afe33023dbc5890f6d0e4e1ed953a82ff01c41c9817ea8831a24a915281a5025ed23dbc70d0f6d4d8626e9361288152d6386839d2969072ea9281caabb31cdc965d25f080a150429a92caa5eb19ec97a94ccabab0e4cb2055c3ada247429b0d3610b25570617a8c5303ba2f62adac4d10041529632694a4ab3b18d432f52f389d64bcaaccc3d905be60921bbc3ad07620ddaac9c70b0e0e5272ac3c3db07ae2982abdc27b1b8955b61ed9200aad70b7c534555f93220ffc0115559aa6629eaaa8d55105d6599aaa8ca5f05be29b2aa5c54f0e5555161c992aeaa83188c1ce8250aa7b1884912532b873a4822037c3db0cf601bc99594ccaa5f54bc50b8ae12a770bac99e47b78f6e2052160c2c12de54876969921d296554e691681b0967f0e2459f49a78ffa269a8f4c55123d2606aa9bc2ed14d954d693b937caa670f4c53642e5a43a0b92a98c1c1037e091aa97c3db07ae2b82a94c0f924ee4422a8ac2ed30494d0e33683db0e6e4d0a3ddc7bb100154362d2861d2b410e1e2728386a9f30e24b5c941aa60b0c3c98252a5a9f24a8a739ce73254a4192a7cc3f70a9e06daa69c3f7078d532e1538859055501e62f58078a9930e0457c51838872460a922d2452d4516de2d885b6a98f0bac5ab521987aa4862349c2ed2d3505ce7d984ff02e516de2db8692a97f0f4c62954bb8bf61542a59c2ed29530f4c20346b785da13d435b54a589ea1ad28bac2ed0c9a45d2a4bc64d0d654c1632d861d0dd14b560ab9576a2334b5408a48198ffe150498247b789921542322d11900ee1edc40c448f891e1912a4ac64d25d1524eaba91f08ba70bbc2e9469988a21a62a44d5750d694fee1c893fa85ab13d4bc942bf857e0b5435a547dab82486aa3ac6a321753a867c18f91082e3d421f7c77307de3a829a8c5012ed54ade1cf92b6a3ff1d847c6473987f21ce48ff440d85b61032942d2792f251fc637592852e490e1e06e935086a70f4c0ee83872eba1fec40187f125360d4c98645db8bb617943975471a95251be66493a4a8d7135c010545b874a552aa29c7090ed951160a38fb2967f0f5c2aa8405167e4982a1fc3e50cda5de259fc55b167d50a61c7840aa84b49fc8bc542387a23182a0ec0f927f320f4b51402982ae0f7439b979f0dee1be41c787fb0ffa1ffc92f921101f25bcc92192390a6a) (ReplayFast.packedGroup 6 0x2b744b797af182d251e91092130a1a46a439b8969071e259417882df13d23df4392839d1f722cdc5ea8949128e15e401449e98caa31324b4cab907ba61b24b2c737071e102c3fe9243286e2e0c48ac9e913d61e2e1ee878a91570f343bb88ab11a32344910858b2eee4d0c5f48a6111a2193c18183fd0cc655f2468d2212a7522ae3bb891510fa2344453c3cd0e6e25944538a0f14520be44b48a3514aa28ca453c3dd156a284c45588a70f152ad61ee87372de21fec3fe80f924ee490cc43910892cb0f344b283dd16ea2ad457bcb4514aa2d0a55ac73716fe2ad433584ed0e9a2194433882524ee490c3a98af72e852dfe1818737071e102c3fe8801248621a4a1b8b7f0e9b19ac276874c96eb0f344b283dd06064d0c39b8b7515520e3c20587fd24862d0c5d1c64d2ed92dd61818aab12d30e3c20587fd0ffe490c91c96b3286e1bd4296814702ee55745ba496586061cdc2038ba30ff61ff43ff866b01f249dc92192391ed2150429a8c0912ca2ad45a2918f2d65259639b91090aba5d0c56c896912ca5ea2604c303080e1fec93b8f690a6a15043ff92390ffa490c39b8c09258a2aa48c7957116854b16b5994371566463e37a838f02f6303e0a3852c98130c0c20387fb24ee3da429e85350a821ffc97f87fd248603e439b8ba30cd206ac88480d10aba463cba1975f0c9a1a7c34e8c09258a2b5a468c3cd0eee1cdc98f88d126020f7455c8b49071e0bdc607840aa6031cdc5cc8b492d7a303e3fe9243286e2e0a5cccb9905ee25cc56e896f0f152e6639b9301080e19a43fd87fd0ffe03e493b924324723da488485410a6a15740d5975f0e8e03448c7958f181e2e6456e558fa86e5c0c604838f1059234651c83dd11a14c7e98f83dd2c494c7e39b88d12b1e2e245a4931f1705563e5b087fb2f3e5af456e4b6181f249dc7b491090a8215740d580d513f227dcbd48b1e91a3288c46988d10f1628e257bc53d2de924566018777079a54ecbbb891515ee55743318b6107ba2ab45ae8b5f2ab647f25b0c3032eee1cdc203987131092bdebbb8a51142e22dc4598a2d05f25ea41ee855d2e55245639b9777122a0c0c57b83dd16c22ab459e866b09da0e3cb32958f0e992bdebbb8737080e2e8c3fd87fd0cd603e49218b6115ee2fd498498878aba5d0a48aca75142e28b4528866b071e0f7417c8914b10b2bd4632838f24be15049645881956a295455958718c9a1ff4921976c98074a5c0a78c02b0db2c4458c8b1f25ea2bb23c5d7a90aba4d1a08dc78b023547f60398d5286c30d848fe5869864a368a9acc73d12470fdc33b892326b206d29b7c44326dd5d1643d9744b0cf50dc16f9582b0af03e40689736a70b351c7aa84631eb115fe2bf8705270a3fdac29d43724c65af2c0dc1952ca535be2bc92589a5f35bc69752fd832a48a26b7d2fd1add406eaca87fb2ad93f660128d529bcb3794138826f1c91381e84c8e0704f63f626f2d01b04e63792000c49b00013fce27a8a7e948b13dc52243659fe6606a1b1c36306c9614644c8aa0888300b422054bd8196198a2a5c54b2979613627084f719215fd61a19100823b0474bfa58499f0a3b8c7865841a83e04eac0dd12d1b1a118c89157fb82ca06c2adac437087256d29fbc01127ed2e5e0568b96afa70ac442353d1afa635d4708810d21711d8e267876308aa4f42bdfc05b09ad58c6c428dc492a35fec4a890289ce713dc5e14cf799ee542215ac2b51ce533de67b80653035502e2fe97be995732f4b188caa8fc31f84a05583b84ce0992c1ac0731a994f769ee8f50a8af1faca2b966ab05f117429051cf80ae461282cc2bb239e4162c15c03d2b95079602881e4aff72544bfd8fe2afb30144bec54139a9a37140868f86a48f074c8da85a728251a6624392470d31606e0319432b00b411c84582c72261481eb059206a2670d148994dc38642032c19342098412370c81c4209b00a07fc1048ffab00b357c0fe8d80a77f179c02591e1061e4712848d00d04e2424254bc007152d28fe9df8a3f1429545e1668ba89fe73fcc89284651b153fce22f84611b1d3b5e27984f7179d36466af8d9104e235c275aced71fe60ce475a4ed7866e0d0c76b514ba2966014100820d1abd45a62e582192a2e45a2c02d0091b1e07fc8245801a25e401c13d8e36af8f029407f97c6aff707fc6ba57d3aff65f4ab05c5892c155ff691681b6aff704440858e36a7bb4f7472c57f7964e01c455257ed82ce0de2bf2c70d07515f66013807aafa734c4be8c10f1a9d2e660ab807317315f3604e984b01415f2e3168fc68f071e0c75957c982223e1ab75c7d92ff94f760828d4c856b4f7415b82b51d0134ee02c8039025634ea4a8c951042207ec6b354f58956538e22e851c9d670af4a7145eb8bd617bc824485d88ba1122078c0fd01e11e6e2f78eb329e9195e31f80c0818711946e340c185064faa03ec26700f900062e2865701862174000879b0181014e35780528d7f1afc8f3436586ca154269dd891013a11d469d4a978b4a07ca44cc899152d574e15885ed0c1220e4bff4fe79fce5bacb3a54e9819609928dcc69d29d146de0868499236d1f7e13395d28187030c8dc87deaf8f171424e984caf7b099c3314c099812193c65049578bbe255abddc1f9300d53ee05294fa869f0d3c90156cdad9a2da22ecc5d90f3e)))) (q (q (ReplayFast.packedGroup 6 0x2c22807c4f909fe31fa151c3cd054537961c28c5a85470a8c1bf900f269e49040528de514320e149108a6e9bcb0294920846d05460dfc807934f0eee37946468b07017211b41bf96f90cc657bc0ca8dcea01f0f34052924108da1ddcb7c8663201e2a146468b710ee2326c39b976d10f6220c93b882124da1d6c17a8c9310fa557458391fd1909403e3b8900ea13362346e7500fa48202946f28a2f1c932a1c53f917b174537969208777014a198c194c46d2df20ca25eacbd51611300e1c28c5c97ab0e146314591889a164457642a38ee20a8a194c32528c50a8e05292410eee0ca41518bd52aae324c8d48c851936488417a8c3d0e6e403c6464bd58546029492087770652270c4e38583079a2f540ca946917db0ebc5fe42a38eee0ca405292411bca0a8c0ca83cd08da300c2968b070e4a2fb26f2c0a524821ddc1948c9b16e21cdc5ea91a92426321426c850d192611346f1c59118792f5692087772e6649043bb80a5079a11b42c185cd8c7a5c2a194d241014a1ddc5ea83290e52484c2e68db51bc604b43e581c1037e520490e4de386521734aab87772482484c5ea80a50b06378c0938e8903624dec0b583a904660c342368cc10d2a57f46f24de3aaae160c6608695079a11b4331864f21b239244b9826b213117365ea87250b9a378a703d22d0365378e3bb9241079a0c946f14de59bca381a6f1cbd50652490405283cd0eee1ca433183cd08da06646f183ad1b4645bc931c9810eb1378e9098de3036948764258938a31f43ac7b783491e11444e192906686532f5439285cd079a0ca2660d6ed29b527a63e188932ea50ca63bb924117aa0294660839d0cc60664b73921308da160c88983290a1a27a2889d6e708da160cafe8da299831ddc33180a524823304909846d0c9e18f4a689113145e2a1c537873725d215749e151138b0614341fd89731fa933061e68cc0a0bf351c7ac82191e0d378ec3087589983029492087770cc611b417d80fd12df0c944b74c6d8af24ba2604c5db27912fb6b7c95ee97ab49040528777079a11b433196f91ef92e2e9af81b48c37186cb644b7f974619acba7887a953f5b4c90f972e946b193c17c96f124fa25262ae963a8f93055c3dac2ed0f0315e41ec91750ad249f2254c64d248659045ba40bda5d6102c0a387fd017a14aa0fbc195262902f621d8b74814b029405e89490952555c01087710eee484c4f7864d079a198c3c081950d2a488426c8583029e25cc0fb838f07022bf20fbc63d265e1dc44f7864d2aae008485591a907fa1ed439283a90a524a5421d85a50b5a2dd40fb80e70ffa5a641e897f88f6b400488992cd183d1e060cc812d0f9607140df899105da1e02254cc03079a1ddc4a48771017a02943319221242613642c1863d09521174aae938d10fe25cc17c864f0f6a15e43e4957111062204442882110d2201435c8601146a2a7c5bf92ec946b008442f95bb0eb6122c21d89fb0ae65f8c8cc47c990fe0ff437a852d032a61a23dacb1b071e25949f2922889534884c0d8199028e28d45c595711106220444287b5104221a440287c90c9a0be435c84a9144a29ec548855716fe05f423184a2971706640a38a350c9a052c31e86f50a524a5421d85a9066a378c5ba87fd0f5e2dfc3e4cadf14be21fc5fd838f0f912dfe17c80b9144a0e3caac840296eb20749219292946b2c6c54c8c7319460c0c2ab94f89293300c4a44969983e0374b404949929246a4909850d12d2606c0528771079a2b7c3bb86630b0627ae31e89e9a45225ce1da907492d302f4052838f0eee1dc4909850d09b246a41e6866312d22d2c5c28b7d1716193c2bc848d2cca3df46a987fd0e522074b26987492d30f343b8921309b246a4c0d896892df193c7ad4969871e055c8d48199028e25a443f855725d60bb45f64969871e055c17c864f2cca259497587fd0dea155c40e924319465dbc9494965acca498cb5949498ee202f40528777079a198c3ce8adf1832297c43f864d23f91e761e6866307fa0be432789491576289458d80b90af24e0c6e79219032a2bf4753879d06860d1c78b93251f7125261e683fd071e3d6c7be832904661c9478b8fb9128f0cfc1a48f6d1d4e0ec497e479d9eb61e747be40bd980602f2455c15b07aa0e048d9963f079a2f8a05ec0bd014a1ddc3b880df879a309205ec0a50eee037c05e92212aae0bd41c093592eba32ec9098c571982417c2bc84d905be1234201958b0ffa1bd440e976f093d02f63bb894701be46a413380a50eee198c05e86550ee22c9c657838f1efa354c1ce807717b9037e05287771156099c1fe866326b25d7406f8aa491571ddc455894785ea02941c08771164e32ec5c881592cdd22ae3bb80a504ce02f432a86631aa619543bb877111562c9cbfb81952bde0e745ee48ab84ce0ff43b88aa5164e0bdc05c838f1c3238b43cec39d0651037e17b957c817b1dc465d40a5980622ac90984d90a1a0f3405280bd01be2f8c90e8bf314aa2fd206fc73705f24c4c06f8a55286e30b443d92770b1d037e17c8c6d185619ac2c792cf2a4102f605287772a7502963bb83cd1156198c90989472442162c9a18be92686143407e82f90c9e2ad46a98f5b3102049c096838f1cbe373c205804f014a009c3fe80df24861e745d180bc928f22ac9108777079a198c4a38b4912e6) (q (ReplayFast.packedGroup 6 0x4e743368b4ca5d70bd49f48aa4a59b5b54c15818e9c27384c88352c5868a3a4a819d49d091e40ca94ac30125294aae1f996d68b6716cc2dc8691211d036e06b80daa52b0bbc5d34ff38a023fca949c729109511de38f8476a48b52447b850cf8d3a433a90fc3e115c540ce0e785c09ecb01c41808f648b33166481940db89d619ec06d51bba3d20dea8dcc62707512e668dc84f5173146e658c84e9162946de39297e68397143cadb854d02ca072a81ed03d05910b7616e97c28a7313dc29c517b850a40fa8bad6e31ea145be33494a4971719dc5c5985ea193137c9b24cc18d363302061c6a30185416610390589a7708bc69d4fe5863650d27eec461236d1e3e01f878e9f6302247c54f43ab6a4d12799c0891ee539261d393a09c77009ca7d4e1d8b8a46e2247c741091d384e20896da9c170bc4b55456d8ada611a6fbc08903350c660e8831908d91ede0b587b69bd315e48ba4d598e1652ea322c5570c89263e16d898e8e371c6c7994c058aea4d82601c20d27c5151e2a392aa980302247a844c98a8a13225f1cd291c751f3e10687ce9733137458f4b6185de2fe2214c601296d0c461888317085127be94488408f770f743dd49eb8aaa53e23cec3dd0f3925ce1f0923a90e321c4567496f84f22d82468c85f2ebd22ae20e8f98914f37dc7098de890bf21ec99b88829033382c13d8fdc8f77101c3cec7fb1f6203e493b855d0ab6550a3bbc3d92f191d2e1ec95148e7703dc72d45cd838a070ca69456b8aee491229cc5750172528228bd7b5232e5ed427b883f103a5a72254c4fd09ee31fa1b7c6550af21d2a194c21d04063cb2151c0251f75024604886ea8237387408d90dc824b4c5c252411b893a432206fc2011ad502260449248814b0e3c1ee978e813f01ccb304091a43e5e5a044c583014a1dec044809f01be046c90980910a2e04bc095850d079a11b4331989f2525046e3b889eb242614348b740df8ee261ac04f80890ef602945808b0913d62e8c4418881104221a4b77857923760f343bd809f01122c0450c80a508da15ac08d8c04817b471c17a409f813e02942c18777242604bc095850d2b8602243bd83cd252a11b204fc771017a02243bd809f1c921dec044809f0eee160c1e695c30651027e3bb877b242613640448c8d0af2326c39b80bd150a05c40528583079a570c23696f901721cec6e78539013e4d6a05ec77702e202243bd80a5017a2a1453f8a2f24da55745408a550ee22a1a05ec77101121dec05e80df16e62dacbb5976d110221a4441882114aa2db427c80a5237605c41e6846d05f6613ca90811baaba122c334809b27125efa06fc77b0eee02940b880890b0649b4909955d2b8611ec23a852b0a52065439287190aa205ac06f80890ef6160c1e6897308da18f480040df82e22f546f28a55180502f63bd877702e202240528b71191a49b4909955d09b211ec6498529091a1bd442f917a813f55746494089814a02f48d48089079a1ddc2c180bd024a027c3b89213014a1434ae1812b025e4a5456f409f879a1ddc2c180bd014a04948d480df02361dc4909812f02561434c0595c31b6a05c4151809f252a055c5fd8c1907120f54b5f42a38cc62e14b62931082371dc405280bd05460f4406f8125242613644f784a90ffa5e7206fc0bd0eee049405285830ee2484c097812b01be099c2e640bd8ee21ddc1e6866302361dec09280a5017a0dbc52f96a112dd0dbe331921309b201a4181896f17c62d2c1ec80d311a102f63bb83cd0cc6046c05e8125154a30945c88cbb2eba02e44558dcf05ea0dae0ca91c682371dec3bb83cd017a484c26c8125014a01a48de937b07a20eb4a9b984501a21eec9ba8a5e817b029403481250eee0dac1e6921309b2046c3ce8adf14be21fc5a58c19071e0c0c2ab8157149602f208dcb27154a046c612436b824a1ddc052926d08ba0f3443f86632d425d741e6877b2af904960528125114e46a4044c08914a504964538777024a029403483cd242614341b58fe510322e621b5c0a5114e1ddc909812b0a1a04bc1e686632529027e052803b079a160c386863d24fa027c1ce8d590e461bec37e8fa104920dbc0f58c0106d63d0a94ac5830c7a4a4e4b98da282fb193c0be4fe595ae2b6452a8adc97332bdc5a4417d8caa2e0a092c3cd114e02945cc97a70cc6484c0958199054604940d8816b028e04bc1e8955700d2162c1d6863d1b4621fc5f4873730861d5c446889324722014203958d05da155c0be82f49733484c092937a96c309ec7f248a7914e2d84aae895a96c3229c90980a50eee147423d94aa956b058c1cd818891a30c0c3ddc7bb080d229e0528069079a23443bb8737156a2e641e688a716912ad63bb83cd014a01a49498b6110322ad4511481987ba1cdc40c52938eee2344949877711a20294034921309b2046c4538a3897330f7440c88a715b920661c7881896c30f7439b96bd0ff649dc3aa8541146a2e645b05293914e2ae208dc38f05ee55e43ff880124721e9c08d817691a30f34052926d263a234293ec05700b6468a936d26d002e5b02936d6c127ee001c00a80552a7148767fb82df260547f639a83c690334be440c49eb8eee2c1a40cc4051032497a151c1b5024a484a052c2a323520294920877724261434c0d83cd0b0611b433189eaa2f70f34236516fadde) (ReplayFast.packedGroup 6 0x330c65c864d070a315465c8cc309f2056412f86eb05de1ef43df923910561e9c416958527b232b465f8071271a16145ed91d1061642ba0d6c3cf04be06b4aa481e103de4af45918a21162e2bacaf39396835b0f3c12f954903de078491b90e705d206b40efc73716aa2e345c092ed05de41420d6c1ad189631b462941ada1ce099c0d697ef164506b6069815b273a224491181ad0326157444788690fd2222c177866d05ae47c416c81bd13ca077c12e42e9946e2a846368a9483df078491b8b25079e499a0f0c3cf04be0e2c2aa81e103de365c21141ef83c20e2c0f783cf0e0a442c1e885552d46210491c87910c2907be0f0838b05d21cdc38285550aee0f3c12f861107d2512421091b1059107861c581590aee0ba491b825f03c20c4c3bc92cd147624b44978385284e2df49f08621271a564c2a341e1a46e0ba41c581ef0aaa0f3cb51884124721e4412f81e10c2a0fa434b8b91070a57720f7c3cf04be28ec5528a6d07d24944a2483851532108430a81690592193418581dd03de45ea1c5c2e9079e097c1c595490e0a0f3c12f97ef2876225c0ce80b70c2e1dfc1f484210506205a3bfcab915662aac9c482ef0c9a55d44c54617afde283c44f90628c231f7451c942114650e2e174923707150f261e7825f2a910e2ebf78abb121a418a174c38b05d248dc1e7825f07920c4c3bc842307a21554b519749107a03e4b9b838526aa041485943c98aaa5d1cb51883d107e03e440e86eb189e315c27b83850c9a5cfcb8d8147276a02dcb47438b87160ba42aa9237079e097c1e483130ef2108c1e8944b11b6235c526950d2412188c30b86fb293a1cc42a3c5470dc50f262bb855503425d1c97596a307be2a6432692552e350e2e174838b246e0f3c9ae42e987920ba491b83cf2fde15dc0ad825f1d2a14d43bf83130ef2108c30883d12f221fdc3118fa10e62568438388570e6e5e2c9b384f715cd215e486903316411fde55f8acd18fa2b1a3bfc8972f164ccc57743c9879e097c1c18f7285d348dc17485772fde289450d8a1d0e0a1cdc1f1855310ae221a174c3cf05d20f248ba461584be42b21e4d2370ef215dcbf78a25143a525451142e9a46e097c0fc82e90c2a07c40d083c907061dfa1e4c1f9079e097c82f983e85d348dc3bc82e9144a28543fb83c885d307e412f981103de15dc12f82e914da29aca4a8a6685d30ba4552838327410ba60ee82e90706409c20b902aa2eb097c0f0842a9fdf0e14a3c817a94571aa485d484d886e10d424047dd9fde28ac1f0917487bf29ec51d83df14d9192eb6393428c9357a417a4525adae073c0e692d284bb1c1439b92e90c92192c12e87dd109a0cbc37b8524a59b097c1f492f88e17097c9f946158e161852888d019222208546cf5185a59e4df2873d0e707c20f8c5aa50e7ab8e2e3a82fd2cd14f31ccc39689f526d511de23b8a78a07705549ef502b83ba0f7c81d4fef87c645d27b2c64d0e0a52226b5c20b1e4106362a6818c9a675f7c0cb4c79a2f2521c519498389ee4bf23d2d50518f11aee0688f64884f417c9b08d41043e3c5220acd33156d0fae20a83eb2fd65c2212fd24104bd10561f58d6303f635aa1f5cd7d2fd63fba1e4c2f5144629ac4b88aa484bf1aecac8825f07460f241bf842707d60f9c20a84132876067405b83a52056260c1bf902b0f4a2d548738b8e8f4b0dfc81581470f4a46145348c2f26e24fea8c2c37f2056439e4b8961f14ed1e9662a8aa300e20b9c06981130f4a4fea815cacb15d62adc59293a115f1109e1cc842693072cd45d78bbb1492260c5ed4f3f83e207bc2d891ec884f3cfc0b8825f07460f24a1d819d019a48dc40b82830512109c3bc87210e5240ac5d78a49273e57cc7a9502ba706212c5d69891230a026279fc39904be0e8c1e4943b033a205c1418289074a2b2c5108aeb156e2be417383df03ba4e0c815425f84be1aee1f483a307da1aec0da944907920b248738f3f03c20a04a1d98312dc9439e3929063086a14a212fc39904bd3a960a3973e969b439ca524aa7ab2e274212fd237154e097cac883a307920dfc9898a2d169a3a9459653138aaa5a8c41e8577263e4c4c5208ba52b2a2efa989c5552d4620f407c807100ee298453d8a7107ca50fcbac97792e6e0bd453a86692625097eac88aa7246e0e8c1bf85550792097c59596a3289620f45d98a4d2b922ce212fd35d04bd26ee0a389ba84bf4f8c4b8825ea6bb15dcba3931f00e229b41ef9418954f0e9491b8aa715c22ab457e8af52b22285c63ed59526b92a9e1d2923707460dfcac8857718fa2a9c5088ac72bf22b3263ec5770efe2aac55d8a0f27122acc0ee87370e0a31f23bfc5771d2a14d49e1877f15de57e457353c3a786289274ad3e916362bbc74a8a2484bf28ac12f8b52a7c72e1412f8a3aa78728549d08a0ea2eb29841f28a2c9d4b0b9c8ba49719d4a0f844b853a182b65ba495a5389abae2ab29c1cd092a394d961038d42a6c3417c10982111aa1260e382898298db193463642bf8ad2495415f81a4a6b725f46e4471782ce1c5cb4d5345866658329a1d6d705560abc1308263039a17040b38716a66f07b4c1451bb8e1a46ea999d351164d4c7e2aa81572666517298bc55502ae5d8ca2e531381a249aa988cf0906723c2a980c5550ad54bf62808b82a5f30f2421152ed8eae))) (q (ReplayFast.packedGroup 6 0x14841ca81d081e716141cc863d08ba4ffcace97672016440c89383911dc502ee0a383e707321c344b5896d183603cc9ff8c210cd6146452d80bb09da5c4cba2451987964054bb386631a3a438a079cc1b079630340798a5b2b8a5d9c33186310a3244ba2ecc3cb0876176460d8983181a1fa4226866b111230524c1c73727fe30845bf8c148bb30f2c1cc863d0b0a17649ff959d2ece44f480591030a4e0d0c77347e9a15230822ecc3990e1a17643978527287517661e585d88f0b13a49dc840a882b15dcad942d981a619b495d888f11221fa491182d9082a4f7a2add739230e5ec225bc4eb0aaa12dc98c455989d60f6c06d855b0ab24e3c29e878492e301ccbc284fd13dd24cea0091ef0aa1225e855932c90af02240a7887f032e20c622e96528fef0fdc5c547ddaeee11b2164c3e907960fb4a2482c910ee40f23decf1d0e4a3c2a3b4d23708d9138e22684e30aa6055c3b494b88c970b6c32586968eff11c42a8406580ca0d8a38bc1c328191c2e6cf81ff20ad1aee6828d2304323332146c28d27d51a8e35190cb21a61a7c86a46a38d761aa435190d88d77433c8664697a29e1a9c356915a8c971a9435791548c93366c6a746179a0a349466d4615a58a3a72308d6fd1e9516be19f8f0a8b033c747cc82691e95158e1708ea08a8f1cdc74745258da66102211c5872b390f7e78e8fbb04f637521e7c5352a690f260a39316872f15542bb9317263e0d1c2b541a5ab220692189c6fb0de50c2e301858d09f645f216bcb1d01ba2baa12fc0210a12423a0f6c0d32a3107863ee83de83bf073c0e681ec834b490412f83cf2a92077c0d283ed03c228dc1f68b8d170219341f78b8f0e6e13e42bc8b5505de19b435a893310cd07861e482d7034a077c1f6935b062607842aa8577261a210491c83ed0a8e051c21193fb06162cda0f0c313034a15542bb930d107e490c1f681e1072e2e8c5a943978e6e15542bb930d107a49dc1f68983079e19b49be87570a820f44bb8861483c315542bb930d108248e441f881d07da260c5c2864d03c2051c21193fb06162ce2189c555034a0fb451c8a33147631e441f924317450b5e0ef81a507da0b5cbe28ab685af077c1e482d7034a0fb41898ab915762acc555866d08422194436927725364df429a948686275f140d242d7834a0fb4be28a0e84bb03342c041df834a077c18987790e15077e0d283ef07da4d6c386839702e20b5c12e825f0a4a151c0a3842305b60c2c0ef8c4b18a62ebc326982d00e20e4462885852b86496c6c241df8e6e055c9b395950a6a1eb4432817b0722077a2a3c25f07ce0dcc1e786110a5614b4b4793450bc60334063969b02ce16bc99b4525834a0fbc38682d7072e05c412e825f18aa330c0698cb918ee32fc2c2852506162f6c038839124b6352a292c585079e06941f78cc31972193427c8c5505de097c1f3837307da4d6c38695c31cee43344189581098614940639206882b076c0aa8378872f0e5c3a781a50e1a0b5c12e83ed04be0f9c97c97c51646579c57592bb0cda034c20a888f11221fa491182d903b640ec1bd439784ba069491b97c516490b5e12e83c9034a097c1f392f915422a8c39b8a692576222c92185631529097612e82d70aee0e5c0d2452586e61c341b885db23c24734011852504c257dc155439787ce0f3ca1d8615028e01c498b42d784ba069412f83e725f20b5cbe287370aee522cbc9883d107e56549218ae7287a2bb216bc1a507ce097c97c825d0e1a0f242bb839705b60c2cbe28acd29162c9c16b8aef16365e4c326883f1092210caa9881d24864b5c4348b1327b22d8422780690c021cbcb888484872f0f240d283ed07ce097c97c935b04ba1c341e7839729162c9c16b8aef16365e4c2c280d305de193441f8843133a207443480b716c218040f083712b861cbc0a985db23c21bec325425d879206942a3825c8c230dcc295968f0a5a5f7c22180cd018e1bec38b454787ce0f3ca1d8615028e11ae1c8973e84bb06941f3825f25f25f145128a232916097450a442384be2af21e4c3ef034b49040d2438b8c9a13e41f082ef0cda1c14a4942d796362c9c5778c77164106b61f09560834b06b40d282d7134a418a16bc1ad079e097c0d2954905ea48dc16b83c907151086177866d29490f261f481b50d7618521c5d2bd11ea418a16bca7b14c229cc39b866d257a285c2aa9487107a210c93b88690eae52941e88b64834b06b491b81a505ad07860f0968e85af30bc63d873714ee2d8c1e7825f2a920bd43248b9b0cda223c43491f118dd078605b96590a5506960d683cf04be06940f082d72a920bd2174c07308d6595c23442d78aee1554986883d24ee1cdc17482d7173a30aa16bc5770aaa4c34421886905de19b416b91f116bd0ba65168b9b14c107861e482f503c25fbc5568ae105af140412ec737250a2e6a0f0c3cf24ce285a0d2c1ad246e2d9c53d8c3303c22bf41e482f502ae034c8bc883d01f206948168c7283c329ec5b38c3301a615dc1e7825f2a920bd428082ef135202dc0a7819683bf2f64af9898b17a506b60ef81ad03c20f3c1f4861512e20ffc83141e183be078491b8a0920c5077e1e7825f2a92077a0f7ca691b7a2a6a0efd23703c207bc17481ad21ce077c39b870502b258448c48c5318961574a4a41ef835a078491b8b8f1546) (q (ReplayFast.packedGroup 6 0x19e071846b00ce4a6423640678176038c0a7846b1552155448883d101d60b240a383cb265a2d0c2ba930d108248e403393ed1679019e05d80e3168615d41e59015072a07441c8926f00d201dc5a08067282a0db48f4835719d511ae1e883dd07c60f94236814f079640542358acf17be21cc1ca8399279a33aa235c3cb028e205c1ca81d1159e11ac05d40eb81c607140e1890f01d60f741e888ac8593038c16483d10fba07140e1890f07ba22b6a6e846c8fbb03440a58153029e038c05d887f0fba02ec1ee974707ca11b45ef839907964b0455e487f81c64fbc55442c981a2052c0a9814f017603ac16488e9159e039456c8c0515ad0b2616481530296034407180bb0fbb244459d80e5168a30145a142c981761554068941d2e6d03ae0a7814701c602ec473890f2e8e5d244e8895306fe1c34ab340e381760b2485587370fba1554b51883d24ee21fc07195b7250606cc010957307a2253ca66896681c721fc0a5814701760b243ee85552d46210491c815502d605e40bd806901c606d41e8944b12a625541c79717112e11b4207813081c705ac85580eb01c60084ab9838512a521fe05d87dd0aaa215e39b88298ad61fa637a852c8fbb0b2499787dd0fd24bdc52947e985921f740cc80c5265e02ec47488e715ae48b4a9c8acf2b6e03446028ad88fbb0b241c390ab265e03f40d0814f029623a44738023250605ac568813d0cd70f2c2364387a4ce06740cd88e911ce052cb8b42c98cd60e1c23682c90176604c5098acf07b6359499e466b8592162433587dd15a2053c5f692668fbb0e1c3ee466b870e11b416491bd07435ddc568438785924af4474906285930b2405d85550aee5a8c41f924301e602ec2aa96a3109220142bb846d0e9e162c2968147070e52d40e8838d255e49bc0388a4e870f02ec2aa96a3107a49dc7fb8849100a2944ab68bde85cb52ac21a9221121e52c4514413d8176162c1eb85771fee222c4499243100a0e1c47488e71552284c2c4932f2156225c90d838101ce0ebc37a84030ae62b3cac6848b0a5a0b940e5957303a22b640719459027a56e21c3c0bb0aee03cc94b435183a25a0c1d043118796516a05dc0bb2f460d4418880bb233e19ac909887f09b214345f483dd0e6e610c3ab888f105621a41c38c17275a30721c3c2ed070e451c35a466b8176484c26c80bb06a2467c3f48a5d17d20bb4336858f111e21a433547e981760c448cf81a107fa02248c98be9064a034c72b9581272a0672335ca570d6917665f0819e862302ec044819b0cd602ec43f845d06a21cdc044858306222aa42ec92130fd228a49309835167a4d8c38691a08fd3143457b4311817621fc1a88737062202245f483db0fd25ae4aab889712c24bd44b347e986a22fa41ed80bb0112067443f845d24da1fa4414885707fa0224509919f234a49249098da915ba4f74336904f217d215e1ed887f011260d48cf838f14ba163c1769302905312e46c488e900e622b23f4c8e7306a22a2335c857017517668cf8b4886a30ff405d8311233e0d441928c2517d20bb46004351862202ec1a88adf233e30945f4921312ee25e45cf850d183225a45a5435181760c444bb897901120d445a5922110fe06740cd921317f612e43e5815907120f4452f955125910d4605d83110112160c1a88a5f2f4e3064ace852194963e2a1a8c311071e02ec0ab8351182220a44168c1f24721ffcb3d850b18490d4605d831118324c7418880bb0b0656745258fb086235e9405dc311168e1fa4290846d0cd61fa456d80bb17ee0e141888b470a4211b41e58c150af24ba4bb38e8b17d24e840e840bb8fd20c445a3852108da0fbc05d8c22862348842ec8a5b265e1fa456d8bf7070a05642ec8a5b215625ac4b680e707a20c4494180231306308c382939d111a1fcc1a8832b02964ce24c1c4cd062325b42ec8a5b12d6039c5fb831107ee0f443f48adb070a308c9ce889305922014236964508050c463f48adb17ee0e142c485d914b6260c188831b08da2fa40e883a92c1e0774821876f05ca308a4c1c5d914b6072c60d896b12da039c0d78f430a2a305460683f707a2308c39b92f517d1222694983ea8fd325ac2ec968b14b518c68ff8f908bb3176456d97ef08da18c45a385d915b61fa45f48d6524d2101c2ae85690ffa490c91347e98c622d1c23683d917d118c62ec8adb17d235949878c23237a0f44c098bf717ca11b22ecc5d90c6219ae91b8c228c630f2c0b882c9168e02ec5fb83e3070a50622ecc17108da14845a3922129921764611981d0e12308495183030cd2102c400886923e230522ecc17108da14845a392210bb1148629083fd034218c45fb45218a42161c56d8157034225ac4b6968d071e5d6c61087e90cd6074443c98150c7614b437985290ffe051c2e0923902ee110cb65452187fa06842908c228cd72b6c1c783fd0a4218c46118bf70b0e0e74bad959d0cd51fa63468be9153e306a335d7671ef918c62908c2315b62d1c0ab846d06960e241ea840524221ff42ae8569248658f43a386f525ce5d9a290c46d0a421766bbb8bf68a432d1c05dcadb02ae02ec23683dd071e4844202855d0ad21ff49659243028e146629680f38dea486a05dcadb0796176429585290dea02ec85483cb01e616141cc959d184230341e58c152ece13c4881912f0722) (ReplayFast.packedGroup 6 0x67c29b8555159e2b5c56e958d0f01067e05d80e30aee0f2c23698250ad64954ac640e3a4ce038c0cf8a13070e2aa418c80bb06ea2b44302846b246e0cac236838107aa50144ae840486eb0dd418c419f81c6019c0cf83a1261e0e8407188e70f720e8420883f130be49ec1fb80fd0e1260745de929f03b2213c3928723064a414a208c0e3017615dc1f883a10b1203f4384841102d60fe42a881b70e7a1322208c46d01762b4497383812f422b721f8c3a101c6019c1f892bd15bd0fc61d083f117150e8620883a101c610ac5548ad10c0a0e04950442b81fa10ac18c446b8e7a161c99093c48857161ca55814f0e7a1762208c76906310e8618c83a108da1dcc7c843a1863203f405d858b0c7a0e840fc839d1f224a2c9d984110ede149cc179848882303f405d84111eee3e1a208c39d01760c641fe80fd01c6189c9d48411064a3922208d48b1f0d0e8605d857703a25a0c1c6840b2f42200c94d97b52eb6305a18cc06701c6067e9338ade81c70e844209239074210ac18c80e308da019c05d8b4b24e658a2071c0e3102a03440cf842b01fa019c05d884925ae10440a38197016e11ac608807309fa0452235d40127291046071831908da0e3c0cf842b00ce25dc4bc80fd02ee01cc608858902d64d2c40a870d0aa24e348cc84c8863310ac071819f00ce50ec0a383ed16960ff407e80bb0b1615dcb9f931706fe0e440348073157a0744608831922fe189c2938f4086eb0fd4b4696010c7e4ac20cfc0e300ce02ec0cf88a914be1ee491b8a2906ea11b20cfc42b00ce038c9108b4b01763064acd8841247220fc40e85750e1a25dc4bc841108da58a40a3852b033e14b421d8045016e5f7c30d9195183d10461ca93cd082110ae07183f52b4e038cb4683f50cce5802208c3ed017615540338b4b1832566c420923928f24b921d0d73501750b9643c852c85931dbc7c840e385ca0b24071846d01761fdc59e8375871e49ccb9f4351838a070c39e83c485cb038c236838902b202ec2aa89bb03350b26071846d00ce2fec05d855500ce30642ba930d108248e4939941a81d71454ba040e38176155407196a3108248e40ac80bb0aaa3fba071c067246e2fea033c0bb01d618f407186f50a5a051c164835100ce4a2c1bf973e8593038c37a82c90c7a0e641e5928a81c70b2417280e32f8a0f2c1f3887f1f05038e172835100cf0b2407580e300ce0dfc1d283a315a218140e88b9310e1019e033863d01d6038c9d9814f15a21814382873726ce2b3a1a8c3cb0591019e16480672fde284a172c0bb0aaa1cdc2b542c981d602ec236879d2f3e11b416480eb07ba02ec3ce80670e9e162c509835105ca1bd4a5a83a085cb11b407583dd247a02ea164c0eb01760b06bab9296827b1e741ee840481e75fa478e40eb81c603ac554814f238e2cf4bbb97ef08d903ae0718067145202ec2aa80eb168201ccbc2883f1082490c91c9355167a04f40a385770e6e05dc9fd80f30e920e3c0e8955b23be11b209ec0bb01c6019c51480eb16825e1441f92430aee1462079c0e3168503ae0718b4301c602ec0338a290aea45dc41f8841248648e428c814727f6074404a8b3d01e645fa04ac38519f1019e05d80950aaa019c42b409581d611b4071809501fa2aa4172813d167903ae033943a812b019c05d943b08da0f742bb885f0a31019e0a7814701c602ec0338155012a03ac2aa82c11222243c996816d167a0e140bd923910824c342ba8b428583053c033809501d602ecba3855502aa0b044a996d707a20f9c43a979f08d90b0604a819d029e019c07580bb2e8e0b042ba8bf312c658da160c095033a053c03380eb0a9a051c05d945d108248e44e8837f058258dc21c8021294e58a455e846c8583051c05d814f00ce0254075945d108248e44e8837f262e01a431e80e3285a58a41c8806308da074418b824681d7153407180bb155223a4473932d02da015c5688ad70aea4fa4bc5855309b213d456a8add01cb18842434095829e038c0758aa927de0f2c071814f01d62aa44738375082223a40ca80670a9205540a58153017611b43ce838d0702101c0e88ad105b6059c04a80e501662b6456785730e6a158204ac74f0176162c09b813109b2025456a94b9107e52d4921857701e503ae05d855500ce05540a383cb13c211b2040d23910825a8a033c14701760b24033808101d60654160855502ae5d2443a817900d204c416d8407115611b2160c0eb032a020403382c9029e0dd420883cb017611b43ce838d080e074416d8131026e025426c8ad5297220f41608ace882302ec7c08f75082210aa1bac0e306fe11ac3028ad10e0a55dc33540eb8102019c0a780eb06ea0dfc2358ad117de0cac31e94110e4a3e42235c37f01760e64215c46d081b1e74202437580ce02ec31e928b06db1bd491e40eb8102019c0a380bb0aaa055c5ff974902f201a41bf838f072211b40e88317085618f4b9e928a8103019c075814f01c602ec55489110aaa0db49968375261a20f4420927724721cdc05d80e3029e2aa42aa81470eaa1504382817b167a18f41bf838f072211b40e8831701010dd62bb80ba86db038c0a78aa900ce0b240a380bb032a15dc05d8555261a210491c836d071e0e4423681d1062e04c41ba806926610db605d8555261a2124402926f080a01a4236840d0261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52ac47d409b802e35a421a809b02de52ac486416f8136067c04d8021002e0ffc1ed816f0aa6578c3348d692d7216142bc84ef105e17d447187052a5a24620cfc435295623fa0b7c4352956241204dc01707fe37cc06895e30cd235a4b5c855701360f6c0b7892713d25cda0b7c01707fe0f6caf186691ad25ae423689210af24c3441e92772ea5026e00b83ff1be603446b496b9141224bc1ec973713e203e42bc84ef2e0d005e20784b113ce12c4215816f081e0c640cf84c913aa400c0078017013658844df807309e6158436f980d07fd15868478d9d0d920ffc1758d76896312c40cf442b881e067c010850b119d103e0b783190aaa10ac20788bf08da5a8cc1c88a2881f10ac18c816f0aaa103c2b083ff119256fc4cb4561833e132418c840f136205bc0398577086a24749c89316881f103c215c3190ac2067c264816f004210e421b89df11b6272c03984fd2972212496b842b2c560344b6183fe88570c642b088db033e13244ef84fd2972212496b883f2486272c0b780732006003c00b809b086a36644f883ff08560bac24e809e8ac3067c3af80208993008421a953c88db15541ee974b24aa22443ab8669211e51ac26c80d1126a16520b7d00302de238c44f8021033e142c482846d121a23fc63e83fe88db067c8c1816fa00600840cf850b120a1a6c0b79003063223e444f840f87260ffa0cfc40f033e400c18c88f91212227c181846d120a1404bc9884310d2132448687092546577c47f44c991f2227c48285012f2620f493b858f07fd11b6adf97a5055623fc47a890d016e0e2c1ff440f833e400c484889f11c623fc32685ab0b7219741ff897d070f034c72f419f870e5e94207838701120c649ad95bf2426067426c80b707fe067c6e480d108da132446d88b92b0e3d9446244c9822e1e8c3d3927710024a342c789ac88db22fc4e58997071626d2207c8d5086a00841c3840f2cd2276c0398319138e27b4bd28a0d086a14a42b085790dea551c3d7440fa006008400780170132026c282862710990e1e18c8387081e28142648fc908d9158621a852b028e1a0a264c4f713d911b62078a050632271cbc9846b90920e3c961440f870e0c6421a840f137e14a437a838f2cf61ff4921957113cd10ae2bb83f0881f0c641c3840f136a10462bb838f2f41103e2bc83870aaa5c9441f92430c9a0fc60108585086a10e429486f50e860e8639a8572870f23544678555118a0caea43883f2486193421a85290dea1d12192c73726f10ab60d282ad081e038a18cc1a52fc20f2c0ce42e184ca0ab60d28067001e16ac8e28da2855702240ce40e38b72007413280e283a337f41558066833f0ffc7e481a500ce0b8417188d481cf00947c58f3d27963d42071c2ad293e019a05dc5872ca1019e071866b03a2067c05d96a31092201407394ab086a18f41fe806706320f441fa8bdf12a64804a588a5080cf039c0a78067238e2fea0e8c19f07fa039c03380bb0aa6053ca5584350aee0c944bb8bfb182252c40b1839f0e1a5a2452f818b183207443bf847b09ee0e3468a432581ce52ac21a80e30c7a053c05d85870e7a1c242b9831907ee0fd41d5895317e22cf4ab494b12d2a50040118a51092248cc5fa43198e121cf42c394ab086a053c3b3929f295e1dbc19594b10649067e1c0819f0a6e039c94b86f5029e038c03380bb0aee0dd418c8589237a0fdc1d789772d162ff21bac3d52ef90c6607394ab086a02ec48794b114522d0c59d83d32501067e05d94050702039cb518849100a10141e883d3237a2cea073c0e300ce0f2c23680e7033e0c6452f8adf16960e3cb314319833e039c05d80e30aee0f2c236831914522aa42aa838f2d465e844248b49100a1dbca11840486331c2439e858701ce02ec07183cb0aee11b418c8a1324662b64a208add0eee2b3a18cc0bb071e5cfc0a38bfc833f067c07380bb01c615dc1e5846d303a0c645098add2f420e049258ad086330fdc384929f18c21cf407180bb0aaa5a8c4248805108248e4a578589079611b41c7840b05b6376c31e832b028e06cc0aa817a833f039c05d80e3079611b40338adf0aaa0e3cb518849100a554420540e7833e0c6407180bb0aaa5a8c4248805079611b4033838f080a0f44073897912ee4e045a540e781c602ec2aa96a30c7a0f2c2368849100a0e3c20582db080a0f442c3873d0e1231846ed94af253e1dbc195815301ce4632195c52d05ca1c943918c0a8633067c0338adf11d2239c55483f72701067e0cf83750632483c07183cb08da02ec384832b15a250142a9872d0e5646e456a437580ce0cac56f4319833e0c64195c0bb01c615dca2e884124720f2c2368c0f2c510c6607183cb017615dc236876f15ba2b3c1ec95250ad237a456b419f8dea0cac0cf831906ea1dbc56e80bb01c615dc1e5846d159e56341ec93f52a490dd66ed86f5017615542b5925507a252bc37a80e301760f2c23685550ad649541ec83d10e121c94391876f253e161c1e5846d01761bf437d863d10f2301c2fe8beb17ce414c1c782db0f090c6637a80e3079602ec0d0846d00ce0c62195c06701761cd439e856b0aaa2b7a0cfc6f501c60f2c05d81a108da019c0cf831995be15542b592e124a9067e9d18c6107a2161c2b98ddb0dea067ca2086810d0a21e400d8494833f038c1e5846d0176) (ReplayFast.packedGroup 6 0x48844bd43ff8b1616ec0e181c10b6a16b417683ff0efa1a44c2d83cd00ce197c327909d20ba0b1c8b243ff8aee070c00f800d0036071400a94d306a24d041e683d107ea019cc1289170c9e15541c083ff2b1510062bb84050ffa200c42292432e9615a43a3959f12150ffeacf88de87e3072480f42dd83aa06fc0e2837f071e0e047ef91e50dea149c92b94ab05ba237a1f5c1bf038a0d7e78e8f71067e3efa16ec1c1038a23cc0b58c6885b31c34b6f42adaf2a26aa132c1c3038a534c50541d5855a07140e181d505b20994a69892484cb09940e181c50e7a503c1e383f5079a0f444c489a100ce056c16f91b30806232c3fd87fd0fce490c16e876f146a280216ec0670b7606fc2d681c505ba280432f96b30c9e43ec19f901e85bb1c243b286691312068400d8015288227cc07d80dd1cf20b7418d894286231c540e081c507f205ac1be42d9835a26f4156d7a503ab0fc40ea82ad06220d7c0d683ff07d6467c45d891b01125b5c16d81c5138625fc1fd880d064e0e7416c43ffa49206b41f588bb055602dc910899512fe26cc909838b0dbe270a1f8c1d5055a0c441af83f105b6007c006801b002a0ffc20088df2f2a2f9448b4401a33e24a41c782db08061fec93b858f12250ffe1af8311055a02240ea82db07fe0e3c0df81c5081202a40a38ee9236e3b7a1ffc1d5055a0d7c044926707d6226c80d88ec87e337dc924814707e202240d681c1038a499c90986df07fe23cc1c795d887ff0aac0b5870d1b860e741bc43f181120e0416d940f0e6a4c0c93a435f855a06b44e4835f13560e049248089037e0714a0887251ee50fae0449213025a06721afc1ad13920c4415681d505b6007c006801b002a4884496955f2f2a242c1c7815708021fec07c972f2e6e27ec069955711ad0c461568089038607141f842ad835a26f450383ff140e075416d81ad137a099439b84030ff61ff493b924324ea47d448192cb028e14b44f186f521e109961c08265134107560d681d5055a26f4503831107fe06b44de89e306be1fa46b7435f837e00340e081c5134214b41ce870d0e4a1c9c4a1852b1dde0fac5d6935306be1dfa1ffc3dd07ae249491089a086230ab450381ad137a07541bf81c3037e07141888195054e191c4f1976d110a201420283f187a20efa188c31104be070c0df88b0865724fc48040e3838606fc0e280e286335f9c3928ee8862f16ec2d680cb0cc107560ea82ad811206fc0e182ad054d0ac60df81c51d6909961c79795120507560d689bd037e0ac4033826503aa0e340e482f11fc109960e181bf04ca4e92158c1ad137a06fc0e2831723ca053c481838f03860704843904321660ac44c44317838606fc0e081c503aa1df449586cd0e460a9c15481951d610c460e181bf2c0a50bc03342ad8b7616b4924902f24250a9e15393d500cd07560df81c1128607543be4265838606fc0e288a7032a47920eac623049106b61e596d7034a019c2dd81c3037e16b40ea93d50cbe1de40d641d5882e06b60d28067038606fc0e2901121da424c9d2833704d2104c709416faade019a091c0cb00cd046e38281ac81531ffc91c87fb24ee03e4984937725c9026e3fd880301f24a6cc3181aa804342cc843826d222d0076a4691b50086074200bc00f17420662007c0a9002e003c08d82db013610d4a55801d139a23fca51846b2971007621a94ab003a0ffc054800f0136075413240178236005c0108435087210dc28493570246120a054c2ad0cd2046c16d801702de026c50289e70af219341f8888110d21ad4a4b84d909e21804ada80a913a90b865a69486855b046c00b908f024e51aa007c16f0136003c4e389b5137e400c47c85550655046e007843502360ab4a5588f8855b05bc04d800f0236271c4da89bf0aaa521c41f92430af200741e6897507e1046e00e809b07fe400c08d82659212026c0b78a050aaa27b42bc930d10922014a1482df04bf0f34033411ba0060ffc176811b03aa607c47f41d585da15e40ea858d10922014a14857903aa163442488050aa6586c3a594b3121a238c92588f483ab13d42bc859305da2124421880510d20754a1488fa83ab005c010850904be213433486010d6d046e1ff82ed02de400c482838f02de279c2d585b9003a026c21a852b0a5219740ca864d02361c94857419f8e124a7a00ec01d0136454200ec017003a032c0ce401d8b720074132973b00cd038e7568edb0682425a007c09b002e16e42d581a50cc2019c010800f087210dc00e819f1282529c18b83ff04ca075407182ad083a3f544ba909d058641720cfc09b002e16e42d581a50cc2019c00e819f04ca0f2cb7d87731b9204842d9419f813616e42d581a50cc20074170416f8136005c010850d1b6a1dc42cd409b8042142c188819f02de026c00b83ff1be603446b496b9063226fc48e89b507ca15e4277944d2e6d0c6600b800f0b7216ac0d28067063a304c33291c507964f52188c16f0136008400b8d690a1e16e42d58a091396069403383cb13e2199427795ac833f026c00b819f120a0c444df419f886a52ac00b816f0136008428785b90b5623fc47c84ef034a019c3bc86650caa455a0b7c09b002e0ffcaf186691ad25ae4ab289b113aa247c4ef83e50e6e1d5c44883112e9623ea04dc0171ad25ae4ab284350136275448f89df08da)) (q (ReplayFast.packedGroup 6 0x1766a8886348b9b44442e682170432361a2e6d2dd200916fe3b089808b7302243be45b5a266401a1c1d0b107060e341c88af08b67117431445ab801e152402e91ab004515862b085ab068635122d5cf7f06923c2a182c5ab060a4c422d5ce9b1d3a0cdc74945618c2a3aa2158d1f71d820ac42b0458d8c223d822c0c00f1c0d0ac61a383410561158676388268aaf4974b66452fa88e0eac99c44fb88360ea2264c3d1034a160403344b186823dfa236cec31bf111ae23187ce886b10d423590e506824452235c435068e0ce487c443985721f3a21bc3391c4110d677e8ed906763b82206d0131bc209d486144018c9e0bd21f5c52b0efe4d4a1e3c347212d0dce68a834319c10c661168cf686173f6c80e82731bcd0b760ca8dbe85b33ac47f68195131e42147808e2f067e3772158d4992141075615881d505b213842758cb685b36144158d563056213a42768a948563558c54981dd8a0232c20eaccbd113213dc65941c58c6a48320d6d02304f237aa0c1d0691c0105ee81890c71f2a434a0b9d087222e09cc718409d804a3e9a00fc00f21564a0cab9401b835a007c04e891b03aa006c47b85550aee05ccb51883f248614b437a85cd243627220b9c01f035a027448d81d5003623dc0a385552d4620f44209277247205cc9f6899482e707040e2870d062205ac4e483792dbe0dfc1e88afb02f50276007801f035a006c47b81d50aee16fc2dd81bf038202740a3945d2e7e4c5c41f884106fe0e141c8806924864bfc91c899512720dcca98824d07a21804311862724aa270c4d7937f02e6019c18688ba81f706541e6806711621b04914409d8a5a1bd42aa857701f626549f489c9013a0f1a07dc57728ba20fc92186f501f61c94907971d139103ee2aa8373013b0f4492a856a803706b400f959f013a006cbcc81d50aee06fc0e280fb1236053c8f2876f28fa272204ec01b035a007c04e891b01f7053c91a409d835a007c0ea89c32f3215dc04e88bb26a225fa04ec01b029e4ec44ad401b835a007cbcc83a71272053c04e801b01c7053c206409d829e027400f81ad074e24e41bf840d12365e644bf93a10ebe272200dc9b9123606fc00d81c1038a00544bf80fb03ba03747328e67067a393a04ec14f03aa06b400f89c30b7600342d6809d0e521c9c29789b30cba4c6c9a4409d835a007c1d3809d138624e42dd81bf0b5a26cc32e864d0e7e257a04ec1d5035a007c00685ad013a4e1c0c189c3074e24e40df81c1038a024c45d850107d61c843948f231e5643ac66f87c0813b060c0ea858b035a007c4e180e3074e16ec2d687250e3a1c9c04e8093264e147c4d9865d2691027649c800d002a26bc04e84fb0c0604bc8a940e3803e06b41d3893903aa15dc0df81c101c6270c444806903064a5c38e8727175a154422582b1135e154c18542b1812611d47f9893a81c7038c3108727029e00342d6938681c706b40ea801f2f3207040df83a71272212c0c2840d123642542bb81bf038a1dbc392831913924ba432380e2855b48ecb8e426586fe1cb200fc01f056209940ea82ad032a0b64200873705ba237c2aa856b079a1bd421a806685bb070c0df83dd05b9100616c82b1003e065413281c3037e0f340338401245222c41bf838f0da21b549d3890a88030ac400f819504ca070c0338401086a009420586f52b1110060e181bf30f10ab600f814703aa15dc15881c3037e0714a6982ad07020b640ca83cd00ce1004485855530f253e2200c1c3037e0f5c7fb888b1126490c402975f18e2100a16cc14f003d0ab600f814f038a070ca69801f056209940ea8195079a488403388f31356155439b856b0dea10d200fc2b103aa007c006801b002a0ab421b840107a210e4bbb846b05b2245c8de88f285b35e5446f816b05b111ae39b85770aaa0e3c986856b107e212437a9243100a5d7c205864705b6038e071825e887324b48de890b0aaa1fa40e181c523fa15aa200c43703aa15dc0df81c5304210e429a846b0e6e48f4200925e88d710dc156892d081a242a21cc577037e07040e2930d304a212416d8805080a0dfc1c68eb123ca1bd4391923d0492252a1e3c1c3038a4d02156c1c503aa070c15683d107ba0f5421c89ab078e1cd4bca852d12161bd4980443984ca1dbc63042ad838a06fc0ea8439086e0ab221cc79d24ae1014200c6f506fe3ac2156c401071e0e04156890a886f1cf42c382650b76006c2b99441092910d60e181bf245222c436a83ea885748a445886d508273d2c78e826f1ba910360af8589252e52ac91a81870f421c743bf42b183aa0ac4b6b83d1038606fc20642b186a25b5c1e882b1125a4aac4d58381080a200c933929b2e6a242a158c401071e0ac40a7890a881f09a475d440d90be15dcbaf933d0c8e0b6c15342dd90be15dc1e6975f267a019c13682771e0909960d681d50b16099416e840d0efa103c1ec83dd1321103e1ff969300cd0ffe2bb83fe881b15dc0e181c506a24d041e683d100ce0ffe51a82f90a6e609216ec1d504ca15dc0e181c5131a0f6416e835126820f341fa806705ea0e040ad80252c790b764c683d903aa06b42c5877d14160b742064265835a07542c585bb038607042da81c507fe24a44c694d304ca1df434882dd07b6616c1e6922100ce487417a43ff835a07540e181c507fe244ca6989912eee) (q (ReplayFast.packedGroup 6 0x71613381c48453099c114425d84ba019a0efc1df00cd1c5e38b80668847099c211490daba2019a0d2c1a500cd24261339394920b099c604490184ce502a47fc267248d23ee1338b9691f3099c90548f584ce3f9235fc2670d7d123e24780668f971f2c033418184ce0602479d4cb00cd23b6982806691d3099cbb248e784ce4c92471c26720c1237e133929c85e7099c17947b98f72019a46dc2672dcd235e13391c091ab099c8c548cf84ce4832023c267008d232e1338be0918b099cc1e48bf84ce475a45cc267279122aeb3880669153099cc22489b84ce4f3a44bd4cf00cd21ceb47806690b7099cac6477384ce46b237cc2671da91bde133961281d3099c0744679ab22019a33ac2672781199e1338d0c8ccb099ca87466384ce4d7a330c2670ccd196e133948c8cb3099ca15464184ce2ff231ec26710b5076613381d88b23099c320452184ce45c2150c2a100cd0a5614a8066839b0734033451984ce4712148c29100cd0a7614e806685130a2403342938526019a14bc29700cd0a6e14d8066851f0a3c03340cd819a019a143c28700cd0a061408066850b0a1403342838506019a131c26300cd031e063806683a7099c0e9431f84ce0c7a190c26706410c8e1338322889b19640334315862a019a187c30f00cd0dc61338664855f0abc03342a98552019a0e7c1cf00cd0c5e32d8066854b0a94033430d84ce21ca130c30d00cd069e1308066824b05ac9a540cba37e0dc403340a9879a02cc05481a72352484c26c850d0196270c64d8c8519260fbc22687371bc62dc2065c0a92426143426c91a901962c9c5888b1f0e6e164409240cb8152022418b8cbb033a032ca5e8520862f02a428c8125a426022439b819d0a1a136405b80cb025a019c18b866117122e0caad8579286e1234092451981120e3c1ee873724e64b2a014c0292435069e44c80b28153226455280a905ea5ddc54240a9950a288c1c7922114720f740ab863d0ff61ff405480f92486051c0d3855d0a3118f654292212f3e28e218bc089037e070c18b93d487df198415543cda48202ce1e682f50166069475c8b8d07de330c1f38c530cc65d9cb1145b1afde02ca1e6c0b3079602cc0d28c53196e198cbb3913f079a1dcc66143cd92e65db2059c89b1986325c45582f5070216c431e8067079a13345c68c5313fe280c0598897117222a465e80dd1cf63a0439487250cf219d473f8e830df21bdc7cd929703f20ea2454c8971136330c2c388ab0e1216c42a8873d1402115ca3988a90ae614b424886b69173225c44d8cc30b0e1c242d8863d00ce0f342a8873d0ec217ecb00919d098e15ca059c89b1986161c45587090b6218f403383cd0aa20184a3980b31f2222a664b88ab05ea0e0444d8cc3115216c431e8067079a13345c6815b18a646cc550872521fe40e43b095c1220a0c3415e90a68167226c66185870e1216c42a880610e7a28042b9852d01661ada456c6b70a5916c631e8067079a3e4444d8cc302aa314c64b88ab05ea0e0450085b107ee1d845c691b3154222b4b458b22915b325c45582f5070205548d98aa11136330c39e88a914024d1c2ae840506ea1fec3ff86f50a5a03e491c814702a6052cb97933f0b5632aa2d8c63d00ce0f3444d8cc30e7a153438488ab05ea22a464b83810b0e28049e295d1253e43fc0a187290e4a0cd42d485b10dde15cc17292970a5212f435b83a925de021c24348ab992e226c661863d00ce1cf41fa83cd0782314c4558b8d07b222b40b1835916460e3c87f48ad8c7a019c1e6889b19860fd439e96012d1a1c542c38d59233a15cc26385509157226c9258cc2915352fc64b489b8e9e1df444bcf9104be18f66298c970c7a2e3444b83d9196e226c591838f28c1226e500968a8c7b488431e489784ce5d9c3318c972c8a55f231ecc9718a60bd41e9863c81230f4c048463d85ea325c1c082672c8a314c2c48a010c7a567420187fb24ee5c14661873d07ee46b443c9112817b5fbc44c8c9700361cfc05e968b150902f60a780bd187a1bac07c883d2f6a3232206cde112de103239fc017257a0d4e00b8353261e1df21a9c0172f4a225a00bc0172fde2dc200bc89f11364c3cbd28b8d0aee24a417a814f06a628e439f801686a72d5c1e994c706a62cdc1d3818f012e609c5bd489b91360ff444b8b909147006c314489f873e4afa44dc74f07fa1df444cc08924cd225e00d937b0b121df46fb82ab029a05240558845004604749a787212409222615c880e90ff009478b484fa3aa5baa00ed247003908c67c58f0d04ee3d4205dc84f04621b8a007c00f017521e6007938085cb003c1724871801e5c5a426c00f112d0976007825c83bf003c0ef4717801e1c5a422c00f2909186e007861a9033003c9b74763801e1d8a389c00f0e251fde00797ec8fd3003cb0547e7801e54e23eec00f2ff91f2e007969a8e73003c39c47c1801e24c238dc00f0e351ee6007949c8f43003ca334785801e4c2a3c0c00f24591dfe00792a88eef003c8314613801e184a3b4c00f26511d7e00796368e3b003ca9844b9801e12e235bc00f2ae5059e00781668d07003c9cd4681801e51a2335c00f2659198600787ca8cbf003c6034629801e493a30ac00f10f118460078b948c0b003c8cc4603801e466a2e0c00f0b81008e00780228beb3934b9082711031) (ReplayFast.packedGroup 6 0x161c39e81c905ea605c9d587670d0a0eac1d6877f117e03ec17241c9820e1c2439e825f0052024400d83ff07a20f643b686690afa30b42c3868d029e0b92083c09104be00a4160876b14f6145c63940bb8ff61ff407c9277248649948844029811202ec0e48029020e5d6cb19410783da022405d81c900525d6c592825f020e15740f795290ff507be04481ee820f022405d81c900525d6c592873704be041c37a8747110a20140f7c40705be2baa083c089164a1cdc12f83fd020e52d43a48acb110a2014bc141ed871e10143fe9243268e15a42ae81572c7a1d1c37a81078c8e097c296987f032a5c04914827b075a3c3a014c1c9017602441fe808915f2268c4cf94c903da4d1c202855d0ffa041c921802918f507b60449634839302ec04880890166072457c815704be58d451a41c9811202ec05983fd0036097c0f6864f30fe07bc2c3968d07ea108c0e486fb0dfa197c57582d72bfa0f6474390671faa047cb9641c987fa07220f7c25f011202ec0f6987f0166193c1fe8b250efa0f740f786f5296a5ef41f88aca83df0be4ac196b283db097c04480bb01660e3cb3287fd24860ff412f80890166072437a96b28393097cc3f80890a5a06540e4877d2f7a0f7a0e4c25f30fe161c2118774817707241c781ed027a0f64b9a8849100a07bc05d838f04be599462b40bb83de0724b9a8849100a50a416d883f24860e3c2bb931f00d25cfc0a3813d0122091c12f852d30fe575437a8bbf0e8a188c128864704ee092c39280bb1f99091e0f781c92e6a2124402942905b60e3c2bb931f00d207b41ec813d04be5754c3f9541176507be0e481ed07a21cf43b381c92e6a21244029429071e15dc98f80692e7e07b41ec83d10122067c0f782f505f2097a0f7c2db028e483c2c3838f0036097c172852d2baa5994c3f85fd0e4a091c5d841c98122097cc3f81ef0dea495c3d88afd0f761d1401283ad0762216c56681c9071a1ef242dc39d2cee29623ddc6f524ae221440296772e522bba3d8c1ef0dfa1bec37a825f07fa006c083826507fe5acc1e88883033e4a6c32f8b992f250e662bb83dd11a107be29681950a52097cc3f83fd03de099408383990caa25143dd8b1a8733097c1cc87b119e2333c67186d504ea339a3d8c25f05e21dd6afe9228873333d47dd82f18c6a177c1b841078ede5d6c08341ef832a097c34d864f2f7a48a467895fc83db15540ab838f2805024612f80910ed607b4baa81ef070207b409e815b07aa58fc58d41ef83de07b41c0815b07aa0d2c1fe8577146a0dd413286f525cd07bebaa81ec820f006c2c3873d27464b9c3428614812302440f792190aba056c1c0959f06e902460f683d503de5e5c3fd80f92dc2200c94d87ff247248642ae879d07320bc4048810715dd0e660f683d503de5e5c3fd80f92dc2200c94d87ff247248642ae87752f1a0244bc387b10732041e2aa91d9020e4d523d8c73d28825cd457447758e7a07b41ea81ef2f2e1fec07c96e10eea5d543ccd441143d1dd60f683d502b628d4baa8a2283df07b417b81ef05be5d5450a42f187025d5409e8a2483df07bc17b82f105b607b41c09405027a154c5268a9130fe39220f7c2f905ee0b7c53593ab1c1507b63cc873d0eea056c1ea8089146a02cca2081ed01f21fecb54979683db5b840f681ee8f331dd4044977715460bdc0488c548eeb1e643ba876b07fa0e041ea834b034202241fd977718aa0b7c7ba83a906363d4a3ccc3fd0eea605c3b5834b0d0a161c973801b0c291dd60ad83d5011228d4059476b80365a2a3b3c76f0ecd1a8e3b786890ed51a5eb9a927f13f91a060a986b70fce01843f4464b84be57f4b01987f2e5a368a2b1c57704be1624b9a883f24861d24afe80248a5f17142f6820d0c11124e8619031058641b21f4cce51f2e16721d7d06f21b609cc70d43958d46192c355869683971f042a840b58b92118c601401f8036007c0ca852f10e1007e00d88792d1642ac0e585890332007c2a7816b07d20e5400d86b7016a124c1e5825f075e61fc6d186df06361b7492943e9803621e40cc801f035e05ac2a7854d21565a2c7a18133063a0c6c7b583a90c42542c3d843afada20dc21cac3af0ae509961ca8ab904ca4d6459343cd8f0224ca1cac3cd2f7a5c0c7c5987f1e2e251c1ca8b070e8a22144028aed10b657d21e6c3990cf2288a1ccc265164e0e64059877515da2c1c8d28265164e0e64059809105ea1dc49074399872a2c1c576809b87b2034c04d9200872b099491b8b2684cb0e5458382652a750e561ca8eb915720bd41e58aed07ca0694bde970307ce447a1cac395079a0694b8183cb120e0e644268ab8873315dc9744395879a15dca4583951632069451180b92f7a5c0c48383e915da0f8472084b90d010e56bc58ab884cb1d3c13280b3079a2264583890701521c341ca8ab920362bb21cacdf7055605ac0d8814b02a602ac8d180610045099644f858b0e9e1cdc2b18a23072a2c1c3be870d04ca2ae42c4816b2b6e06cc0d88551163e2bb41e880d108962e643cc4265a4ae1e741ee86f504ca10121cac56314460fb455c8aed07ca241c1f383950796067468c875f073246ea2b1c913034a0fb455c83cb15da0f942b14913960e0e4c5764067ac5e019a133c2672a3d0076133801c8177099c05d491184ce36a2487c26723cd)))) (q (q (ReplayFast.packedGroup 6 0x128c378889d2e6a20f493b88d90e6e1d5c457866d0b1e234a378c4a3112a1c44378458f91b2128c2c791bd113a1554b9a910b2896212437f88b7100a22bcaa288a50946188c1ce836d0e5d163e2c788c28e2305ac0b091c715a618a22c7c737094622541f988b7273a1c14445910b24862274a1b816104be22ac0b78628894710bc4668711117a1dec46982ab2f4a484c05b88d909b2230c32684a3103649dc2c788ae8f7b0374457477ba33e2332388d24111990dd60ad838106ea2334bbb88d90ee2166c26c87090b0610cc39e85730e2222bc25e93fd118d0dd60ad857706ea5d5437a929711391bc645b85770eee22f4378889d261e2364acf92588de315dcc1083d3115d19de11b83208bb3196c14a429199ca0a422d7c0c700450e8e1e583a3033916462dd83708993216c7f844559ba636e419f8dc0884b1ef42d7441789122534229866a8747105c1d184192dc50e8e1d18cc904cd0e8e1d18195283e51bc0d243a399920e8a20fc3572a0d0e8e0d283a3283e5f3c20dc5d9119d0e8e20b83a3283e106c2d843a3882e06941d186432f9d105e66482671992507c1e58416883b244c127441789921092191c64f2e5a0c8c20e841721ba19dc3be441dae5a193c191841721ba1df41fb873d083a124c925947a883b21dc3304417811242f2191c2df05c62a1218ec2211ab5099e0ea83cb01ce06920eac1a5083a24bc13381d5063a0694bde892f083a0694abd841d034a02b42c8889b19da15ca133d631083a24bc0ea831d034a52f44c341d584ce07543bd8933125e105c20f841d034a5b5c1df83c32c0250ec37885710e8212e419184550dbe56ac36f8981121e261a22ac4d109a611543648690864702ac73a96b106461b2436f97c086470c8c341824c84cf1ddc0d28933015a075444d86570ef6246436f95ab04ce58620eac7790ef6107428f81d51f0d24ce49a81a512665ef249ac1a5125e1074abd4933925e10740d286d52af524c688182731c4924bea1d81a50cb261ca496c1b310ee1e02495d1cf0131249e23f871f2f9920d60128fae903312e46fb43bb91360eea389c6390f95006600c800b019d1be6a0f86f9032d0a2e2ce81d3001647ca0c0c713274900260c0800905151ce636e86cf045512de33d84b68e275beca0f8e0e81c3155407097348dc302b4c1d467d8dfa4a5a329c66905c1152e326862d0ca620d433e44af90be12ba267d4410ae21dbc34486e1099e152c38947118ee24e8a309c3f703690d3e73893272c9e1c4440c861324490b4e0ed82d285830f2c1604053840e014a05ac02d0169082e105834e838b071412f431186221ce2471c8bf11c5244e0e08912891f113424742a99b460aa2467c8cf04bd1f2ec1d81a4854b50bc152407f80fe066c0ce81490ed11d8e10395d28e271d8c3894645adae1f2a272c4e50c891c6e38c871a8ab7037433d855a855f0f74b03422b9bbe0aba04ec0251d5e41cc04e822b1cbd249630292150b8124861fd88168def022406380ad0dee0a9a48fd70514c5247607e93c68c1b189411a93bf0911043e30696851555040e5e0977e820304040818da5021e395a081c1090205246644d86612f81245e7a897311b89244e055805f00451f5617a838504c910de21b8db28c13211c3eb88390faa1e4c2f680510b92118c7ca86092c1201ea0bdd03121a605ec05c846a911309e466a8cd119ae222466c49079baa3eec13c8f6091a31ba42b686e2830709b40d681831bfe380c4448d2a917f08e4c50485b90b63c22438c871068a0cdc68948719a060cec67d47bd90b61ef478d885b868a0cdc7b747bd86763c223ddcd17067e33f23d8c3b50ae51bb68fc86ed30c91e166718ceb066e33a2169ce53058b0b141698f46893349147c040798066126403c477fa3a61fa23bac66f01ee4f9a092c58902491d9e1078d788cdf19bc51347498e4a1a123a3c3571e7d1a168c795271d5119be0148a428b733fa42dc82191fc116be7bf85af1ec5176e0a6862930961e121b9c37319fd15f61ae83a886570cac7fc857d21f916e610f8fe88b633aac78e457d86923b72080cf571b96040472d442388462a0c27c80b2884713dc27a8a8486f302245c0802919150a5e14b802503de476c1bc43f1811228dc0148a8283df0a5c01281ef04660de61d882d7076a1dcc14b42d799c6337c19e8ce883df0a5c01281ef052e0a3645c85a705190b06b7c802902f907be14b802507620c120f6d081221e09cc715410799c6339c13a8cce81f70d1cba840918d9a16e2014c0910052041c07d41c9832a1582083c2db020d03ee12f80290122058c1fe870d073e03ec1bb81c903da07ba123d76106f107be8e3887d032a60cc91441ed8daa1b4497841c9812200a4083c25f0e1a058c1cf8377073e1c348e3887d032a22c401e85db0a3103ee04480bb0efa097c0b18f61064232d4b9640bb8e1a058c1cf837704be161c1fa837b23d232d4b9693748123024401480fb0112097c0838c7b2c8e1cdc048959f011202ec20382df185d041e048808901f6097c014873d020e510461796350b62193c3b58a772d7a25249344107811203ecb1a8091011203ec63a825f005230bc16f81c9302e16c433781068393024404480fb18ea30bc12f82df0cd2041e06e84072aaa1fec2b380f9104a573cb9740fb84be00a4048801b020e) (q (ReplayFast.packedGroup 6 0x49430287b6862712cc15781b51506155425a81472d46210491c93ed14de0c4c5438737271a054c0a588bb072e5cfc0348391148652d43138527090a5f8c2a2892523dd12d60da8a8309660abc2aa8857150d12ce0379266894702dc618449f82a6066a191c3e50ab506d68cf8a8514fe19342bc8a870b0601bc45d8a55150255740da8a6f25d228bc0ce8df72b8651b40a58a63108a0c8c0b787e6836b484c8cf85830146066c35b816f0556570cb9686f6827f06d409f84cc836b1cf41fb84cd0b5606d2051c70d02da028cb0b855088d33b5c21984ef1491119e021890888672f3c5228bcc88631b7c36a9800881b31fc2708c8087db47e41f64403808a57aa1ffd0070dbe4042197d09122750cb678b8195052d095680c8fcb041a358a129c72b2fca1cca0f6ce73178d079e0129098837b3b146d9406f80de2a1a0ddc06f147505ce80081ed1b5e06f40b98d2f30663894139907882e706f412a8daf200205cc0dd8273204a088c0e985a522d65f1c73641bb9bde088c0e98a970b3905ce0de8255005a10bc2e281bb0bda014440781d903ce05cc6fd862f0586094c7128e2707560cb470f4173837a0954028820d08c600b46d78273087e0fc4408966b0f2a41fc03d817301fa0a460ea88a884ab36bc800825504e641f4148907884ab36bc8008e291bf60a4449841d98fae20e43e8880b08c63744328852e837b36bc80090831c5a029c8819833052234bc8868027085e17241ff911529b2088c81f81bd0fa2202c22041bd80a217b40de81e7108e0d2c12a81d921ca0cb6196832f0b450ffe8818291221a172437a83ff11b6074c2ce8ee1086a169400385c7051620241a591d503ce07cc81f43ff88c607e4111903f07fb17b430583f188c6214c42a880b0f26374405c97d887db3ad476f43e7855e055c0ac8a2c87c320ac25d437590320aaa1b6d57f1e722d62157c2af144a0db450c81551442467c13296af142a19b41ed97b286db0db49208a2086db0abc5128a150eee283c1f2836d07c20dd443d83e724ee4ad450b43e186da0abc5128a150eee283c1f2837507ce285c1578a250eee283c95a888d0fe61c140d2873700de28549bf90c504ca3a2c508437580de44821b6c2af144a1cdc50a8777141e06943bc82650cda0b8c5cd888f10d2522ca9042af855e60645108709254619a491b8a19303a5abc132873d142a1edc50b83d32f2e200443494a514390abebd282af034a28645078a1507b228841b682652d5e287443082d486db283c3b7873d28821e64b5d42af942a0abc16f836c855f0abc1b68a0f07fa00a4164972c855f0abc1b6d23714310abe5078a1507b200a486087710ede28841ff8264855b0154011415582aa0ab4acf82ae855b055439b83fd0b1601bc3a78a0f07ba1e74bba923d080a3e4450b86f506fe14ec3be4155a4420554bbb8a1682ab499c037c06f055a0f2c0aa8a19005248845074155855a48840aa855504be0f2c1ba8a2f2d461cdc41f884906da490c40281952e4e50a4c3f894486eb055415683cb011215543a787372d4615ac42086f506da48e4a5a814713a20e4433742ad879601bc0aa82ad06ea285c39b856286eb0dd40aa825f0e6e247c44592432e4e195453f437582aa0f5c12f87370aee3fdc92c888b11261bd492188050a5a61fcb939797032a191c16d8c71075a1032156c2ad00de05545178a2d167e283a156c06f02aa00a450c974714dd01be15681552b3e01bcc0982af855e48f2037c1552b3e5c74442880510f649dc41282ad0aee49641ba825f003628b40af91bd26f60f440688a6105be01bc2018a7506fe0584569862924690ab61ba83cb02aa28bcc0991bd2b3e29bc1e882ac86eb0f2c0aa80292b3e5c7443d889f24ee4ad4537436d82aa1554414415584be02241e58a8307e2488453b83d71fee224c402956b2f2d05361c884e480ef053445e97ef00ed05360a6815511b20f74251807706da4a5a0aad237117a1cf4384814d005201dc44a8375116e058c1cf83f52d1a5d6c8c8837b0786342c33e865e80ef053403b88bd0052128c44e838f0336051c5ff83d9115d01de03b923711b101de44e88af07c2231c0a684a30aaa15ec291843107ca5d34ba5925511221d5c334807702aa4fe203bc8d3094615542d0842f0b3e10c421980d124d6230446184ef0aea566c41f8841103a4bfc250849f08ce11a403b860710a61e5c32a8e3a87c305343de84a3029a15542bd8523086210cc1f0882502aa12ea1f0c4a3107a566c461415582ae03e441987512e6d05362518523086222840a688c702aa22f41f688d907c222742aa97350afe20f445b882524ee2054068806f115d0f861f688d9029a231c4508431086646f49bd981307a203441f043ed91420fb4987889c87db053446388a1094610c42199735107a20941f688d309d212cc25a866901a24a921f6d81d11410f8645b8705147a19ec45741559142128c1f688b7029a231c2bd8523086248dc95e925111b2227446181550e0a1554419962c829b228444a858f117a22bc91b88d907c2227491f937b029a052442243e189460fb445b8523086215540ac857b0e0a0f842a1939c8b1f22842c784a3261e22742aa88af2d46212440286f1116e1a8c46982ed28511bc625185552d462124402922f303a234a2c7c8d91142163c1ed88ae8b1f) (ReplayFast.packedGroup 6 0x4346a48d41067e355201acdd9061200d41a04183829614b2037c62f0ec5007e037801f0b12097cc3f95fd1e1641dc79d86d504d23d3a00fc089030601bc014807d244206bc1c7838129922bf400f952e835f2f540d78af10e0a0224582873703761d5444592432e3a1bd439785290a5a1c1c594834519ca097a0ddd21f15e106be39b8089070a317c2aa856b0dea1cbc2a786ff28ee06ca0c3c0d7096d060e3b7806e824b1534b2584d68177040c1c782ae80df02243be806f0c25023e72e8e610d3a397a037c08f035e006c43c80890efa1cf404781af02d602243be825f0e121db42c4866300de132c2b9406f8b32534a014c06f011204943be930f00365a2c09280890efa00a41a980290112060c0c3838101762d8a0c3d2970dea061a0c1d2970dea0acc0c1818792ca097a0c1d4ab0b0e00a41c08a2d06d6192a092c0e3113e1dac014876f0376097c17b9297029e61fc0cc87250dda41c436a831f03de0492037c01b2d1601ba092d1c70dda5312037c01b2b3e0764037808919321cdc0718b6f024a058c62f92b51116490c12f836f06f1049694b814f0e4a0622037c0e300dd023e04484cd0ef901beacf8577011e01bc3b780bd2e3e0a2c2c9406f811e15dc037889f252e1bd40928b6916e613f4bb494b8824b061c6478737073615ac2a98c58811f006c03e8089024a0ebc0718a2f16b6058c0c1839f0e1a21f4042808f012e572c1f1877d029e52ac1a783eb0f1e2dacc26837287c7023c2c3814f07d50ebe092834b02060ebc071857716e64a5ca5586f508762dac90d84f711062084add825e875f006c0ecc58704be1cf40ec41258aee04941a58103075e1dbc05e850126a25e4c41f881d2486140461b864d2e4e4ed405c825e875f4a5c37a8187191e0e6e2bb921b07c6217a159c5012f260a2e41f92432d66097a092c12518b601f41b5816303060e7c43e808f012e572c386825f06ee0c7c4584125824a040cbda883f24860a2c32a825e8517567c3a2412580fa060c37a81870ede02f432681250e89061e03784f72f6a20fca2f825e82a3058c0a794ab257e5a2ca9581510736061c02d92d083b3053cb458640835b360c6b98d5c83070e7c918417b868e0eba01ac34b19ca22fc1aa828b006a05ec0ec827320d206b48358d6d041a060a0eccded17c6385c70a8d2d030701440ec920282f709e40c1403599ca05ec25a8d290af638147238e431a6a37d415980350c110d06184834109d212d4762434186120d04139826d08b50d06837834108d905ee70c90c71af6124c0bd445b9c1a386c1a08dac85730ae4760827308690f1e6748cdf068233ca19ecf6309623a72185c30b078e43e419e8efc878f0d2419f8ed88617407475b83411fe90b666c28da1068e34f207dc0fb1f710ac601292291fb23ebc6e78f2f19ca61d43e742a9834a2e9c1878c3c84df21143f342418d0a065422a407d84be1c8c12082cb032a01f43948eb0848301f412084e5118a61f447482b9056212ec13c84350d9a52b2120c2410d9a5ef2120c2d9079601f47e782a90db61c8c137833b0482400216cc3cb00fa022416c86db06161c8c2ad877d0e7a1dca185c6db07960906120832085b31ca403e872305b101f61e5807c84df0c2c259826f04f6426a1d7d06f075e12d47f5407d80fa097a048c06108e6130c22d407d81221ca438f872307620eac0cf807d0a860f1c47489050871150e391872901221dbc1d5819f118a0c8430f86270a861582048c0890ac6024439180890762097c3be87290c32188c0e983c68af7526c720826d1bfd158e36d877c878f0aa40ca83c71fa113be21a82b904f212ee2778ecc887361f46d784bb08710f1e1e38eac85730ae4413455b90e21eec6884543876223a40ca807d0552161c1e585f123ba090c2a18b2930b216dc25e84cb02665cb22a1c01b0de618ec2e0453b9bca2c02291d7a529bd13261d88dd8868b0d1419d84c889df13bc1a38339214913be768833b1d9510e61d783471bae3afa15cc2b91c460ce471742b9868e0d0470f402f89d210d40fc823b044a10e401784ef1b42457482d914d0572452221ccef71de23bb469e8ebd08c6042c21c44ef805e0d0487990f5206e43bc6bf82b985721822274d0db1d9e0d0485144bb99ca61f425a84bb1bae09b47628e431c960eac01a83471c8236bc15988bf1a6a0a2c6fa82050c12391c272c23b11ad0a2e1ab8225051512eec3e84b519ca38148378dab06820d1c6fc8daf075622fc25d88d705160d5c0c144bb847608940c144b584d641ca220c1f908810ff623183fc896738241388e4a8883118c2e498370881116609893e700de00a40dd439782ce0df2189c19503dd0b9600d86fb0dfa072c22c85c0836b06fc0e182a682070204bd28a6f0102161c541857702060abc1c281b5145e1cf455381472d5906d6040981d150a1c2495183f71506040c157855514de161c45d96a3107e2104921923927da051c29682e50dea1a34b59859904be49ea081c10324cd04968cb82d48207097c0a780810e7a161c3204081836a2a0c25982af0aaa12d40a3810314de02049f64103836a2a0c25982af0aaa2a1c39b8577020652d437a856a8207049425a814709660abc0da8a831486040c1c8926e824b12cc15781b51506155425a81472d46210491c93ed14de4e3445d8313145e))) (q (ReplayFast.packedGroup 6 0x23fc12f402984be00241d6825f003e238c6728c6107620a3447f810708b202c4c1d85a70a42146401780292b02546c16084e5044a143c04541d3803e241a0e4d65d0cbe342a0e2c5450bf618520ded7b921ba1a7435590de835f19dc14a418fa17251d485f418b8b5a16ec32e81b4830b05bc35b819a82f71b5c36a859a820f08dcc3d4019803e00640b1839f25e21c34083801b10fa5a2ca55847d007e56bc123401982f6041c0c2876b0796097c18f91f90016572c1d8801f0032229a0c2c17b020e063c12f810703160e943b5831f02f61c9c0d78185032a06f42c48585198e1dd20dec18b074a06bc0ca81070ed60c7c00f95fd114d06be00f80f2831f17940e9825e8317063c00f936b0e62062c08388d704bd063e0bd81073056062e00f849882f7007c083825f0316236c0bd88bf09ca4ebc395418b84be007c95b818b032a05240c78b290762622c0d788f90da2229a0d7c01f0be9063e00f835e8317007c2d8417b803e29e2048c0910aa1041e00f83a7029e041c39992b9031608f47724107829e0e9c0c7801f04be238c0a783a7156a1bb48f240fb81f61ab451540fba25a1aac85c407d9c724ef485d403580fa099c05681d5034a007c3898231008600d43e540899b8a61dc7a8407d803e06940ea83a300f33e2c7a882791b8900d62d38518805361f427783b10051007e1e5801e805361f46d7817b0611009637d852c803f007c01a802900f2097cc3e80890762009403e941f01f641da03ed31500fa027601e87de81130cf40448ea906723dba044c33b068e3a6a03ed3152f7a14949ba4079a66a00a601a801f053e00a41d881bc805300a401a865904bd00a601a829f0052007c03e8225035e01e4044809d050d022601a801f053e06f203ec035053e00a400f807d020e08e404481bd83ee097a044c29f050e226c1d68ce5032a1ec4673808919e1041e01a829f003e06bc03c825f013b065498a8279076a333c3b940899112331203ccf6d1f720cec7be403584be007c03c80350e92007c03c80350112338c26481c50a59022603c8749011209a403c83b10e4a0272044c079003e3c1c74c834306923d3c3928f5e80f3007c0ca88b1076201e4b0e8f071e9a1c9419b8f4e80f3007c0ca81070112072416e877d0d7a1b4c03e81bd04ea3c5403c8f12837b007c0ca88b10762115439281bc8393007c0ca88b1076a0a2a0dec01f1b7e22c41d88785038a109203ccf1905e201e478840298052097a0d7d8551ebd00a6014801f035e06f40e488ff0cb6236c21c41c991620ec42ad8228837b007c01481af30fa0a5cc3e88b0835f06542e180358ac20c141d8841b099100a600f8029003601f439284fb0e42097c01a81af03b606f46ec9511116202dc120835906620ecc31a855122e615cc9ba849508ae1da20dec3b1075a226c1be85490f6106be03e801f00521c9427d825f006a06bc79081bd1e0500d62e188ff0cb6236c01a41bd84ee09d41348f2f1b76332478f41af84be1c943a385ff19e60f1c67488db067e338a0b9cf791e260d0c75141459ef20d0c789409d9e920d2474b401f84be00a403e81d90daa06bc04e81ef0392007c0ca8173032a00a41c1871903c248a200fc1c900fa00a40de81d90daa06bc04e86df003e1dbc37e814483c307841bb41739e163df40b9827b19a657f20a2c1ef063e006c0cc932f018a04a487484872cb615342a281452bfa0e0c78596cf1efa09c4595907a839301f401481d90daa06bc04e81ef199608a40e481e684530ed43b941e7805201f40f341ef8b8623fca6c81e782e648c41c1409d835e08a401481d90daa1b2436f81af09f61c9404e92292e0257f46808cf083c31524afe409d863e03f400d80b7032a047c3af81450ed2013412083b1013906be0ec86df0daa06f400f80290636079c13e823f0e4a0a640d7819503de0cb475383491f7106be91483b50762226c7b38cef035e4b9c0f0429983b21b540f3839d04fb09f49148297876a0ec444d87850ae509f60ca81ef065a3df41a18ea683cf076418d86df0d921b540de802900fa3394c4d82230466183413e81950cb2332cafe81e684fb09f414b819884fb3edc7c9916d1e5e57bc1688ae483b306f416d802901121df40cf86692e5a0c84bde829904fa02dc0ca8911019204a40f781d9038e239c11983e904fe57bc16c87e304ca219c35986b508ca2c2c27a8b0e83b30c8414c827d032a07bcbde887f03b25d4214cc0890efa1cf4145c5870ee509f619081f92f7a01f49148835004a373c672989b04463e7c7ec8f2f0b920ff20ecc343069241dc3928fb8837b0eac0de819503b209f414b94c50e4a0c2a13ec5c311ce08cc0f7843483b306f436a94bd053106f674481bd075a0eac16d802900fa0224b248ce531360764145877d2d1a5cb419080fd0466088c0b987d50c9e0ac42f6827d05660cec8b1909b1b42392c926914c856733946bf844121e509f63278ce5038e1bd432c96b32bda10dc44087e504fa0acc87b8d7f249a43ca159c339069a3bec1638ae0856340dc19c833b1d7a196482d428bac92626c0de83ad075600a403e81e70636536446d82b90afa079c07e802520e63abc15882c71e5d07661d6807d106906f60448761130900be01781bc803f007c392852d0b1257f40ca852904be61fc178922883771554bc041af88aa) (q (ReplayFast.packedGroup 6 0x15dcbc64607806a2ed42bb86091482181cbc682f48c1324dcb4546079482181c5968bb718fa2e92303d19f1776181c0718ac08c0f00d4c118bb48c0700d41d445fba88638722c8c5ad0b2109de2c387650c6a1842134c269051a09dc207418f8c860752004c009031d0d96004836481f7002407d40898012022203cc00900f1062e004818a830b00240c2449f8012127a197c009065d01f6004807c8beb00248a54431801210c21ffc00907fd0fb600483ec8be3002448b45eb80121ce22f2c0091b2101fe004807e8b93002449045c780121be2033c00900cd170e004978882df00240b7401d801200721a8c00906a116e600486308b6b00242da45ab80122132104c0090411168e00496008b430024c02459f801224322ccc00927a10ad600482b48b270024a09458f80124f722bfc0092cf915f600497c88af700242f5456f801219122b1c00911e5032e00480ca8ab7002494541d1801207422a4c00924f5150e004868e84570024115452580125b62290c0092dad146600495a689f700242b744ef8012205a274c009289d1396004866a854b002415244cd801249c2265c00924cd13260048602897700246f844b780123f1225ac0091c7112ce00490488963002480444ad801238ca24cc0091c6912560048e7c8927002488d447d801244aa239c0091b1511b6004908888d3002485b445b80123e1222cc009224911560049044889300248914441801244a221cc009226110de0048d92886b002489b4433801238f220dc009228110660048f8c882f0024825440f801240421fec0091fa50fae0048f0c87d300246af43e380123fea153c009054d0f2e0048e9e878f002485a43c58012346a1e1c00922390f060048eea877f00247c143b5801233b20cec0090339066e004819a876700241e143b180120f021d7c00922590eb60048d8e8757002485d43a5801240a21d1c0091fc50e6e00490b886f300248234377801238da1b9c0091a610dbe0048dc486d700248034359801236321a9c0091cd10d3e0048d66868b00247a84343801235321a0c00922010cfe0048f72867b0024708433b801235d219cc0091cfd0cde0048da6865b00241e2432b80120efa189c00921150c2e0048e6e8613002479e43078012423216ec00921250b66004906485af00246b842d1801234e2166c0091cb10b2e00490a6859300246c042c1801238fa15cc00922690ace00491388563002482642ad8012441a14fc0091b290a76004914285330024876429780123a12146c00921810a2e004912084f309e40f7427784ee07ba01ac03503290a1e8bb80b925b109f60048f8684f70024a0840e78012039a13ac6c9301109ce00497f4832f00240cb4269801251c2029c10900a5099e00482c882eb00247e2904b208e05d46f8425f80124034898913728ae364a0bac62d02e906d60048f2681ef605c004822b054e06d434480f728ca0fdc003892c848f00244a8424187ee1f72018c031267508ee36598608463226413242298cca0a220fbc0090a4e34ca05fd1c327761542001c2bd017e0c1c00187830fdd07be0048f8a808f002409180470252047c09680c9003652f47e183710daa105c31c86370892134c8498e8522820d9489a82cd095a310a0d2c009018a048c0c088b9301e069418641818012048c00d85a70302030418d85c3130e0024094811f025a0c6c2d380c10d821b442ef841721263a148a083650ce2545a0c0c1810b4e0314a7441818012060409141e788d210cc52384fd17a50006086800083c300247c441db8012010c28c85a70dc2039a0ecc0091f1d0756004973a83a70024be741ad801256920d2c0091a3d06560048f90820f0024abd40f38012261a058c009046100be0049714804316e40d6401f89f213dc059401988ba4bba004c009003e097c00c8021032a104a00cc0b1005e097c00c8009003e339446280f31d9234fc7798ef90b92041c6db91db283e0c4c77f410784e6029c77f8fdd1dea1b5cbde40f384be002400f829f054502c612f80b101e6065414f81d281e702c4017825f0012007c76491e31da502c6017825f0012007c08381951d92103c769402f828e008612f852b003e008467a82f08043097c00f8009054500660178195003e008400c94c0804300bc00c8009003e0a74c19941f004200bc14e941f3066239c0588347034a03cc017983331050696017829d283e60cc47380b1068e007c0ca8efe81e700bc14e941f3066239c05883470012007c13681951d9102c6004801f213e459c13690e0803300bcb528019034a10640584019805e006409496a5024602c6004801f1e9603cc78e4019805e007c00c80b119ea00e40ea835b073a24aa0eac02f003e5a9400c8f1d00123d2c1d4823f04be03ce1348f60816300bc00f96a5016203ca0dec03901560ab2017c02f003e3752083c009003e229c12f40b1805e007c0ca8dd481171f848d3402f805e02dc004801f0826097a017c009003e3d2cc19801f1ec209ac12f40098012097a014c1bd22c2457c35090d680130f2c0148639119e0022014c02930fa226c1da8573076200bc0ca82d6805f007c30b402987960026014801f0012097c1d8832b032a0f7a014c0290bbe14a2014c63906e2097a004c25f0762007c004802f020e00a411d88e9059613ba014c01f0052552c1d681b2805f) (ReplayFast.packedGroup 6 0x56c4ad8ab085f303443ee41df86a2045a033c15b022e019c34d8b5d03be1cf41fb85490b7a1bbc26641df8752068c09f806714e2056c5ae811707ee46f42088af282b7045c287813f00ce056c63284a91851056e28e815b09a6077c08b83512d15077e0ef813f0a3a29942548a8882b704fc28e83d503be056c1768a650a3a04fc1c483d517fe056c17c860a8a3b143c08b41df822e077c287d7a50345077e28781df027d143e08b80672f4a068c09f809b1851102e1ec93d287535e9408bc13d03922a4409f813d0752068c44c8b13022e019c6358389250e312208bc13d00ce31ac09f83a903462264589838907de27745be82ab016e206409180c7019a328c1e88a910fce13e418180d10f52045a1d4c0350d36162c20541df87022662033c067027a04fc0ef82ed1891077e01a813f00ce04f465181df03460b54421886909ea193434d877d0d721804978981f1625077e033813d1132488458981c9152204f45be8157027e0e3cb9141c98d360ea433c407f8c9a07ba033c13f0e2a019cbd281a324965a341fa8b5105da187cc0f8525156221f4a79962680cf5e9409f81a30e7a5a341fa835107620ecc19883330c7e01fc0e483ef0b3e143c17f82ed17520e740ef87a100cd143ec0f813e839304fc206981e80ff068c09f807f03922b9404d8a1a83931c54b4683f50e7a0ec419983b306a20e7cb13867d03911036206813e80ff068c1a8807f09a704fc5858ae5095315dc3da85370e950fbe34d83a98c9e184a09ec4d3249204f490982ab113204fc28783ef075219e458596af0c9a12a2287c13d027e143c4eb89d90f165ddc5bd922105e9143e00d84d32492066c0a382ab008204f490985830e6e04fc1d4867901b20e3cbbb92cb07a205bc0c2858101462d721d4c64f075207ba269c035027a1d3c205c77d032904f609f919f027a134c265840a89a704fc0d18577167e60841ed8c2889530d14251c29b03dd103618182ed14c9102ebbb8af287df467c11841ab833a0a6c7b0413f806a0fbc0d1813f190e06ac4d7819d033612e41e880e315fe1554885944b0dfe3164340816b057f02ac0d8413f806a06ac4d7819b033a010409f41ab806a0fbc0d182bf081606ac53e84a92f2620f407c8b69081a5a5cb2a8c58881b00d41f781a3035629f42548b690a3a146c06a873a881700d41f781a303565c7cbc9884310d215dc64282bf14fa2da463f8c3505de4d44a5296b718b10afe01a8c87035629f45b483ef034630d42ab8f28835700d45b482bf0aae30d401a8c87006a26bc0d5968b15fd06ae01a83ef034631fc2ba974d02ae517492a8c85107a0c8c07c97790a3a06ac334850f01a2134c26a849108ae00d41f781a318fe15d4a2e89af2e36195435b8896857f00d45b48267186a00d4642803507de068c4d78c7f2dfe193416a883d108603e4434968b15fe5c6c0ab82be87df00d4bd28c8718fe102c28e848d07de29f490997a709b2321439b90c90cf2067440d84a287df00d4bd28c8718fe102c28e889915fe0fbc5b48157081a30d42dbc0d527be19ecb1c440b806a5e946438c7f07de2da42858c850c9a555c53e900f0ba630d21f7c03507de467c64297a5190e29f415580b718fe102c61a43ef806a26bc1f7440b806a0e2c9108c58827b256c13381a3027a488430c413d84ce04f49108ab0827b00d40d19257027a1bd41c694b515890c96acc8c48834700d4641840b03462de419280e3161d0c9601a89d31906102c0d18b79064a16ac5464325806a16dc6338c83081632b462282eb064916de01a8c830816068c9108b78881700d462287091906099c05985b7151a102c5bc83d924d215a46f48c9e881700d438482670b6e2a346418c4501660bb41fb92a3237a19a4587838f0816200443491f1193d16de622873d0c622de41fb92a30b7a16dc2664631806a320c05989d3193e1f243184635828e066a0d1ccad0c6a068c54645af819a16ba31ad01b1889068e62289d3034618c6b458b0e8347327c65683dd0e6e619c0d188968c5300d4b96461f873e0e745588697165d01fe03f887c8c3300d42bb85573041185e32a81ee8a3b185c65289cf233e18645bb83ef0a3a484a30cc0351902185c65297a51952467c6538899161a055c1ee8a350cf22a2c64e8a8f0c9a174c6214617806a185c5bb89cf1902038c2d58b0d15165cd4424880528520bac6214617806a256c5868c810c2e32a43ce979e8c2f185c4ad8b0c8c2f00d4640861707b2310a30bc03502ae15541338ca7190221d41c796d3188518562c4938b2a9e48aa0adc15b0aaa0e24a894613af7a07ba1c1c6cd0d9e0e0a308c473093a0dca306c039007a08aa1d4c6d32f7907d61ab91ed03e90e0e23e829f08c20ae20ebd47f03ad094e01a825284c700d41c183a90559019e130806704c61c721f7c3ef2425182e09187aa864300d41904591837e070c2c880f28c1300d41c146078c0e2eec30482f52f4a2efc5db860b0cda2e92305c0350c0e2eec5da860b1482182417a83032f4a2efc49b91f110ca49dcb799753165a0f441ba460b8c0e2eecbd28bbf0c120bd49098bb70a1a29545dc46098c0e467c5dd4607806a2ed43058b2d174a0f6430386088c171824bd586068c1300d45da8ac1071e0ea419f46078c0e2efc304826705e9182649b86092d162902304c035176a))))) (q (q (q (ReplayFast.packedGroup 6 0x3861a7845508c612ca06cd0ab09ca1644091408181020c7c31e8dcd025a04a4244806701b203842308f9c81c3020418f8dcd025a3e9206cc081063e37340948d5081030a4c6e6400fa80205bc007818480ff1e140d8407782060364459807f145a04fc0408077029e054417a826701c1054608180d914ee020403f8a2d2e3204fcb9a810300fe03645169255173a29ca0a7c10301b222cc03f8a2d027e020403b97a501c31e2c53d40d98102053c1ea80d9027e0e2403f810302e20f9cbd2819b04ce051c07080b3268e06541df833f0aba16e4394963d0d3a07820a7c0d92f4a04fc040807f146e066c0a380e081b30204bbb8081027e0e2403f810302e20f9c51d814f0ef61bd406c4087810e019a0a7c10301020f541ee8a7a8207227c15781030e1a020403f838f076a065419f839d0e4a1ca40f0925b0a520d0c3e983eb0432289c52497a501b1040e081813f89960aba081c13f02061dd406c413f82060204386807f14761cdc0aa83b5032a05c42aa981f071e15ac16d833f033a1bd41ce87290efe14a451387d3084d040e2c380810e1a01fc00d8151055e127cb9a88412472607c1c78195067e0e743928729125614b40f08343028e087cb148a2681031bcc040865b02061364bd2865d0846137426786308207040c04097a50cba196c13386590c9a04fc157959b032e20fcb8d80b7103a56c209fc65b0102099c32c97a50cba567cbc9883f103a490c9cc843b2955040e04097a50cb6099c32c814f0c9a1974157959b107e5c6c40e95b1017702dc0ce407f80fe040c05d407f833601fc2a4814107ee067c387854902820d441fb858902a614641e6813e80ff01fc07182ae80ff02ecbbb807f15465ddc2bb9533304101fe2c4807e8177488433580bb14ee15dc3498a7b02aa561cc10469384ce488405d878f0d264c3c157469385ea19ac53b8693303d02ee910866b116a22641ba8df72f4a0abc05d83d1028e576453d478f8aca06523c2c19b033a02ac3404783889e019a3bfc03912551df699380668eeb1bd40408157071e1dec1ee877d154618d4b9f40d981024a5c157838f0a5a051c040973f01b22a8c2c1807fa33e1dd4ae1807f15311df6bd2808111320abc0ab86f50ef60f74b2f477ba4225fcc20241038696040a3bcc4d909e20722211c4230ce2196c28086768eef00f4ae690408eeb162cbd280a88ee74c7403341af8dca198c0e84035806a06ba05dc035017514ee01a853a8ee300d494a41ed806a07b2040c0350101040e01a81028b9300d42e44423806a108a179c03505e51db601a8de48ed300d45ea4765806a33023afc0351b851d4601a976a8e9700d48e44749806a590a3a2c0352df11cee01a96ec8e7300d4a5a471d806a23c2389c035101913ee01a84fa8e2300d44db4707806a270a37dc035178d1be601a89c08def00d44e246f3806a22ea378c03512fd1bbe01a891a8dc300d449c46c1806a26f218fc035063d0c9e01a83268d7b00d447b46b3806a318a351c03513291a5e01a8c8e8d1f00d45e14689806a3222342c03516d519f601a8c5a8cef00d46464671806a322a337c035136519ae01a8a6e8cbb00d4541465b806a29fa32cc0351509194e01a8c928ca300d464a464f806a30e2325c0351605191601a8bc48c8300d45b64631806a2a0230fc03518b9186e01a8c908c3300d45e44617806a2f2a309c0351601182e01a8b048b8f00d457845bd806a2c222b4c0351585159601a877c8aaf00d461b4537806a2e9a290c0351875147601a8c3c8a1f00d461344d3806a2b8a266c03516dd12a601a8b70885b00d45ad4411806a2d3a206c03516e5102601a8aae87f700d41fd43e1806a30fa1e9c03519350f2e01a8c98878f00d462f40f399ca0a92072c34919ca0ed413d83c719ca07640ce804904f60504079801b22e6232c01191ef0a2a020c07240f399ca09ec0ce895701e60ed41de8772878f0ef417880f28693149c0cd41d983b20fac1a483ca87530ea4bde86d503290ea61d481db8162076c03c43a981ce171c1b2ccc90be10c96296816f0d010c8e0f382b88127024c03342df806a0c7c140424186ca077e2448066812f025c03341a9864615a406e832303524f6c2b287bf0a7a0f82046c509089e023438a861a811b02349b941c9a76e019a0d1c5c30da60d9209fc3f70a421dfc120413dafae0f1a08bc3d32521019e08b80670752068c09e85550391045e09f83a900ce068c08b813d2d46212440281df16fa312416f94a9303e31acc098b1283bf04fc1d48067034615dc08b813d0649019e133811700ce32840add7bd0c2d045e09e81170812056c1338b7c82b7102413381df0752056c09e8c4882b704fc1ec838f02b5102609f81df0752068c08b806716f6311c65083d90aea60821d4c067027a467cbd28cae83bf019c0ef895b04c9077e133813d0393256c589411780ce04f409f811707a20fdc1f98caf18d6467c1c0815b01c62c4a0adc13f2d4e068a08bc521033a51b4063858080cf045c0e4840d03be0ea40d1855502b6019c6208653033d019e09f81df0752068c2aa8067039210b4917880325365c94544415b827e077c1d481a300ce0e2408b81c9081a056c1e883f70812509451841df83be045c20883f706ea0724208811707ee46f450d8b0b081a1cf40d197b51086514c434916e8823) (q (ReplayFast.packedGroup 6 0x1784046807d004e03cc12080f70d7e06d416280ff0f9e078207bc07d016903ce001804f806a01ba013d4ad00070d0c046807d000601bc0f7824101e6065405a804f0932115422c8629041a0144013806701fa049c28487cf0bf61254167844104ea124a027c0670c5203f40938509009e10fc408879501ee0ce41a9820d2fb103de21f88110f2a5f540fc8320809f00b419b84b50976013c106880f0bf60b3c2198275095903ce03e8003048201bc36586df03de02341a1817b056e11f415982c10562106c1f88e1c800701bc09b800300dd0236037880703aa01bc111807d064219d436b8240800708dc190400183f2088c11982370006000203ec07d00de0394314400180020ab203ec0e500fa07bc03782db01e646a43a2970d0f1e006c2d5968b02fa5c0c0ab97550aaa0e3ca89840107a202342bf40f380de03cc096819c81e707dc94b807d03de01bc16d9213032a1e3c29685870e12006c0a384e5240a04cc0cf879f2ee61d14b86970313d61002075c72504990206314806e80fb0394bde406f83b601f404089572f7a03ac037894d0d9a1894332826880df01f40ed808112ae145403740eb8a8a0bc2061c48500cd02060ed807d010252f404081db025203ac03340818102076c03e806f2f7a076a037c6d300dd020603b827d068604441a2407d80f2030c15280812386020403380c301ee01f49c2810308c6042a040c0f301021454bde40f381e603de06180f72f79042e1b9826b05ad040e24c826b08d903de366858c81e7090407980c3af7a03dc04080c3020614540338269238604a2081c1350cc61b9a061c0f701021b4c06140f78c72020446a81350d9e237a040c07700f24f9c46a808880df01dc146829f04d20414233829680570c0c3b840038102000c01586df0a2a032407b824a8057020436986c70dbe01bc05883eb036a0d0c2a181e100560552037c08100de144407bc067238602d61a181e108c6116a037c0810dbe000c36981ef0d8e1a6cb4880b508ba01bc0da854303ca0782070c26d01ed01be19d834f075a0b5c2e2826d00dd02d603391c30a36038408184ab0c5a15ec05a833b05ae0af4b3a87f904da5ffa05ac79b1fce0b1c16c400381021b4c0f786c70dbe08ac086800300ee00ce1a1834502160dba001c69b01fa14548e1806701c2040c05a833b06e611cc3088033000502d602881af075602d423441af857a472c7594175893202d425a410d81021b4c36f8078818704d446a81ae81030204061813b0482032412591c311ea048a07bc5c50ec5030e040824100ee34dc2cc80450156030c0df91c328125f6cb2d40c3810201dc69b8599233e1a6c12580a10dca03dc12580770b320284153863f1a6e07bc12080451212030c1ac869903cd030e061811106f20ebc1b585ed22d1030e1d583a50736515c1d140818d921b5410d820b063e07bc0ba845d04b6082c18f807703de0a040da810d010210cc149825e810304340618081096212d401585d105061f1442783068187515c0614281863e1a6c1bc8439075e171470e8dc710a60c4c3e382df0fd60ffa0bdc2b3053e08341584175841605d42cd832282eb0a2c1058a53063e1b240ba82832426079c1ac85a1147d05d636482412386082c0bd81ef063e1a6c0ba825f0af6467c18f869b03ce0d6414083ae85170904022859300ed05ee36a817b0645082e12080e5061d00061bf8137055e082c1208001063e33941264001826e467c157820b032a1b540f786c90d360c3c000827d08ba079a000c00104b70d3c1d6843706b2387441d88510936213c1b9828305ad000612d841706f212cc70e800110a612ec3e382930fd612da12dc1e100ee14bc428885323aa1f1c42387eb0186168416f836a8187164c2e282930506097c06183fc84170abc09b869b09b21b7c36b86cb05660a7c15881ef083601442f685c504b60c3c15b8e1d1b8e214416e91d529de082c1a6828b076e0a6215bc0e50b85096e2f6829f0d360c7c12d8281a2d20ffa12dc28105260b7412d82c0855f04dc18a831b055e1b7c09686d70a2a0f7c033863d0b850abe18d831501fa04dc34d82410c7a086c159829f05620ae420784650b9600ac601421b863603240ce4201869e10dc1ac97cb05a104de36d8194820304dc08080768347514c2b2413182624f9c03b415580a205462f6820128a1053e39e8564814303240a8864300ee0d141f580a10b1e068c1a1857d00561b4c179828f0612053c0f085cb26761f143e691d5106e20e4be981b5255a106435282b729d653d48c0414f819205441a2807701420d0c2be86d305e603340d1864307d64c6c22d814f08ba3b8a0a7c6d32bee4a9a050c0c902a20d141da8077007202840a782cd0212249c13e414f8d9a00e40aa95f08143053c064821b00ce028409f88990a05053e064821b08b6190c1f58151068a053c22e8ee302a223ec0c7421b807205441a2807712ae11ec13e8109059a132caf840c9833e048c0c780c9199202c2064c123019216720c7c18f03a5084e23684970615068e32184270e52068c109833b042a0e8a109c21b041e0fa20d1c2c907c60844165419f818a048c3af83b50daa0c340ea415d8c9a184a0aac5d529ca11dc00d815d0379054618f829a829f0fac10981e0827f09f422d845f03c104a61c181a2820710dc22084630869) (ReplayFast.packedGroup 6 0x1f439f801705ea1f5400781a10e7e09940ac83d30e0e159439b83751bee484c1e8851d028e13649ce888d24724fb4416853301024e3c329407d8cee005c92480b32f6a20f493b82f507a65c1428e40178e7a248c007c01701f2003c1d3861900fa0bd408580bd014a1c24bd687a50a39003e03e800f01f2042c05e80a50e12005c38385870e5a1cc437685d70e7a5eb419694c30cee06b409181a70bb6065a07fc78309a103e608580b30aee0994a2e88412472155403e82f50c6a4fb203ec00f002e029438487070b0e1cf41fa968d0ae60ecc28c889b024615fc43984c702a6059c2a8400f814a1c2408580b3002e15dc383800f0a3a01f441e884101f248e437582f50e7a0fd4b46920f24660ec41d9863f017a194c199826501fe15540ab92df0c321bf41ce8683246101f608580b3002e5ed433b40178216005c132807d0216608c059407d801e0994083810b01665cd441e80f9081615540ab8841247205fc5d883d107aa0bd41ce807d0a4903f607e986e846703f4a71422581fa5eda111c0fd305d026607e8098819f03f4067421b81fa147a07ac0fd01e9086607e9016842703f4193413b81fa0c7a03bc13b00ed04e609c807682eb05d403b4083810601da049c09300ed048e0918076841b143403b4121824201da096c12d00ed04be0978076825704ac03b420b84c201da062c0c500ed01ee03d8076805b00b403b420189c216da092c585024907de113877681c31aac07041e78432515a0f2c3ed0ac1063e0c78088838f08943a341af825a100a033c48700cd06a62408066834b120c033419f888a019a0c0c50700cd05f623c806682f711ec03341758a12019a0adc47500cd05562388066826f11bc03341358c4a019a099c62100cd04a62218066824f111c033411f88fe019a041c08300cd02160428066822f114c033411188a2019a085d7a50149041e05297a5002e09940598577001e01dcb9a88412472042cb148069028e000444b4017817a0652007c0a5001e5e94059400f8952003c17a801704ca5cd44248805022e2d5a054c527032d003e00780771706056c33c407d85b6607a007c00f04ca005e00b8194801f0294bd2807d00ce12a449480a501665cd442488052ef6003a03ec4a9014a01ccbd280b32e6a13f41c7807c814b1e3c05284a907a6162c05481111132099439b811f1132099430c81570a6a4b7c08387ac823f584428e411183f202941e987370f1e226413284a902ae162c05480fd0a3a56541f2936701d64f7c40985350a7a1c0c38086530f86224c3ab86690ce619dc08885050c4e0db2088c6f90dee03f4033871d05d10296088878f023e22642c580a904ca055c1c780a500ce20b491c87ff2f3d02963c7889904ca047cb7b8127071e141422780a5080a19a43fd985709a9049e3c7889904ca047c48a838f0b1602a409389f713f21e2a093d85d0a7a4b5208fc78f11325bdc1328157071e32ec08f92fb024e051c29686f50ef5049e44c826502ae162c05492e502ee4fec299806917ba59fca91411f913209940ab858b01524acc033411182222e443c7889904ca0e3c39b92cb080a051c3fe852d24861bd490d857917050446b128b90821b5a2c03b40a399ea19e40c2842301463eb2085c38f263d041eaca851c8207168c19683f51651037e12a870b0432037a07fc65f2d1903ee313806681ef019c289807681e7144403340eb8cf606a205ec0bd01d60e0444f82f481d71cfc2b2876b00ee02cc075809b189903ae03b80b3003e5ed44248805080a0f5417a839f0682130428f40e981a6396a03ec07d1081036607d81ee81930d6cb3640c18e4603aa046c12f046a0c7a040c50500cd01f691c9289272605da03dc0d9033901be3979231282d01467838d41020a3942027ccc9031d011e1178fd68043008418e8fe90ece3582017cfa71f521a847ab402d862a00b436a8047005e0c5418d88ff062a011c01686d5020d011e016831b019100b6016804705460c52023c02d062a0c6c0d288ff07bd00b60168cc9033900b618d85d9062a104c0c08046804f481435b4003868a0d0c10f81e0800301f40378003004e36c4120812d0c5201bc013800300fa36c4120812d00020c7a013c06f0006009c32b802d0d8a07542ea890e805b01bc001802700fa090409686cb0c51009e037800300fa00b4120812d004e03a4020852a805b01bc01681370c5100b60378003023e04b4013804f03f208b466481ef005a080421b869f06b100b6013806f000604b402780c10c5633240f7822d03f2047c03e8419005a112424a84550d3e3f1a027c0c9032900b60f7811f025a09f424b82cc804f00b4013806f0c52009ca5e8002805b0fac001806f03de0cbc13882dd005a04b4148402d83de09c4037807d0006179416e824106261b6c109811f0c51000e001802d2f7900d607e86288007000c083402d800601bc013802d0dbe0f7a016c003004e01bc03e82410db60f7a013c07d005a01ba001c07d00de000c013802d8dae1b44120402780fa01bc0408027118a0902013c4d900de0b6c0e380030c8e009c13f87e310ce0d0c04684bb00a201f424c802d01fa049c19b804f096a05d4231820d00f61e348ea94e70d69009e0378343011a000c013803500fa01bc12085e10c5203f4093849506720d4ca8086bf1caa11aa013c3430006))) (q (ReplayFast.packedGroup 6 0x2174014819d0526048c02f877303b21fb42c741d985260214091405f8fa6179c025885d005204d40ce80c70526048c0df81d90fda04dc0c0818500be093c39087e929d9076609a81bf030a045c04380668053076401485650e12161c0ed85e7009621740df81dd03cf010c0c241dd83b200a42b281db001e067414982a1020b1d743ac402983b2076c007819d0526048c150802901b20414262821a820b076c007819d02460a840ee81ef0d561ab48a98e910fda04146cf41dd833a0a4c14641d983b6003c0ce82930542179c025885d2f4a484c04081d90bce012c42e819d001e076c909808105260a84291875883b706742f3804b10ba05f4149804f0245076634a802883af07ac38b84c906ce15ba0e9c181001d074631d85f90b8100b6016800e839f1b7c00741c3846e084a0d9c1b3038612e40ce41b3836605ac27741c7844a1b6406141c180120ebc352843882871c640a141338266060400b40918e3e17cc048401f801e007c28089e2831f003c00f84ed03b9059e18781cf0455050e390842482830174078413f81920cd209cc01b0286059c8fc4109807603f2080c69b042500be0178344818b00e407e8011019d00d634d8034817f00a4371800e81631b240ca408584fa013c03b84fd09e6312c1758344809f02c404280bf00360214058804f0b5e08e40ca8725018903862a681a8818b07640a0827a809f02c404280bf018e013c062813500ce1e0c07a40c5a42602c40ca827d001e007c28084ed0ce232c418187830e52077c7ac894d0d523d6a05fc195022e021c3948066810b02c41bf9213019a031c001819504fa011c0708101030a021439480be810b484c07081ed00aa02143f38ac7018a2cc2080c27d0006484c07081852426000c13e84f701c207b402380b106fe033406381950e5202fc02a80850fce2b2c59a80c5a50e0312058c0b101f602c4909800304fa04045e9850104a9040613e8133003d03864a184f7127902c60588047068902fe08b80131eb2339c13e804f03be351c489805d129a3c8405f8f5b03ce3c1a058c0cd0162004c043841d009d02c67d0818480ef13cc27e867080a7484c2b24043822e473c033402f805e039c66488d5020100be021804700f207540568661005e096c028c135001d010e023804303a602c431c97bd06e21874028404383b650c42f080890086217409f8667000101462ef813e808f01440019213008e01dc02940c5975613dc5d7407785d62eac5d7806589ee09f2029c051008e000c90981ed04f9011e0ce8047024501460ce864303de000c0ce805100a6048c332863d027d014e13e86ad09e613f4273800f17a6142c5e8405180a2075c0f04051833a190c300825b00a2014c09180c50cc2063a029c19d0c86180412d8065031e240433182f704fa06d402982cc80cb0a241844051833a190c300825b04da0074091827d036a0424a6a82cc803b18bc0704003800607e4028818f0ac6007409c81f904c100be01793231eba1ab47db401d8006014400e82a713ea01da00ec1f9038e190c00e80030e52070200ec065003a07cc79241c7800601dc02889f5054901de0fc801d048e09846a38077001e0c040e8407783f2007400181c703ee091c42c807683ef07e4028818f000607dc366856283a301440e881f9031e048a0fbc01d212a27d400141c783f201440c780030d9e158a03bcd271a8e5f4403b4139827207fc1028f06827300743fa8f2080a301440018139038e1ca40f9c06525c63c2a0e3c0510383007484a413980a2007484a800300a2019400e87291e49019600e80651e42083c7814065840607f47834051800607e4114819c803b000c03281f9000600740288859026101962fb81f929f9007600185f703f2007478380651e9e0854a7e8d4680cb007467380030bee07e4a84806503e50146bdd8002809f34dc09c401d83f2067400e8047809e02c200ec01d03f2067400198070bee048ca7e80510422083c6a5401d83f2000c2fb9803003a000c73581f9033a601c2fb81c1076218142ea80b1024601441088342803b07e4683800383f207dc1a28003084e07ec431801d038e016427d94f10441007600e8003084e0d140fd886303ee011c001834503f6218c0e3832a83f7081c0fd8f14803b00740fac28f033900761b28003803a087c0fa81f7000606741448047065500760fc801c843f09641a241f5833a07e40fb8345008647842d2825f03ea099410f936483eb16a42d281f484cb3cb41028d5084bf0d140fb81f9083e09660da820703c108861158d3b04b5071e0fb81f906ae071c6848426843b47ec12c41f784be08747ac8f4f044207dc6a342618c86067212fc25f06523dec1038f2484bf3d646b58f4e83ef07dc8a2425b872a096a10ec33f043a078212dc6e5001d06963c1817503490956099800e846301ec05b80cd018e0be44d441ad8246065a0d3c7d3132614aa0d0c6df0425042e0078133021505fe106921282c3099c007410b8302041e3c181a881f30c3c0074005894a12842e7842f000903de07b9212802f1e0c033400f802e003c3c740bd82c2228a059c2f70a71003e118800f249101f61b49888801f01f400d800f071e37dc0a3837507a2101479987ff0e421c9491c832502ee01a400040a5a39e026203ec00f014a488403e40a580f6003a03ec00f0342) (q (ReplayFast.packedGroup 6 0x44e054801b02264dec0af83a728aa06240a481bc8227006c135802d09fa02a42c4820f28da099437e885d0a5606cc0a5811304fa091c11280c704dd0996107852901ca0986010827c8463043c11881610b7908c605480e304c20584566826b005a2c6c28b80f9121615dc57782eb04610986130816116350986135802d2f6a094e424880504c108c6135802d2f6a212440284f70152101c146839b07a2006409b82650462094c0f7426b841e043c1358161164909ae087820f0c1609ac57c8ff7112620141eb802d15d60bacbcb40f1805a1e0c099810b007e03c2135c10f041e02a40b5870d120601fa133c70d02d601fa089c02d01f200041dd989b018a087a087c0e30153132c05440eb853a0f041a382ac8167014406140a9841e00b40b080a90c1610242de861318fa134a054c161005a083c0598b25156e2c5c07584d909c213cc58e8255002e042c0348aeb05d6034caca97f1242e1e8c1bf8af9022648c405b80a881d700b41078b17164a0f7439b9853005a09f400c820f164a03ac57581d305d61ac41348f6100d205049c240b3805a02cca76810f0599091e0168079018a0002059c02d04d609f40e994b9107a49dc2a98161048e09b405988dd11c22aec55584af05d61054ba9801904d23d547b087010e0619cc001843d02823e6c7ac40b384fa074c2a984ab01662bbc47788eb105e105438087030a960e62059c553005a09f417580d304ce02cc1348f6084db05840168b1b15665654573426b805a058427b8b1b15660f747948ae684d3073c0be802d01f2006410c85c284cf0f6401680d304fa266c0e793d72cf201a405b803284cb11f40e7846884c30bf4016425f844a09f212cc04510ba178c296402f84a2092402c80fc805b00b40ce802f0245094e24e833c8113355c0a08d50805f0004095802e80f301e404494310be1092e30986850aae1a2406e84e2848f59dc55583db157503ae5758b1d01d62c92078c7e901e108de3b080d68467160c2c380d6845703ec0a8c117018500de7d18f611e6a3c747da8e63057600dc0a841c38d36070a114c69b0b65088e34d822284431a6ca7b41c78d3608ca007c1c7001d04ce099800e843f10ac007421b8d36086a051c69b0145007e34d801e831f1a6c0c740538d36014a0b3c167001d02c6058800e829f1a6c0a742158d361e3a072c0e5001d062e34d818a842710c400742118bd6003a107d19f001d081e247800e840b1a6c3a542038d361d220ffc69b0e8907f634d873a83f75a5c00741f78d36570a0f9d32b001d07b6476800e81971a6c06541eb8622003a0f4c69b1301077634d8ffe83b71a6cad441d98d3647420e5c71b001d07063dc800e837f1a6c43541b58d3657da0d7c69b2871068e34d95fa83431a6caf0419f8d3657920c0c76f001d05f636e800e82db1b6c00741418db2003a09fc6d7001d04de369800e826b1b1c00741298d86003a092c623001d041634d869081e70c5c00740d78d36159200ac5872a99003600a800d01f9035606b80d30c8103260f083450d4a1062047c00703d24782037c28d05661abc15c4063a39e03f202fc01904f9017602b815f0131012606a8410805305b4a1940198032008407985832b86006401080f3001e02040be8027249205bc2c186950ada592a013c1e1005207ba010c4cb00ba0064024804b026e0074010800f0436084c01585850456009c02f86091e9d017e00d825d2865009e00d8603004e03241b0870d04ba0df2010c05d0096008400d8019033e04dc0c0805f0c061c34031802701920d840b7839680c7162459994ed19b9017e00e83490ab5017600d819d003a00640bd813702fa012c01080490252067c02e805f095616140c0860f001e072c0c2819b00c6149c125954b050615943ae81250ae2068c3a781b5011e0b4c2dc94e70bde1f443eb87db0ff2469c33f862d1e89017e10d830f0b1d0176063805d043603d4187968680bb031c00d805d0b0a12fc2b98741039501763c081408093006402481810b0a580a024c19d009600640bd81370bbe086c36b86d3290653b42c4844d015603d400a805d03950086025801902fa05ec00e81f900be012c00c817d026e05ec00e8049003a00640bd817d198e00840fc8137004d017e42581a101bd01260fc82130dbe173435d802786c6583a00cc04b0092007402f8225020a0064063948f0b5216b418b85e303360a9cb3380450b0a052c35b826f08ae01bc9b4835f2c56050c013406f8ae223443b7806f084a0ec41b083fa8033007411588730bbe0062082c05f0dbe1b74187819d291e178c94b825280bf088c024c0490bbe127c42e40498096012429385e3291e065a025c123033901260ce801b0a5a012442e85a90096017c119931b0296160c0d780c70b5e4924137845700de115c196832b0ae216fc26b8713240901be09f806e80bf1b7c924404b8b06007411582a7008a21742d385e30096142cb5a83bd04f5012e00e822b2492599c0078105003a08ac022885d2cce498c00740098382002435786a7086900a634e8418803b1f4c0fc804b0bce06fc42e819d05420a2414980c700521a6c09a805f11a21ba43f68181017e048c0c294831f8207647a58fbb1f6a007479a41d9802602fc68790dd21ae35f481a92050a5e17b42fc885123aa53bc1a594ed2042132202fc5e70096) (ReplayFast.packedGroup 6 0x840a080b4801700fc030802f000e00b403981710016086414f402f800e00b4039820f007201dc2aa8577261a212496b80b9007a0452005c007005a00fc039829f01f2002c003802d007e01cc107803900ee15542bb930d108248e497f817106be16c40a381b3007605e41aa8429005d002e016800702e200fc0068065039a002c07e4059800e05c402c802c80cb0184003802d007e01cc107803900ee05c41128d9d00fa019482a805980b2089c11780fd0076158203ec007005a01cc107803900ee36740b880b9018a3912032c20f005a00fc11281f900c20d2c01c8077000e15542bb930d10824bfc41e882501f207b486881eb00fa136c032865080fb001c01680730072193c0f185ed260d01d6003802d007e01cc1a140618072001c016803f0aaa15dc986884925ae20f42ab80610d2e56543428075007a5c3a03ac0390aae083c01682e70e721a3a030c039000e00b401f8073041e01dc2aa8577261a212496b806107f248ac0d980d1022a02dc0cb40618072001c0b881fb049500fe030803e809300e401680d50092193a030c70903020954395405d83a6072201fc0070aaa00b401c8577261a00fc030805d003620f412a9231073a01f4aca807504ce1a1203ec0070aaa00b401c8577261a210491c85370a5a051c9fd4075805a13dc132405d8036001c2aa802d007215dc986883d02e201d4aca88c9030e187c2168491026614b4456808700b901d601c8007005a155c2878c0f0129018601f848b000e155401680390aee4c3441f881d0d2e13dcc27820f04c214a201fc03f00c216141d0406180ea15dc030804680eb00fc39b807e807f01d401f857703a6011c03f80070aaa00b401c807d0c9e31f44648641102a187a03ec0070aaa00b42bb930d107e207403e407f807215dc0e98047000e1554016930d107e207403f403f807215dc0e98047000e1554016930d107e207401f807f8ca201f63ad80190a5100fe01f86ff005a074ca76857709b2001c2aa807c807f00e42bb81d3008e13640038555005a4c3441f881d107a209412a872f06fe00fc1f08651091a4bcc3ad844b0a7e0064ade80c2807f09540e9802d29da03442bb804709b2001c2aa803f00fb221c1e881b30a5900fe0038555007215dc986883d104a14f4382803f269a187c1ce864480eb001c2aa802d007215dc986883d24ee018433786970aae011caca80ff03921a1407680ef0cd21d4c37f80f080cb00e40038555005a232430f90d105ce07cc322406180ca00b2023c02d00721a5c34480db0aad00fe2bb8007005a1bfc2a0872f06fe54fa01cc039000e0e3c0ca9335067d00e601c802d007e0bdc09d8344807f001c1c78039007e06541a2833f008e13643928264807f052c00d819d0b5e001c1c7828301620ed40ca833f08320c240b681cf03c209f4390808b240a0b32012c197018e033407c81250a5614b401281cb0dfa1fa4a478111038a070412d403d81a2205201cc01b007203e4016820f02de067445586b7010a006401e808700ae08942c2820705ca14a201ec007005a0e3c01c801b033a02dc455814701f2083c0b786b7010a03340a58019007a163c26c8007005a0344a7681d300e6446201ec20f005a1f9c13781bd00c208940594039805a0bdc003838f00020cfc11f83448027031c3f4401180c600b2003c03900ea00b408782190152006c003810b007e0264005c011002609ba003c0a9007201d4087805d005a086413580e1000e0264005803d09d201f430181e480fb00f42c4802d02d61c342a8815b02e60d5448e81b6800f006c03a80a9000e004402a87dd07e602a403a80130072043c02e8603034e079202ec02d0b1206cc01d809900ba004c02d81a70aa21c3403e814304c501d605480e3000200e403a80e50d7a067405480c7019a1e0407385c70e1a01fa073c03900ea067406380a9005a09ac07286bd019a1f9c068858107a2184c27b82310e0a4e7420a888f0a66154c41581332ce6192a072c26b0aee067405b80a9005a000400180c7019a239456387e709ee03444d482eb157d01d601c826b0152162401682db01ce13f4089837f027e180c0b5870d029215a403a8d4f23d205f40d380e4829300b413592c72f0904fe13580e7005a13f410780a926da02f412f411381524d3c135802d01ce13f416d8039022604fc2b480751a9e069c0be81cf0b9904fe135802d04625e141ed886082272afc2698075071a352a073c039046209ac054802d0266039c9a7811301c204fc26982532f2504fe118826b005a04fc1c9864a827f08c4135802d0ab219ec2a3861281cf04cc01c823104d600b4073810f022715a455f85591591039e12a80390152039c9bd936d10fa540c2fa82550fa65b540ef80c3039e623a073c13304aa00e4016826b0c06038407387d303be073c0ca40e7807202a4072874706ba06cc27440e581be073c32440e189ee13ac58a40ad84260ae2046c1cf011a02b205ec15f15a602f2056c13f07bd00e601c819c809f021c0704039841e049408980ad015200e4063802d0362013c09980f501c3045c115802100cd013e0928113015a02a40d880d1007203e405b826b005a01a402784d91d1a5e4a01cc0a9005a000401c82bf019d02b600d80a902ca05a42d780010072006c054816902ca16bc3c080ad01ca039c0ca81cf01c1)))) (q (q (ReplayFast.packedGroup 6 0x12054c0cb00090276ab88004813307a4002409583ba0012047c1db000902360ec8004811706fc0024089ad660012043d5ff000902160da800480ff2a74002407d835e001203cc1a3000901de0d0800480eb067c002406d8f120012035cc77000901968f8800480c34d24002405f8eb2001202ed4e10009016ea03800480b34aec00240579736001202ad4d70009014617d8004809f0c0c002404d85fe0012024c2e30009011e3368004807f1aac002403d8c9a001201dd1eb000900e626f8004806f13c4002403389ea0012017c4f9000900b62808004804b1ad4002402389fe0012010c2ed0009007e1778004802b035c002400f8d720012006c3ef0009002e00284d909fe063c00f800b0f061c5439e968d07ea0ec42cf868d0d160e7407d8333066217048e681a9024e008a005c0050a0213e427f818f189619c43c1800b07b22e040b580148017001427c85010ce20c0c080813d2d19001e0828005801a001c2aa802d2d46212496b800b033a066c00d80b70a4e003c00284eb2d3e04540348001030a045c12a80c2800b003c003802d033a02dc00685552d46212496b883f103a15dc00586f50072008427b945f04fa0454017807300da01ac96d81d30ace06440c98711000900860068007005a00840cd81470016149c2aa96a3108248e401c8032801f0034003802d0042066c0a3800b0a4e1554b518841247200e4012800f00671a1434481571f66042a007c02501a200340038555005a5a8c4209239041e066c0a393fb0016149c00d883f0aee1bd401c84f728be09f40c2802f02ae4c5c0698fb300d2074c08b82a9001e520a017c0070042006c0cd8185001a051c2aa96a3108248e49f6819d007210b4320825d0e1a1614b0a4025804212ac024402180161bd4003800d0aaa15dc986883f24865c740168007001a002c37a8161003648840108555007215dc986883f02e21da4359869719f213dca2f81470a560064012402180720084370802f04ce181a017c021000e00342aa803902c2185c46485368043001c0068555005a00e41078577261a210491c883f00161bd40b88791005e19f427b945f034e180c9fd8147028a0084295402f805a001c038800d0072083c2bb858902c21c340b5802f0aae011c173803300ee1e0c2a84033800e00342aa802d0aee4c3442492d7007a0462017c00d005a13dc00380710aaa15dc986884925ae2054068811905b6000a006c0330b0a00bc0068039041e1b04005818500ae081c172403382c200e410783cb041e00dc01c861b0ce200b49108032806f00e4107861b005a19c400384cd02c2055c1e582010a4100ce290811b078d00be01c820f0ce21954006800b0dea001c0b8802d2b4607bc44185dd013a0dc441086370c7218cc3ad821f0c36031402e400d800200340058039000e083c01983c7005e069c37d83911a961c943938ccd0bfe037a019c00d0016001c1c28d4b0e4a0a7a017c12501f2002c37e8039041e1b041ce8251049e023c0c2400d8072083c3608007005a01cc03882550df6013c0c2400b8072083c00586c1000e00b4017800d00d201cc03886fb0a520144000801900ce045c0c2402f801600e4003820f070a0e441e386fb02c21ce2006c5290a5a051c01c820f001619c42bc8007005a10ec00681770f5e2074921802f0caa02e494784a6805f00e4107800b0d82006400e855b076a06140ca82550e42010a008c65505e207ba006c20f005a00e403b843b001619c40039289103e56ec02f400b80ea00fc017800b003a14a2005c00b000e00b401f8073041e00e403b85770b6a49bc4b88147087614c2005c03f005e001c0b8802d043203e402c80730aee0044005800d042209241bf926f028e16c2006c03f000e05c40168219047a0032005c011041e00b401f802f0042001c0b8821901f20164039803900ee15542bb930d10924b5c05b80cd022a03f4068804d001604a401b800d807e001c0b8802d043208e4399400b807e00b40038171005e033407e805b041e00e403b85550aee4c3442492d700e602dc08a80d10022089426b848b0ae200ec01f800702e200b410c800d001600bc039820f007201dc2aa8577261a210491c92ff0066180412294b7288a1582019c0070aaa00e42bb930d016e03e441f881d017e191c0798277094a1a5c33e88c90aad0046107802d007e08942c2802f0042001c0b8821901f2003409a8141026e183407e805b00aa5f74019803b0bd2004201dc0070aaa00b401c8577261a00fc02a800b005e05c410c80f900e6210491c828926aa0ad42874033826a00b40038171043203e409b860d01fa0154107822500b65f742c2800d02ce00463e08010805f083c016803900ee001c0b880010432031403c8235011a02b2005c007005a00fc039817100c2002c14382db00f2031403a400b807e001c0b8802d001601d402c82188017001c0b8820f005a00e401f807704fa09a403985550aee4c3442492d7001600cc6a180891a8e02dc82c81148017083c0168039007e01dc0038171001609f41348577032a083c016803900ee001c0b8827d00e604d409b860d01fa015479884110792066a005c03f00c2002c01d802d041e00e403b827d005e001c0b8802d043203e41078225026e183407e80ef102900ee003802d00c200fc01c800b005e01cc10780771a9e) (q (ReplayFast.packedGroup 6 0x5e00e874f005a00543c18011006a005c0d48079008200bc01980930c15010604a91570082025c0824035803a03ec300874f002a00d40198041012a0182020c1010056434201ac01d0022182c29080d3008e1cdc058886524ee015c3ab97ab0999004e0338019018500463a780110b1201ec02192131bee0aac02080b7244249240318013005a031402a803502de00643f38781023a03d40488150806b0ea40658051006a4362009c01100f6010c15580b72442018c2c48171002606c4bfd854f02d2042400085ae80c7007437880e70d45004e9098df70556006c00e807b0226010405580cf098606cc1e880130dfe53fc39a8755007a15e43c3403f803a0f1c290801f2e0a011c09d4029803a00bc3a78111018a01548ac4011803a004401f804301ee00bc01e80290c8202cc3274029803a1cdc2bc80f7091a038c40d8029024900fe00e8011006e00fc08a827c807f0044909811300a500a605b82aa802305c43a78585007e035c07f802d02fe4924008849f00c61c6409c40118e9e03fc016817f00e61bbc2c28011001a352c0c2838508ae00a42164061803a05d40d2807900c100fe3a7803f005a03fa01fc03f008501c608b827c807f00740ab8585242608340398071028e3ecc3d987a7033a02dc04f82db00a203e40b78019249214a435b80b90e321c8c8e78d51007e354a038c831032d00b60409212803b0074016838f00160cfa016c00d005a132c47e8b172426492400c81850a521c8c38c927d016a054202dc6810e3214a2016c00d0096016c0168ab3003a026c573402d801a00b413e80192955016e2c5802d04fa044402d815f017a002c0c4405b803a15dc02d8849100a162c0278195002a492c57a94a915cd007600e8053801a012a021c74f01fd007600e80530d0a2264910867d0a76007402986851bee051c337837507a2010c90986971132184c0ac939d111a223c91c8869105a05dc040806900e21a2434780db01f6061400c815080a7010c34b801d1132184c0ab855727be461c02c4043af4a0076338802d00860054029867d01121a1498786130a7605640dd814700390226029867d0ce215dc056855680a719c4016804302520054b4683f50e7a15cc30a954f0a32155c2b680e90d090076338802d2f26210491c834b02b200743b6882c803b19c40169793107e210491c80530f221a3c2aa817124860d2c07d80110a76020c9aa86f500d214ac04480c1003a09cc7fe40838e5e1ccc384801480a715549f64043802219c401680430dea03ac39981530a524c6c15c40438ce200b402185550c2652acbc9883f2486022400c82b8808719c40168595107a20fc93b92430112014c33e80430d0a2ef434b97050aad014e33780a2808703f42ab402380ee0a14081400b832a003406385290032014c0ca81290e52031c0068529003a006405292970016180c041823f0b2600340ca8721018e14a400e92970016180c04181290e5200640c1801b0b5e010c011827c814b02e406c40838246082c054400baf4a031c2948011001a00641ce804b001a013c00581010735011601e8b74802302fc00880c7032a1ca439080d5024e04a400d80a48023031c0ca87290e420044094801b008a020c01e8127014b14a42968153003203cc0f34083a52e184a022c02d0e4204a406381711f5615544209239008a14a42968153028e02949f6839d0cf90116016803d024e0674294827d02de0112008c07b017e031c1bf80110ce21a1494b852d1d4a184a008c137032a1c8439481290036031c29480110106010c0008018802300440c24137817e01ec063813d018e0dfc33886850aee576c2a992970a5a2104b6e8612817f031c44c97a5026e01ec0bf80f7017e04f601e81398a5214b40a980f38b2e07ba05fc6970c261a14344873702ae02fc33e839d01e61a3a052c6130d1e029403880010032353a09bc0c7032a04a439092130a52226409b801901020004084d1cf00c604248d74137822600640bd8000824f0ea40f740cd81060542063c7250329030608b81368133177401d4045803201140674095833a048c09583a90196455a013c0c1024e0254013829b0339025600d8099012a066c1ce85c881330aac0b79213019a08ec3f34095812a026400d82ab0526031c2fe81d707f615ba063c0c7019a025404c801b0b06093409e8561060a14ac09c825902aa07448d1413d818e033404a80550132006c2c185c904ba484c0e884bd0fee0dec1dc8572824f0a0c15540c1824e08b41219213003214a4060924882774b3c03240798bbe01e402e81c8826f044400c8783018504d63c181108267044413e4005846e0012094c23300090326064800480df01bc0024027804e0012093c1c3000904969f88004823708a400241178446001208ac2210009044e0e3800480130024002411184360012051c0a3000900d601a800481b30364002405380a60012080c1010009043e3bc80048217053c002410582ba001207fc215000903f63f8800481f3062c002402b80560012079c14d000903c616a800481df0b8400240ed88420012073c38b000903965fc800481c7432400240e18f92001206fc7650009036e3a6800481af1d4400240d5840a0012069c2030009032e0ff8004818b07f400240bf8abe001205cc1f7000902ce2e980048163525c00240ada6a2) (ReplayFast.packedGroup 5 0x7401e81ef005601740068019005a02d409780c8805b007401e81ef005600ec00685bb003203340c2402b803a00f40f785dd0baa002c04140238e7a008a014c01d00560004014807b0556013c03a8344805301ec0168077010a00a400a8709001a4a8c1fb856f011e175401a837f010500d600e8001009e19a403292c310dd00b600e802b807a07ba014c07b003a0004006803d009e06ac7dd401780f2041a007c017001d0096050819c80371c2403e4011803a03740364001803a0004006801b0022161cbd287090a4200f49ac84cd017206140ce9205070e048a008c001001a00441e59213003213640b7819b2492006c014802500b61032014c01d0002003400883cb2426006444c803d00160aac2c1801b0e8202e429481851efa0b9412e8768804b0074000800d00220f2c15580b70af200f402585830ae6122c252882325ae021c1f0400180020094014807707521cf40fa8102805300041d481ad006a0004012870900520264045800b0e5d00a60008633005200041d4819705360322014c01d0002191c30080fb005200ac0728017802e21b2014c001075206b2012c0250a560074000858b00660ea400c85df002a3484046402580020ea4025802500220f8400e801101e2212496b840d006602ec0434025803a051c0008647002201ec0d983f30d660f8403f8651017a16f43b48cf88003067400e858b0052007439e80b7005a1614000857501e220fc40e8025024900b600e80010b1600cc0994001803a00042c5803304fa05d40ce8123032a0754094810b20e9000600e8033000200d404a802d02521cf41a887090ae606740cd91cf015e1ada01ac01d0b1600cc0384001803a162c0198071003a00cc13e8001005b00742c58029802a00f47dd4001800204b40ce4001803a1cf42c581150b0a15d4aed884310d220fc40e80330002012c065800f04f21294012c48b0ae500062c581150c0200040918131098a017a00fc1170269005e94d80f08023005c00f807b004a132c00e801109a6182c204868724f20162012c01d003e01ec00b80370022226402584d3020a10240248047004a4b3c02c401f803a005c01b80110052226426981050e6e011c00f80250086219438292770b8e015c91084088053007400b80370e9e005408b82b8802f1d3c00b805501be00a407b80151f7900a600e801100522264269806b0c9500a63a780150051005e016801702ea010401a81630e1a1df201ac041007e00742ba803d0e6e00d428780511116490cacf874280a31c1495a8f692f561042021c01d230a019201ac0350039010600e801109a6182c01ac047003e03b407783cf10c9))) (q (ReplayFast.packedGroup 4 0x74000803d03de001404586370c7216ec2ea805d0012003c0148011005e00cc01c810f170e03840868b1c80230f141cd83190b41001600e8009001e00f40f78085001a004400982b907360a1400a82412f360c4c2d08379000a0b0c1e14015803a00040078013007a07bc00482b9002a10ec2ef8045134e006a009c01d00020044007803d03de00a4006802f006e00cc01c801700f22e1c0708b1d0016004a00bc01d000200dc01c8033005e004400780290482041c0498b8701c22c72008c01d001e00f40f78011006e00cc01c801718a1004600e800b0012003c01e81ef001a0d041cd83af050a0a6c14a831306ee0dac053821700621f143ec82568013000400782db00160044004806f000a1492008c00f04fa000400e8021009a00dc01980fb175d003e000801d007a07bc015803b0c6e0174007801f0222135c068804f09b2003400880c100d2002c04186f50232256404e4011803a00f40f7800f022e03ec0128194801f007401e81ef005601740428029001a0064007802d05b6082c14a812f023603fc0ca968d02ea1ca40f88209166a2ebc0088bd6801f007400c8601007a136401682db001d00b600e803d03de00ac01d8639010a006401a802d0242067201ac12b023e0a9411e811a805b003409181308027024c0c680128033) (q (ReplayFast.packedGroup 2 0x140068023004d000e00e803d03de021400280030c665e940034003800200242ef85e1001a014c027819d00ea0a3c0018f551e6e3d74783821d0371002600285830119001600e800d007a07bc0078009000a1754045805d0c6e0044005801305720e6c1a08723052a16d2009c01d006600e40878c508023) (ReplayFast.packedGroup 1 0x40028003000e00846004007803a0034003803d0945001e006804b003a00f40f781990202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38324 : (runProg 6 (evenMask 217) (s38324,get4 s38324 0) p38324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u106 Z2271 106) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s38324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7449,(R u1 Z4 1)⟩,⟨Z993,Z4694,Z993,Z993⟩,⟨(R (R Z1646 u16 16) u30 30),Z5466,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2628,Z6964,Z2628,Z2628⟩⟩,⟨⟨Z173,Z3877,Z7592,Z173⟩,⟨Z1122,Z4861,Z1122,Z1122⟩,⟨(R Z1884 u108 108),Z5754,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2815,(R Z7142 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z356,Z4096,(R Z7735 u30 30),Z356⟩,⟨Z1220,(R Z5013 u102 102),Z1220,Z1220⟩,⟨Z2069,Z6332,Z2069,Z2069⟩,⟨(R u43 Z3011 43),(R Z7292 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4384 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1414 26),(R Z5287 u102 102),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6839 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7488 u64 64),(R u65 Z32 65)⟩,⟨Z1009,Z4746,Z1009,Z1009⟩,⟨(R Z1672 u80 80),Z5499,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u124 Z2671 124),Z6988,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z192,Z3983,Z7633,Z192⟩,⟨Z1140,Z4894,Z1140,Z1140⟩,⟨Z1965,(R Z5792 u102 102),Z1965,Z1965⟩,⟨Z2844,(R (R Z7181 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z383,(R Z4224 u102 102),(R (R Z7775 u30 30) u64 64),Z383⟩,⟨(R Z1249 u87 87),Z5041,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2101 u102 102),(R Z6672 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u124 Z3085 124),(R (R Z7308 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨Z1456,Z5323,Z1456,Z1456⟩,⟨(R u49 Z2497 49),Z6879,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3390,(R (R Z7381 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7528,(R u65 Z66 65)⟩,⟨Z1033,Z4787,Z1033,Z1033⟩,⟨(R Z1755 u42 42),(R (R Z5551 u87 87) u102 102),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2725 113),Z7012,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4015,(R (R Z7659 u30 30) u64 64),(R Z271 u14 14)⟩,⟨Z1158,Z4940,Z1158,Z1158⟩,⟨Z2028,Z5849,Z2028,Z2028⟩,⟨Z2870,Z7216,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z4288,(R (R Z7795 u30 30) u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1317 26),Z5213,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7326 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4573,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5373,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u113 Z2521 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7399,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,Z7567,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4814 u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5668,Z1850,Z1850⟩,⟨(R Z2783 u102 102),(R (R Z7065 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z323,Z4055,(R Z7687 u64 64),Z323⟩,⟨Z1204,(R Z4967 u87 87),Z1204,Z1204⟩,⟨Z2053,Z6212,Z2053,Z2053⟩,⟨Z2887,Z7253,Z2887,Z2887⟩⟩,⟨⟨(R u107 Z547 107),(R Z4338 u102 102),(R Z7847 u64 64),(R u107 Z547 107)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨(R u45 Z2307 45),Z6788,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3246,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z957,(R Z4624 u102 102),Z957,Z957⟩,⟨Z1590,(R Z5421 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2555 113),Z6938,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,Z7424,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7456 u30 30),(R u65 Z20 65)⟩,⟨Z997,Z4708,Z997,Z997⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5473 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2651,Z6969,Z2651,Z2651⟩⟩,⟨⟨Z178,Z3881,(R Z7598 u30 30),Z178⟩,⟨Z1127,(R Z4868 u102 102),Z1127,Z1127⟩,⟨(R Z1889 u108 108),(R Z5761 u102 102),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2821,Z7149,Z2821,Z2821⟩⟩,⟨⟨Z363,Z4108,Z7745,Z363⟩,⟨Z1226,Z5020,Z1226,Z1226⟩,⟨Z2082,Z6384,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7296 u16 16) u80 80),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4402 u87 87),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1419,Z5294,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3337,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z7503 u30 30),(R u1 Z37 1)⟩,⟨Z1020,Z4769,Z1020,Z1020⟩,⟨(R Z1676 u80 80),(R Z5523 u87 87),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2677,Z6994,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),Z3990,Z7644,(R u1 Z206 1)⟩,⟨Z1144,Z4922,Z1144,Z1144⟩,⟨Z1969,Z5801,Z1969,Z1969⟩,⟨Z2852,(R (R Z7186 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z391,Z4238,(R Z7779 u30 30),Z391⟩,⟨Z1253,Z5193,Z1253,Z1253⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),Z6717,(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨(R u124 Z3096 124),(R (R Z7312 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4500,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1460 u90 90),(R Z5331 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2508 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,(R (R Z7385 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7534 u30 30),(R u65 Z70 65)⟩,⟨Z1037,Z4794,Z1037,Z1037⟩,⟨(R Z1780 u102 102),(R Z5558 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u62 Z2736 62),Z7031,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u78 Z284 78),Z4024,(R Z7672 u64 64),(R u78 Z284 78)⟩,⟨Z1162,Z4945,Z1162,Z1162⟩,⟨Z2035,Z5984,Z2035,Z2035⟩,⟨Z2875,(R Z7226 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z486 78),Z4299,Z7813,(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),Z5218,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2237 107),(R (R Z6768 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7330 u16 16) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4586,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u93 Z1547 93),Z5378,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2525 49),(R (R Z6925 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7571,Z141⟩,⟨Z1096,(R Z4821 u87 87),Z1096,Z1096⟩,⟨Z1859,Z5676,Z1859,Z1859⟩,⟨Z2787,(R Z7086 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z333,Z4064,(R Z7696 u64 64),Z333⟩,⟨Z1208,(R Z4972 u87 87),Z1208,Z1208⟩,⟨Z2057,(R (R Z6252 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2892,(R Z7263 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z556 107),Z4343,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1399,Z5268,Z1399,Z1399⟩,⟨(R u45 Z2311 45),Z6801,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3261,(R (R Z7347 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z970,(R Z4633 u102 102),Z970,Z970⟩,⟨(R u93 Z1601 93),(R Z5426 u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2574,(R Z6945 u64 64),Z2574,Z2574⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7460 u30 30) u64 64),(R u65 Z24 65)⟩,⟨Z1001,Z4735,Z1001,Z1001⟩,⟨Z1655,Z5480,Z1655,Z1655⟩,⟨(R u124 Z2659 124),(R Z6973 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z184,Z3885,(R Z7602 u30 30),Z184⟩,⟨Z1132,Z4875,Z1132,Z1132⟩,⟨(R u109 Z1931 109),Z5769,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2835 u87 87),(R Z7166 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z372,Z4196,(R Z7762 u64 64),Z372⟩,⟨Z1241,Z5025,Z1241,Z1241⟩,⟨Z2092,Z6496,Z2092,Z2092⟩,⟨(R u107 Z3041 107),(R (R Z7300 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4418 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1427 26),Z5309,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6852 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3353,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7508,(R u1 Z41 1)⟩,⟨Z1024,Z4775,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5528 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2694 49),(R Z7000 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u87 87),Z7650,(R u65 Z232 65)⟩,⟨Z1149,Z4928,Z1149,Z1149⟩,⟨Z2015,(R Z5818 u102 102),Z2015,Z2015⟩,⟨(R Z2861 u64 64),Z7191,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4254,(R Z7784 u30 30),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R Z5200 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R Z6722 u30 30),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7317 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4556,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5336 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z6907,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R (R Z7389 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7545 u64 64),(R u1 Z91 1)⟩,⟨Z1041,Z4801,Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R Z5567 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2750,(R (R Z7053 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z300,Z4033,(R Z7677 u64 64),Z300⟩,⟨Z1166,Z4954,Z1166,Z1166⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z2879,Z7236,Z2879,Z2879⟩⟩,⟨⟨(R u106 Z500 106),(R Z4316 u87 87),Z7834,(R u106 Z500 106)⟩,⟨Z1383,(R Z5226 u87 87),Z1383,Z1383⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R Z6774 u16 16) u80 80),(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨Z3229,(R (R (R Z7334 u16 16) u30 30) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z930 u90 90),Z4596,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1572,(R Z5390 u102 102),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R (R Z6929 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,Z7413,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3835,(R Z7577 u64 64),Z158⟩,⟨Z1102,Z4840,Z1102,Z1102⟩,⟨Z1867,(R Z5683 u102 102),Z1867,Z1867⟩,⟨Z2801,Z7099,Z2801,Z2801⟩⟩,⟨⟨(R Z347 u87 87),(R Z4068 u87 87),(R Z7711 u64 64),(R Z347 u87 87)⟩,⟨Z1212,Z4992,Z1212,Z1212⟩,⟨Z2061,(R (R Z6280 u16 16) u80 80),Z2061,Z2061⟩,⟨(R u113 Z2937 113),Z7274,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z4354,Z565,Z565⟩,⟨Z1404,Z5273,Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R Z6809 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3296 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4648 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1608,Z5445,Z1608,Z1608⟩,⟨(R u113 Z2602 113),(R Z6950 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,Z7434,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3660,(R Z7482 u64 64),(R u65 Z28 65)⟩,⟨Z1005,Z4741,Z1005,Z1005⟩,⟨Z1662,(R Z5487 u102 102),Z1662,Z1662⟩,⟨(R u124 Z2665 124),Z6978,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z188,(R Z3918 u87 87),Z7627,Z188⟩,⟨Z1136,(R Z4882 u102 102),Z1136,Z1136⟩,⟨Z1956,Z5782,Z1956,Z1956⟩,⟨(R Z2839 u87 87),(R (R Z7176 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4208,(R Z7768 u64 64),(R Z378 u16 16)⟩,⟨Z1245,(R Z5032 u102 102),Z1245,Z1245⟩,⟨(R Z2096 u102 102),(R Z6572 u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u124 Z3079 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4480,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u124 Z1446 124),Z5318,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6868 u64 64),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3375,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7522 u30 30),(R u65 Z62 65)⟩,⟨Z1029,Z4780,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7004 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z4004,(R Z7654 u30 30),Z263⟩,⟨Z1153,Z4933,Z1153,Z1153⟩,⟨Z2021,(R Z5831 u102 102),Z2021,Z2021⟩,⟨(R Z2866 u64 64),Z7200,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4274,(R (R Z7790 u30 30) u64 64),(R Z404 u80 80)⟩,⟨(R u26 Z1310 26),Z5207,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2216 43),(R Z6739 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),(R (R Z7321 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4562,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1505 93),Z5356,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u113 Z2516 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R (R Z7393 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7561,(R u65 Z117 65)⟩,⟨(R Z1064 u29 29),Z4806,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u107 Z1830 107),Z5663,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2764,(R (R (R Z7059 u16 16) u30 30) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z315,Z4047,Z7682,Z315⟩,⟨Z1173,Z4959,Z1173,Z1173⟩,⟨Z2049,Z6084,Z2049,Z2049⟩,⟨Z2883,Z7244,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z522 43),Z4330,(R Z7841 u64 64),(R u43 Z522 43)⟩,⟨Z1389,(R Z5234 u87 87),Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z6779,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3236 u64 64),(R (R Z7338 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4607,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1580,Z5408,Z1580,Z1580⟩,⟨(R u113 Z2551 113),Z6934,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z7420,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3868,(R Z7588 u30 30),Z162⟩,⟨Z1111,Z4845,Z1111,Z1111⟩,⟨Z1875,Z5698,Z1875,Z1875⟩,⟨Z2806,(R Z7117 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z351 u87 87),Z4084,Z7728,(R Z351 u87 87)⟩,⟨Z1216,Z4997,Z1216,Z1216⟩,⟨Z2065,Z6304,Z2065,Z2065⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7286 u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4368,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,Z5280,Z1410,Z1410⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6824,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3308 124),(R (R Z7356 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z989,Z4659,Z989,Z989⟩,⟨Z1617,Z5450,Z1617,Z1617⟩,⟨(R u113 Z2612 113),Z6960,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,(R Z7443 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7451,(R u1 Z8 1)⟩,⟨Z994,Z4695,Z994,Z994⟩,⟨(R (R Z1647 u30 30) u64 64),Z5468,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2647,Z6966,Z2647,Z2647⟩⟩,⟨⟨Z174,Z3878,Z7593,Z174⟩,⟨Z1124,Z4863,Z1124,Z1124⟩,⟨(R Z1885 u108 108),Z5756,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2816,(R Z7143 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z357,Z4102,(R Z7737 u30 30),Z357⟩,⟨Z1221,Z5014,Z1221,Z1221⟩,⟨Z2072,Z6344,Z2072,Z2072⟩,⟨(R u43 Z3016 43),(R (R Z7293 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z599,(R Z4388 u87 87),Z599,Z599⟩,⟨(R u26 Z1415 26),(R Z5288 u102 102),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6843,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7489,(R u65 Z34 65)⟩,⟨Z1016,Z4747,Z1016,Z1016⟩,⟨Z1673,Z5502,Z1673,Z1673⟩,⟨(R u124 Z2672 124),Z6990,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z193,Z3984,Z7639,Z193⟩,⟨Z1141,Z4897,Z1141,Z1141⟩,⟨Z1966,(R Z5795 u102 102),Z1966,Z1966⟩,⟨Z2846,(R (R Z7182 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z385,Z4228,(R Z7776 u30 30),Z385⟩,⟨(R Z1250 u87 87),Z5047,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6688 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 Z3089 124),(R (R Z7309 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z736,Z4495,Z736,Z736⟩,⟨(R u124 Z1457 124),Z5326,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7530 u64 64),(R u65 Z67 65)⟩,⟨Z1034,Z4789,Z1034,Z1034⟩,⟨(R u106 Z1771 106),(R Z5552 u87 87),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2726 113),Z7018,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4019 u102 102),Z7663,(R Z273 u14 14)⟩,⟨Z1159,Z4942,Z1159,Z1159⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨Z2872,Z7217,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z4294,(R (R Z7796 u30 30) u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),(R Z5214 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2225 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7327 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5374 u102 102),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨Z2522,(R (R Z6922 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3467,Z7401,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,Z7568,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z4816 u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5671,Z1853,Z1853⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z328,Z4056,(R Z7688 u30 30),Z328⟩,⟨Z1205,(R Z4969 u87 87),Z1205,Z1205⟩,⟨Z2054,(R (R Z6236 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2888,Z7255,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z548 107),(R Z4340 u102 102),Z7849,(R u107 Z548 107)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u45 Z2308 45),(R Z6792 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3255,(R (R Z7343 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z958,(R Z4630 u102 102),Z958,Z958⟩,⟨Z1591,(R Z5422 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z6942,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,(R Z7425 u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7457 u30 30),(R u65 Z21 65)⟩,⟨Z998,Z4718,Z998,Z998⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5474,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2652 u60 60),(R Z6970 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z179,Z3882,(R Z7599 u30 30),Z179⟩,⟨Z1128,Z4869,Z1128,Z1128⟩,⟨Z1890,(R Z5763 u102 102),Z1890,Z1890⟩,⟨Z2827,Z7159,Z2827,Z2827⟩⟩,⟨⟨Z365,Z4118,(R Z7747 u64 64),Z365⟩,⟨Z1238,(R Z5021 u102 102),Z1238,Z1238⟩,⟨Z2083,Z6456,Z2083,Z2083⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4404 u87 87),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1421,Z5297,Z1421,Z1421⟩,⟨Z2435,(R Z6849 u30 30),Z2435,Z2435⟩,⟨Z3339,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7504,(R u1 Z38 1)⟩,⟨Z1021,(R Z4770 u87 87),Z1021,Z1021⟩,⟨(R Z1677 u80 80),(R (R Z5524 u87 87) u102 102),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2681,Z6996,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3991,Z7646,(R u65 Z221 65)⟩,⟨Z1145,(R Z4923 u87 87),Z1145,Z1145⟩,⟨Z1996,Z5807,Z1996,Z1996⟩,⟨Z2853,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z392,Z4240,(R (R Z7781 u30 30) u64 64),Z392⟩,⟨Z1254,(R Z5194 u87 87),Z1254,Z1254⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),Z6718,(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7314 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4510,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5332 u87 87) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6904,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R (R Z7386 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R Z7536 u30 30),(R u65 Z71 65)⟩,⟨Z1038,Z4795,Z1038,Z1038⟩,⟨Z1784,(R (R Z5561 u87 87) u102 102),Z1784,Z1784⟩,⟨(R u62 Z2745 62),Z7032,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 Z287 78),Z4030,Z7673,(R u78 Z287 78)⟩,⟨Z1163,Z4947,Z1163,Z1163⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨Z2876,Z7227,Z2876,Z2876⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4310,(R Z7816 u64 64),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u107 Z2238 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5381,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u49 Z2526 49),(R (R Z6926 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7410 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z7573,Z146⟩,⟨Z1098,(R Z4822 u87 87),Z1098,Z1098⟩,⟨Z1862,Z5679,Z1862,Z1862⟩,⟨Z2795,Z7087,Z2795,Z2795⟩⟩,⟨⟨Z335,(R Z4065 u87 87),(R Z7703 u30 30),Z335⟩,⟨Z1209,(R Z4974 u87 87),Z1209,Z1209⟩,⟨Z2058,(R (R Z6256 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2916,(R (R Z7264 u30 30) u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z557 107),Z4350,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1400,(R Z5269 u102 102),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R Z6805 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3262,(R (R Z7348 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨Z971,(R Z4635 u102 102),Z971,Z971⟩,⟨(R u93 Z1602 93),(R Z5427 u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2576 49),Z6946,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,Z7430,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,Z7464,(R u65 Z25 65)⟩,⟨Z1002,Z4736,Z1002,Z1002⟩,⟨Z1656,(R Z5481 u102 102),Z1656,Z1656⟩,⟨Z2660,Z6974,Z2660,Z2660⟩⟩,⟨⟨Z185,Z3886,(R (R Z7604 u30 30) u64 64),Z185⟩,⟨Z1133,(R Z4876 u102 102),Z1133,Z1133⟩,⟨(R u109 Z1936 109),Z5770,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2836 u87 87),(R (R Z7173 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4198 u87 87),Z7763,(R Z374 u16 16)⟩,⟨Z1242,Z5028,Z1242,Z1242⟩,⟨Z2093,Z6528,Z2093,Z2093⟩,⟨(R u107 Z3042 107),(R (R Z7301 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4420 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1430,(R Z5313 u87 87),Z1430,Z1430⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6853 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3357,(R (R Z7373 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7509,(R u1 Z42 1)⟩,⟨Z1026,(R Z4776 u102 102),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5531 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7001 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4001,(R Z7651 u64 64),(R u65 Z233 65)⟩,⟨Z1150,(R Z4929 u102 102),Z1150,Z1150⟩,⟨Z2017,(R Z5819 u102 102),Z2017,Z2017⟩,⟨(R Z2862 u64 64),Z7192,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4256,(R Z7785 u30 30),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z5201,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2212 43),Z6726,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7318 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4558 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5339 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6913,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3436,(R (R Z7390 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7552,(R u1 Z100 1)⟩,⟨Z1045,Z4803,Z1045,Z1045⟩,⟨(R u107 Z1819 107),(R Z5577 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u62 Z2751 62),(R (R Z7054 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z308,Z4035,Z7678,Z308⟩,⟨Z1167,Z4956,Z1167,Z1167⟩,⟨Z2046,Z6064,Z2046,Z2046⟩,⟨Z2880,(R Z7237 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4322,(R Z7836 u64 64),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1385,(R (R Z5227 u87 87) u102 102),Z1385,Z1385⟩,⟨(R u43 Z2247 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R (R Z7335 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4602,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1577,(R Z5392 u102 102),Z1577,Z1577⟩,⟨(R u49 Z2532 49),(R (R Z6930 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7414 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7578,Z159⟩,⟨Z1105,(R Z4841 u102 102),Z1105,Z1105⟩,⟨Z1869,(R Z5686 u102 102),Z1869,Z1869⟩,⟨Z2802,(R Z7109 u30 30),Z2802,Z2802⟩⟩,⟨⟨Z348,Z4074,Z7714,Z348⟩,⟨Z1213,Z4993,Z1213,Z1213⟩,⟨Z2062,(R (R Z6288 u16 16) u80 80),Z2062,Z2062⟩,⟨(R Z2942 u105 105),(R Z7277 u64 64),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z573,Z4355,Z573,Z573⟩,⟨Z1407,Z5276,Z1407,Z1407⟩,⟨(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110),Z6819,(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u105 105) 109) u110 110)⟩,⟨(R u124 Z3297 124),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z985 u87 87),Z4654,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u93 Z1610 93),(R Z5446 u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2603 113),Z6954,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,(R Z7435 u30 30),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7483,(R u65 Z29 65)⟩,⟨Z1006,Z4742,Z1006,Z1006⟩,⟨Z1664,Z5489,Z1664,Z1664⟩,⟨Z2666,Z6980,Z2666,Z2666⟩⟩,⟨⟨Z189,Z3974,Z7628,Z189⟩,⟨Z1137,Z4884,Z1137,Z1137⟩,⟨Z1959,Z5785,Z1959,Z1959⟩,⟨Z2840,(R (R Z7177 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),Z4214,(R Z7769 u30 30),(R Z379 u16 16)⟩,⟨Z1246,(R Z5035 u102 102),Z1246,Z1246⟩,⟨(R Z2097 u102 102),(R Z6580 u30 30),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u124 Z3080 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4484 u102 102),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1447,(R Z5319 u102 102),Z1447,Z1447⟩,⟨(R (R Z2486 u80 80) u108 108),Z6869,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3378,(R (R Z7377 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7523,(R u65 Z63 65)⟩,⟨Z1030,Z4783,Z1030,Z1030⟩,⟨Z1731,(R Z5546 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2718 113),(R Z7005 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4010,(R Z7655 u30 30),(R Z268 u14 14)⟩,⟨Z1154,Z4936,Z1154,Z1154⟩,⟨Z2022,(R Z5834 u102 102),Z2022,Z2022⟩,⟨Z2867,(R Z7201 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z405 u80 80),Z4280,(R Z7791 u30 30),(R Z405 u80 80)⟩,⟨(R u26 Z1311 26),(R Z5208 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2221 43),(R (R Z6748 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3145 109),(R (R Z7322 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4564,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1507 93),Z5358,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2517 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7562,(R u65 Z118 65)⟩,⟨Z1065,Z4808,Z1065,Z1065⟩,⟨Z1833,(R Z5664 u102 102),Z1833,Z1833⟩,⟨Z2773,(R (R Z7062 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z318,Z4048,Z7683,Z318⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨Z2050,(R Z6100 u64 64),Z2050,Z2050⟩,⟨Z2884,Z7246,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z531 43),Z4332,Z7843,(R u43 Z531 43)⟩,⟨Z1390,Z5248,Z1390,Z1390⟩,⟨(R u45 Z2300 45),Z6781,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R (R Z7339 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1581,Z5411,Z1581,Z1581⟩,⟨(R u113 Z2552 113),Z6935,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7421,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3873,Z7589,Z164⟩,⟨Z1114,Z4848,Z1114,Z1114⟩,⟨Z1876,Z5701,Z1876,Z1876⟩,⟨Z2807,(R Z7128 u30 30),Z2807,Z2807⟩⟩,⟨⟨(R Z352 u87 87),Z4088,(R Z7729 u64 64),(R Z352 u87 87)⟩,⟨Z1217,Z4998,Z1217,Z1217⟩,⟨Z2066,Z6308,Z2066,Z2066⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7287,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4374 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z5281,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6825,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3309 124),(R (R Z7357 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z990,Z4670,Z990,Z990⟩,⟨(R Z1623 u87 87),Z5453,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2613 113),Z6961,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,(R Z7444 u30 30),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7452 u64 64),(R u1 Z18 1)⟩,⟨Z995,Z4696,Z995,Z995⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5469,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2649 u60 60),Z6967,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z176,Z3879,Z7595,Z176⟩,⟨Z1125,Z4864,Z1125,Z1125⟩,⟨(R Z1887 u108 108),Z5757,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2818,(R (R Z7144 u30 30) u64 64),Z2818,Z2818⟩⟩,⟨⟨Z359,Z4104,(R Z7738 u30 30),Z359⟩,⟨Z1223,Z5016,Z1223,Z1223⟩,⟨Z2080,(R Z6348 u64 64),Z2080,Z2080⟩,⟨(R u43 Z3018 43),(R (R Z7294 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z605,(R (R Z4392 u87 87) u102 102),Z605,Z605⟩,⟨(R u26 Z1416 26),(R Z5291 u102 102),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6844,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7491,Z35⟩,⟨Z1017,Z4750,Z1017,Z1017⟩,⟨(R Z1674 u80 80),Z5505,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2673,(R Z6992 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z195 1),Z3987,Z7641,(R u1 Z195 1)⟩,⟨Z1142,Z4900,Z1142,Z1142⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,⟨Z2847,(R (R Z7183 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z386,Z4234,(R Z7777 u30 30),Z386⟩,⟨(R Z1251 u87 87),Z5050,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6700 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3091 124),(R (R Z7310 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4496,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 Z1458 124),(R Z5328 u87 87),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2506 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3394,(R (R Z7383 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7532 u30 30),(R u65 Z68 65)⟩,⟨Z1035,Z4790,Z1035,Z1035⟩,⟨(R u106 Z1772 106),(R Z5554 u87 87),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2731,(R Z7026 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z275 78),(R Z4020 u102 102),(R Z7666 u64 64),(R u78 Z275 78)⟩,⟨Z1160,Z4943,Z1160,Z1160⟩,⟨Z2032,(R (R Z5968 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2873,Z7223,Z2873,Z2873⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4296,(R Z7811 u64 64),(R (R Z455 u77 77) u105 105)⟩,⟨(R u26 Z1322 26),Z5215,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2235 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R Z7328 u16 16) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4575,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5375,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R Z7402 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7569 u30 30),(R u65 Z130 65)⟩,⟨(R Z1091 u87 87),(R Z4817 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1856,(R Z5672 u102 102),Z1856,Z1856⟩,⟨(R (R Z2785 u102 102) u126 126),Z7068,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z330,Z4058,Z7693,Z330⟩,⟨Z1206,(R Z4970 u87 87),Z1206,Z1206⟩,⟨Z2055,(R (R Z6244 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2889,(R Z7256 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z551 107),Z4341,(R Z7850 u64 64),(R u107 Z551 107)⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨(R u45 Z2309 45),Z6794,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3258,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z959,(R Z4631 u102 102),Z959,Z959⟩,⟨Z1592,(R (R Z5423 u87 87) u102 102),Z1592,Z1592⟩,⟨(R u113 Z2557 113),Z6943,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z7426,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7458 u30 30),(R u65 Z22 65)⟩,⟨Z999,Z4720,Z999,Z999⟩,⟨Z1652,Z5476,Z1652,Z1652⟩,⟨(R Z2653 u60 60),Z6971,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z180,Z3883,(R Z7600 u30 30),Z180⟩,⟨Z1129,Z4871,Z1129,Z1129⟩,⟨(R u45 Z1892 45),(R Z5764 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2830,Z7160,Z2830,Z2830⟩⟩,⟨⟨Z366,Z4120,Z7750,Z366⟩,⟨Z1239,Z5022,Z1239,Z1239⟩,⟨Z2084,Z6476,Z2084,Z2084⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4406 u87 87),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u26 Z1424 26),Z5303,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2456 u64 64),(R Z6850 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3351,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7506,(R u1 Z39 1)⟩,⟨Z1022,Z4772,Z1022,Z1022⟩,⟨Z1678,(R Z5525 u87 87),Z1678,Z1678⟩,⟨(R u49 Z2682 49),Z6997,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,Z7647,(R u65 Z226 65)⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z2006,Z5810,Z2006,Z2006⟩,⟨Z2856,Z7189,Z2856,Z2856⟩⟩,⟨⟨Z395,Z4250,(R Z7782 u30 30),Z395⟩,⟨(R u26 Z1257 26),Z5196,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),Z6719,(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7315 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z750,Z4512,Z750,Z750⟩,⟨(R u93 Z1494 93),(R Z5333 u87 87),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6905,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R (R Z7538 u30 30) u64 64),Z88⟩,⟨Z1039,Z4798,Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R (R Z5562 u87 87) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 Z2748 62),(R Z7033 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4031,Z7674,(R u78 Z290 78)⟩,⟨Z1164,Z4951,Z1164,Z1164⟩,⟨Z2041,(R Z6028 u64 64),Z2041,Z2041⟩,⟨Z2877,Z7228,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z496 78),Z4312,Z7828,(R u78 Z496 78)⟩,⟨Z1362,(R Z5223 u87 87),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R Z7332 u16 16) u80 80),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z921,(R Z4592 u102 102),Z921,Z921⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z5382 u102 102),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u49 Z2527 49),(R (R Z6927 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,Z7411,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3831,Z7574,Z152⟩,⟨Z1099,(R Z4825 u87 87),Z1099,Z1099⟩,⟨Z1863,(R Z5680 u102 102),Z1863,Z1863⟩,⟨Z2796,Z7097,Z2796,Z2796⟩⟩,⟨⟨Z341,(R Z4066 u87 87),(R (R Z7704 u30 30) u64 64),Z341⟩,⟨Z1210,(R Z4975 u87 87),Z1210,Z1210⟩,⟨Z2059,(R (R (R Z6260 u16 16) u30 30) u80 80),Z2059,Z2059⟩,⟨(R u113 Z2928 113),Z7268,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4352,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1401,Z5270,Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z6806,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R (R Z7349 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z982,(R Z4636 u102 102),Z982,Z982⟩,⟨Z1604,(R Z5430 u87 87),Z1604,Z1604⟩,⟨(R u49 Z2579 49),Z6947,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z7432,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R Z7467 u64 64),(R u65 Z26 65)⟩,⟨Z1003,(R Z4737 u87 87),Z1003,Z1003⟩,⟨Z1658,(R Z5483 u102 102),Z1658,Z1658⟩,⟨(R u124 Z2662 124),Z6975,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z186,Z3895,Z7608,Z186⟩,⟨Z1134,(R Z4878 u102 102),Z1134,Z1134⟩,⟨(R Z1939 u102 102),Z5773,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2837 u87 87),(R (R Z7174 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4200 u87 87),Z7764,(R Z375 u16 16)⟩,⟨Z1243,(R Z5029 u102 102),Z1243,Z1243⟩,⟨Z2094,Z6548,Z2094,Z2094⟩,⟨(R u107 Z3044 107),(R (R Z7302 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z714 78),Z4474,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1444,Z5315,Z1444,Z1444⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6855 u30 30) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7374 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7511 u64 64),(R u1 Z44 1)⟩,⟨Z1027,Z4777,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5542 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),(R Z7002 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4002,(R Z7652 u30 30),(R u65 Z239 65)⟩,⟨Z1151,Z4930,Z1151,Z1151⟩,⟨Z2018,(R Z5822 u102 102),Z2018,Z2018⟩,⟨(R Z2864 u64 64),(R Z7193 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z402,(R Z4260 u87 87),(R (R Z7786 u30 30) u64 64),Z402⟩,⟨(R Z1304 u90 90),Z5203,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),Z6727,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4560 u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1501 93),Z5353,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2514 113),Z6915,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨Z1046,Z4804,Z1046,Z1046⟩,⟨(R u107 Z1827 107),(R Z5580 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u62 Z2754 62),(R (R Z7055 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z309,Z4036,Z7679,Z309⟩,⟨Z1168,Z4957,Z1168,Z1168⟩,⟨Z2047,Z6072,Z2047,Z2047⟩,⟨Z2881,Z7238,Z2881,Z2881⟩⟩,⟨⟨Z512,Z4324,Z7837,Z512⟩,⟨Z1387,(R Z5230 u87 87),Z1387,Z1387⟩,⟨(R u43 Z2249 43),(R (R Z6777 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),(R (R Z7336 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,Z4604,Z932,Z932⟩,⟨Z1578,(R Z5393 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2549 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3861,Z7584,Z160⟩,⟨Z1107,Z4842,Z1107,Z1107⟩,⟨Z1870,Z5688,Z1870,Z1870⟩,⟨Z2803,Z7110,Z2803,Z2803⟩⟩,⟨⟨(R Z349 u87 87),Z4076,Z7723,(R Z349 u87 87)⟩,⟨Z1214,(R Z4994 u102 102),Z1214,Z1214⟩,⟨Z2063,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2063,Z2063⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨Z1408,(R Z5277 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R Z6820 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R (R Z7354 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z986,Z4656,Z986,Z986⟩,⟨(R u93 Z1611 93),Z5447,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2604 113),Z6955,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3578,Z7440,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,Z7484,(R u65 Z30 65)⟩,⟨Z1007,(R Z4743 u102 102),Z1007,Z1007⟩,⟨Z1666,Z5490,Z1666,Z1666⟩,⟨Z2667,(R Z6981 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z190,Z3975,(R Z7629 u64 64),Z190⟩,⟨Z1138,Z4885,Z1138,Z1138⟩,⟨Z1962,(R Z5789 u102 102),Z1962,Z1962⟩,⟨Z2841,(R (R Z7178 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z380,Z4216,(R Z7770 u30 30),Z380⟩,⟨Z1247,Z5037,Z1247,Z1247⟩,⟨(R Z2098 u102 102),(R Z6588 u30 30),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u124 Z3082 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4488,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u124 Z1448 124),Z5320,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2490 49),(R Z6873 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3384,(R (R Z7378 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7526,(R u65 Z64 65)⟩,⟨Z1031,Z4784,Z1031,Z1031⟩,⟨Z1743,(R Z5547 u87 87),Z1743,Z1743⟩,⟨(R u113 Z2719 113),(R Z7006 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4011,(R Z7656 u30 30),(R Z269 u14 14)⟩,⟨Z1155,Z4937,Z1155,Z1155⟩,⟨Z2025,Z5843,Z2025,Z2025⟩,⟨Z2868,Z7211,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u102 102),(R Z7792 u30 30),(R u1 Z414 1)⟩,⟨(R u26 Z1315 26),Z5210,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),Z6760,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1510 93),Z5359,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2518 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R Z7563 u64 64),(R u65 Z125 65)⟩,⟨(R Z1067 u29 29),Z4809,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1837,Z5665,Z1837,Z1837⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7063 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z320,Z4053,(R Z7684 u64 64),Z320⟩,⟨Z1202,Z4962,Z1202,Z1202⟩,⟨Z2051,(R (R Z6108 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2885,(R Z7247 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),Z4334,Z7844,(R u107 Z542 107)⟩,⟨Z1391,Z5249,Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z6783,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3239,(R (R Z7340 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨Z941,Z4618,Z941,Z941⟩,⟨Z1582,Z5414,Z1582,Z1582⟩,⟨(R u113 Z2553 113),Z6936,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,(R Z7422 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z165,Z3874,Z7590,Z165⟩,⟨(R Z1117 u30 30),Z4859,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1879,Z5704,Z1879,Z1879⟩,⟨Z2810,(R Z7138 u30 30),Z2810,Z2810⟩⟩,⟨⟨Z353,(R Z4090 u102 102),(R Z7732 u64 64),Z353⟩,⟨Z1218,Z5001,Z1218,Z1218⟩,⟨Z2067,Z6312,Z2067,Z2067⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7288,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z589,(R Z4376 u87 87),Z589,Z589⟩,⟨Z1412,Z5284,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6828 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3314 u126 126),(R (R Z7358 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z991,Z4672,Z991,Z991⟩,⟨Z1625,Z5464,Z1625,Z1625⟩,⟨(R u113 Z2614 113),(R Z6962 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,Z7447,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7455 u30 30),(R u65 Z19 65)⟩,⟨Z996,Z4706,Z996,Z996⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5472,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2650 u60 60),Z6968,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z177,Z3880,(R Z7596 u64 64),Z177⟩,⟨Z1126,Z4867,Z1126,Z1126⟩,⟨(R Z1888 u108 108),Z5760,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2819,Z7148,Z2819,Z2819⟩⟩,⟨⟨Z360,Z4106,(R (R Z7740 u30 30) u64 64),Z360⟩,⟨Z1224,Z5017,Z1224,Z1224⟩,⟨Z2081,Z6356,Z2081,Z2081⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7295 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4396 u87 87),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1418,Z5293,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3327,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7502,(R u1 Z36 1)⟩,⟨Z1018,Z4768,Z1018,Z1018⟩,⟨(R Z1675 u80 80),(R Z5522 u87 87),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u124 Z2674 124),Z6993,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3989,(R Z7643 u30 30),(R u1 Z200 1)⟩,⟨Z1143,Z4921,Z1143,Z1143⟩,⟨Z1968,Z5798,Z1968,Z1968⟩,⟨Z2850,(R (R Z7184 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z389,Z4236,(R Z7778 u30 30),Z389⟩,⟨(R Z1252 u87 87),Z5053,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u106 Z2201 106),(R (R Z6715 u16 16) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u124 Z3093 124),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4498,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1459 124),(R Z5330 u87 87),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2507 113),(R Z6892 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7384 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7533 u30 30),(R u65 Z69 65)⟩,⟨Z1036,(R Z4791 u102 102),Z1036,Z1036⟩,⟨Z1773,(R Z5555 u87 87),Z1773,Z1773⟩,⟨Z2734,Z7027,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z281 78),Z4023,Z7669,(R u78 Z281 78)⟩,⟨Z1161,(R Z4944 u102 102),Z1161,Z1161⟩,⟨Z2034,Z5972,Z2034,Z2034⟩,⟨Z2874,Z7225,Z2874,Z2874⟩⟩,⟨⟨Z459,Z4297,Z7812,Z459⟩,⟨(R u26 Z1323 26),Z5217,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2236 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7329 u16 16) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5377,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u49 Z2524 49),(R (R Z6924 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7405,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3827,Z7570,Z139⟩,⟨Z1095,(R (R Z4818 u87 87) u102 102),Z1095,Z1095⟩,⟨Z1858,Z5675,Z1858,Z1858⟩,⟨(R (R Z2786 u102 102) u126 126),Z7084,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z331,Z4062,Z7695,Z331⟩,⟨Z1207,(R (R Z4971 u87 87) u102 102),Z1207,Z1207⟩,⟨Z2056,(R (R Z6248 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2891,(R Z7261 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z554 107),Z4342,(R Z7851 u64 64),(R u107 Z554 107)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R Z6797 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3260,(R (R Z7345 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z960,(R Z4632 u102 102),Z960,Z960⟩,⟨(R u93 Z1599 93),(R Z5424 u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2558 113),Z6944,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,Z7428,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7459 u30 30),(R u65 Z23 65)⟩,⟨Z1000,Z4734,Z1000,Z1000⟩,⟨Z1653,Z5477,Z1653,Z1653⟩,⟨(R Z2654 u60 60),Z6972,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z182,Z3884,(R Z7601 u30 30),Z182⟩,⟨Z1131,Z4872,Z1131,Z1131⟩,⟨(R u109 Z1930 109),(R Z5767 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2834,(R Z7162 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z369,Z4194,Z7759,Z369⟩,⟨Z1240,Z5024,Z1240,Z1240⟩,⟨Z2085,(R Z6492 u64 64),Z2085,Z2085⟩,⟨(R u107 Z3037 107),(R (R Z7299 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4408 u87 87),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u26 Z1425 26),Z5306,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R Z2457 u16 16),(R Z6851 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7507,(R u1 Z40 1)⟩,⟨Z1023,Z4774,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5527 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2688 49),Z6999,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3995 u87 87),Z7648,(R u65 Z227 65)⟩,⟨Z1147,Z4927,Z1147,Z1147⟩,⟨Z2012,Z5813,Z2012,Z2012⟩,⟨Z2859,Z7190,Z2859,Z2859⟩⟩,⟨⟨Z398,Z4252,(R Z7783 u30 30),Z398⟩,⟨(R u26 Z1258 26),Z5199,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),Z6721,(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7316 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z767,Z4554,Z767,Z767⟩,⟨(R u93 Z1496 93),(R Z5335 u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6906,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R (R Z7388 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7543,(R u1 Z89 1)⟩,⟨Z1040,(R Z4799 u87 87),Z1040,Z1040⟩,⟨(R u107 Z1815 107),(R (R Z5565 u87 87) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u62 Z2749 62),Z7039,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4032,Z7675,(R Z296 u102 102)⟩,⟨Z1165,(R Z4952 u87 87),Z1165,Z1165⟩,⟨Z2043,(R (R Z6040 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2878,Z7234,Z2878,Z2878⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4314 u87 87),Z7833,(R u106 (R u78 Z498 78) 106)⟩,⟨Z1365,(R Z5225 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R (R Z7333 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z922,Z4594,Z922,Z922⟩,⟨(R u78 Z1559 78),Z5385,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2528 49),(R (R Z6928 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3832,Z7576,Z156⟩,⟨Z1101,Z4839,Z1101,Z1101⟩,⟨Z1864,(R Z5682 u102 102),Z1864,Z1864⟩,⟨Z2797,(R Z7098 u30 30),Z2797,Z2797⟩⟩,⟨⟨Z344,(R Z4067 u87 87),Z7708,Z344⟩,⟨Z1211,(R Z4978 u87 87),Z1211,Z1211⟩,⟨Z2060,(R (R Z6272 u16 16) u80 80),Z2060,Z2060⟩,⟨(R u113 Z2934 113),(R Z7271 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,Z4353,Z559,Z559⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3295 124),(R (R Z7351 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4646 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1605,Z5444,Z1605,Z1605⟩,⟨(R u49 Z2588 49),Z6949,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R Z7433 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7474,(R u65 Z27 65)⟩,⟨Z1004,Z4739,Z1004,Z1004⟩,⟨Z1660,(R Z5484 u102 102),Z1660,Z1660⟩,⟨(R u124 Z2663 124),Z6977,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z187,Z3910,Z7614,Z187⟩,⟨Z1135,(R Z4879 u102 102),Z1135,Z1135⟩,⟨Z1955,Z5779,Z1955,Z1955⟩,⟨(R Z2838 u87 87),(R (R Z7175 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4206,(R Z7765 u64 64),(R Z377 u16 16)⟩,⟨Z1244,(R Z5031 u102 102),Z1244,Z1244⟩,⟨Z2095,Z6564,Z2095,Z2095⟩,⟨(R u107 Z3045 107),(R (R Z7303 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4476,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1445,Z5317,Z1445,Z1445⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R Z6862 u64 64),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3373,(R (R Z7375 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7518,(R u1 Z45 1)⟩,⟨Z1028,Z4779,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5543 u87 87) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7003 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z4003,(R Z7653 u30 30),Z247⟩,⟨Z1152,Z4932,Z1152,Z1152⟩,⟨Z2020,(R Z5828 u102 102),Z2020,Z2020⟩,⟨(R Z2865 u64 64),Z7198,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4266,(R Z7788 u30 30),(R Z403 u80 80)⟩,⟨(R u26 Z1309 26),Z5204,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2214 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7320 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z776 u77 77),Z4561,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1503 93),(R Z5355 u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2515 113),(R Z6916 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,(R (R Z7392 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7560 u64 64),(R u65 Z116 65)⟩,⟨(R Z1063 u29 29),(R Z4805 u102 102),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u107 Z1828 107),(R Z5583 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2757,(R (R Z7056 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z310,Z4046,(R Z7681 u64 64),Z310⟩,⟨Z1172,(R Z4958 u102 102),Z1172,Z1172⟩,⟨Z2048,Z6076,Z2048,Z2048⟩,⟨Z2882,(R Z7239 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z519 43),Z4329,(R Z7839 u64 64),(R u43 Z519 43)⟩,⟨Z1388,(R Z5231 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3235 u64 64),(R (R Z7337 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4605,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1579,Z5398,Z1579,Z1579⟩,⟨(R u113 Z2550 113),Z6933,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7419,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z7586,Z161⟩,⟨Z1108,Z4844,Z1108,Z1108⟩,⟨Z1873,Z5689,Z1873,Z1873⟩,⟨Z2804,Z7114,Z2804,Z2804⟩⟩,⟨⟨(R Z350 u87 87),Z4082,Z7727,(R Z350 u87 87)⟩,⟨Z1215,Z4995,Z1215,Z1215⟩,⟨Z2064,Z6296,Z2064,Z2064⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7283,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4366,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1409,Z5278,Z1409,Z1409⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6823,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3307 124),(R (R Z7355 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z988 u87 87),Z4657,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u93 Z1614 93),Z5449,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2605 113),Z6959,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3579,Z7442,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R Z7485 u64 64),(R u65 Z31 65)⟩,⟨Z1008,Z4744,Z1008,Z1008⟩,⟨Z1669,Z5493,Z1669,Z1669⟩,⟨(R u124 Z2669 124),Z6982,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z191,Z3976,(R Z7632 u64 64),Z191⟩,⟨Z1139,Z4888,Z1139,Z1139⟩,⟨Z1964,(R Z5791 u102 102),Z1964,Z1964⟩,⟨Z2843,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z382,Z4220,(R Z7772 u30 30),Z382⟩,⟨(R Z1248 u87 87),Z5038,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2099 u102 102),(R (R Z6600 u30 30) u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u124 Z3083 124),(R (R Z7307 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4493,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u124 Z1449 124),Z5322,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2493 49),(R Z6877 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3388,(R (R Z7379 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7527,(R u65 Z65 65)⟩,⟨Z1032,(R Z4785 u87 87),Z1032,Z1032⟩,⟨Z1754,(R Z5550 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2720 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z270,Z4012,(R Z7657 u30 30),Z270⟩,⟨Z1156,(R Z4938 u87 87),Z1156,Z1156⟩,⟨Z2026,Z5846,Z2026,Z2026⟩,⟨Z2869,Z7215,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R Z4284 u102 102),(R (R Z7793 u30 30) u64 64),(R u65 Z434 65)⟩,⟨(R u26 Z1316 26),Z5212,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),(R Z6763 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7325 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5362,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u113 Z2519 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R Z7565 u64 64),(R u65 Z126 65)⟩,⟨(R Z1068 u29 29),Z4812,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1849,Z5667,Z1849,Z1849⟩,⟨(R Z2782 u126 126),(R (R Z7064 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z321,Z4054,(R Z7686 u64 64),Z321⟩,⟨Z1203,Z4965,Z1203,Z1203⟩,⟨Z2052,(R (R Z6172 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2886,(R Z7248 u30 30),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z545 107),Z4336,(R Z7845 u64 64),(R u107 Z545 107)⟩,⟨Z1392,(R Z5250 u102 102),Z1392,Z1392⟩,⟨(R u45 Z2306 45),(R Z6784 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,(R (R Z7341 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z954,Z4620,Z954,Z954⟩,⟨Z1589,(R Z5419 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2554 113),(R Z6937 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,Z7423,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,Z3875,Z7591,Z172⟩,⟨(R Z1121 u30 30),(R Z4860 u102 102),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1882,(R Z5753 u102 102),Z1882,Z1882⟩,⟨Z2813,(R Z7140 u30 30),Z2813,Z2813⟩⟩,⟨⟨Z354,(R Z4092 u102 102),(R Z7733 u30 30),Z354⟩,⟨Z1219,Z5012,Z1219,Z1219⟩,⟨Z2068,Z6328,Z2068,Z2068⟩,⟨Z2999,(R Z7289 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R Z4382 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,(R Z5285 u102 102),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6835,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R (R Z7360 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z992,Z4693,Z992,Z992⟩,⟨Z1630,(R Z5465 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2617 113),Z6963,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,Z7448,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38324 ok38324)
