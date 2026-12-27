import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25408 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 927831144039825438) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 90169080578056) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211025) (lf 8707908134668730171440) (lf 7584211025) (lf 7584211025))) (node (node (lf 92919001325701) (lf 954876383787122766) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723179) (lf 7379517379178834346028) (lf 59927477723179) (lf 59927477723179)) (node (lf 974937) (lf 6567833600744187363340) (lf 974937) (lf 974937)) (lf 16376496348)) (node (node (lf 44533509398543) (lf 900799095412162576) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376418857106) (lf 837769591349788726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810645) (lf 747687708834709540) (lf 1810645) (lf 1810645)) (lf 3326251)) (node (node (lf 6715326495144419672198) (lf 8265096191712208519192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 116009215361044) (lf 516157) (lf 516157)) (node (lf 62129453998121) (lf 104464611000356) (lf 62129453998121) (lf 62129453998121)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 819749701120606252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 7822239229252087496734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 7674638242969750470664) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 134153170223166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624254603) (lf 6862873421732043227152) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 8855337969871575646252) (lf 103915460059301) (lf 103915460059301)) (node (lf 1108004269683425430) (lf 7674692288364302270476) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3252619)) (node (node (lf 97317584773263) (lf 954846689523630104) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437512784544503578662) (lf 8855337977568157040698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1990885) (lf 882798996190953514) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 972865490711117960) (lf 1080956277062172700) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 8560081975002093977638) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 878301992559493136))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 7822347315643144585246) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595529) (lf 78074720927756) (lf 132505178595529) (lf 132505178595529)) (lf 16712114419)) (node (node (lf 81000834017446539126980612) (lf 6862900443329807499280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 12214435894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101272265) (lf 6936723447322287325198) (lf 15101272265) (lf 15101272265)) (lf 3457297)) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 8265069196502723313736) (lf 105016045559987) (lf 105016045559987)) (node (lf 7047258181) (lf 15570567272) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 10478164998020038557708) (lf 1116992771199516700) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128106595147913) (lf 15839420524) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 8707655929791062081578) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 927848735823216664))) (node (node (node (lf 1122313) (lf 1008908582051905594) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 8264961092519480180776) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745107) (lf 6936714439023520940044) (lf 1745107) (lf 1745107)) (lf 16577781943)) (node (node (lf 113809185431691) (lf 8855211853688846254096) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833297) (lf 136352864600136) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810643) (lf 10738630676) (lf 1810643) (lf 1810643)) (lf 3440927)) (node (node (lf 116558434312338) (lf 7822239225953552613400) (lf 116558434312338) (lf 116558434312338)) (node (lf 4094124061) (lf 14161084424) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 855771350710796430) (lf 131948912148508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15772246155) (lf 7674476113383164837896) (lf 15772246155) (lf 15772246155)) (node (lf 13503521126143666995278) (lf 97868346441776) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 10939367452)))) (node (node (node (node (lf 1204357) (lf 1008895937332641822) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 8855211861385427648542) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405532717199) (lf 91268592222216) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 104465550524466) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110512261243017) (lf 1117005970372755534) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 9150404810258172526636) (lf 59926672416805) (lf 59926672416805)) (node (lf 974871) (lf 7231916387398939181068) (lf 974871) (lf 974871)) (lf 134156258083004)) (node (node (lf 44533509398537) (lf 927820693310636048) (lf 44533509398537) (lf 44533509398537)) (node (lf 3422855189) (lf 7822320307239519846454) (lf 3422855189) (lf 3422855189)) (node (lf 1843297) (lf 11007164452) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1261056275853262868) (lf 756691601501437980) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1614019) (lf 1062965520469164052) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 134151425392676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 900827139401121836) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 7379535385880762466334) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 114358336749576) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 134156257230956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476885643) (lf 756683904920027152) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 1080958476085723180) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120901717) (lf 9002857861673805905932) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 97316510998665) (lf 6862900447727854010392) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 8855364999165921312826) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990887) (lf 1098971778305130538) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 3959660571) (lf 12482723868) (lf 3959660571) (lf 3959660571)) (node (lf 13893181639) (lf 14161330214) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 1008913528579162128))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 9150539910550412492830) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595473) (lf 747685508469276684) (lf 132505178595473) (lf 132505178595473)) (lf 16443547861)) (node (node (lf 774698310208405636) (lf 9150296708473952649232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 131953610063926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564270233) (lf 103363622961166) (lf 14564270233) (lf 14564270233)) (lf 3408153)) (node (node (lf 12013756563) (lf 774702703892070424) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 9150666034429723279432) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 882808891795603516) (lf 7315693605) (lf 7315693605)) (lf 3539279)) (node (node (lf 10551960982613777399822) (lf 1008908577555300380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668971721) (lf 1098994320172548156) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429734148749317144620) (lf 127554758180906) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1116982327987077144))) (node (node (node (lf 40134926082057) (lf 1116999922454822970) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 1080956277062467624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 8781388846397831544844) (lf 1744981) (lf 1744981)) (lf 136905775554793)) (node (node (lf 711647915559436422) (lf 9664299024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131953275011216) (lf 16643981388) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728667) (lf 93468420816916) (lf 1728667) (lf 1728667)) (lf 3178789)) (node (node (lf 1237015) (lf 7600896311467144855576) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 116009215295500) (lf 12685107373) (lf 12685107373)) (node (lf 16040927463) (lf 7674611236765148987428) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 123705863905425) (lf 1080977167783411740) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928820162573) (lf 81372987424776) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194319) (lf 127555160834096) (lf 16175194319) (lf 16175194319)) (lf 116559171977244)))) (node (node (node (node (lf 1204359) (lf 1116982328389730334) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 109961766567966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071971074416623758) (lf 93467615510536) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584161873) (lf 104466221613116) (lf 7584161873) (lf 7584161873))) (node (node (lf 7379454317793767399558) (lf 1117009268907638868) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 7822257251347178405932) (lf 33538124849165) (lf 33538124849165)) (node (lf 2023641) (lf 97865930522636) (lf 2023641) (lf 2023641)) (lf 1949886)) (node (node (lf 10035389090457605734408) (lf 8855364976076177129488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852236837) (lf 1008906378532192310) (lf 7852236837) (lf 7852236837)) (node (lf 123709823844560) (lf 1062939682751217700) (lf 123709823844560) (lf 123709823844560)) (lf 3424567)) (node (node (lf 84122774184073) (lf 927828389891653660) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 116011094507580) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915945) (lf 8707709969688055742500) (lf 136904835915945) (lf 136904835915945)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 8855274911780210950174) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192781) (lf 7231970428395444469768) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 8560226102284798001212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944059559947) (lf 900799095143366672) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511117) (lf 9150512896649229615148) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510288921) (lf 81373390077966) (lf 6510288921) (lf 6510288921)) (lf 3178765)) (node (node (lf 114910844559501) (lf 7822131139562495524888) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107989974220161190) (lf 8855446063959214129210) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 936845490254381104) (lf 1925283) (lf 1925283)) (lf 3375433)) (node (node (lf 12550660251) (lf 14227767324) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 11946057778) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 8560136018197622521894) (lf 7315742763) (lf 7315742763)) (lf 89620398440472))) (node (node (node (lf 11208302727) (lf 954870335600754742) (lf 11208302727) (lf 11208302727)) (node (lf 792726454291169416) (lf 94569274638376) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353681) (lf 846764700271607820) (lf 132506252353681) (lf 132506252353681)) (lf 16712130803)) (node (node (lf 1171471) (lf 7600815242275805528080) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 113262180548666) (lf 7583703085) (lf 7583703085)) (node (lf 761931) (lf 8707709957593427836942) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 1946361877) (lf 9150359763266782461976) (lf 1946361877) (lf 1946361877)) (node (lf 855787295844221082) (lf 1117024657037197388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15638241477) (lf 1071960076145508412) (lf 15638241477) (lf 15638241477)) (lf 3473749)) (node (node (lf 105014166282391) (lf 927851479636181020) (lf 105014166282391) (lf 105014166282391)) (node (lf 7969930299079227113608) (lf 1062965524495695952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177963) (lf 7674692304856976687146) (lf 16175177963) (lf 16175177963)) (lf 107213926793244))) (node (node (node (lf 79791760605869319544422404) (lf 1008916280780783688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 102266124582956) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 6494019602851450667020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905708437720)) (node (node (lf 927828394321764486) (lf 136349106503696) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959873587) (lf 136353267253326) (lf 3959873587) (lf 3959873587)) (node (lf 6510321749) (lf 103364025614356) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 10268893331) (lf 7822320290746845429784) (lf 10268893331) (lf 10268893331)) (node (lf 4228341791) (lf 14161117196) (lf 4228341791) (lf 4228341791)) (node (lf 16577847527) (lf 96768029491236) (lf 16577847527) (lf 16577847527)) (lf 3342697)) (node (node (lf 123156108083344) (lf 1117009263874179100) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114947084) (lf 792721504474628104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 7674692308155511570480) (lf 1974385) (lf 1974385)) (lf 136352529055772)))) (node (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 8560054936911655288840) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 129754989428796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885804043) (lf 1117024662070427760) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292645) (lf 900814488574951468) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728663) (lf 127552744914956) (lf 1728663) (lf 1728663)) (lf 991345)) (node (node (lf 114908697059469) (lf 10200776728) (lf 114908697059469) (lf 114908697059469)) (node (lf 1387172460931465236) (lf 8265096208204882935862) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 123709555343520) (lf 882796797167697958) (lf 123709555343520) (lf 123709555343520)) (lf 3350935)) (node (node (lf 720660063086346376) (lf 1116979577059786780) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111478853765) (lf 129756533358700) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 93469628776486) (lf 136905372803273) (lf 136905372803273)) (lf 107212047613968))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 9150485867354883948574) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750363153) (lf 8781496930589865377800) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 8781695117560772362300) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143965709) (lf 1080943082922541072) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884133) (lf 8855446056262632734764) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101272277) (lf 846764700405825550) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 114910844690577) (lf 7379454317788934766616) (lf 114910844690577) (lf 114910844690577)) (node (lf 1531963) (lf 1008916274136842312) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 846774597218435122) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539273)) (node (node (lf 10478020865789331144716) (lf 900819985864507420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99135164195684672269221896) (lf 14161526846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 6936768498711723900970) (lf 15906726059) (lf 15906726059)) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957384) (lf 116559507521576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898670224) (lf 1062937482385784844) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023667)) (node (node (lf 81605370651179753903570950) (lf 7379472327789397770256) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703057) (lf 136351925076026) (lf 7583703057) (lf 7583703057)) (node (lf 679963) (lf 738678309751390228) (lf 679963) (lf 679963)) (lf 3490077)) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 9150666037728258162766) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1062963872007028816) (lf 15906676901) (lf 15906676901)) (lf 3539287)) (node (node (lf 720663361889681550) (lf 1117002666804314140) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8560262142083443753096) (lf 6493884492663606050824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 7674728333653995716650) (lf 15906676909) (lf 15906676909)) (lf 107214597963804))) (node (node (node (lf 92919001325703) (lf 116561319460940) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 116559775957036) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117540287063797563540) (lf 7674611223571009454092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443613405)) (node (node (lf 26939175854093) (lf 7379535378184181071888) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213598867) (lf 131956428636256) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820701) (lf 127553281785876) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 10671546515) (lf 1080947480969445400) (lf 10671546515) (lf 10671546515)) (node (lf 12819325111) (lf 1062965519932293132) (lf 12819325111) (lf 12819325111)) (node (lf 15503777959) (lf 8707655926492527198244) (lf 15503777959) (lf 15503777959)) (lf 3342701)) (node (node (lf 1351843) (lf 6862945487022662680606) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 936836692550746120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 9002857881465015205936) (lf 62129856946225) (lf 62129856946225)) (lf 878304192522305566))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848736225869854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 774706002426953758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967751) (lf 6936714436824497684488) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210993) (lf 8781695110963702595632) (lf 7584210993) (lf 7584210993))) (node (node (lf 92919001391241) (lf 1008919579315667022) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 7600878308063751618604) (lf 59926403964941) (lf 59926403964941)) (node (lf 729111) (lf 96766418878476) (lf 729111) (lf 729111)) (lf 16376496316)) (node (node (lf 26939175837705) (lf 7600959357463881646096) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 7600896327959819272246) (lf 4094058533) (lf 4094058533)) (node (lf 794719) (lf 765702107344224292) (lf 794719) (lf 794719)) (lf 3178801)) (node (node (lf 1253401) (lf 9150539907251877609496) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 14161182740) (lf 516145) (lf 516145)) (node (lf 66527500509225) (lf 114360215797796) (lf 66527500509225) (lf 66527500509225)) (lf 3252619))) (node (node (node (lf 1089541) (lf 878301994438541356) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 8264961087021922041886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523123217) (lf 8560081958509419560968) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191877809) (lf 129755526299716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 684626313297985552) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 8560136003903971360780) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 114909770817679) (lf 1008889885857382424) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512784544503578646) (lf 1080966172667117626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876163) (lf 936842191719497770) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 1269787) (lf 1116985074618007580) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 950373881590972452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579048063144) (lf 103365233573926) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 900827137522073616))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 8855364983772758523934) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858284177) (lf 6936615359831718608908) (lf 114912858284177) (lf 114912858284177)) (lf 16443662549)) (node (node (lf 81000834017453136398098436) (lf 7379409277394614468624) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 113261912113206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16711950553) (lf 93468018163726) (lf 16711950553) (lf 16711950553)) (lf 3490065)) (node (node (lf 10403094675) (lf 6715389545532692463640) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 8855365006862502707272) (lf 105016045559979) (lf 105016045559979)) (node (lf 7047258149) (lf 15839002732) (lf 7047258149) (lf 7047258149)) (lf 3359055)) (node (node (lf 1302559) (lf 900822184887795740) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 16376291444) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 97867943788586) (lf 1941613) (lf 1941613)) (lf 954852741401444376))) (node (node (node (lf 22541666230281) (lf 1008913531397734458) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498123) (lf 9150404808059149271080) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728707) (lf 7674584201973245181964) (lf 1728707) (lf 1728707)) (lf 2039929)) (node (node (lf 87420906365063) (lf 9150359758868735950864) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030800529) (lf 14227767372) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810635) (lf 846764700808478740) (lf 1810635) (lf 1810635)) (lf 3473695)) (node (node (lf 954846693886673028) (lf 9150404799263056248856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 499757) (lf 950362884595482632) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 6494019616045590200356) (lf 7449944167) (lf 7449944167)) (lf 3473761)) (node (node (lf 88521357598865) (lf 136347495530524) (lf 88521357598865) (lf 88521357598865)) (node (lf 1053955576127045770) (lf 720654014831771656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 103365904662576) (lf 16175194347) (lf 16175194347)) (lf 13086851100)))) (node (node (node (node (lf 1335429) (lf 1008913529518686238) (lf 1335429) (lf 1335429)) (node (lf 1026915284316102818) (lf 9150359766565317345310) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1071971074416656582) (lf 6936723444023752441864) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695729) (lf 114361155321906) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7379382255801213173892) (lf 1008922875703066708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 7379535393577343860780) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038938879508502) (lf 8560081960708442816524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577847487)) (node (node (lf 10035389073414974177288) (lf 1008885487811264528) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852154917) (lf 8265042165009354391606) (lf 7852154917) (lf 7852154917)) (node (lf 6510288977) (lf 846766900637040676) (lf 6510288977) (lf 6510288977)) (lf 3506485)) (node (node (lf 1261056275853262856) (lf 10603446300) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630403) (lf 116009483894820) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 7231970443788607258660) (lf 136905372803303) (lf 136905372803303)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 107213927055404) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 837756397210255390) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 7674728343549600366652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624500363) (lf 9663905808) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511141) (lf 1116987273641558060) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973385241) (lf 7674728317161321299980) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 114908697043081) (lf 7379409281792660979736) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 9150512904345811009594) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892547) (lf 11812470832) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 3959676955) (lf 13422362652) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 14161362986) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 129753513033766) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 1080971122617221136))) (node (node (node (lf 2617368583) (lf 107214598144054) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 8855446048566051340318) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353737) (lf 765699906978791436) (lf 132506252353737) (lf 132506252353737)) (lf 1117027414004498644)) (node (node (lf 94567664820362) (lf 92368640737296) (lf 94567664820362) (lf 94567664820362)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 16711884953) (lf 7231970431693979353102) (lf 16711884953) (lf 16711884953)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1008919572671742028) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 936852087324147772) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 10551960982613777367054) (lf 1080966172666970140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 950373883738456132) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 129753781469226) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1116999920173121560))) (node (node (node (lf 79790579942186610048679940) (lf 109964249628744) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 7822347321140702724136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (lf 136905641238745)) (node (node (lf 7600770206283894702214) (lf 116557896908816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131953274978448) (lf 116562057658446) (lf 131953274978448) (lf 131953274978448)) (node (lf 1663131) (lf 96766955749396) (lf 1663131) (lf 1663131)) (lf 3195173)) (node (node (lf 2080579607) (lf 8855274908481676066840) (lf 2080579607) (lf 2080579607)) (node (lf 12685099180) (lf 950349690724188172) (lf 12685099180) (lf 12685099180)) (node (lf 16577798375) (lf 8560054952304818077732) (lf 16577798375) (lf 16577798375)) (lf 3178857)) (node (node (lf 88521290481808) (lf 1117005965339246620) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928551661581) (lf 738678308946083848) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 129754184122416) (lf 16040943823) (lf 16040943823)) (lf 116561319460892)))) (node (node (node (node (lf 1335431) (lf 1116999920575774750) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 10603823134) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 6936741458422261956616) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584161841) (lf 107764756545596) (lf 7584161841) (lf 7584161841))) (node (node (lf 7379454317793767399556) (lf 1080987066810892384) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 8264979109117012951084) (lf 59927477723173) (lf 59927477723173)) (node (lf 1777815) (lf 103363488743436) (lf 1777815) (lf 1777815)) (lf 16510730430)) (node (node (lf 79724190736521) (lf 8855446040869469945872) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236821) (lf 1116992771199696950) (lf 7852236821) (lf 7852236821)) (node (lf 1013430876934635680) (lf 792724804620124198) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506487)) (node (node (lf 88520954929289) (lf 954849988058529820) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681079912863791333380) (lf 116011228725310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 8781496945983028166692) (lf 136905372803301) (lf 136905372803301)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9150422816960100646942) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 7674692286165279014920) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367650955440) (lf 8707800054874742849596) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 42332338626571) (lf 79169937702928) (lf 42332338626571) (lf 42332338626571)) (node (lf 130304812916909) (lf 8265096202707324796972) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120901705) (lf 738678309348737038) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 97317584773257) (lf 8264852997332330070040) (lf 97317584773257) (lf 97317584773257)) (node (lf 1107989974220161174) (lf 9150593969139103825978) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990851) (lf 1062946279820984368) (lf 1990851) (lf 1990851)) (lf 3408201)) (node (node (lf 12550627467) (lf 15033171996) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 950367285460631602) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 8707709970787567370278) (lf 7449960491) (lf 7449960491)) (lf 107212584484888))) (node (node (node (lf 13355786375) (lf 1008906383028650038) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915957412) (lf 9150359772062875484200) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1080987069898670280) (lf 882793497290637324) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2040055)) (node (node (lf 43431850270731) (lf 94567664025616) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695672337) (lf 116560715481146) (lf 62125695672337) (lf 62125695672337)) (node (lf 1007709) (lf 8781496933888400261134) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295844155546) (lf 8265096221399022469198) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15638241445) (lf 936856485370658884) (lf 15638241445) (lf 15638241445)) (lf 3490133)) (node (node (lf 105014166282383) (lf 954873077803057180) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560226109437932765320) (lf 1099008065611399276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 8560136020396645777450) (lf 15906726061) (lf 15906726061)) (lf 1335324))) (node (node (node (lf 84122371432583) (lf 1080973874818842696) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350187) (lf 109962706092076) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726246480931749908) (lf 93467883945996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1121531563521933528)) (node (node (lf 927828394254614662) (lf 6863008529720864587792) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816619585683) (lf 123159530176596) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321741) (lf 104463537258516) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 10671562903) (lf 8265042148516679974936) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 950362884863918092) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 6936768495413189017636) (lf 16040911047) (lf 16040911047)) (lf 3195245)) (node (node (lf 303139) (lf 1080987063388209180) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 10738532360) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8560136023695180660784) (lf 62129856946281) (lf 62129856946281)) (lf 878294296917508126)))) (node (node (node (node (lf 1597579) (lf 1116985077504344104) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 131951999451166) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434573) (lf 96766150443016) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107217) (lf 130854501072956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9597722763) (lf 684626310076760080) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 7600959372857044434988) (lf 103915728511147) (lf 103915728511147)) (node (lf 2023623) (lf 129751768203276) (lf 2023623) (lf 2023623)) (lf 991329)) (node (node (lf 88520417992841) (lf 900803493189877784) (lf 88520417992841) (lf 88520417992841)) (node (lf 1387172460931350548) (lf 9150539923744552026166) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 876647) (lf 792727003643379754) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 972865490711134356) (lf 11274616860) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026937276696404162) (lf 130856044986478) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803241) (lf 6936741474914936373286) (lf 136905372803241) (lf 136905372803241)) (lf 734173610343907344))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1008893184392658974) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843385361) (lf 8707800026287440527368) (lf 62127843385361) (lf 62127843385361)) (node (lf 1108019665060905138) (lf 8781713131959281877052) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 42334217707533) (lf 1116971880478375952) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368585) (lf 882793497424855054) (lf 14564368585) (lf 14564368585)) (lf 3375377)) (node (node (lf 6493974569610265067656) (lf 756688305382555672) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 94902964506261946789871642) (lf 1080973869248512072) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 855781796473192498) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 10478164980977407000588) (lf 100060658843676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 14161576004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 7231916403891613597738) (lf 16040943819) (lf 16040943819)) (lf 837759151089598488))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881915941000) (lf 123156577386536) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8855446076609906933904) (lf 6272631652368769122316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16577880247)) (node (node (lf 9961593089371192508422) (lf 774698305845559312) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914660876304) (lf 13422395464) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1007691) (lf 765699907515662356) (lf 1007691) (lf 1007691)) (lf 3522845)) (node (node (lf 117108257235077) (lf 131951596797976) (lf 117108257235077) (lf 117108257235077)) (node (lf 499771) (lf 9150593983432754987092) (lf 499771) (lf 499771)) (node (lf 16443547845) (lf 6494001601647080685604) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 855771900802187414) (lf 113254932774940) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 8560172049193664806954) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107214866432028))) (node (node (node (lf 110511187370119) (lf 123158389325900) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 8560054939110678544396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443613373)) (node (node (lf 44531361898509) (lf 7600896307069098344464) (lf 44531361898509) (lf 44531361898509)) (node (lf 837769598262853778) (lf 136354475212896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241755165) (lf 129752305074196) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 10671546503) (lf 1116976278525280280) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 1098994316951322636) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 9002803831672416895012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479)) (node (node (lf 1368227) (lf 7822176178857304195102) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211049) (lf 7674728336952530599984) (lf 7584211049) (lf 7584211049)) (lf 900809546275553310))))) (node (node (node (node (node (lf 1106053) (lf 954852741804097566) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 7600833264370896437278) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912858267791) (lf 8560027915313891016712) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856716849) (lf 8781713125362212110384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 110511187435657) (lf 1080977173353726030) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 8264961094718503436332) (lf 33538393350181) (lf 33538393350181)) (node (lf 974919) (lf 6936768482219049484300) (lf 974919) (lf 974919)) (lf 16376365244)) (node (node (lf 44531361882121) (lf 8265042144118633463824) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 8264979114614571089974) (lf 4094058517) (lf 4094058517)) (node (lf 778319) (lf 792723705108496420) (lf 778319) (lf 778319)) (lf 3211569)) (node (node (lf 1261021641035644936) (lf 9150593950447406153752) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926021685296) (lf 950362885400789012) (lf 175926021685296) (lf 175926021685296)) (node (lf 108807751488355205487820840) (lf 127554355527716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375481))) (node (node (node (lf 872488965) (lf 837764099630121004) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8855256897381701435422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 103363220307976) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 134154378182736) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 8855121781696298680336) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 927836086473424940) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288981) (lf 8707709956493916209164) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 114910844559503) (lf 1080947480969052184) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503480342) (lf 1116994970222952506) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876131) (lf 1044928582776586282) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 2080612379) (lf 11543085084) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 1062965521542905892) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 104464745218086) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 107212048007184))) (node (node (node (lf 13221798021) (lf 16644595832) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 9150512888952648220702) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353743) (lf 81373255860236) (lf 132506252353743) (lf 132506252353743)) (lf 16712114405)) (node (node (lf 774698310208405636) (lf 711647911062257680) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 116560447045686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272217) (lf 6936741461720796839950) (lf 15101272217) (lf 15101272217)) (lf 3522833)) (node (node (lf 12013707411) (lf 6862963498122637312024) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 8265096218100487585864) (lf 105016045559963) (lf 105016045559963)) (node (lf 7852630117) (lf 16375873652) (lf 7852630117) (lf 7852630117)) (lf 3408207)) (node (node (lf 10551960965571011592206) (lf 102259682131996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455598217) (lf 950367286131720252) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 103365502009386) (lf 62129722466349) (lf 62129722466349)) (lf 1008913529116033048))) (node (node (node (lf 40133852274697) (lf 1080971125435793466) (lf 40133852274697) (lf 40133852274697)) (node (lf 837764100167843978) (lf 8264979106917989695528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1990867) (lf 8560027917512914272268) (lf 1990867) (lf 1990867)) (lf 8121131113)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318323159184) (lf 15033172044) (lf 97318323159184) (lf 97318323159184)) (node (lf 1810587) (lf 1062937482922655764) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 116558232961156) (lf 7379535382582227583000) (lf 116558232961156) (lf 116558232961156)) (node (lf 499741) (lf 1071972718918615048) (lf 499741) (lf 499741)) (node (lf 7047274535) (lf 93469494558756) (lf 7047274535) (lf 7047274535)) (lf 3490145)) (node (node (lf 123705863954585) (lf 954876376337989660) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162629) (lf 6936615357632695353352) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 104465416306736) (lf 132507192090831) (lf 132507192090831)) (lf 113260637044764)))) (node (node (node (node (lf 1597573) (lf 1080953531370700830) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 100066161770526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936862535504150670) (lf 8560036922513145774088) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194641) (lf 129754318340146) (lf 7584194641) (lf 7584194641))) (node (node (lf 7379454313395251101828) (lf 1008922877850550356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 837764093791649836) (lf 59927477755949) (lf 59927477755949)) (node (lf 1777875) (lf 8707655913298387664908) (lf 1777875) (lf 1777875)) (lf 2015470)) (node (node (lf 10035389090457605750796) (lf 1080943082922934288) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852154901) (lf 9150485880549023481910) (lf 7852154901) (lf 7852154901)) (node (lf 12986944728738600517712) (lf 936838893184614436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869)) (node (node (lf 1261056275853246472) (lf 900806791724777500) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1663171) (lf 116009618112550) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 7674692301558441803812) (lf 132506789404841) (lf 132506789404841)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 954857689941966892) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7822257243650597011486) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418185) (lf 129751499767816) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 8560172059089269456956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 819734300642738192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8265069181109560524844) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510288969) (lf 8560226075896518934540) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 97317584773261) (lf 711652309108768792) (lf 97317584773261) (lf 97317584773261)) (node (lf 135802505322663) (lf 8855392020763685584954) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990891) (lf 846773497706807344) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 10671579283) (lf 622620) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 14161412144) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 7231970444888118886438) (lf 1925227) (lf 1925227)) (lf 1116982327450206224))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 9150593953745941037086) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085524113) (lf 792721504743063564) (lf 123709085524113) (lf 123709085524113)) (lf 2023543)) (node (node (lf 94567463469188) (lf 7379454313390888255504) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288703017) (lf 109963645616186) (lf 3288703017) (lf 3288703017)) (node (lf 9150593986187708924056) (lf 7674692289463813898254) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3473689)) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1080977167783411788) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906709733) (lf 1044938478381236284) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 88521357615247) (lf 1116994970222805020) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668906121) (lf 1062965523690389572) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148749316948012) (lf 134151828045866) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 89620801110044))) (node (node (node (lf 79791760533807327459983364) (lf 927851487487967304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 9150512894450206359592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632900) (lf 91268860657676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1121531563521933528)) (node (node (lf 927820697673220230) (lf 123154966773776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 123159127523406) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 120960373571738) (lf 9002803822876323872788) (lf 120960373571738) (lf 120960373571738)) (lf 3227941)) (node (node (lf 3691192343) (lf 9150422813661565763608) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 950356287794053132) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863)) (lf 3211625)) (node (node (lf 123156108132504) (lf 1008922871206674460) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947140) (lf 747685508200841224) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 134152230699056) (lf 16040911055) (lf 16040911055)) (lf 123158389325852)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (node (lf 30239321546759) (lf 113260301500446) (lf 30239321546759) (lf 30239321546759)) (node (lf 1712209) (lf 7231889363602151653384) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 114361826410556) (lf 7583965233) (lf 7583965233))) (node (node (lf 1006739467) (lf 1080987068958376032) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 8855274919476792344620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728711) (lf 107761535320076) (lf 1728711) (lf 1728711)) (lf 16510730430)) (node (node (lf 88520417992845) (lf 9150666003643397701648) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852040213) (lf 7822347328837284118582) (lf 7852040213) (lf 7852040213)) (node (lf 123709823844512) (lf 11141382182) (lf 123709823844512) (lf 123709823844512)) (lf 3359035)) (node (node (lf 88520954912905) (lf 1008893184392282140) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 116011631378500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 9002857874867945439268) (lf 132506789388457) (lf 132506789388457)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 7822320294045380313118) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418129) (lf 8560136001704948105224) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085497268139327664) (lf 8781587031169715273788) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15944059559941) (lf 927820693310242832) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577741) (lf 8855392013067104190508) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286937) (lf 747685508603494414) (lf 5973286937) (lf 5973286937)) (lf 3326221)) (node (node (lf 114909770817673) (lf 8855148807692109463576) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107986125593821334) (lf 9150666026733141884986) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990819) (lf 1098975076840013872) (lf 1990819) (lf 1990819)) (lf 3424585)) (node (node (lf 837756402512576650) (lf 16107044892) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729796874249) (lf 1062965522482430002) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 8781496947082539794470) (lf 16040960235) (lf 16040960235)) (lf 774708756306296856))) (node (node (node (lf 10134610055) (lf 1008913531129298998) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 11274911784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1008921229322158224) (lf 936836692819181580) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130791)) (node (node (lf 43431850270727) (lf 6715389541134645952528) (lf 43431850270727) (lf 43431850270727)) (node (lf 3288670225) (lf 123157785346106) (lf 3288670225) (lf 3288670225)) (node (lf 761883) (lf 7674728318260832927758) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 5704458261) (lf 10201169944) (lf 5704458261) (lf 5704458261)) (node (lf 846779546229620890) (lf 8855446074954330406990) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16443613413) (lf 1044942876427747396) (lf 16443613413) (lf 16443613413)) (lf 3539285)) (node (node (lf 105014032031895) (lf 1008916274136809500) (lf 105014032031895) (lf 105014032031895)) (node (lf 8560262138234951729288) (lf 720652915320127496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177957) (lf 8707709972986590625834) (lf 16175177957) (lf 16175177957)) (lf 1597468))) (node (node (node (lf 92918464454791) (lf 113262784528460) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 11543347244) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470204565) (lf 6936741460621285212172) (lf 134704470204565) (lf 134704470204565)) (lf 136905708339416)) (node (node (lf 1187857) (lf 819734302119346192) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 131955623329876) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321693) (lf 107762072190996) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 10268893319) (lf 9150485864056349065240) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148511) (lf 950367282910494732) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911015) (lf 7674638258362913259556) (lf 16040911015) (lf 16040911015)) (lf 3244397)) (node (node (lf 319523) (lf 1117015860944044060) (lf 319523) (lf 319523)) (node (lf 61028331806735) (lf 846764700003172360) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211053) (lf 8707709976285125509168) (lf 7584211053) (lf 7584211053)) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 11544059948) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 136350046027806) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535523155985) (lf 6936768480020026228744) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107185) (lf 134153036005436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403029131) (lf 6346364587667236257808) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630359) (lf 134149814779916) (lf 1630359) (lf 1630359)) (lf 925793)) (node (node (lf 97316511015049) (lf 83567984214040) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 11409817642) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 972861642219094152) (lf 92364077334556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 954873085387358340) (lf 134154579869812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789159081) (lf 96768163708966) (lf 132506789159081) (lf 132506789159081)) (lf 878288798419763216))) (node (node (node (lf 11074117765) (lf 15033720928) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 1080950779504328734) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192721) (lf 720654015100207116) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8707800059272789360708) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 6346391609265000529936) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 9150666019036560490540) (lf 130304812884109) (lf 130304812884109)) (node (lf 16711885013) (lf 936836692953399310) (lf 16711885013) (lf 16711885013)) (lf 3408145)) (node (node (lf 7674638247921714299016) (lf 7600815246673852039192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 94905178124558541550665770) (lf 1117002666804346952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315726437) (lf 12617777212) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 10478164998020038606868) (lf 927841584031383580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485861384) (lf 14161674320) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 7674638261661448142890) (lf 16040943787) (lf 16040943787)) (lf 878304192119652376))) (node (node (node (lf 13356032135) (lf 954865386523361338) (lf 13356032135) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 131952670539816) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080987069898621072) (lf 6493992581253686394892) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023655)) (node (node (lf 9961593097067773902854) (lf 7600833256674315042832) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390276241) (lf 116561655005256) (lf 97318390276241) (lf 97318390276241)) (node (lf 614427) (lf 792721505279934484) (lf 614427) (lf 614427)) (lf 3359007)) (node (node (lf 83572884127876) (lf 136349643374616) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124077) (lf 116009215262728) (lf 4094124077) (lf 4094124077)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 855771900802187406) (lf 116553870311452) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15772278987) (lf 6936606350433440595976) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 8560226092389193351210) (lf 1957999) (lf 1957999)) (lf 109962102112284))) (node (node (node (lf 84122371432581) (lf 131954482479180) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 131952938975276) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 8707628891700623392780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443482301)) (node (node (lf 26939175854089) (lf 8855274904083629555728) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 136355548954736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305045) (lf 134150351650836) (lf 15101305045) (lf 15101305045)) (lf 3162411)) (node (node (lf 12282224791) (lf 7822347312344609701912) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 950356287928270862) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 97867541135396) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 1400995) (lf 8855193846986918133790) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 6272631650169745866760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 8560172052492199690288) (lf 62129856913489) (lf 62129856913489)) (lf 900827138461597726))))) (node (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 8264916051025648255006) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405666967695) (lf 6494001586253917896712) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194665) (lf 103366038880306) (lf 7584194665) (lf 7584194665))) (node (node (lf 110512261177481) (lf 1117005968225271886) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 8855256905078282829868) (lf 26941055082509) (lf 26941055082509)) (node (lf 581655) (lf 7010555458514021908492) (lf 581655) (lf 581655)) (lf 15839494332)) (node (node (lf 44533509398541) (lf 8855337954478412857360) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236851) (lf 9150422830154240180278) (lf 7852236851) (lf 7852236851)) (node (lf 778271) (lf 801730904363253796) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 10330573011789929414664) (lf 9150666008041444212760) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 950367283447365652) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 129753378816036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 878304193461829676) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 9150404802561591132190) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 107761266884616) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856689) (lf 129757942218856) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624270987) (lf 9150269686876188377104) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 1008900880974053420) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973385289) (lf 8781496932788888633356) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 88520417976457) (lf 1116976278524887064) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841255) (lf 7822347331036307374138) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925351) (lf 1062942981286101034) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 1946378259) (lf 12214255644) (lf 1946378259) (lf 1946378259)) (node (lf 5302198343) (lf 1071972720797663268) (lf 5302198343) (lf 5302198343)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 927848735286345744))) (node (node (node (lf 1006706695) (lf 878304194132918326) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 8265096195010743402526) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573265) (lf 738678309214519308) (lf 123709085573265) (lf 123709085573265)) (lf 16712114389)) (node (node (lf 79174300680324) (lf 8855148803294062952464) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711885001) (lf 6936768483318561112078) (lf 16711885001) (lf 16711885001)) (lf 3375385)) (node (node (lf 12013723795) (lf 7379472332187444281368) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 8855446071655795523656) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 855787294031331388) (lf 7315693637) (lf 7315693637)) (lf 3457359)) (node (node (lf 10551960982613777399830) (lf 954865381221548060) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595131529) (lf 1062965523153518652) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144652) (lf 107763548586026) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 1080971123154092056))) (node (node (node (lf 40134926016521) (lf 1116994973108994106) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 9150485872852442087464) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728659) (lf 8707601870102859120652) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 113810124972175) (lf 102264245534736) (lf 113810124972175) (lf 113810124972175)) (node (lf 131953275011240) (lf 16107044940) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 116558434312324) (lf 837753098675372056) (lf 116558434312324) (lf 116558434312324)) (node (lf 4094009373) (lf 950340894631034892) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 6936741473815424745508) (lf 7449927719) (lf 7449927719)) (lf 3514795)) (node (node (lf 123705863954577) (lf 1008919572671741980) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535388872717) (lf 7674485120582419595272) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 114361021104176) (lf 16175194343) (lf 16175194343)) (lf 113262784528412)))) (node (node (node (node (lf 1138823) (lf 1080971123556745246) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 102265185058846) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1071971074416656526) (lf 6494019600652427411464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584194609) (lf 134152364916786) (lf 7584194609) (lf 7584194609))) (node (node (lf 7379454317793297612932) (lf 1080980471888609364) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 7600896322462261133356) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777863) (lf 9002803818478277361676) (lf 1777863) (lf 1777863)) (lf 2015422)) (node (node (lf 10035389090457605750792) (lf 1116971880478769168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4093943829) (lf 954863182198439990) (lf 4093943829) (lf 4093943829)) (node (lf 123709890896033) (lf 1044925284241702948) (lf 123709890896033) (lf 123709890896033)) (lf 3359031)) (node (node (lf 88520954929301) (lf 86866519113756) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 1728672) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 8560136017098110894116) (lf 136904835915977) (lf 136904835915977)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 954870334929666092) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 8264979101420431556638) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388905489) (lf 134149546344456) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367919587504) (lf 8707746011679214305340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1155085) (lf 837748699420655632) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 8855364991469339918380) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120967257) (lf 8707800028486463782924) (lf 8120967257) (lf 8120967257)) (lf 3326217)) (node (node (lf 114909770817677) (lf 7600770210677578252312) (lf 114909770817677) (lf 114909770817677)) (node (lf 855784546461073558) (lf 9150539925943575281722) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 882802294725836848) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 10671579275) (lf 13825064988) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 950362887279837232) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 7674692302657953431590) (lf 7449976939) (lf 7449976939)) (lf 1116999919636250640))) (node (node (node (lf 10134560903) (lf 954863187500105782) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 9150666011339979096094) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178546321) (lf 10738565132) (lf 132505178546321) (lf 132505178546321)) (lf 8121147447)) (node (node (lf 94567664820356) (lf 756683907336044560) (lf 94567664820356) (lf 94567664820356)) (node (lf 3288702993) (lf 12482871354) (lf 3288702993) (lf 3288702993)) (node (lf 761939) (lf 8560136005003482988558) (lf 761939) (lf 761939)) (lf 3522841)) (node (node (lf 5704425491) (lf 8855211858086892765208) (lf 5704425491) (lf 5704425491)) (node (lf 105015911211163) (lf 1080987063388209228) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443580645) (lf 1062952876890751036) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 105014166282395) (lf 109956263641116) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560262142083443769540) (lf 1098994320709419076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 7231970447087142141994) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107212987154460))) (node (node (node (lf 79791760605864921497911300) (lf 954873085252239432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 6936723446222775697420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905708437736)) (node (node (lf 927828394321764490) (lf 131951059927056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 97866467393556) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 3691241495) (lf 900803493458673688) (lf 3691241495) (lf 3691241495)) (node (lf 4228341815) (lf 950357387305697292) (lf 4228341815) (lf 4228341815)) (node (lf 15638257831) (lf 8781415881189735350308) (lf 15638257831) (lf 15638257831)) (lf 3309929)) (node (node (lf 123156108132496) (lf 1080980466318344220) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344237589254090412032012) (lf 765699906710355976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796814) (lf 7231970450385677025328) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 131954482479132)))) (node (node (node (node (lf 1204363) (lf 1008898686447255592) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 116558836432926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 7674611221371986198536) (lf 44535523156041) (lf 44535523156041)) (node (lf 111225344864161882050265136) (lf 127555966140476) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885787659) (lf 1117015865977405536) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 9150422824656682041388) (lf 59927477723149) (lf 59927477723149)) (node (lf 2023635) (lf 114358605185036) (lf 2023635) (lf 2023635)) (lf 8121098337)) (node (node (lf 97316511015053) (lf 711652306021744664) (lf 97316511015053) (lf 97316511015053)) (node (lf 1387172460931465252) (lf 9150512902146787754038) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 123709823778976) (lf 846768000148668454) (lf 123709823778976) (lf 123709823778976)) (lf 3506491)) (node (node (lf 119307817394313) (lf 1080950779503951900) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115943859833552900) (lf 116012436684880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899561) (lf 8707800041680603316260) (lf 136904835899561) (lf 136904835899561)) (lf 89619861569552))) (node (node (node (lf 11074084997) (lf 1597516) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 8855337962174994251806) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 8707709954294892953608) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 8707908141265799938108) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957921293) (lf 1008885487810871312) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120901657) (lf 792721504877281294) (lf 8120901657) (lf 8120901657)) (lf 3162383)) (node (node (lf 114910844559497) (lf 9150296712871999160344) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974220062870) (lf 927851479636213832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1597603) (lf 11946688562) (lf 1597603) (lf 1597603)) (lf 3457353)) (node (node (lf 33537050976269) (lf 16643981340) (lf 33537050976269) (lf 33537050976269)) (node (lf 99135754527527676485877828) (lf 14161510460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 96768432144426) (lf 15906726091) (lf 15906726091)) (lf 878296495538143256))) (node (node (node (lf 11208351879) (lf 1116992774085738550) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 113260972589096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080978823360086160) (lf 1044923083876270092) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16712130743)) (node (node (lf 43432789811215) (lf 6862963493724590800912) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 131953878499386) (lf 7583703081) (lf 7583703081)) (node (lf 680011) (lf 8560226076996030562318) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 5704491029) (lf 116558433779736) (lf 5704491029) (lf 5704491029)) (node (lf 855786745484361882) (lf 9150593980134220103758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676933) (lf 1098986071956291652) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 105014032031887) (lf 1080973869248479260) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769480) (lf 6272523563778688778248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177901) (lf 8781496949281563050026) (lf 16175177901) (lf 16175177901)) (lf 100066497314844))) (node (node (node (lf 110510650499207) (lf 116559171977292) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 113261241024556) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406084) (lf 7231889365801174908940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905574121688)) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945163411) (lf 136353669906516) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241820749) (lf 114359142055956) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 12282175639) (lf 1008889885857775640) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309471) (lf 950373879980359692) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 8560081973902582349860) (lf 16577781927) (lf 16577781927)) (lf 3309933)) (node (node (lf 352291) (lf 1117024657037197340) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465414) (lf 882793497022201864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 8781496952580097933360) (lf 62129856946257) (lf 62129856946257)) (lf 13087522846)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 819741998700740638) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750412361) (lf 7231916385199915925512) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074449) (lf 114361960628286) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 8265042159511796252716) (lf 130304007577771) (lf 130304007577771)) (node (lf 2023575) (lf 7231970430594467725324) (lf 2023575) (lf 2023575)) (lf 3195139)) (node (node (lf 114908697059465) (lf 927825091356753944) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437260579116744491030) (lf 7822320309438543102010) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1925349) (lf 846770199171924010) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 972865490711134344) (lf 1008898681950502940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026930679425286276) (lf 950356289404665892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835670185) (lf 6936768496512700645414) (lf 136904835670185) (lf 136904835670185)) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 1116979577060163614) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573321) (lf 6493893502061884063756) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131093) (lf 8707908152260916215888) (lf 8121131093) (lf 8121131093))) (node (node (lf 81000833945388945089052676) (lf 86871082516496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 102266795671606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564368537) (lf 6936714440123032567822) (lf 14564368537) (lf 14564368537)) (lf 3440913)) (node (node (lf 7674638256168252833928) (lf 9150341748868272947224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 94905178124558541550665754) (lf 7822347338732888768584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 13959954512) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 10478164998020038606860) (lf 1008906378532012060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107132035271) (lf 15570985064) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 8560081977201117233194) (lf 15772246187) (lf 15772246187)) (lf 900827138058944536))) (node (node (node (lf 7305658333200028598407) (lf 954870335869190202) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 136350717116456) (lf 102815948431499) (lf 102815948431499)) (node (lf 696403) (lf 90169349013516) (lf 696403) (lf 696403)) (lf 2023607)) (node (node (lf 87420906365067) (lf 7822194185559232315408) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833321) (lf 123158724870216) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007643) (lf 801728704534691860) (lf 1007643) (lf 1007643)) (lf 3408159)) (node (node (lf 954846693886673028) (lf 819738700165857304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124061) (lf 950356287525617672) (lf 4094124061) (lf 4094124061)) (node (lf 15369543845) (lf 6936723459416915230756) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 855771900802154638) (lf 123151745384476) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893197963) (lf 7231754255613330292744) (lf 13893197963) (lf 13893197963)) (node (lf 1648379043718709350) (lf 8707800044979138199594) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 109964249595932))) (node (node (node (lf 92918464454789) (lf 136352529055820) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898317) (lf 136350985551916) (lf 33538124898317) (lf 33538124898317)) (node (lf 729159) (lf 8781415867995595816972) (lf 729159) (lf 729159)) (lf 15906611389)) (node (node (lf 44531361898505) (lf 9150422809263519252496) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 7379535399074901999670) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843421) (lf 9002866873271107174420) (lf 1843421) (lf 1843421)) (lf 3195179)) (node (node (lf 12282159239) (lf 9150512885654113337368) (lf 12282159239) (lf 12282159239)) (node (lf 105015844192414) (lf 14161133582) (lf 105015844192414) (lf 105015844192414)) (node (lf 66528037642313) (lf 103365099356196) (lf 66528037642313) (lf 66528037642313)) (lf 3457393)) (node (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 6493992579054663139336) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856913457) (lf 8560226095687728234544) (lf 62129856913457) (lf 62129856913457)) (lf 107212987531294))))))
set_option maxRecDepth 524288 in
private def p25408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12cc03383a708460eea7e6cfc914f53f2e34c8ab89f931a6c53f477f8f021dfa7e3c0b903813f16249849f0ce13f0e4ff8a7b06f61a6c7aa8a7e9e6f054479b4ea38c8e3a8a7e0c2d714f93efe3ca8fbd8e3639b27ddc4ab1f2d3ee673381c69f6f197c1be868e9f6b3d9c0c44fb382fa3ec60d881e09f5f06a41b08151037906ee05c81ba9f5b190c29c433182ae13e431f8f2e865f0cbc24f83309efb1b2431e87930da63df40de4fab880e03ba03ec0851cf101ce03e807300413ea6264819a9f4f117c1c8846c9f4b00cc064470f8f2a1c3a7d1c4c50a291d5e3ca875709153e8632c865d0a713e7e2258f9d898214427cdc3031a111d1e3c087469f3301940c54f9782a606227cac64f1ca93e4e2288516867f0bc419f4f9186f639627c7c44908213e3632b86709f1717443404f89895a10e42864ee588c23b92373c7250dcd3e1e37083231f0b1e2c3884f838ec23e063c586ca9eff195432885389efb0d647b14f7b8bd2102a7a6cf4d0db93de6258850303563d940e34f778076057400b80cc8c77119431d4f7586f61a527b9c0e708193dc6230847a9edf05bc79e4f6d8e463c840e4447788c211da3b2c7670ec93bfe2da86191dfd3dae0d4835f03793da60de8f679e3e1b2278bc1a502d63c5c0e34f659cce0622049c16b1e790246048800501253d8e27f86849e57164c7954e818ad215347404f618afa19d27afc5eb1e453d7632986410c8a3d4a7adc1571e5d3d660a98f2f88be3cba7abc36d1eab194c3474f538d1a3d462f185e70a713d3e265819a9e9b1e543ae4f2989963ca27a5c1af01be076279bc4ab08be3cda7a4c7670e453d1e22f84ab02d605540c486c70d921e543c986dd0e9a071c26a84709e8b131c7a1c5990ce93d061bb817d1cb13cfe1bc8f0c9e7b141c1b881ab038d0ef61de8f3b8e9a1cce3c987329e73055c0de474f8f161d3a79bc47103123cd63a687930d913cce0ab8f189e63130c78e4f2f88e21d3c3c586d503793cb62b4868c9e57194c2c585390bc61a32794c17703353c9e329868d0bce178c792c6711e47190432285389e431d9c3724f1f8f261b4a78ec4ff0a293c6e0bb865f06653c660d28e5d1e2f06f478ac6dd0f2a1b42789c4bd0ce1080e01882029e2312dc0c54e97813e3a5a379c06f0de61e3c3544f0f8af215dc2504f0d8cbe1a3a785c53f0cca1612180c52d0a6205241804f098a62149c02882209cc707f47318e8f04d13c1e01d80cc9e0b027c0624f038a9a168a780c54f0b453bfe2a685da8ddb1bb43c187750b913b2e08b80c4857b0af47654ed18ade3b4277ec0a909d9033e2aa86848197032c00380ce9df7131c2504ef989960672752c5750b7a3a941124ef78b72099a77ac6270a9a15bc12285a28ef307fc3bc4ef38ade09147614ef189221a32777c14505f707fc17d4eed81320972775c1ff064e087a774c52d1dcf07fc1804ee589fa11ea771c0a504d13b862b683d09d9700ec7654edf9c96033276ec6fd0dd11cb63ad872c9db73af437445cf8b62173a76cc29d04d53b5e1c3846b07293b562d785c89da712ec2504e818c32169233bc0431d0119be33784910ced3b4602b82249d9f16d42ed469f8d3e000a766c7830ee93b2e066867f1c95391e0fc8e468d4f1a9c3674ec980ba1282763c5690b490e8e1c483a29d8b07e401e82b704113b0e02b82209d83087410f800f0a4e09b275fc55d041707e41054e9983f23a623bcc1451d3d1a9635287789d7b1e3c37946f783f201142af820e8d431a8437b4ebb8b6e13b275cc6f30f1e1c0a12fc01704be0c0275bc6f50dff1e4437f4ea7847a07e475b820d0a3a147c7534eb7800a001c110852704d13ad62dc82689d671574758c1f91d6108460fc82109d6300f41084eaf871201142af839e9d5b0e24022855f07413aae1c480450abe0e8a754c1f90aa6082a37ec78f0df93a9e1108ea5801e09a23bbc7770b9d3a8e280847a9d431acc3c1872a9d3f18dc1804e9d8eea3a6e3c186ec9d33157431b83010012084274bc5bd04d13a5627e84b90a25387e0fb804b042d244635d89038f2a1b72078c5570d0103be077800f01e110a62148e971d2a10b420b8910885310a474a89070836240a214c429167610745a14429886a10a459b43819c3e0e0470a4e97887610bc2118b4c9d2b2424486842112013a4e0248565042d294e529858115453a462d0824b0a9a0b1a747c0ab09d93a3605285b904d91cde3c087368b57130422685128b5316ac28e85a89d170b644ad4e8988c212e42504c05846208a46024e87813e0a740624e858b7a17ba741ce6103c20f660d7802087a70f6424783d29d030e2423a855b074539fe2dd84ec9cfb0f742764e7b8992067273cc4c9033d39de3c9874c9ceb13e423781bb1ce71d3c3c586d49ce313d40dd850d1cdf1b4c3c9875e9cdb0d941c24e6b87b60fba734c5bd04d9399e36e87950d8d3996265819e867f06a41b0833e834316fc27641998342124c0cc4e63869602a41354e6182f206b40f04e5f8a9e168272ec507034a393272dc5d30bb214e272cc1b103b5395e1b78e5585e20c8a729c49b0922394604483d49c9f0bc41ad83189c9b0dcc72645fd8bfa17dc71b4e4d82de071a5abc5030a0a2d5a725c09d014213b2724c5310a3e391e02082109c8b051417f4e4383e6080a720c03b018d) (q (ReplayFast.packedGroup 6 0x194c34685e90bce0e2c1d580131e4d2a3641288271e4d251e29c8f230ca219b2388c5d50e21236e1af81a914a21afc23d88d501220dac7ec88db128e0b9460e4a01829a054c7518a908dcb1b947a483848e630dac6f146bf8e621afa44ecf6b0e732a241c246bf94a211ec35f84910d1a17a4347836d09463f245538a7b09721b3c1af873912822804034889c94032a7454d8a0109f2054c2828f16913b236453c473991aa2272367c5e9128a2a2c5488a8f00d2054c1d38a8d030a105c1c886cf07721c9439c4aa789221a342f485dd0946131425f8a9f15762acc55685830a0a0e9c553841707b60e441fb874d8e9a0eda36dc7250db52a965518ab7140f01a446cc4f902a606147b38f6a8d7f1cc452886bf08f623647e488dd153e2a4c503894d150712d4034816b0316399c79e48dd89fe3f3a46cc6bf1f92227453d88d589fe282a44eca5101223f641728eb5113a306a35fc6bf0e633f2436e8a7a8e23174429c46dd89fe3e7a35fc47b14a23f2435f8a9f151613fc78e85111fce06a41af81e9088a280446c8a9b0a0e0dc47b646bf88f629447e684ff1e3a14447f381e9088a22f428381a50d7e2a5c4718ab115560dc47cb46bf834a141c20a858309663f7c326865f1fd61c4435f8e4d0dba1e5438d8aa5070a0d7c46b46bf95061afc46a471185aa235c46e88d5074e3dbc0b786dd0dc21e543c587310e220eec11783249fd70dcc5374fdf8d1a187c3118fd91bd11afe06b86be9f7f1b547c081849f1f191476786869e4f132c7934f738cae19d2540c5e90d19282e0f38f928d7f019c35f4a038bd2252e34686911293197c1bf49438752110c7b948df9f421a32410c5e901ce1a3424d8f8e8e9b1d0c398473588be11ba2c0c0b9037d11ee5288a0b038611ec27f87350b02130c7e78fc10e9a3d5c0b581a50a0e3efc0e3474d94161cd423d85810986252479f882306ca13ec4a186471fea3c622c0c74d14a21cd4505847b09fe070c410894b098216a446f8aa3157a16041738de891bf1d3423d8a0b038613fc39a88211296130417388de9297294428a851103d604e409a844d0b52237c4a88aa3157a01a42c08c2291bf16a45018a5090433f04528474d94a21cd4505847b09fe070c7cf8fcf0922128c25c8a811e22237c0d285071cda1c6c38e87950f261b743a681c7104205ac4a54a8195023c461b6868e9503237c0d28f111e7e2a02788c1a50a0e39340b7864f0dba1b843ca878b0d8e1d2c3888821064a252c1178f1091bf0d9446f4fcf8a2a14447dec45103d530fe27c8f3691bf141c4a88ab702a213e478b473588f6282c39a8a511eae3cc40f488df1fd239b438d87950dba397479f8a6e91bf3cc40f484c509fe14440d284451fb230fc7ab88de987f3d5c46d48df834a141c7de87950dba072406b8a7691b7236c1b288df09f630fc1c248df829a055c75188de987f06f4544cf1f0e391cd623d84c509fe144428a81e9141606942838a510e6a3fa461f8f3f151239341b98fbf9f7e1b7261fc47b098a13fc28a81e90a221cd41768a511fd22a647f58ff0953329447f485a914071a6455085831bd11cd620a8a0b08f613fc2838a511f3e111439a88e315462ac455582d501ae0e9c1ed8a031fa11cd6065847b09fe3e7c50581c314a2234c16a873515362a6406b80b905ca03bc61f473585aa019c55287950dba39747ef80d70d7f3f3c08787350f161afa7efcf3f15052a9603387310d763f3c08880b915493e5e16a80d7039224447e84f6d85aa035c7b68384950f0e9c1dd4a0387f21d0c35d41bb89f606ea410c4f9140511ee50581a51f9a2a1c410894d02d63f7c36e87950d8e1b447cb84a309562acc2308647154e13ec23d4fdf9cba3fda7cbcf9703122acc0a68fb9897a3a8a410ca87141620847e64a818a0e2a044a1806902d63ee40c548219e7e0d9427a8821097a3f7c0a88ff582ae252a7efcf1914dd2a1e5058fcd150e132c1b28fdf1fea191c55984f91e323fde79f8a849feb132c7ef83651fea3e345424ff59e3213ec5534f2f89f23cba799c4cb0ce12a1e7e68a0b1e7e2a1a795c82d105e1a7433a8f2b15692a1e26588209047194c338482189ea0d9479988211e3205340ab8ea314f1208641088230ca63d54346866d0d3a2a1c7f1861906821a0a799c36509ea191c7fa869d150e3ccc55a4ff58c8e0d947fa8f1902ae20bc4168f5c9feb20844118f5c9fe71a7455e4fc782d606227e1c6190d0511ee280868508f60d640a681bc9407117c0ab8a029cb311242064a0b9f8639644ff4a0589f63f1a3a9c7670ea5280e31f8470917b282c52884c50a2a14440f488bd05aa280c34c8a08940710547cf84451402281450180671f9e02e439c81110d8b1c943624fef8d8e1d0e3ca87429cb33f5c7f3837b1cb2079c7f74fed94a20b547f64ff18d3223827f7c4ff14a23f6417288d31fdb3ad47f5cf9f0196320c05c8aa90d322aaa72cc4ff1cb2124c28a4fe985ae0b544704eb594a2024460d894780c6019c4a3489d91b201a444e418d83fa3ad20c2c18d090606127f3c4ff1fcb07947d14fe38ca63d74336863b1e553f8626f84d303793f7e0a681571d462aca7eec1891fb73e0438f4fd985aa234a751c4611d453f5e1bd8f549fab120c24083249fa7117c25481570c7e13e42384fd1817210740864fcf8b06) (ReplayFast.packedGroup 6 0x3de620c8ab29ee713740e24f6d875211627b4c4c1089614627adc4ff1e693d667c18ab09e9305b47dd43bd872213dc1de87349e8f00fc1cf4f438136032279dc59b0cdd2aee55d84709e6b130428a4f2d8c7a11b2795c38f029a11e2793c65f06fa1a52792c3f11e2f1cfc36b4ef786f61a3a779c01102b93bb63a386e29dc713741f74ed9807603122f2c3dd0bca102a768c01702b93b3673f840907c53b0e1d4840c9d8305b40c54eb5874e0fe2339c5550ce53a9e2618510929f021c263859f129d3a961c8873507da1cfc3a840e389ee0e4407187349d4712e478e4e9f82f2008274bc57d0ce53a4e2ad839e9d2313fc28b4e8d8986146273ac4dd07f1052e0bc814a9ce315d41124e699cfe17ba733c5c30d05393627d81531f760e445554e4589fe3e72602c551073d2af62f983f695773cd40c34ab989fa12e42884ab7808a157c1084ab5905e1a32559c3db07ed2ac627a8aa2955f126c33a4aad80860e7a555cf350e692aa601a803908f1014e02984a08e770fb41fb87430e752a9e74885a882b312fc0ac4a039042280a412c4f91eb5141e2838f168f2b13e47ac479388be39d2281c5031ce11e462838f468f1f0c4c412478b8a063e22101c54b04051e260fd8ef68f0707f4760478183fa3bda3bec1fd1db11dee0fa8eec8ee707f47524767845e301212fc01904bd1c961198e928393141c0e4421783ea085a12ec1f704b90e4e1c38392872b0e1c1ca4397870e0e5a1fcc50507f111c622f847088db117c236447388be11ca0e2c5070389072e28381ca87fb14141fe43f78a0a0fda1fdc50507f51c36392870c8d871d9c36146d98ece1b62355c7830d551a7e3c8869e8e531e4439446eb8f221baa3b8c7910ee51cfe3c0873e8d831e04360475b8f161e22384c78b0e111cf63c9873c8e0f1e4c38347158f2a1c5238cc7190ef91d6638c87708e5f1c6439746b98eb61ae2356c75b0d591ade3c7877a8d471e3c35b448b8eb2122a001c6a3000508660fa8218954b05bc0e3c507038d2a8e258850d8a0614321a6c34d04ce14b41328aa1802e3b9a54fc5071c992a762658f72953707ec7684a9983fa3b8a54bc1fb1d852a560fe8e96952707f47464a9183fe3a7a547c5751d092a360fe8e68841f07e4107439b87120e6a1d0c3890741052e233814a841b07e4106420983f20822111c1fb044508960fd822484cb07f4132422183f6088210fc1fb043d08760fd821c88fb118423e447988c211e21f1c38d07c50e761c4839c873f0e241cf43ab87160eaa136c1fd04d9099e0fe826684d707f4135426983fa09a217fc1ff05fd0bf60ff82fc951707fc7224a8382ee3992529c3771f65282632c863a940f07ec7794a0185323a9a4a8ce2908d6388a4a7c3a908860f5a4a6c01102c525160b58f7891c7131c470c5990cd9236e09a809091af14a42d148bd8cba3cb2417c6490c863d42416c5d11f4120a61d484a0904b0c546bf41598336067c0ac80728e830f0425047338ca619d2398c5cb0e573b3439546d38ece1d02365c3a71cd60ee4399873c8d7f05dc0ce40e39e760eda06fc0df01c60082285c1731f2111ee7b4818485db294423d88bd0d7e0bb428584bd0986131c412450b8a160bb47aa82e706da1afc45e847b14a21b4c16b86cb06be1cc23dac66d0d0215f42e186168d9725145498a0109fe14441b283850e3e1e2c36587b48da72ae44148a9485db1afc45e850b08f6294441782ed0da620b434c8abb098212e4552482d8d322542369cab9098212e446b42ed94a21b4c16b86bf117a142c34c8951157613fc78e851105da07ac2268135027216a45518a5300d2308a176c6bf1576142c0f382ed10592366283816b038d20b635f8abb09fe22f40f38fed11c51ede27c81531ed51b4e528847b0a1622f435f882f1572253c27f8f1d0a221edc1768fed11c11afe45e850b08f6294441686d3097a131c35f869d11af253c55a8a0715411b4e4168f5506da13d435f835f1f820e1438e87930da63dac0a68ea30d3a253c0a98ab4917b142c45e84cb098a20b47e58aba917b294423d850b117a235c1af836b1f820b9c6f148d78ca61a341b58a950d3a2a4c27f8f8f1e6522f645e869914fd22f646b835f0a1620b45288abd157213fc78e81e503d2144445e8fe905da238420a837115320e1421f872115522abc3c080b901ae1b0408648d788f6142c417ca970d322a52416c69b1fe520a627f85111e3a0d7c4a787b71fd223841c280630e3e23643c58ab50d963a8c0a681848f6f079c2268a0915062a823dac18500c601a446b844d15151b3e0a6819a8d7f1a7454a450b8d7e142c25184cb097a130c528847b098e209427a84910d1a178c2f386cf03520d7c3db87b5105111be22f81531ed639cc237482986d6209a3dac63d1e4620b47ac87b4904f3f0c3374825953e2a4c5598a071299142e35f86531e86294435f847b0a162a344128fb711ba29ea412c47b0d7e29442858a8d104a3d541b6837f11b629ea285c6bf0ca619d423d86bf14a22a3428547b78f6e20bc50388288a171afc329868d0c32187c23d882506be06a427a836b0d06385431e86470c82142c7958f5912812096329868d0bce178c41288271e492a36329868d1eaa2a341af836b151e2a441bf8177176e1282548c173094213845c8868703c618747ec8bae951f))) (q (q (ReplayFast.packedGroup 6 0x161a880c04b21ff159c10b50fd814a2a32810c4a5204143ee2c390f98eb21bea87bc575152d43d6265867486430d0419382fc863f0c84244831ea0a3131c265808e8323064482840bf805a0e4c75080bea1e7009c72150f18b720a7c54c50ef8a9200ac876ce9d0b9543ae04b90eaa16316d42ba861b216100ae0158e42873f3abc1cf803904b543ae2d982db0dfe097275cc04b0aca0b6c75c821699df43ac677830f1af943ae182830319cd21de43c8877004143a624f868d0d1e15d41958224a1cf18dc17f4e0b99ee360c1848e0a969b00cc089908896872d0c59d841f169943966c383091c19438e0a3832905fd2cde2188b36a1c3106c2108b38966f109421b8b36968710642158b42a1bf12f4280864708ed405e20e90168ce7153433950dd80ae420a86dc64f0b06199a86ccc851ae60a546fa50d784ce09b404f82c8878f00e42a883c7073d43562dc8559054a176a869c2a3007a0332868c2a52121433e42a87c50fda3cdc44650cd8a020e8a6adc00b00320332603c00b003203125fdcc07046e08c411d8bfa980f356c11c822d180d356e6ad8bfea19735ec1488c8ea193002406350c7a18e363c65182871be5431e8638c8b050a3192863c291051635da862d0c51b1a09ec65050c584fe09e463150c39ba231e41488d68a14f430c8538c7504fa3182853c283214d430e6528d9104f63752860d0c104fe0a446b650c198fa09e463350bf850638ca85ec1170262103285dc22d046235ca85cc6191e0507360e680a301d142de00d800d019942d600980151f4142ce2ac820ca163101c2f74f8f894a3e3a0b3c4a502cd42be1b08824822302e408850ad8c3a176a386c63f0e1942ae81985a2a153312c13c8c46a14f0a546b350a5807a08227a6cf4d0dbd3fa62da85591fd20842851c27104ee09d46be8e0d208e3242078c5010c9203c423b50a18352209284fce6f037d1c367e981570eaa1c3418d4d5b8466356a84ec2490411426e2de8266a13305b4837c4b120dd425e00b8164a12b392c1ec80c4a127383c67783151af90cc62548330a1231564105508f807605927f4c00b001a3e820e0c5751fd106e60dc84d50381423628085d50c921a021fdc3fb09a21432845c03f2113026c0635087808211f2842c041008a11e2841c2250cba15d434a5081905e077c318507f8d0e077c342504ba0961d7a26bc4d707f141d623b90751ee141f672d8686a0f70bf431c868ea0eb010c0ae4ab58a4e16821ecc03b007e11e206fd07501bd077e4168ab483bb153412a40df81be41d40ef81dd02f60f6283cc07f00ea0082823c03d208d41de04d80ec9eb33d647dd435183620d4282cc1b103b93b6e76d82169a7314b43254d07810e416266ccd0719b20c241828d0a9a0f337c69c830f1a0d41d60d6817903b5399e80a8392829706b40a5450385fa18dc34240b5894a13e421980b90a1a140c3af84dd0e7a39dc1f88e6708e1000e05a800286333f4c0ab836105e20c62839c58700de41c6356876ea0df054427a8fb59f6a3eba836c40708b141ae04f90698066031a389c5d70d0d0dd61ba87131edd40f67d0868e9d4b05b481e4e9f82f63a7a55ec42d07b62af47524f6582a612ac0d28f64a0cf12a42598970a0cb130422683d6a0c7130422685189e6f13e40b68f36a0c3069446c505f8bae1a0a82ec4b700ca3b021bac16f06e9416e29685da9e430f8c27647139e421c4a66ccce3060633621bac3751f293d960b78f6515491c2e23883198e160c6282cc59d089e0f4a829d05320b641646dc829118e1416e1388287050a31d282cc27904f63212829d0531ae6317413f8d62a0a7414c62d828b1acd415e1388289050a375282ac27904fa37d2829c27504e63182828c14103012536002894ca09f0104257c55d04210f2625783c8930305ac7b288d88adb05bc0b68936879312a425b8980877f0f241df84a08ad715b42b584a0a09b13c42384973894a12ac25389729307260c2588b5aa0971cf41f850338a9e40ca824c5d70191411e2ac82bb0421411607381d8a08705b40c4504187221cd281fc00704d140f60b58a26a077111428b42a9855206323a9cf8103111c2e3a9870a8dff1bfc3824c3d987a2f8c0818cb6a07305440c44f4d9e3e06fa0b3cf4d204105860b3800902c140de2638599079d40d62b782249ccf18f473340b18c7a208a001c0b901620e4c3978002a067153434150318b7a09a2817c6290a2140b64168630a05705540c45029813e09a2813c70f0d8d409601c83a2a0470e34276502189e2143280fc3911c5540762b4854f0a71406e2da85389ee7035c7b983faa033167c33a501781ae042a80ac72f0de1404e2f685eb0a7140467b884770d02056c807c557073d4026346868f0bba0db480483fca01b06940e3500b8756128275ac0d71d6940263a486e70391401e36889030e863e267c481c4a00b240c0e450038ab60e6a800c501097e3dc44178ff50d193ffe06b8cbc9ffb0ea42054ffb9e9605627fcc1a503793fde03c81751df120b62ea882c9feb127c0cd4ff3874e2aca7f8c4cb1fdb166c33a4feb81ca00827f4c05704493f7e45e85a49fb3194c3464fcd817232aa7e5c1cf09d93f26247849d03393f0e2cb85389f83127c0cf47638e8e1d8a7d9c173033d3e3e7c784709f2f1cd47c7ce770ebe14327c4c48707f1) (ReplayFast.packedGroup 6 0x2afe1b98abea3fb123c20647198e321bea8fdc041041147e62eb836a9f2713fc7c951f7834a47d60a88980a3e708bc87f4f3d92063cf28f8c041231d47be1b3913087730e9c20b83b8a3db170c7bd8283051e36da544ca89037d134626881bea26313ec05e81be854700f404f82a3226209a2488c911039147ae05b81bea3d30dcc4d351e780ae03a23a8c3910ea23fca8f2c3d9018d25a68e185e9088a138c205849b0d1925964b4841712c93fce20b8ff29d173a2c44f4f1787b63c5c1f75005a00a1c6a8f1c4ed1cfe0f8a8f0c44f0c69401e06b83db200e06fa8efc99b05aa22aa8eec6db0e91476e254863f034a47660ab83651e5d1d463a891d887f30f6c1fc51d9895213dc2364aed95f217a457651d785463c128eac5570735474e1bf868ea3a3111455c51cf917a1682350c6a10d6546fe26091bea39b16fc1f14e6b883a39aa8e5ce2b07d632821fcc41d07f13ad621783db1d69472624b868ca38f14742f74ee589723b928e2c4b907b23a4a488c9110219470e2f484451de214428e0c65f0d1946fe21f8510a37b15342d046f383ea012437951bb95f20b4453d42d795f20b5c52d51b98c923dc28dbc373158d1d463a38750a36b00f48c751b39c3a0c3c6c44cef99de35fc703830919e1088e7878222a363148c29585a0a35f094454d825aa357026c8d544db89b60fba8d6c249232546ae02680e8878b0f141e18eab04b546a61ce839b1d5e00e42a8825aa34f186c34650ab917a42aa8d2c55521d1468e0209190a343026c0744531828a3b9a292c5250a62176a8cfc21d043e016c7874e9389723b9474983a085a7171416980bb19194676055826ca0b7148482d519b83f207f415f51999bc60c146f04c05878630128cbc559041d4656296826ca32715741569126a25b156c89650e5a1ca33ea8c8c55904213fae0708feaa31f15741074ed387523b4a7b6c3d51eda0f4a8c6c0d72011462e20784130752117269cc51f1a71241e2158906a313001400380e8838b0f6c06b81c51dda0fe28c3cd7920aa37028c2c38b08c612828c0d181083227428c1c4610a02392a8c0c4170856279a781cf030a9a44727fac4911fe945fe848820b22fb1574340517b83fe07ec19a517987ae0f442a883a28fd71fa43f580208fb31f643eb80209d87110c76151778cbe196417f514b891e144a820c4f7208143be14a90ee9d7308c475c458189f6160281cc16d20710ef625383bc81c7129c07150e98b72452a5a1cb371685438621290e09f1f13c47c7505584e241524c1c3c913053fe627a8ff8867b156c19e50b98ad242e20c8c05b21d1013e0278190a1a7027c869509d806e4272833c4b720cd45d60528264a2e7130c411420383e6080a3c4c29f0f111e0614f87808d2b18e429685290bde1a527cbc4a509e23e5a1d0c4b9074145c627f8ea6a2df19647a886909da7118476943f7883e0e9c1fb4ecd89da029c766473b87b61cea039c1e302e6067c7a58072a2db118c1c584cb0ca612828b5ce1919260fac709515b81061692862c4b909fa11da6bbc0bd0f49358632990f4981b09241064bfb889e456a3b3cbfb1aee1d9c6b082351819430e86290c2a2d3080485382932181459e1a784eca2cb458c6e582891b6d458e138827d1bd53946264838907161674728516188c60e2c671c65f19c5457e20a903722bb457420c842b10d9457643a841f10d5412e279841907b6412c810515b87120e2c8acc08509920f428abc4491b41407e20b901e9ef7320c64d827718e536861c6838b1ef535de5fd8c231aee08ac6d0503787120e2c81b509f89e2427c8105129849644a20b1c69d02c545562488478a28b132c231838b2289454e5588e6f1f5d45460aa81510fd5059e0b381c6a2933edc0f641638a721a641c4889702c6194c7aa90df111a45241c490df111a118c1c584cb094207440bb880b10aa453e3f68cdf86ca337a8a4c7c52292453c431837b03d9453e255815503121b2478f87b70fd945260b5816d2292202a8a6c17d066d452e14f85daa28b195c671c1770941058e29c8699112e058c1c490df111a003400f87ed02ca055c1b28ce282c70e2486f888d1eaa0d648a281631e7e0dec8a5416386b20e2486f888d1eaa194c231838b10c6058c26584a102ee05cc8a5c85510161fb466fc15709f23c620b1c359111a003400f87c502c61fb40aa836d09f2141c66f880b05e245261be8854a28f132c41151459eaa007c55ec3411dcd1df604f877c87bf03841ef840c89bf0e9c27d84b50722054c39a80e30e961d0c55e44758bba15f431743a189fa11e219ec47507410cee19e84df06753f0e2c88fc28f2b12ac3ca5143898a3c728a0ca7701ae234a89fc0a5206144f6002800f019144ee01f91398aae0e8a89bc005000e03ca89ac56f047a154c1068725800a0882154c09f055107d60fa8724a267149c13450b3807a42ca898c51f041944be09681eea25b00fc1d1512b813e0992894c553224f00f41065125824203ba891c56f043d23660d588d8a243154c1268037041901ae37786ad00d5447e35686eea23b149c2ed50eb84ea43aa88dc127033944662d8825ca22f15d410f511580ae0872889c5af0b9544460288220a21f0144886c56f0441442e023806ea21303dc023806aa1ff012487f51078aea0882882c04d01d917fe2ff91038ac6)) (q (ReplayFast.packedGroup 6 0x207c40e8653247e3d547ec90f50ce229f417483650a9e15a432082d91bc614e45d6836b068a39fa0c3ca7b134a0ef40c381e713fe117c0a883651e320eec537445f89f629d21ddc36524620dc479f8a70830f122c53f84c311a6061c0b68a6f0cae45c420a874d14e601940a881850d9a1cdc7b083ba830f122c53f917111a6122c53f84c3082a1d3453984b500ca2a1c2228a7514ee13ec05c81870d96117c53c4a87891629fc1de818303d61d342878e8c88bf0e3c86f4187874e141425a845f02a613e455d81870c7a1b1c36687570e6e193474b8a869d1b234c53e82d905d229d422b80cb01722db4329868d1eaa0ffc7e5474d8986194c80c82ec891712dc3a686dd09fe29cc8e18a770a0a0e9c2458a711e7e29bc32789a509b305b481c815106ca1b1c36487571e3e136426781bc891726943a686dd14e613fc8e18a77074e141425b835f03523a34537864f02da122c53c8ab908a229d446985811ece4172245c45f0f6e1b6c2454e8d89fe1d3425b81830cbe3edc34789ff1f9e0db425c898102a629e23a6c69914f90ef61de8a75228625047518f6914f229cc25584f707221d3453f92411d1a234c222806520c629da3a6c3bd228640ec4a043bd94ea450c4a08a7d1e6229fc3a688d3086a13fc7518f3514f229cc2bf8065077a054c4d252999e7e426c346529794ee29cc53d8a750ec73fcc25684f30ec53bee2d285a30cae3bea2fed2970bfa38c42f98e32a52f38d471c86091c754a56096811703b1415694a905720aa36e294acd731b2209dc6b351b38a021a12857c5690b6a058a3c7d0af0f1e46ca6bec3111af94a4e1838302a52335fc1858e069d53092c7544f3d89063cf43684f3989f23ce2947c1e30a154a362659018a517187c7ec512583a64492944c2ab21394a1e1a38ee6a50b152414a802aa5070e9c25b848b0d4e3e62813c4ff204d2a0e7948a83006a0592940c165033949fe416927b8c3a1a323b1c7630a19409e93d91709d9b06c41bd868f0d22127c24b8ecd1f613e567ca9027207149f602e8220a3bb0df47aa4fafa3ba3eba93dc653234e3d74340527995063ca40bb84cb0ca6208c7ec8a9d0c8219143bc85690a720cd41238f08a4ef0da43434fb582a23ed2552c4c30ca619b2372c6e5154949d624c848d033949ce2a6866ea4e30f941d883928a33131428c526f84de176a936c1310195447e2098456a183003c003808ca14f429c86082970502316a889c5f722251c06014911f00dd000637d8701042e000412e526b8bd2237a7cec44d1f393e8e0f48fa29f3312d47cc5269835a0762933cce11dde34da90ac7431206069490a4f1789f63b94862814d071e3c5c0dc45cf84fa173a932cecd0d193db69308f6d08b9032600d800d0191498e2ad8f46a4c3131c261845ca4bf0f74209525d8022005c076525b828606d292cc1f903f6094288fd11f0405495e2f7868ca4ab1bdc107855307a916ae0f385aaa4a7096c129805104490b3652d82cd14f507861bd81b10d1e1a4424f913f03c1494601b924f8aa6083a926c46708c20592916c67f09d9437631b82fc9f5b14048468fad0d0143662a081f507261ca437a50839fa6055c3aa86db0371387686c922c8777120c24383ba9c1f420c86e817b03c10c0e7078e1d06063622910c6550ca214e47919220a49717a47ec4d859ae236141188d5c99cf339c1868d88a1b3492c86c8285050e329286cd24b191a0a4486c524b85260a541448c84a45b492c9168c5d052e4362916c28d2459492e6bc8c6705163642924cf0f201548c60a885069f131d0c4818f888d3f140434043fb828605720e5c42724620fec3ae81ca81670e1c37a86f90e521a7c3568393016601ba774c009000e0d1c1508ee904d5491e1d98392a48b0c9c0e042a5854a4642921c2fb05fa00442948224a15f33c467e831119cd419e0d490aea07712dc53a8f9311a613fc78e86dd097229cc81d8a79072229dc27b806520c71b2c05c89a48e9b29f453a91431e3a13fc751906320ce124428b8a7914e61a3420a84470afe0e442ee8a771fe60e9c3a6524188a23a3291fc6531fe148f62df8268a477054c4c0417f82fe0cca7b9c1530a0d07260d58371039113560bb865722f511fe2cc8a9c8397072c0e4848309a90ff63a189031ee50fee37183fb0e8e11fc1fe50db8966436a826c4a5209941062539040a33b16fc8ce509588c24252808c501202139362558e4c957712ac55d46cb882e1b2a26fc41b09bd48e625e86471f192abe2478aae922b1a7448a523781ae2bc291ac373159548ce12282eaa463109c73a522f82aa3e3a8cbc2c5232e0afa916c28f18c148ae32a8674a4533f0c12d522786820cda912c46708ca0bfa0c5c2e30279018e031818aa447005400d838b01d21032910c5930cdd39d63a1890301ae072c0e484871ce9487e16c8ad6a047118c811521d859e04322b9c5730bdd486e29185330c954866232864aa42f01ec73d4f7381ae3dcc24383fc89ab1354286521587b63e2606b8f8887f71b8c48187470eba0fea909c6870d0a17543255211883e382a907d08d105e3d465048f509f8312447e0520d82a611c2905c00b003a0572904d08d22dd11f67b8847d09763aba8b7d16f0d1d481e13e8d1ea40b01040b25203872221ea900c8bd237a397c340433d80860cf28ffc63f0f21) (ReplayFast.packedGroup 6 0x492240eccdd10393ef6005920b1d253ed600f800d02ba3a4a78ac1a51ff23c540e34f9b8c6e2a2a2c5c6550b1619d26d3cde71b4e08a46c14e53893e394c04486771cf53dce60d8c090452300240fc50108c2437c3238fb90cde3c4c1c485510086482c32a865107f6207c29c4ed79a6e3e6c69e43198c7e0c6240ec1870d36207453f47498f6e3d9c7dd46e78e921b9c0e44a79805229e2762c5e30b81399624f81e103620dec9478fb10d220d5c2f4925d22ed060600a801f030246126d2cfdb1f31355e6d482371b3935560f492409aa705b47cc4d33834a12ac91d406382da018a698c647236534be10f91170cba1a320dac01b003e06d48114d1d8c7a3d8a68cc5290b4d344e8488ebf0d05341680283849a0313e47b94cdd8a12061a65dc4fb1cf132de2558da4996b3d9c8214cb39e923d9c3db4c539d463ef455c4c498a0241fa623c44b15712fe625a8fb497ef10645584bf182aa470a53ec4f30a1929de25a84d9874e136253ac4fb2461237626188dc903f3aec340481d903e20740c3869d14fa3f643298f5d0bba17a453a88e314ee106494b49dd89223f3a304c3ad23aa407a2c3c5b52159157e57c869b1fb22bf22a2d2a113ba347414182770abe4a9c6978c530a8a1cac6a9454584de09dc697828318a644a46aa803d095e355c2a286091d963b149448cbb047a2fdc68c83b50b0d157e4ee8d1d0502170c1378c4b1a92157c7584beb9d7a07d22c3c5650466161c87c8e1e93bb4a844ee8d411a3a0a0c2e1826f17d63aa47324beb84de4a924eed2071a3a0a0c5f589dd07660ebc13b826f1a0a2fc46234beb93ba0ebc1d98ed71a3a0a0c13b85c304de2fac9448bd517e3032c094813117f12fae6268bf11a6634c24eec9dd1dae34745f592a097db08cc86c4beb85063b146274be3822e032a4eecd1d0506481c13789dd00522f8c5f68c4717d604a40654bed97c609245f94be384ee34aa4eecd1d04ee34ac4ee8565254208f468a49dd9a3a09dc69589dd17c63474141826f254208f462490fb196927761138cb31a3a0a0c903826f1c3e32dc3b786ad13ba2fb4023806f01ea337411e80cb188d33760658c4893bb089c68e8277240e341468989dd047e03d48858bf0996f089c2a386070b0d2fb665b8bed047a2faa65bc24304923402659c5470dea337437d4be3844e436468e828304ee481c1378be3196609bc6828c4d196e00dc9514cb38492311c659803302523d0a5f1c26f17d62fc45ea8be321f700f47654ed79a3a09dc14092070b86340c6968ed7044e0924125823d17ea353468b90d98aca0ecc014854721b207d42e290fa9daf170c9038ed71a05429613782089daf09bc8528c4a805f00bc76b52a784de2ada10cc0490aca08cc10c52a58aa63ac2951c1131e8534ce0958d32a13b09bc84e472b82623e222e3c72b0b8d3b2e04d8ecaa4c70eb493152a19a12481e13e8d1c99bb1ca43ac83930b8a161a625ccdd18a2312c1408c589a07340c68882811a15421e8438293240d421e69382791a9d16162b285849a5309bc1054c0d806e3032692cd251a060a4468f4d2584fe09ec6854d219a4a09fc6a64cdd99ba349c13f8d4e99bb0a5c1418d1e99b735143328d4097df09bc6998f8913ba4a84951855919ba391c0228037254a09d466d8d2117de040c33d8d2908d6421c47552a59f12313a843c67f210d4a8e9518c4b04e2311a951c28704ea340a950cd3505164a7e13a8d1e9a6b31441398c4a99bb09bc8c88d3293bb3e246998d1b189a09fc696867f189a09ec682827f1a5a19ec13785591c8e33748c88d35210e0114697846b11d602dc05d89dc9f1309bc0654d3384de34cc0658e649a6734cc14782831a3534ce69382751a6539966268c5904ee312a268c0831cc9043606b81a5016e0b3c08686bb0d7a3e2478f84d09fb73f6c1c24da586e206ac6d25019898e195c80c529d8a960e5480ad01504054a6e6898d0504562fc2923c05701d9470e8e19040a10f0114843521583e207bc0b98fb09ecb0dcc7b2450789f2054c1b8835f0a0d3a3632b84cb1d1a2a727f1c4cb1fc548360a98734a3871d2c3a18ff2a28706c4276514189f24832831c0b9242a1aec80b503b801e031a05ac0b903720d6405a4fcba18a3b9402184fd09723f2c2884e6b89f602e473550078a0213b20adc4c509fe144432390df1f72056c7e5cc050cdd3da6481900c9ec307a47984e9783d21462746c6710c8a169273cc1a5017210748034de583d2450a6ecc28f186d36960aa898099af39fc7e14cd58b760f8a361c6c30e45305e263867497cf131c4144abf82e23d3a55dc4c707ad2a1e6c08da50452379253dc4a10782067a53cc541248d1dee0d8837b06a5146e75e86fd1c3e146c3bd4585842e43e42c24a7399ae2f9c1d98cd494e337641d98c1694df175c93b4a25811239e2507c647097a208a04ec09d018d27fe1b98371160d26960ff81fd06ad25062328ee691a728c41788a248e9b313407b8bf08ae715cc506836f141d1b2e1d980be80a705d4029457386e22afa245c2831ac5117e2508e7f0ae50ef60bb817306fd071673f83ff07c5061e53d8187038a25021ddc4ff0a2107161de89a503ca27fc0d281e911a6131427f8511082a0eec53f869914fa112c2228a7514e629dc8a083a72012071432f816f14dd0eee4d282ed11a6)))) (q (q (ReplayFast.packedGroup 6 0x203c43e81ef0f5d1fc64228fd70f97059c41947c1898e0f523dcc0d70fed146622885188f5f10747ff47a99ba236f41428d688f33340c40e43b98d322b220b3c7990772059c34d87b90f5e1f0436e81a906be21543e2836f1ca22fec40c87a905aa0e1438e8f1f0b0221ea3e0c7c103061f2c25886dd11191f2e3a4816d0dba21523e0c4c9098212ec34d87b910aa1f14659888c8f5f1ebc34d87b90dba197c3e287c1097622342838fb710151f0625b81a90712461494b816910161d241b88981111a053491d47b98dba1fb23d7c46307161eba3d9c1e302e601f20b3c7990772059c3dc87930f96118c1c584c10d321f043d98ce30f8d1ece28387b3101d1f065648e4d0f8e05b43e047cb8d321fba3dcc7990f721a6444747b98772059c00684bb0712140423c801f02ba0ce46c487928f5f132467147998772059c0c087b9112e1fc43c981a906be1e6444887cb0f5e109c84f80b910fd1f2e5fd87cb0a0e204c3a4816d1f6e21623dcc1670f7239343e547b9877213040b38799112212ac3f887b702a6141c36a88131f02410c42c87b38cbe4a5a3ccc799112e39343d3479989761e641c487f109ea140423c8477029a18f47b586d50e12393c84988588f3312ec258c389001a007c280815d08f10ee6258816707721e4e92488990d362252258c167077239343c9869906720e24006801f0fe21f2c27f81b51f6e21640b68749096222423c9c33910e622646c487ef09661f1c3d3888f0f7221f21dcc1811f7e1e643c9886b067213fc6c481b51f6e1ecc7da83b88f271e4c435c33911aa22123dcc4fb072211ba3c9c33909fe36240da8fb71f6a1e4c3dc447b80ca11ea3efc5d710391efe1ed841709f644c405e8f248f333efc0c087df10de1e8c1af886b09f639e43fe8fe70f7e1f7c7db8fb50f3121be2288e9715721efc437850711aa1ff2849c463071612fc6714fbf82ce3efa837c2e110393efe4228f998d3620fa74ac45103ce3a527b3c3a1209e4312726c3391b1313fc7f381b49afb223c43a886e99cf3624849830b19cd2fde3ae88828f57058c3d54ab18bae18ba53ec1630fdd222640e9169214d21de1818d7d252106ee1c481ba90e3194c297852b24ad21260f38f3089a3078c268480383ca3cc20ddd0df100d059e0dd81670716118c2658ce30ca60ce48e9416782ce1ee20ddc1670f7206260b9916c82cf059c3d0818902d2120c0b688031092215495081bb098e223443884f9240611ba424c1670f4206240b6880302d214cc29b85230a5e14ac0b188490f6e3c7c3af902122be212e7db8ac89093194c8c284bd1f6e21420c4c189109a06240b387a120de216a3f5cf1f23dd1f661c490df111d062625584690a6614dc291852f0a56059c3d081630f821d243f6915f20421d847c0915103111f063a487ee8f43194c3e092508f3321bc65988488f271e4c0b687988f2721443d0879310951e660d4835f001a007c00d80150e9223ac43b85811ece3e621dcc00d003e006c00a87d90fd61e643f187df02da12ac7cc806507221b3439b83b89103112c81b4167867222040b3888589fe06d20b3c52f0a6614dc295852302c6059c42d85070fd9059e1c490df0126240c3ae8167109a223c8af8ab082cf06ac1b8816b0a0e059c8af87ee9107106453e488183020e2486f880706721f3c0da87b709fe3c7c40587ff0ebe2fda43ac44f206d216e1c4885a90db1f9c3ca485ba1be2232426c389001a007c00d801521be1faa401c00d003e006c00a91dd0fb11f9e31e91728f833d540e88f308f4f0e24006801f096305741d041bb897a195c8c241818fce4a9429785330a6e14ac29181bb110a1a640b1888909863cc43298f5509fe46140c081d10369060679f8ef7030106ee95287c1071206ec44184b10d3613d444490df22be220455181530ebe1d8478f8f811ed6410c42d8f3f109906ee95287c1071a118c92084ff0dba21b427681a310ea200c22887a700ca3efc0dd4803871a13fc23184ed254a1f041dd851715721244440868f1c9a073c40152a5a54a220c26292a903ca3c72954c38b08c64a9444184c519c621343f3838910064aa444083a1029a0d9478c84fb10e94aa61c58463254a220c2628ce3109a4aa43f352a587121f9c34d8889254a21348b690df02e62204954ccdf10054a9634d914511114a8e0d890229b13424c67e83091b1149462619184a10f09349284d03a10e340a950c657252f05f48c252498a6614dc291852f0a56058a920c389029a054c1d08880a477140423c4e9d8b5e15242e48e9d21e5482e2dc8a9898bf317c639827d1935481e27286869a8715146a1515389ea454a8fac2ab1d7d471e2808f8b08ee0e2429c4fe1825e032a017c53f076600ba1b0c361067e055c7f04d219a42315a5eac0f917a946ce6418c5f04e231ca1f7c73f07dd1e4e0d484b5072202e40a98792a217207c0b050fb8b3618ba87cc08320691a5634a82fea06b094481a825a89a305cc26850d98c7a1a02856c65721593fb632b8fec9cab05b472a50ad89863fb2831c41d20c53f2e3238fcaa0ff11448b84fc782aa3f1a2adc4c31f3e112c2cc8f4509fa19bc24d855a9c9b05ac72650258b6a471c767501fa10a12ba802c1a5096a47d27a6c4fb017206947a68a9e9d9316d42f74abb83a603ba2adc3cf1576156c8124cdd9d92) (q (ReplayFast.packedGroup 6 0x9d46e54439a3da37aa202c405050e0a3c13a8d6c880b1014633827118f9101613b828918b5100675791f108ed081e2c190ee839b0fac5e540e987d22f32051c439087a2cea02cc015003603a202ac85100b2074c8928405024207bc287849703d61314200849f107e111417582e91f56015405181cd0026005402b807904ae0abc10385c11f4121460e9812100b23eac346484f9cb649da35fc78f0682339a29bc4a71f4d1026204843508622412204c901087a2ce202cc1d30242016202ac12103a6015431580588607325c2048c9a814f029c948830280b306ec0f7405582420ba402a836900b110261f28c9480b304840e9837f03de0164246885080b3074c0909189140e0bac127840903de25241bf81eb077a131419a84a10d7e051402c81cd02ca13f4276440983a60dfc89284092381029e9498876814713b4200851080ab0484175824f03a607ac0f784c50146067424c8055039a03a40538536814704840e99189109e028c053924d0a6d213e09081d303d6063c42781ef098a4494074805900220ba48c48165249a3a2427e856b0ca61444200843f22ce031c553484f8242074c0f581ef098a0bac125824f05d2281c892837f077a1afc32f83350ef245cc427885189c247047d58510909f197c67188290ad601648de80e90136029416345378a6e07ba420d1c106fd20fe8b38949094120ee10187bd1c5d20de2d990ff1d6e09723dfc2430f7d20d66538d93052a38ea3fbc8ed05b22be23f3d1b30fce35c413a8d648fcf0a1c13d8db68fab1f5470186071c091f562fa85fb1c0105a68098fd8813b027442281691f3111b600d801501d217a4209409d82d220fc00f809d08da20dc2208835082a0e2486f883b07223e5c0ab87d488db1fb404e4169803e25a404ec8371082007c1c484ff2046068c04e865322e21e8486f8f5524a210fc3fb883b06da05a441a84f7094e071c1c886df1cee1f9c236409d813a2112420d249108121361d98c3a872b0ecc1ca48478136046420392468f8b188c836403180621f12419c025221120c6018929c905712ac90648198cbe4a62409c54724e1173e2a485ce8397035c0e543978a960e5a04cc27701311ffe08991aa8ffb12ac8a047d1871a1f423fcc2ad22511fce15d90b2815702ac8e647f1815648f23f6cda1003d149e8ab801e870f2a5c2938a9880070e1c00147e3897e40421e2c3c523511f6e28491808fa3488c00f47cf89fe1c4a3e5c4fd23890e5e01883968cab19542b790f48eef0d9c8f542c99c3a0b2440e472d8e5a1dda3e2c54b1cce080a3dfc051220d1ef62a48e428133026488c47b98692052454847afa53634543d2c22f1ee51e8e3d18c091b3a08ec6d447a38f4608bc1188c2a8f47306c1198de88f3f1e8c3cf8d848f47355c6ae479f845208b46f447638a9243ca2e3c5470b8e0e5a3aec3091a6d148e18483151bc243746f645198a42235a1a7cf91093e3dd20c0c84f10a21a7434d8ac916363d747ec8653161e17742f488e3162a10643b18b0882cf020c77c410f83d21462075c165004205d40ac401f821e1f2c00f81c30302003400d80eb09fe166436e81a30faa059c06381bb082a12b440e8367069e04343d287a30f7e170c3438681069612bc62f434f816e35da0ddc4ff0a2e0eec26281ea82cf03ac08784510776124427f87cb0faa1664291868d0d1e0d141a787130d0e207485b858706ce057e6f18c9304ea3712075cf9901d5043e075809d8d32210200fc167013a06ec3ae801f10c61f6c3de838d08c613fc3d38fb710be13b442384f902a6068c7a48f7d1e6d007e0dd875d021e1f1404e80eb0cc60034299801f0a461fb4297888d02be054c3cf8f4106ee294c0f881210c9618fc67f838319d91e7e297888d0c7e433a087c10f01391da624f8ef68ebb02743ae8173003600541bd928f01da3ec23aec09d0376059c7f388628eaf193c0b687568a5f140495143fda42a41620ddc69b01d50276075809d0d36202a04ec7cf0b3213fc07586630302003400d80150ffe03cc0dd921b0f4e3e8c3ce809d01721ee462041bb8b32068c3e784ff07124314342880706b20cc2075c7f102ce0ff43fc884501d614bc83f87cf11021ffc3ce80b9001a006c063875d0ffa3cec31e81bb0b3212b440e84a703460d9c412475d8f3a1ff41c4800d002a1fcc046806717be0e440dd46c5a4ee20721fec16710663cfc1fe4599871a118c29bc4ff09d90ff61fe88308a5f21c442244f3903a12b627f8a6e821b0d9c08643fd908a1f541c490df19be20ea075c7f101d621140b3886310160ff41bc8855229e216a1fecf551089043e27f92a281d72114438884501d63f6441b887522ba06041c490df0be2043c3a1875d110640842568d7c821f177443a8ff31069042e2568ff30e862fda075c8450fe214bc00a801b01d61e7c284818107120e2c29b8455098e16641ea80610f72109c08787ff037613cc25287cf0a1a02e43b486c50215043e1c490df084e1f4481087af0eba1da43f183fd0d8a1774085810f016e0b2c558882a8fa3213483188788f5f418c21390210eba1da41fe86c50bba405c08780bb05962ac43e84537884e40dc29b80d7197a14240f745378712003400d87ff03761ff41c880c71f9a1f3a297c50908b2005400d80eb03021e7c29785330a6e14ac29181630a12) (ReplayFast.packedGroup 6 0x237a6b6c4bf08c20f6476f47a98f5235d413c8d6c9aeb35d46c64d198a423462728c10b085625f4593915313c9238e2ea90df1efe010c471900e9c9b464425786829c8f04bc6854e43800a003c0664e1d809215948394e05983a09e4607453f8a7e19945ad4dbf844a15dc3464dbb8a5608922c1c38d0b0532266df8c8b04fe37ca52ccdef191209fc6dd4a5594b2412c52a4d7984ea0a2c6e94d758f5209cc6ba4d6d9ba209c46f84d639a16347c1388d2c927b0e2c1c6840b003d0a3640e9055127a358c139828d1ad9358e6bc82811ac524f682a90570526461a13bc277103924ee49d893d19060a3464d493d852e0a2c6f5493b9bc6324c1478e18927324e449e810b1275122e04f848a98fb3dfc33a4a21a072288263ac5dd146a042c520453789ee14da32dc5010c861a122c1c38b1cb2007a287d19919d509de28782770cb609d42c1465b84ee37541458c7c84ef0a34147827718e914d6230900685ef14d432d802105ee18ea6a0c67b1a810076005801d02c9350631d871091af235c6a04e038996162c79192211e653806008800502c935066a08d709b9b12fc23b4dc39b7a496a6b2cf7f0ce1122e01980cc880b10142454c718152076255bc037224212bc33744778a022adc23b46d984ea33aa21ecce91b9a0c346e1426b84d63ba41084439887a10e223bd01f08ed122e36c8c71052a122a638cc5d04fa31c246bd1651aca09dc6c34097812e235c9424de98ad6169a184cd7119d60c246f040c5802e00240624dc19cde220a6dec007212d36e601a815c9b530a3c5d64d1592823452550c01700120332135c51f0a422a841354da182aa36226cece2119e60c546c04d89872210ac7cb4d41a2c636da68ac7b909d9305e6758cfb04ee33a25d3c653182d2e6e68a8d41045a3422197cef11e3905fe197857502fd2e4615a829d0d06481c1aa90e7060f005c86443059a7a34dc76b8305060e33848f88d44861f34f4684830f19c10c4669e8d45062234220bfc21f0442197c0bf417582ea485a5c6c69d13412e2e79981ec8d633d74358419983323be25b2c4332042055c3af8f1f01692d760ce8199833205cc0f746d9880a35e46e0827b19191b4e05c86d90da63b8c2c04b3999ba0cd2396c5470e5a0e4a544ca8907092ab61b2835b13992a664ff8a2706de28ca133d2671a120c2c6a241b384d21fc413381b309d9238662f8283052a35923bace4b1e0d1bf66f68d7106163782359c50123711ac6263865311c11aae24b8e7f1efd173e8628aad1dc916ce1b281571e720e76739904086a30dec1a843938a8e00b41c9425d814a03b2060c4a1018236720dbc5430472390a060cb3902421284092811d08c23aac12e800b018206dc5ae8b9717160fa45cc90f100722eac5038871012e2e345cd822b106d06de2308eab036d030609084a11672118475580c1036f2e2c13d8295175643c45cc40c18242049408e825d0086008c2308eab01ea0304878839d0eea1acc0618b8b172e2e645c08549036e444c5c88b9b053644fa1cec0c10242049408e825d0046118475580f51d361aac5ae85b30736147428f8a9905ba2a5c1ce45b388c23aac1eb8a07073b2e342d98b8a84bb11848bc839c818303d408e812108c23aac5d5812504ba03022d9c049045601bc72183ad0a760e6a060c09716ba2e2c5cc802501821ad435285ce84bb025c2308eab2272475401c800b00460eb4503887101821acc35886ab0dfa2e3412e8b65174e0124115806e84bb16cc12e4b39824204942508b39172d2cee28e911c967312846c48d9d024a138408e83d10242144c5ae8b9507620f9c59d869d1671367608b812116d13626250927b05c2048440e8b990a8a44fc3464d858c8218ea379c0250de535f656a8ac715e6256465989b29a4f28645798ac719be26ca688c98315f21a6457d4c598a8a3164693827b1a2135de34e895a9aaf154c12585a293071a7434d8afc8dff377c657827b1b2d0ae62ac82b91c8d026613b80fd01321bfc16d43c993060f2425284ab130933fe83a816099db3d0c0029076997b1b442418f6898cf00147794c5b83520cc261dc2391a15306e0038ed088db0e2c00f852708d915462a8854f08ed3026004808c96b7012c2c24a65a2e6153c33a4a6194c20bc45324a4996b607945244bfb82c233c25fbcf9d03d52f7e15f8bcda0a620720eec55903b92f2e160905510392c3e34e8ac8961330741198df29283119c4a041cd89963e32074c0e9039a2f4255ec1d3024607ba558c2cb04a517e65c48bd308d62f322e5c5f90b5e0fac2e5446383fa119423185b90ab214e2150c2a110392a9e0078a8c8c1703e43058eb893031194231901c91af3b7488c403988c21254246913923aa00e41eb40e987ce03a244cc3271ce1225e2308eaa91230ae440e488f88ca118424b848d111b157433a864a910b1384342488188c2119c24c848d250121fe2308467240921ee270868890f31384246851090e315a4438487789c212348174875825a07c2438c46508c6153480d486f89c21a1a435c61d1d91218e02380fd00dd2166161881c90a300ec926483f88ca119c55e439d88c20e7237cc48d09d91ae62b391010e32178206dc3f522021be435c80da8b0709cc652450f8a1e160c63882811909160e14b82831b71143e6468dc104fe37d221ed1ed1ef6))) (q (q (ReplayFast.packedGroup 6 0x6264018a1a800711a405a80851006132c3298f550d1a000c0c480f522e213fc53281b506fe0ef426a8a9d039a22f43208f2302d216f42da85bb0d0e0dac68a83352466069c2338eb7048e09040ce88510585062605a808500063d541b686530d1a200c0c484ff036a0dfc26a8a9d039a22f431e8f230b6a07ce34381c786b206620d3c3bf19b906660d281988007132c179800322e2105427f81a50ca61a342ee8f5506da13e48b986750c7a15f40d381c7090647620d3c2d90dbe1b8c78f877f0eee185c40e85c324ed000e17988030996194c3469171082a3cfc2ee8f5506da45cc33a863d0afa28341b2815705b213e426f8385034e1c6c38e87210e1e3c7c3838e770efe06e418d847108e6185c05b80b903e615242538fd50006085401842f3831245cc0d28f5506da18f41b281999e7232f4412418990063d8445f40b18a521d8204bc2b31039021605a8085012e0bcc05881ef03123d540cc837e831302c40f7846903121ff2058c36508523f5c7aa837d15920db4058871b0e3a1c8c38a8f1f0eca40842198361164502c625284291fae02c47aa845b86da0e12058c4cb0162487a214c4a509963f5c47e80b18162419a1bcc36f15ad0bce34e809683132a0c1bc82f31e35025e57c8085016a025c0f78189033313548a289dc8313025c2348f5506fe3f647aa87f70996194c0c482eb05d21ccc94683690ce215a42cb824f049611745c8864103321f4400e81691cb63a14163418983de06241b28d2c83130da41a18bef1039025e3298fd706ca3f647aa81890fee132c23486710cea190432284d706d619ec33e826f0e720bac155829b0562093c113928d03323ecc00e81cf1f8605a473f845b08522e8c5d58b77012e2f4239cc1731fae132c329867108d21fdc7ec836509ae19f433d86750ad2191439c85a5175a37ac1df860d1bcd1ce626586530ce2190433a8f5506da3f640c487f708d2055c26f8ceb175a068c00e8cd689af132c33886450c8219d46f182eb05d2093c12581991b7a007454690af1c820b1a042c0b5099613e439c84d70f2a212c3fe8177153a073445e863d0c8a02140ce814d209a1d5436d8f6b15ad212e79f87fd9592337c50d47398d3a135e05a84cb1eaa1ce41de83650f2a0dfc54e81cd117a18f43228085033a053426b47b789964a341228bad19b91e568a3864509a2132c32986750f663f7a26bca1909ae2b5239cd28f1e7e11a469344d7834a13e40de8f3d1e5d02d626b80b509861d5c39c8fd71d160d947aa836d0f2a06a426f47959142055c1c2871d1e3e06e405c89668e73130c39c875783d63c7239ccfd723ba1ce4564816d0e922b5a39ccfd70986194c7ec917109fe177420a879506ca1d5c8b884151fb217747aa836d09fe47747eb84c30ca623cc16c873907091e560a984ab02da410c79b87490d9a18f43bf87b5243e239a3abc1a910d91ce638e87211cee1dfc3fe863d0f6902d605a895289bf1ce479c40b589ae1d5c0a984ab0ca63bdc7db84df159205b482187490d922cc447e8f1f016a2c8a26fc69d02a612ac56a87b70daa3e048218ac689af135c42484d709be35dc3ca482b898e19b23cac4df12b11d8629685ee89bf194c77b84df0d3a212c34e8153095613e40b690431e6e1d247ac86c91f0218f478f8e770ec220ac59188831b120f9c5948b210372250c1ac8ee889bf3edc25586531dee13e426f8b0503520d7c23787950c7a208c2638b0b07222c4226fc16d0e922b5226bc4d709be24bc499892d143e05b479b87491fb245c427f863d1456111c7b1868106d24092499c93319be257a499cf571a6524be79f8a1312aa141c56744df89ae137c51d869d1479137e7aa836d1a6625dc34e897889af3f642ee84d709be24d434e893322e21134223892b125e055c8e144df89ae06944a99171089a137a4a9c95b0d3a256226bcf5506da34cc3ab9171089a111c26b47579eaa0db46998a1b1eaa0db4699869d1431137e2d9895289af286c50a84df1421133e57b895709ae133c7b48969142e2bac27f86dd1f9e2b74248868f0d1a0db42ee90610dc61d1c7be44cf95ee133c7bd84d6899f2bdc4ab8f6915a6133c26bc69b15e5133e4b48aeb0a0a3edc46a86dd158a23ac56e816d0c9e3e3482e84d725061b2407c84cf1e3e06fa26bc505096e417421183a70d8e1d0c26b87569f1b0d7c82e836f1fb511f627f847c837f06a41af81be87fb0dec1fe4f699ed22bd279ac36710392fde5fb8f349efb3fcc5714f7b89fe3b327b4c69915ed06060c08b18964f0f742e04b1f963e042c5934f49800a40ea792c29d01953bce8c584589dd3138c3424ee581ae0e9c21190089daf0cd476b8ee380220882042c08522b53b7638a833e9a57040c6954ed78996162c7f88eb69da31a7457a4ec99cca3bda75bc221222200149404e9b8dbe3c7c3bb4e978826007a744cf7f1e8939e605b81b88ed31da47c849dd9e7e49e223ec9dd23a50cb6055916686570cac1968cdc88034214200918f08f90e5e80a839694a30bec9129142857f414c15f8a509ce7175c7214e6f807a493a733cf230d0539661418c2c9b0f0b0c30c879e86070fa41814d7b99d637b41868de098bf1e9411a8d5c91c323846e58c5f04f6361a654caa1211d31ae6358d7b050a0a1c6544d7ba19637e2635cd951af60a2c6354d759ea2) (ReplayFast.packedGroup 6 0x3cfc1a780df003a06f40018a1c82a700746f280df8006037c1b283d702a60bb21a7ccdf1595037e00184f905da12940ab83d7069e0bb4001838306ca0f5c34e8157094a007427c80df09ae337c7fc83710e961b4436a8f1f1e2a47043a1874f0ebe121c2ee87350a1a2d447bc838f082a10ac5ac8b49075245621ebc0031e7e2b2c001838319be28721e4c36920bd0e0e001836505da0e0c0a98383003a0ff477b8471079217a4732925d06a30da48bb83508793000c17683830d3a24545b28b5087070bb42528157003a000c27c928f13060d3e5018ad915d22bc46e08f6a85db000c57d42c18b3a4782159cb2b19762c9212ec0031595085627c8a4f146628fc4b486dd035202e42c08a4514721b5c1ed839107dd08460d28e9b1cb906f60f2850a82ff2b2c72e8a1c82a72b644788ae9035210cc05c909e810b021457e40e3874e105c07140b591ee0dbc47f408f91e20b3c53f408585b223c200ec003011e054c4b681a9003a02147db84ff17ee25d42d9897a811f12ac00e8085000613e4047815309fe3c345fb836d016a34045198a3908de0e4451f40b580060d7c05a8a3282a73cfc00e40b58a0e2b62047cfb7003b000c4ae800308d2058404281531706338400e80b51d4a023c0f58fbb187e11443648f810c7a3c7c38f84ff095a0eec7b18f8b103a398c248835919d23c440dc8275070902d6042801d08d205840018acb02a633840f384ab0006410c36686c1016a25a41bd82f319e603441c188f115e23f44574401d8006054c04284f9003a3a940478fbb187e1b2431e8f1f1ec60d641b481b9037a20740d280bd147d007623481610006054c67084ab010a079c00e8ac911ee0d9416c84ff19e233ac7bd8b0706d6419c15990d8803b000c234816102a6338404281e7095605b482187490d923c7c7bd8aad003a23fc05c8b24811f000c7528a99011e340410840b582da1d2456c408f80060d641af8b071a3a3cda042c00312ba02140f6808e810b3edc001895d000611a40b0808502a633840f681f1016a164c1708aad06d633c205ac00308d205840a9808519d6085405a817f15950856234816119c207b41bd877684231d24519417f800605b40bf87491eb22a042f4886710d21054816417f800605b43a48f591656106459240b5966632cc58e4085810a000c05a817f06da34cc06f417f9e1a0214001874b016a3d9406fca4d0d3a293a042cfb700061d842c98f3f03620dec042800308d20f24707821501be1a4c1a782c10922126c32680e70246046c5ab83d704b21e8c5338a6d127e136453140df842a05fc001808506f606c470780df042a0d4c1b482f31dee1da47f48115087220720bfc2f31dee039c32e8e84809b013412e40df8f3e094c52f40858006021406f876106fa3c9c3b285690a3205fc26e8ee31dcd037e2c98085800602147db8760810b0dec3488f3f0ad2085404286171d090216001821506f606c470789a506a602141b480df0aa60bcc10880e700121a5206fc56901be42e446b82ec81bf037c128421588d205840f8821481bf021c03f91b10b42037c290811b1cc20bfa3bbc38319e51d9612284dc8ec3135c3a58cb301691d2e5878b1c8e730dbc565461781ce0bca2c9c76903e2137e09082f289bb197c1be914c85830b047ba44d7966a1a7459944738d1a174c7d0447186f61a42236c07f20690fde27185c0803b13e400e42f39dee0b061bd849f1f6102d64c2869d130d02161bd81b106ad00760dc81bf02a625b2001c6530006021491f801d021e200c7ec83f709aa474c05a8aa522e2188c16040b5801600640fe81f91fb202d417943f780060fdc00e44298066430406343f7a496007c81342f38c420bca00ec003003a0212160c1fd03f2002c00c82c10bae19ec066905305d90b060fe828d06d20b02146c1fd03f20bb46ad8404838f2a3487e8c70803b3f642f185e91eaa0db432984691e6643d431e86190c420074009842903f207f40e3828c803b007c26a8e028027194c7a28fd90bc617a47aa923f09960fdc8e983bd0852004c005801d033a3d3c0f1808c8853007c70143f79fb2194c87a861f1e8a17a400f85e31dee380c0ff81f9101200743fd921110010d86008817120150b0616091b505890a36160828c85e7031c0f9c40510b1021600180851fb2130c399861f22e102d630c8fd8810b0214234816103860bca042c0031eaa021479f837d03da194c7a2808f125224ac0d485b31259023e234816103e5021600183611fae0d94042808f0c7a194c7a289731fb217a400f8f5d20ce1eea047cfd708d205847ec8365010a19bc2c980b505f63cec891861f0c42194c7a285e30bd217747aa836d09f2209c1b58959011e24e205ac5e9003e3d440fc8ce6811f004400b800904da083c0478d871b4e3dcc05780b50352317c544408582a63f5c3298f4512e63f642f485dd09f2021431e84711e5e1d2c3aa84dd03521d0c353904316062c141fb8afe810b3f5c3298f451fb211a433785930c32187c1cd815308d205840428cfb19ee33d41f28ac121322b3a1b0c46902c20bce0f6821582ae33820f9c15319c106261c6846c816b25944b3408588d235f2001c653016a0214001868d042a2b2426a9145153a073445e8f5f042a2b240e6863d153a22f40c48f5506da194c34685ef0b6a13fc0f9421599be)) (q (ReplayFast.packedGroup 6 0x12fc2808f7121ba052c23c83890d6609740d4835f09ea215c904920f0d1a3e840e58b0d0f161d7c78f85811625156e27a814d1ed61b54384855b02b616ec1af801300e6393c047863d0bae1a7a2ddc01303922b2a12ec55b0423004c47841cb897e11e40b984611f520e640e784ed07c205d401041c99f6e034600980670ab607bc27a858b02b62ab40e580d110ce21a45198b071e32053480040d180ce072c2c5855b03de12fc8e9849f0d9e019c0e5815b23a6004c2ad81ef0b162a6428081b50cb20bf412e868b211a19741f784bf09ea3dac36886d512061c240688811144e08448e340d189362a7c0e4885711ee034406b8fa124be2c5a12ed2090e8e34ea0e5c01300ce056c3a4858b097e156c0ad801322c2197c54086e304ba1a3440888870f5a17740e5455b8b76156c2c581e302e6056c7a58821003e004c2c5884302b11d1e17888568ab71d1c033837f0026056c293855a8e8f004c001874715ed1d2643388690dc51d1e2c5817702b6149c372c65f22f61b8a108c63d1c9d05fe0b98ffa80cf3cfc0bf874703de004c2c585bb097e056c280908d14de11dc047909500ce13d440e8acb06ce06240098373016e08446268c5110221af48b7834318b10dce00988c906e6069437247478b76056c297c1b106f62694297920882ff162c94785bb02b6004c36081a50e6a1404537881d23de1b44481817e8e6b004c57446c1802628722ddc01300062bda2c5c0030026133c0ad858b0d8206242dd87c90dc516ee0ad80030026133c360858b03123cfc2dd865f00ce13d4347836d0dc648c440846e38cbe1a342f385e31e7e3124366d1f91f591b067db858a8d7b49fc31487ec8b77004c1ac835f10ce31222c5c06709ea000c00984cf02b6162c2dd818910862b2c50e88f124123124108869586fe185e1b4881c8b770d94009815b0006133c033858b0a4e185c27a85ba8c2f0db42ad45bb92ba48c450e458b80ce000c00984cf02b6162c4ae90991595162e2c581f10ed22b622c5c5271086162c56c437391ee0dcc464458b86f648222adc843241114661bf92088a0f0b7440e44d387160e3474b446fa382197c0bb84bf01e2118441490130c861f8a12ec3711439056e0098d1080cf2bec009c003002611bc0ad80670c8e14620d3c3730dc9019e46e8d55098623ac0d38fed0ab6019c12e82ed86b21f3c79a425d834a2b8c2c08cbb0dae1b048b8844514d60bb459f406791ba069c2ad84c31fda2b8c6aa88eb017213ec4fd8a3505aa019c35e8f1f037e097451641a791ba35544758ae306ca285c7a68cbb12d22c520adc46f034e056c40f81a788de004c001861715ea134c7b088eb05b207343208645153a451426a81770cae13fc8b884c31e7e3f6445e81691e4616ec2da86871a2a0cd40d384670f6e3ada269c4d3142e3cfc4ab85070b15185e23780130006185c7b088eb142e1a5456483651e9a2b8a34acf6111d63d5c1b282d9034a1b94562461788de45c427f8f310026000c26981eb17ee111c57186171fb23d5c2ee8365246225844b8897d1cba1a4e7768ff28c2f3cc40f58ae322e2111c27f8bf71262290451a84b51fb217745108fef1fe5141e1b88ad288df283c23744dd9c4236041858e0888df11bc00980030a0e13742d9c1cd09aa132c8b08f5c89bb16cc579850715c613d479f8f5524960d941b6801f246213722d9c61715e5141e28385b28c2f2b8c40288071fb2492c3588c748a0f2b8c7ec924b0bba007c41c86b10a0d16ce5238b191cba1b8c3a3888b10b63f6492586b10bba2d4c7be8b4488df000c2d9923908dd16ce0018013141e3b446934449803e112449e44bd897a19b22c5c3652461120e1b692308027000c00984831f9645c42c58445003e20e4813458b91d63f9c7aa836d0b66255c1b281510b160e122d9c2d915e9162e38e8ae31e3e28122a8d25d1cc1146627e8f9f0986173c2a8866e8a1b079475144d389f62b8a241c01300063f5c507848280e70dbc1c280730e36134c76e44d7a1be0e247dc86470a023e2c47190fa890723ac7aa837d03022bcc27a8ae30d3a02e421984d7037e1b4478f870f0ebe143424184811cad135e42f84d716590c061808e7e80272124009450b89aa45140ac4045808a0f4a009c1c300063d547eb837d141e2b8c0c0846f0a4e2bcc26b909900261372283caeb02162b7226ed24b1fb2177472887c30d6225c226bd24b1fb2177442e86b1163d11be7688af288b7103400f43fda46e24421f7c1a5035228ca12ed171153a189427f86870c5642b46aa84ad07de0d1c40e80cb22fe101205ec8c5118602f412e43ef8996162c0bb86571dad0f5e1a1834706650e7605e890a87070a54628434f85be2072176c2d500cd044616a8a5a80cf10bc033811084bb0e740dc407386be227200ec1730996078c039801d035a411210ac00f044905160a28334833313e451881571ed5054e2cf8e53251905162508f0f24f9037e79a8e79103900760b984cb0cae3ca454187b308ce051459c400380060bb4556801d01be13140a985f1021e25a427f83bb1fce105410a81a519be3ce4368825d0cbe3c348d3836d0d0218f40cc425d93fe23dc73a8b16842b0854464415380060bb45568153069e069479c8f1f0e3a0974786808508b509761a78cdf04b90d3e001801d01be3f9c50e42ed8006) (ReplayFast.packedGroup 6 0x516001869909fa069c8df8065034e1b741d68365021a12e427e846108d214345218a3d146213ec05c83db083a3c740df8f170daa1b5c31e87090e7e39ac1f8838f0b8611e4343814d031e1de41b58e4f063609bc56488310cbe089c0a241a780060d94086806509fa004c0d391d10362203c51e8a371462203427d80b9240206fc23787e30da21b5478f8ac911a618f438787090eb61c741b7831f062e436c1c2821304022ac44fe41a781ea019428681b900e6019428681a68373115c0dd41a7803e043403284fd034e0dfc0dc41a79fca286a086c0030d3204340d38f3f1591069e08684fd00ca3e8c477810d034e0d947a68ae6834f04340d88a1a821b12e427e8511082a01947d18f3f095a207408681a711ca069472e86df0fd623a20d3c1b1117d04362568f35103a474416781bd034a04340d38ac2837b12b479a881d23a206c425c84fd059e007c50982ed06da06e63fa920883631434032c1b109fa2fdc001869900ca13f40d885ab0371019627e81b10b560d9403288a512f213ec05c81bd12d63edc0d48ac91d160de454441bd89fa3b320d8c0030d32077c0de8207000612dc03284b909fa1444223839f03622b248e08f0d0bba0db48fb8a3d146e290c51884fb1f5e3fca1cfc4b91e3a077c27e8511026a04e40328013240206f41038003096e3ef43d384611e7e2b2481c839f0d8e10048cf89030ece39744fe41df837a077a0dcc36502a2000c25b806509fa3b347db8ac90c9e40e41bc86c70d921c3c78f8e55037223f405c8b22840f000c34c806512b5077e25c8756837b12e40de81e71e3906f67de80650f4e12e427e84611e3a144407884570b9e190c809868d0d223e840e78e7c836305b4001864f096e40e4363870f1cae2ca41ec8b2080cb314c7db84b909fa14448e88f1d18a63a547cf87a708c206c484685cf0c8643747de81bd241e482462481df1ea60db40e781d303a20d641b5864d1f4213b42d685bf00ca081c44f847b000612dc27d81510906239223dc003096e23ec47988f907b3141426c4207921223d448088a30a0a29da032c41500ca02e41768c41059603f4161862f17b6093420040658026000c4aa8adb0be211a4032820705be0b0c3178eaf049a309c6168bdb005a171a103c46111b610046f48c2d17b630ac1038c00837b12e427e83d9018e306c3e541b1897213f428891d11e3a314c23081b1095a13b47f0881d08ee02ac0de43fd8ace17820e2c4e703890b0617182c0872b15041ca43ef824a1f120dbc027036d0e4e1f5839287db19446c243ab8052204a1d0d1db00050dce01f8c04867f1a6c00140138cc6004a15ecfd90bc6179c925801f1e450ace0928faa84bb141494140b3804a02ca108c4c914f5079692c9228838b138c0e241cb8fda42020e4c8510579056e15b80ca81a3416c34140b5987a1d3407e8bd4811f0fd435c4073988e25a425c84fd08c23cfc67191c10bce0eac002800f1d26496c8f140678772000e001801300ce01cc7b484cf098a3c74047835f1e6a12b4597408f80e6000c009806702b62b8c58d84cf0a1229240f48f4d11d501ce05a806700e647440e486dd011e3a8c0ad8013039603440f2855a81a3019c03986dd02b6023c8e9864d0026474455c84510392034454c8ea3016a072c1788a1d02de3e1c72e41cb960e2c4c58683fd035213ec0f2833f12c502d60338ab900e6114410840858c9a395a039c08f00ce3a8c00980b500e60794556808505b211ec5a8408589b602d40338ea300e60794009808f07de2ab40ad8a991572105427e84b905da069c51f40738026023c55680b501ea019c25c84db1572105427e84b106de0214176897b02a201ca05ac4db011e019c751815b002602d40f481e5155a02141b940b5811e019c751815b0026072c0f388ff016a243c1af84fb010a0e1438e8f1f04ba3daa0e5c08f00262ab40338ab91d4607ac223801309b615b427e8bf7011e056c54c84150b1616ec27d868b1cba3c6436f8903029a0acc0e5873d0e360e841ed8385071e183c1f6468b802624dc5fc8a388b77004c51f897b200a2cf22c5c96d164a29d4519455b896206a40098ae90b021b54570895d1f02354a258c013011e2b62241ccb51ed50ff65898a2719762c5a0dec7e70c522382047c36500ce2ae420a815b0026120c07a84b1037a156c8e884ad103a023c05b86c1034a48d41fe455b81ea004c04284db0d8213d60d281a685db13ec05c82ed0709136e0ad8013159512c675184fd1d9a07aa241c0671d46056c009848303d206f447b8373011e12b404244838026019c0ad8ea3157213f425c846109623b3462981eb17ee04d409c92011f7a0e7c8cf87a314bd0e7e25c80f10b9e190c27e8461073e096c12c8f6703223c3c427447b82b6004c5648f4d149d0cfe0a8847a85db1c743918f1f0da63cac0dc40d181a223fa0adc01300062bdc1b2815b1f6e004c4ae8a1d15d23c3427d8482856705444c3425d82a2229a0e5c15112fd0726176806682b70d94033801302b613fc7d188f082b7004c0ad8845143a210c574846f19762bc20adcfe700cd03461598a3280cf004c57d801300062bdc033801315b2034400981c90e72162c25f85010ab611e41c7825d03520d7c27a87350172160421986d30dae1c5c39f84db067d0346009815b039203442ad80670b16))))) (q (q (q (ReplayFast.packedGroup 6 0x69e0d380a38866028a0efd1f30e320ff20dfc0fd05b506f62f99102837315641578c0c817f025407d80be805b00b414783eb07263a8406141a7834e10c448340bf875e02fa0d8c13708b902fe1f38541017d06a629e83eb0d95069e4868437120106962ab8f468347101c7424199935a26bc20b89aa83172a9c738418989fe1a1a0c3c2d9115506168708b41085a2d2a0c0c42d121505ae45580d7135d056677e826c82af467427641458a8a3392088c5451a9d04366498d7f04f6371205bcd4f0706342a039c6551d19019e6c98ca704f6375a032c64702c1004e002820508d9000e19f8067002605ac0d2807300ca000c32f881d0d1e0db480686df1e3e061a001c0670026000c25b8065236e47da009c33f00ca004c50c8ad51f6e02dc563401380e62074033818300ca004c04e8a19107a34440a88ef703c20dec9048593105a058460b407380e6197c00186990d363cfc347836506da04340398067000612dc0c18065002647dc4058809149628bc37181a90662133a086cfb700e5037e888813c80e7000c34d8065158e01cc05bc36f00ce05b400184b71f2901ce001869b0d32019c0c1806500e621544298b0515920d940a8836918922fea039c0030d3601940098d1115aa0da4033818300261c4c1e4863d0a023cdc2674067867e0d9403380df00e60194001869915f101ce0398177016e0624372806507422bca06fc06700ca02dc00181110006019405b880b10123cfc3718a2f18b6291a033c0df02ae000c0328073236e05640c28083021a019c0a2869906ea2cc20a2c0650006004c327816f1cba13d437086990f260b2c8dd8f8511260e841b483251ed2196c109850124ee396c45e8258821b019405b8189021a0dfc0a288530742482458c414586fe0624032800303020dd4430410d85c602dc0c4807300ca051442983a1163212fc2809209189229bc1a08343021a2a120a2c065034a397436f8f1f028a20740c3d1ef15c905160328144830b0194476415980ca000c476815905ae13d41dc415980ca46dc05b81891a5e05641bf8e1120f60dac70482e114c22a1c0fc8181a412349a0acc0b700ca2b1c03284f5028a0b320abc065016e2862086c477241e1a344168d6d0809037e0018065021a037c1b2865f0d324704347836d02ae0694039817701ea02dc03283a11a0a1fdc0c486e515e5055e06b8aec821b037c086806506ca02dc5178065016e06a40018331148e202c40486e302231a6452540df821a04440328365016e03d40f7837f0ae6351c1b5826f158e01941b284f501be1fda088c065016e03d40f7810d145e288c17891d30cb20bf469b410d86ca3cfc07a80b700ca044408687f7030e0516693850114dd044605b8065143213d4563410f983a03dc66340b7867e02da05cc567042e1c642ef40b7817201cc05b928f03c60d9c137836b1a7902de05c807300ca02dc0098d10816f09bc76480b6821b0b3c47640b780ca09bc1b583670196324c05b839c81730cfc7db807301720434001817303c63d2c0328365021e2c1442a885303520cc40ac8180821f043c0b981e31e96000c34c800300ca2be4293883d02b20c64579410f80ca2b52086c0b900ca2b1c001869900ca037c3fb891316620de41af81a9070a1c7478f8581169d037e001864f103a01941b285d7013a20f44768ad505e20c640d4836f15e61a7c417863d01be39b4165811105aa072c31784150afa167456f84b30cce1e143c3878d0e1e3c7c38387370646160418b8487072e0eda06fc1a90e3a3c7c2c08ae4817301cc94780650006004c34c881d021a244c7668b4f0a0202e406f8f68821b0dec3488ef70bd215441a840df80060d9484140bd89be1da2039c0030d3601944ac406985622072032c06500260d9403483a11ed2133c262810f11d613fc2888ae3088a32ec575406980061a64039836500ca000c009806909fe02f408680df1f4612a431f90a1118104367f38068817b13fc03484c500e60d9403280131fce037c7d183bb02ae231c22584ad017a207206fc8eb021e3da2034c0df09fe000c0328013099e3f4c3aa86db0d4e18fc0ab84a900e60d94198908320ce068c057810d125223040cc8bf7030a11f451484511f9e0184034865f091a27e4932818a821b133c0ab81611f6e33840f388a1207223ca06fc00300ca004c26784a909f2055c31f83650e160bbc386820102c2420c6788cfd06d219ec40e829521c901ce001869906ca000c06f8073021a12a431f908320ce02e47f38a2a80e7037c1b28003021a420c05b80b900e62072086c0651fce285a06fc00306ca019400984cf0952055c31f8fd32106419c3aa80b90d4e1b6c06f807312ce28ac81c8fb7160101ce27f84ad1d9a28f2032c0030d32019427e81451f4601cc36e91bf11de12e427e8511082a0694086806508c2069c5648ce30cbe0e948c68aee834f0d940dc800280e7019427e81451f46070c25c84610a2201cc0018065021a13f47d181bd0362069c47e41bd897213f428880651f46070c23081bd00e701cc67191c10806115a0dec365021a000c0d88ac903730dd47a68b22836304340e191d309fa12e40328fa30a2206d44a492090d2207ec00c81f903fa186c30f862304a64794161828c834f0dd4564414580061a640a2810d00ca13f40d88fa3118e1e743cd80730a31) (q (ReplayFast.packedGroup 6 0x1612087c10f190900060008de2806303fc663400183120b0400083190d060c8c32389ef0c8219144f987ef0c7a00c40b489e913c210646b0922f12490c8e000831901320b063418031057a0b5a0cbc12b04a9061e0cb8193094100c60fc81fd179500060008569240e0b041918031064a2f2c1648599065900c619182c1030e0004113868709fe0cb45e5824d00610cb63418641206615a40fe85bd14fa0b22018c1df0062183c70c43238d0e13fc16b42c1830e00042b482c106460c945e5852705910c962b48e6f249e077c00682c8864740cc2b485a70dba0b5a176c9a30d36267a160c1870d0618f400085dd0b360b042f4868709fe140407e82ed13ea279c4f6875113a90bb634d89d905b7042c4f542d7936e1a6c4d94187830e0562164c1fd0b7a399a0c3c0010c3e477c2cd85e30bd21fb434384ff05ae061c5e581df049a00f484482d4830f40cc0fe8fa105da0b54126906b059105660c389b4815702ac1968158858b0b6c16242378fb221943e38cb7101d08a611b82290462363a11bcd5f046e36c218dcdaf07ca36b218cc60f0c2638da18bc42b1c550bd6088881c85df20643b942ed81de3bdc87e42db8212040c65042d5864a30cc0808be48513094c2ba92528403080465c42779abe32fc6c7853f1b2900060008de281fb278c34d89de80030c64000862f1fb20262012c02500dd030e33b866c804702948f340018046421c011800101fa03d413b86f7192624ec6128e1b1c3245ac70980250186151c35a86a50b9509de13b859f0b3a0c6404cc09913ed09de00080fd01ea008c1208eaf184a324c49d8e1b22d6368c01291f30d42030a07ec023000209dc17683ad05b60c6407e82d505110bb60118eaf00020a2416a8c2485b734c47554289a2d623a213bc319136a0a24011800104ee18c216bc8bb0d3622da07ecbdd186e30e407e8c31072616bc1f585470e6109de2a981f904ee007c16b83ad07860b6c0468c250206314455d916e85b7324c70c802d1c250b5e2a98eaf0b4e15bc61282d51b4645ac11788ce85ab040c6494277888209da162cbdd020e30a2144c319051226d2046c08d17ba03e45f242898002008c2ce82779d5e324c612916b020622ca0efc2c504ed03f66ec8bdc811b03f40818c4280030004317831a8003000417680010046093418c842907960b5a029c08d0122132c02940998d3606244f940319a7a0454018400180020c644da8631025e34f2000c023007a0c648eb8099019609bc4da862f03be000211dc23b045e36c20efcc25045e368a0decbc9178a11ac5c240018632309470d8e191b4637142d7856723e600040ef8ebd0d4a172438185cd0a8e0b6c20e8e13180a385204cc023007a0264063800f037a089c886420181fa2fd20dece170476309204cc99b0632008c120862f136900c66128cc91c3202646e240239bc600c46bf831900462f2c164809f046e08a40de8db11b660f1c6d682890c6236bc1f289e0837b008c11b8e170046089c887406180c2300c11d8d8e80c308dc11a8c34806335fc01182351849008e0308023183a00c413782c900662f2c78281271a5900c60118061183a08043188df11bea37dc2fa85af1ae60b245a68cc7011e367c0188df3078e091c6f783e514d100c66fa8df70bea15242b180311bde0b543b68f0b037a498c6fc42d59bea37dc2fa85490ee20b52100c2c900c2008c60e80331796027c10042ed824e34f2011c31900460b5a018c3af00610b5e31889b4804701845e582c9013e008c61c82898066080609580c6804701841648023025e04ac5fa4023863201845e582c9013e080413780c7004600cc01f8c03186e20ec2d785490dd9080640e8f050066300c1448c36837f1524876876280c301841648bcb037e0cc440e82010bfa0bbc6f88d731bea37dc6f983b5004e15240de876d0ede1ca435683ab1bde00fc78280f51c3a01bc16b804705da331a177c5fd00c20c8c1778d911b1e36342d7853d0ac60ed42ff876b1d7a1adc8f982d705da32fc1fa85e085df018401382891c6638dc08483b50a8617fc70e876f05ae1ab443182ef05db096c1c3420185920c5c40e8bcb05920c8c17a8d8f05da32fc1008d8b007e391c782420187660802198c1bf04de0cc46b98df51bee1f5474e4331863206fc317806104b626820dfc2c9037e18c45e5809f066237c46b98df51bee17dc1a8826f019a278401f83e51bdd0d466fb8df10bee3a72198c2c9037e18c418d4325821203f466643239c760a246c941bf837e0c5c17a8d7e85af0b5c6af41bf9afe06fc137831b1bea37dc2fa8e9c863726d418cc60f0c0638ea0dfc1bf0632391c0654319837e0c5c40e8289019604bc6a743179fc234b217ac81d05123862177ccc705123342176c11901950b5e6cf82891b6506fe0df899a85ab37d476a8df6837f018412885950b3a16341b982d51afe09bc2f88e1305ae04bc65c81bf1a590b5e13782030de21a942a585f100c22f2c16b82ed0b5a17240df8df485db027c0fe90d724ee12b42718455018e104c002800d00763f2481a853914a60bd40f58cd885af334c74e8cd0837f080c3758705037d0b568e08a9a8567188c15981a30ae23bda166c5bd05630a74814428da1fa3cfc0e042178262081e15a80ca840300a42a0886320e217fa0d8c62b079606c2018c3e50061) (ReplayFast.packedGroup 6 0x3b6c01541838c0e333c6518d8f00963b6c94240dd80d603740c181a281bb03f406e82c7049201ac0d18203194a33440df8c3684070b1c1248607184a333c65181bf81ee11ea0d1c0b90749037603580b901ba0e940c1c3ab07de0f9a06ec0b900d603f406e8cd103060ab40654183844e375471b85651c3e1bec3ac839d074a0eac22e83ad0b12198c68840dd817201ac70b8607074902e670c80fd05be060c06e85f1044e06fc89f81a30492309402480b8837f037407e81bf0492080c3118c25088a11ea101c0fd01ba06fc12482df184a11ec236868303e207bc82781731de206720dfc2df03470c8c40e41839c3203f406e82df103a324c1418dc481bb03f4038c2df019501ae07e824b00e201ac16e881d06a204b468b406b80e203f4127806b01ba06fc174829d0346060c18283f5070d06fe07e807100d6092c6af824f181636cc11382c70632366c2d881a307de0c140df908b0635068e07e80711b6601ac06e855f0bea36d206ec24f04960b7c315881d06a20de404f82b119da345c76c85e51f9207c2035c0fd049e01c46058cc1008e36cc12580dd0346080c40e829d18de01ac07b838684070d9c0d1c0fd00e2092c16f881d01960d4206ec24f18163304023824b1abe009c6d98227063220743de82df0dde1ab40d180dd0609068e6058cc1008e0e1c19280dd8812345a038c0711c31023e7ec8d1080e303f4127824b044e08c4047881d05ba110430685f504060b1c06e804900d601c40c1846f1aa1060e2b481a280e318341f88055070101ae16385f501fa089c03583fb03e207bc0c181c300e2364c65f8c610ad23a1404a80f710660fcc06c86a30d5101c60c180fd044e009c3b186ef0d5a01c21fdc46d1a1601be3b186ef0d5a009c1fd806e80d7183411384451b1a01ac1f8818303e103766018bdd186630e494285691d0a1ba40d183f30d462f94025809517ea07bc0e180dc840711042fa80fd011e207416e8231049e092c14e820308ee0fbc70d44778c1a3852101c60d01fa089c101804908f20dcc23b847d1b1632fc6b380290a361aa4204447d8092009c3b186ef0d5a1022035c02700d61d8a23bc2271a3e32e423b8d0a88f7000c45544799ba233346c684778a361ba43b1420398062f946098c330a360dcc3748203186111be02a869088db314407b8cb8888b111465080f71999111608280ff1885110607e8231074910260f8818300e301c41fdc3ad08b90e9600189b4811f03f4047824b064735fc14a8c92811f023c1378323059a49b41d2432381fa092c047860d04620c8c0988366811f09bc936808e86cf09bc17440b98172386a047c26f17c603f4113824b049e08c404783fb059a0c8c1b380ff1a0604b41c343fb81fa08c42af4387800622e2047c26f18660e1c1668c390b5e023c5f18be48463093c12582270be20b8c16f8621103a032c41a8231009202e2118cc03052a2f7205cc5af017103f607e800180060002029c6690cd61d04029422f961208c41178c34804b012401243db87f60762196d18f0d050c166d9860d1b5d08ae5fa8c51020a352a0d8c20b0412147c81f40fd836207e407e822b0d0615741ed86410dee083c00682eb065a04e47aa86530d0e05a4270845308120c14214cd4d0c0e353a182c3bf21c60c12204d16b067d101e0018924865b0cb419f80030d3a277a19fc9e1067e2d3a1f8cd4b0c1a353a1edc0fd1a2102660018098836308ac07e83f103620ede0018b8d133d06c61db81b1026e0f6c202c00313c10fc617580fd87e203f414c8d1281fb1a0c1f881fd080a0fc4115800303fa1a0c15e81b101f9101615e82ec87eb31bc60581051b5d0fc6115830f861e0b1a1c7c037231d0c3e34181f9057a0fc2115c38f053a0b3418783f5026204b409483a50562147c893822b14b90e3e1fa8129025a04c4187838f04de0ab411586830d0e140420283ab00062682202d12d025204b407a90ab20663f6476383ad17ea345c6858d4900921c021c7c38f07e90ff600189f287eb0bac187c3f5053a0b341fe8131025a18b43fc809f1e0e0c3a1fecf2507eb0fd48c9868287eb0fd41fe86210c46178c2f384050fda399c00c800b018d101611682ed80060bb2200c00313650ff67ec83f087eb04b4170879887e3000c16b405b80b63bea1f4c575222e0fa411040918caa19d4263809087d3003c79f8a8c878f304c61b828317b9030e93080c31ed906c611683b703620f1c19643e787ce38dc2fa8e3887cf17ec3038e3a87b738543068e1887b3371470c827d1afd08ae68b8bf50456342a1e1c8f10d2e23b21dcc43b08110ede6d18c25045635fa1d5c3ab1c66181c71843ab8c1a184471b43a5874a38d42fa8e32874b18043068e3a845b08b470b43a198662f7407d8be4873f0e7c71683b518610e7e1d783b118690e7629e85431b210e5e170838f825a0bd21c3cc03186e09f4609422d845a368a191c3231c650d7e6bf8e1704723092116c22d1afd0cb61968e3306be3292130c783043a087c130868d0a3a42d21c1c21d043e003c899435186a236ca1bcc3191b650d9e6688cbf04fa33121b2c4130f8211521afc3e71c5d0d4663782951abd0b1e1638888866338cc6c6829519410cb68e583e907ca327a192cdaf181603fc66043239ba209f46c643199abe09f46cd41a9812a03dc0d442c1a176))) (q (q (ReplayFast.packedGroup 6 0x46e0fc855922de074c89b807f8bae083203ac01b05ea17a4000861b0c32187403a82a904b2044c043812700fe08e407a85f104de0c8c079c003033101d600d82f50bd2000430c861d065a01fc12a8bdf00ea046c87e80a50ed203ca03fc00106a201fc8c883798002175c17a435185ea000400d82598c32187412c432d85ea000400d86190c3a094c00d82f50002187430d813d00fe0c962eb9190864737c46668e311d7236ba18dc2b505cd0c66271805c85f307742f789471e460be218bc185070d0b5623280fd0d1d030e22e85d90ca6030c7b682d51f720e241d186410016396a187c00313ed0be677491fc85bf138c16f42f796862d1c5a7841716a9081608d8d3c81cb1e4c72d40e181c2039c072894f0bda15640fc8f550ca616d47678eaf040a0c147918169058a3fac17b82f906fd0c16299816310fa1f64439889507220c5a17ac3a505c3000c34e89b285bf103433c848f10450b56329882a828f051c17d42cd9e463592164ce3118660ecc7154185830a18543088df2858b18ec72d41859be2184c7184101966e061207dcc1304f6300a07cc10101f203ea14fc61d0c32094a13bc275194105e60bc926883bb0e2c1c6845a82030404621403189a601ba00dc0310002077400d90d483bb000401881fd00360774052818d1fb20b120eec29f000200c4164822709a616e40fe868d00de3e8440e81dd206615542458277218d0b2600d829f1fb242ac04c82ec84ef09dc3328c6a8037000400d803081f7331c07d8df0803707f411485d70036063214fc00100620b242ac829e859343c426982bb8b7207f446f429f800200c40fe85b9053e43c426982bb059a0b241738257026634f2166c00100620a7c17482c9806200040fe86bc8577153446f42878b7206ca13bd0c7057614ec2aa8c6b059209dc6cf8b5b198d09de1438276820332140808ca0859331bc29f8c4281f3041c07c8ccc857f2e845d7828716e50aee15d82be84770abc754422f845e08ec6cf42c58f2601ba15fcdf70bf637ca15dc6030c2638e211dc22f047500c6018808e85670aec7a1423b8476302a14ec5d71c9909861628c1d190a04146f842018576032a0cbc449045100c6000803103f2043e346809d105903fe1579090806300c407f8bdf0402043c047859b032e18ca087c08f0402112408742458bae08e66b1881c821f043c000422d878623ba100c08f040203fe07f808e819f3bcc11684e3019d034632080d0845b176c2db8ef281ff0004313822d01fe1af2116c6531de219d2114c82d0d19080606c8000836f155493940d981b22f7a064cd8f194609ec6e940619a4a3142018c0311fb20bb2018c03100c202647ec90aa80c300c40db82bf0192112400085d10baa3f6403088de819300042e885d70baa032460388de836f000401880990c4a24f47ec810f8d1a20b407fc83d0d36210a06cc5d7019502661148d9f217637ca037c5d908e5018640b869b1035017679186848063023c0008031102a1af2018c0010c4e08b2013c0611ae6307411c8df28003009c000402b85aa00c460e40278056009c50080ff048a090c02e8201059a2a3c1f982ef04de0b74146806f1b2238dc61b810f194a33440db80470386025407b86e90d460362037c0ff0056009c100805d05de0b7413782cd048609141138a010132181c1d58ca3186a333c6c7804701ee01ba04cc0ff0056009c100805d05de0b741668243048a0e1c04c865321ea07c4105c46d17e9026602e8098840300ac07f824507ce01747ec8098816f11141d0405d81fe00ac0138a0105be0b8c40e80b7059a1dcc89f909b14a6017205bc0ff05be009c40c80ff05be2074171802b004e28043468577044a003c89e826508e201760f780b680b715bc886805d00b5043e0f78d4e81ff00ac01383e901fe47040158261004d03fe015802710320e0a013c02b01fe009c163823d0aea0884002832c81ff00ac01382c70402082c07f810f07ce06fa105c2010056009c16382e1103a44d43168139022108060158027058e08f41758027061d043e013802b058e08f40878221000a0822087c2c70a3a082a07fc1fb0ade281c2698d570d0e0fdc7334027804e3862038c68d0cbe34ba013c10f005601c43df829d01fe009c02b81c11f6e468207fc12d01fe0b7417a40ff876e0b9c156820117e9009e14e802b00e21efc08782eb05d2089c11e826f01fe0acc3038d8f186a333c0138763008e1bbc35684091a990ace22e8ba7013103fe015857507560e1c61280ff03de3edc7a4822481ff32e407f8d4a853b0e5c015829d047a0b7c1ec881c853b01c401585751e920882118ca9d0caa0892038c10f00e208c214cd1c11b7d08c61f3855e840330ec6a64071821e18b40988071021e18b40988f490056087411086610d19043e0158245021e17c41758131025a0fc2087c10f04022072101c12d1a7908060df802b048a3d2488641bf85c20e92087c02b048a09bc721910c811b023408741a384de2ada0c1c12720d103f6276916701522a3206ec4c903e100ae0158000806300c46f8406b840234b2015cda300d600ac06e83ab027210a206ec0fd00560b8c1d240b99ba242fc650402b81ba02e403580fd03460eac1f3802b056643f2015c3e705d20a6413782cd044e0f9c04e8d11059215840c18e37194a33446c8839d0096) (ReplayFast.packedGroup 6 0x6dc3208fd903f616d410181631e7e3edc11b404d8036005402b805c804f006c0068001047a03fa006c01b002a0034011d0f700e1003600d80150002003411f8057004e008c5ef806b0ffd008e549805b0045009e0fd8027023e482c146893d00dd003600a8001009a003403a805901b101d600a804d0002003402c813f17bd01662eb920a801b006c00a805700b200348d0806b9f6e01760e08dbe801b006c0068191002a016408a8001009a096c8d7856f0a9a16848e0865f00fa16d42f7868f1da6491407c405b851a11c202cc015000201345ef8a930036482c02b85d91e7e0a346dd82ba809b013400d801500ae07ec000805900b608a48e08dba80b707042f48fb701dd0166000801b009a07ec0cb8001009a175c00a801b038217a47db91371c99013600d801500ae0a64006801b0482000400a90b1030a0352018c39f059100360068f3b003607ec15e400d803600c4026800d000101360188205002900c67aa8015009a46bc018801b00020c9c7ec837d0b6a0fb402c81e4809b006c00a8057048208c401881f11a7900c600081b7002a006c0fd8031235e096c10d90191e7e2a4c5ef8119034a3d547ec83270b6a3bfc182807e8063006c00a80011fb216d42ba90b101c217ba015c00313ad009e089823f17bd005600d8015004e090c3df8070804f006c00a8027222215d40384027803607ec000802b021a000401585d7002a006c11f802705de0362015cd11003600540288027000200ac8888f09221a14ac026402b802a006c0008027001b3f640288247046219bc11f81fb0b6a15d41448f23203200340454015800200542eb80270196005400d81fb00021af4046802708f5005601380010062081c0008031002a009c00d81fb00b616d42ba85ef045a0644035802b08ba100c03a8fe080b7000400a8027003607ec269805b045900c600a8027003607ec000805d05d208b40c880b7041600c422c845d075207ec2ba807581ca119432c80dd0941017600a8027011a08b200ac027000200542eb80cb00ba000400a85d7003607ec69885d1004e01d4313861d0c52344c05b88eb09a60d7c5578091119e2334208860911a101d602e8001002a006c03a82210aea033a03ac5d7000a003c14e818d17bd017600080150bae009c0658001003600540fd86bd002a166c000801b03f601740ee86330aea037a02ec0150b3600042eb801b03f634c42f880270c36023c2bc808d044e0f141b287f103a5005600d800100ba07ec7aa80711a5e16d42ba85ef064e08840db83ed002a05a202ec027000201d402e82b505d10176061805d004e00ac18b40c380ea0174013800101f63db203ac01b03f6000402e80c303ba3f642da85750bde0be418c807481870174013801b03f60004061820105d1030e013801b03f600040468fd90b6a15d42f780c301a20bbc5ef85590f5605a202ec027003607ec000856f0b3e3f642da85ef08ba0b7c0ee805c840707ec2ba901310d508062ec85d31eda49841c48c7c821b134c1144091836e3a22026c1fb036e01347bf8090819f134c100408f8c66134c2ea85d109ae0c644a3848f098e47541b2405b805601bc0674027804e023c000861d0036016c09881dd03f608a2047c001011e016c18d802681f734c489d40278002006c0fd80270b0608a40138001011e016c00d85751ce60882013c08f003601c4000808f00b61fcc00d85b50aea17bc8888221002a03ec01382ed0b6a15d40fd804c81f716d407d407580ea103207dc57503f642e407d8e8081bf1744026405b80b6023c038801a80b7023c00d80010aea016c30e861b01bd016e047810d0002006c17382af0aea088400a85b5222e197c3df81fb0bb2396c34784651dd6016c03f835f05d9043600d808f00020fa45ef85591d9e15d41108005232d03ee2218ec303ba0c62047c08f0406023c17182dd103a006c11e8001021a2cec2dc878904d23cfc10a409981f62f72047c099011e160c100c01b03f608a400041d39bc6386c64990eb1b8906660e781ec823700a41ca40998002023c00d85e90c3618642ba85b50b0607ec2ea85d718921c44026916f103a0bbc2328099208e44ec144825b1a0e0cac04184cc8133414c11f813c811f023c04c8d1081f3058466c40d5861e1a6c1fe4099813a00040db85b5003615d42f78f550ca607ec0268f23202634c41208a091e6622644a6878e80ff3dfc79182c480eb123c24d8672809b3c8c337401b80360bd42f4804d00fe000403a907701360014824407f8036000417a86190c3a01fc04c80750bd2186c2f880f91196296c52b8427199a38c46c68daf01aa150c34d82c081f301fc00d8001053e0bd203fc001009a01d4100404d80ea006c17a85e90002187403f819917be0134000801b05ea18740cc86190132186c07c82530235066600082f500fe00dc192411b80ea232a03fc00100360bd430e8619045e186c130807506a2232a03ac01b05ea000430e8075023601fc3f982a9024e091203fc2f50002006c30e807f17be0de440e818d0fe20afc05484ed03fa186c3f685d50cf245bc1a68f5080ff046c03a82f50002156401b807e827f0454122411b80360bd4000811b015e187430c822f00ea186c3f685e90b86205452d8a571892295208dc00100360bd430e80750c361fb42f4813d027e046c5ef85d7227d)) (q (ReplayFast.packedGroup 6 0x1aaa114c09d22dd05a604e8168816f027405b421f813a1c4210ec09d20f1086e04e8c48842b027474f4213813a3f8a105c09d24d5082604e9012840f02747914205813a3e82101c09d1d05080604e8e5a83f7027429c4021813a00820d2c34311ad067e2468499033d05060a08330828f38c414b8cac82830694149829718c5029e1398bfc809f175c05384930cfe013c0a38ce70282017467f404f814e127c0c8868f0d1a0da477b86bf0686207402781c91dfe1f9c12b82e683d742e40efc79f05d9029e3c780a71516196c0ef816083cb000c4c741df831e0c420eece6114a6439a0e9c1ef038333846a283151a1106ee670875d1a1106de08390ea82ef10f40db830d02ed06de36c8c44836b3c4c799816083570ab411e9126834f35bc1488c7e834b365c1488cae832f0c346a241858766022a0c0ccfb1c1a0c34714417b974613b20bbd0a31bc105b62a28d5882d7000c3e941638c520b1a0aec1fd03f2466c5e6413fa122082401e81de82270a446b5410d86da3c342b9410182da40aa07fc00313bd03ee00189da81f33edc79f894b1892178c36640ef80062732075c30b1a11033e3f884ec80c3349485480608147028c0d389050302244a051c0a3019e2d1c2178b4e81cb164491540e39f821a32070c52105fd037e10f821d0a52004417f40dd8006268a06cc779152206740088c0881af0f2440e40d58996034e15e88228127470c23a80e2803b05cc0f18f4b0126451400e406b882e01aa068c10105ed033e07a83b8819704641594075859601d2061c00b1ec502de075815c8157002c3e7409382ee142a00ec4d5003902462338360811f2504180408b84661bca03fc3eb0e5901d610987a480e3445410e817b1f61018e33d85d50ba235d202ec49f077a1a3a02bc9bb1372042c4de401f800626fa00cc0031329005673e83608017000c005801922e2111c20a8fd90bba13fc7ce8fa3141e005448e891b1242247c1c88ff3094e13dc02e4015801613fc7d18f9d003221247ec85dd22e2111c50780571eaa0db400a8063003e27944e389d30d26236200fccb7003d018e4e28cb715c5005600584ff1f463e7400c88491fb217748b88447002a283c02b8f5506da194c2618a6506d23b3c340863d0f2226c202bc98f122e01344c88bf100ad017603587450b8639dc7968680803f018c4e14019802a26d434c89b6802b002c27f8f9d1f4625a450584511f9e314c8b884910d1a1a3c2ee836d00320dac2eb86810c7a007c00a8091136247fc48d8751123d007e4c78999009a26443a88056803325a400584ff1f46282c7e784910d1e123434685e30156179c293861706d20d141a086f919aa001c00c80a11a821a0425788e0802b2b8c3c8891c801711ec1ac805d00e2185c00a881d001606ec27f81b5136e130c3298f551fb23cc453281eb06fe05647d583bd09aa2a740e6864102d2115c946807f07960efc1758b5f01ee2df2005c6dd0186033c05b801f0016276406b89cd0dce3ad200acfe71f6e005445d88af019e22b444d8a0f06de05b4475815902aa12ac7ee8384802b3f9c40e80750126032c7db8fe709fe005426186531eaa3f645078f3122e21e84532836d0bba074420a8159070a1c6c38e871f0e421c3c3a18e771f021dfc0478403087e128404584650f6a05a431e87dd0a6e1fa2047c08f091212042428ab3123e40ac4f2401593ee2734493843505b20dbc1c2805b0e361c7c4ec870f0e2a1d0c7c091bf002a27aa065c9e1138a278c48e82d906de283c0b6838515c61c7c0aa84ab0ea5024e7db89a680eb26dc005c4ff0bae1a047ec9171057a188c00c800b03f207f406382c2803f25a400f87e101250176455807506d60174068408f9352395448c405d89fe175c340808f0dba25a402e898b13520dd44d3405d8cbe26bc4c589a900ba26aa047c6dd12d23edc86e89af1f6e3f9c4d3864f135226ac48c82f102da2ec412e40758c2e01c623d826f06d613fc76681bb01a601c44d680cb0176023c0ac82e901762db4137836b082a3cfc27f91e900ea321c1a283410b3213b464080d505a619ec59d905b0a4a3aec64785390ab20c2c62e40d5861e27a41ff8fd8811f13fc766826f019626644cb808f0986194c7ec85c514ca0ba47678c8c81a701c4068c699136901d68f48074819f25a400f8797204e22ea061c969003e27ac3f29026816f25a400f87cd204e2662038c969135a09bc1ac836b09fe3cfc76681bb082a11ec4c582cf23d205ac0384093a04e278a035c39109ee01aa048c927139a27ac4ec86930125023e16882cf1171022e49288b91592272c02d89d680e30e14361807080ff195c54e817707960efc73d885116e101f60a68fb913dd01d606b8e750d7601c605d921c80c712d4031406b874e1cea031c4f702aa0e445558fc680bb06ac772405b82da0dbc6d240598afe26e202bc00313250136001898c804f000c45840238a3e2ad200dcbf31a56313a00ac16d06de0bc472b831f067612042428ec100c60fe455980d3106d00365ed8e5918210006000801b002a0034011811d04860b942eb82ea80470004011800d003607ec35e4023803600540118027002a000400690f10036013402b91c10cbe1a3c858805500b22074174811700c1016616e82b5045608b202bc01b009a086c00680150002281c02b866f0462) (ReplayFast.packedGroup 6 0x411c24a84e1091a421c1e7812b1f120a74343439fa35a1a221b2c461172a2e741b28b8082b3000c0ac427784ee0afa0bbc177087a0e7c13a8dec873f05dc64e439d94b209d41458dce870300dc165428594b209cc63b427998f60e04651427796da0a145b541a79ba209dc6f8406780ce069c13f827918d10e5e5d5827f16d1029e1888285014e2ffa1cace190506324a073c0e70a5a0f8a1c8cd231a9609e468643899a1e315c1488d4c80bf126424a846700bd044e657827f1bbd0326064811304fe0e221c6c55505dd0e2e5e38b7905222e921c4c27918c90e162aa80c28313002c0c4416382c62f7a0afc15f070a0a2c13f8db6870b320c1398c72870309cc6454113822631ea070d0a51a52002407042a5831a001c152421d8cf20a1a0bccf4b02f20872009c507002506de30281b682ff078c0bf423783fa08da135c26b0541032e01e80ca83ff07fc31b81fa816f05ac05b42d58cb20b52188ce0517fd017e02f802084c30c4433d8439070609841c0438396e236a45e043818cfa033a130c67b059a001c1c0834b04c10e061888438846f15a411b43758ca606d21b8cd4b18aa0a446864329a3e20e3c0ce43158266049c42c430fa1ce3e6c55f42ad84620a260b582bc84b339fc7ec42318016000c00f89950d3a265a100c19503e107ae25e8160838b0814346414995c623ac219841d16a500ae3ef802a81d7002c0f781ba817f000c00f8988812f30045f48315185d01be67a8c4519f202fc658404f9a8a03ac69b402b855a185c33d800b04b222440b5806f040a080402781b51046339c24684c705f6052400b922d038a0d241b4802b067d013e33d88910402013c0b5800b04b20ab4102806f0c2e025c0f5828910e222f42d082310bde20a492183cd04a107ae69781ea840305ac0058259055a0814347806f0cf6224404b8fb7061e080417690b90f3e0c9c2ba823084030ab4102868f00de0ca410088bd0aea094a194c52908ca18ec05883270652094c12885a1079a20a2187c00b17160c3a015c00b07fa10ac015410195463e0c080436f8d3a27821b2c46b15c50d2670590dd06bd05261a4814905f50d7e6c18cf7062a3892187c1b503810c1600f8990856310c421280fa84cf025c173868c81f301a42a282b10a3e0b6407c42138a9e18dc0b585690387023c0fd40f980d215140dd83470609035600581ec810b37247138283193101f60a68266803f02141af869d003e0dbc2d983a4803f007c042865f0d1a0d7c34e869b000605ac03e8927061e32dc2f380f913e101f61af869d003e0dc400180d5080e32dc03e894481ab007c19c8255000605ac3ef82bd0d3e0e0c65b89b0810b070c00f833906fe0d7c04280031eaa0d9200fc01f1e7e03520a2d2270669007e06a8145010a0dd4005801f02d61a745648f550682084a1bac0850006002c00f83658d36270206ac365028a0dd434e800302d603544e5437586ca000c34d89cc86cb000c00589c8828b002c0a283450d3a051400189cb028a070c0b5894b0bba17a41b2822d159e2b440858acc86cb1a6c0778145810a05141b2869b00063cfc50789c086cb02140058f3f003d05160a281c30006002c0f6892313da05840b7c15519c10516042800302d61a6c34e8f3f159227047ec924b045a177402b4085828a000c0058365010a27d41ba8617139102161b2814502de0c740e180030d36185c4e68f6f0dc23e1404291d286cb3d540a2831d03861a520a2c37904aa05141af869d06c905161af825506f2070c1c183810d3a11a40aa8f5506820d0c0b5800b03da05841d2806302890e0e001891887030de4507800313610de61af836f8d360db600189b686d70d7c34d800313ee0da634e835e86cb05ac7aa834104260e92035c5dd00d50d867ec85eb0bda081c411435f801610021a8d1f505be19ba1a6c5bd04650d1600189c884df07843bd426b84de09aa027c04f103904fe137813e819f09bc06740138026207219dc26f1f4906c613781b0846308c440e41bf837e2072143c26f050d0cc61378efe865b09bc6e6432b84de3b62037c06f10390636137818c864709bc76f431f84de32a218dc26f16750c661378774862f09bc7b3431184de3aca0d9c26f0365031613780c4861709bc550430584de44aa180c26f23f50be6137920a85ef09bc76442ef84de3b3a174c26f1d950b9e137858685cb09bc60642df84de3aa216ec26f1d7d0b661378eb083c309bc0f042d384de45d2168c26f0fe10b3613784ae815702ac40e42cb84de4642164c26f23450b1e1378f02858b09bc89a42c384de4482160c26f227d0aee1379030856f09bc82742b584de3dda159c26f1529097e12f881c855f09bc74c420184022072156c5d310390aae1378e48854f0abc40e429f8556207214ec2b710390a6e153881c85330ab440e428d85362072131c26310390836137820c84d309bc172426584de0b9a130c26f04c9033613780cc84bb09bc13442598bb2207212ac26f06d5027604e881c848f000c4f74245975609141398271174109165d78279173d090e4e482f1137d0906120828b04e62f5a120cbd904fe303a11fc1c1152206ea11cc003115108de2de81fa813b027483e40f9813a03e20bfc09d02fd08ce04e903c80c702740314231813a0b12117c09d059901be04e806e845b0274358422b813a)))) (q (q (ReplayFast.packedGroup 6 0x1b1430f868d0cb2081432585bf129614d40e781ba81e719f40b580f31a72178c0e5868d06e64552079c54f02d608a4015867d0d8a22f400581fb040a082c0e980f3033206ea079c68d0c3e382c0158465016601740798211030639ea0e9c02b08ca02cc79041c5801607c40dd41bd892e01da0d5cd710a4633aa0cdc00b03a502ce72580b2830f39ec0cd83c1030d02ce05988588353339c60d826c8303132425d816082a321440f9414f801607c40e0412b8016000c00f8999023f1a6c00c411b830202941478d7a814b029462240f9801607b40e040e9800627c2072c00b03de34fa070c31f00d1033e35f82fd19cd032e33e8f550c2e02ee8ce80fc814b32741868c90804b1bfc0528295004902966318caf04fa31e204dc0a5013607ca059c0a91d1d0216001899e80ef0d2c067406d89960392024cf89042e04b428b40479a7249bc3434045893e124419d832b033900de1ce8284805f00dc02240299d8a0712012cd690506318a006c34104a90016470808508720014012800d251200a46398281192500a614182971b89009600280250872238401483b3005e012414183931b321cbc11e86af060234a4674851d152e330c07b804703520544036404998da08f469490a50a3a1c92017c00517da009621c88e1004a0a0c14b8dc700ee3712012c43911c23254639807705020e52002c43911c2372c64d81f704fe38649448077001a388c1d98541000a38a48fa82b7044e08f467d8dab009207d437a80b30e52053c08d400584fe386403b8e230a8218f401283011a52429467d81810a3a001401780e10e4e0c7475e8219044236aa012c3b3044e08f46d58565004a162431f811b17d61c9a012c3b30eda1dbc39486ad14f202ec01240c18e563e240968e90815b093c33a407f80fe062204ed0870ce901fe0b584c30ca619d43398fd9117a16d4117405f84ee0afc1458291173d0156270805f00aa01fc944839e80ff015401e807f025a0274005888103e1027602a807f025a0a6401e8bb7013a0a047438baa813b017c5e0407f813a015414c805f00fe0b8c1518d42813b015401684e7092a1384246809d0a2601fc85e80d1172d027602a813100ff015414c803d00be3a1c6a1405589c20154005805f0d0d015624c848d092a125c01684611d5a017c02a84e715c601ec03f845d0182114c209802d08c23ab403d84e108a607e4232917d041101fe2308ae300f6125c311868c80f703a45ba8b7907ca2dda02fc05509ce1254153805f00fe187443b86290816000403d809d05c643445d5827f16e102762308ae311d6052405d8b7680f701fc3138497092a18742ac81f908ca06ac03d407f80aa11840fc8497091a472443886751ed101ee2bd821e80ab015403f805f8ab2125c133405580fe017c02a82a70ab200b427384950262032c31482e7223d015602a805f00fe15640d582a709d2125c24c8885055e0cd443c807b1f124a541bf8573172501ee03f81b9013a01ea02fc07f054e017c270848d0a220d8c000405f80be01fc1538629013f04e41b3405f89c2015403f82a7091a14540008781072d01565c7807f054e1564173807f054e0154003803d031a027403f82a70ab211840168ead08ca125c2468bab00be192c16f867480bf06f413f8b7501f22d9a02ac07f03720a9c2ac81f909d2125424b820d049608f42bd846306a6015402f812d1f11027604e807e80bf13a4273805e813b0a9c15b82b9110901fe2308467240a01fa02fc0ad00bd01fe437809f013a11840168ead08ca119c24b8499053e01fc943883f05fe2eac19b8283047a2dd45b382dd01f311ac5bd409f813a11840168ead08ca119c24b849910fe17e454882ff10de051411e91f4813b2f0443f809d251209241c7887a813b027404f829f10dd027e93a8461005a3ab416f8bbb16e22d845c18bbf07d60ecc0aa896e813b07e4274803d0532027442880f9178201fc1aa8a01013e0ba402f409d90a202745d58299007a11840168ead023e0b342fc411f853201fc1408bb681f3427414c409d853200f40fc8a01013e1df4169851f05ca017a03fc00b251203e403dd27510e901de953829e805b225c09582d9005a00dc03b82cb070501de0fc812b005a00dc24a848d210e0f3c04e82a100ee2eac015888f001621fc1d684e909ce11942338497093201fc1b2820f0a3a0c4c03d8021015a047c55e835705fe2a5c0a2411f80560a7203bc4e909ce119c03b811f015a00821b2c089010e0c4e0f8829c813b00b4843846508c2125c246888d062500b6016848d092a0f5416c812b074d00b604e802b06ca0b6409583ad003600b204ec48d092a0f542a981f908ca1184270809d062721fc189436586ca0e841b18bb687430d94246849507aa154c0fc846508c213841d0809d8c96163c04e43a190fe0d94189cbb717860c4c5c14365891a12541ea887f05b204ac1d3802b075501fe015846508ce3b9c1b283a1074616c403f43ab80160eb424c8e7b03e203d4016cb7117822eb45dd800300590e9e1c181f9092e21c434643a396ce2dec1868b6e87432e245e9830d17690d965e78b87061a2eca16cc495091a0b641ea82df053e0a9c43742d989c206e41249289071e1a2214ecb6917322e541f583648257411c01e8495091a04ac1ea92550aa6167c16c829d08c21194325887a8257) (q (ReplayFast.packedGroup 6 0x2c0f6828d0112004c12d800b00e21d9c17640718f060d0c0384089802a3d541a18fd90b7a09b400b82fb035101ee3148ab880e7000c3ed406d8172044c14b828118f1016602c8ac880cb441c3464053802a019200ec36b003a19bc3298671098e013c02981b5019d014e020836a809f148429485a48083005400591490082007400a910b037501067db801d0cae005402081b501f1010631b8f550682438c05f86410c8a19f44a08255053e0c845cd866b0ad607fc0478840806b00540b086470d3d00761a8829e802b010400e8015228e00d402781730996191c04480530cae2a7404881450c2e0d9c039806d00f639ea048c6370a6225040c380d8803b00d48a3801d03c60c3a044c015228e19ec3238035009e05cc265800b00a6195c54e847f01b205141bb861703ba01b41a3826901362d7419d87e680db380488640538cf643748738617068e09a406281f2806b00d48a3816b00820af43ca4035806a0a248a34035802a0bac00a800b099600d45ae914723e219ec0208fd71f66191433e816b1fb23d541b08733117a01140e781511cd1011632981750e6501061569146806b451c00a838f055a00d417580a2806b05cc8a38015099600d492680530e6500961b780fe8043139434040158996005401081cd1e6619bc7e2865102ce0674127824d19ce0bf41a382ff002e185c02287e68043005491f80250082020c03d82ad005602040448ff700da132c0b5867d040e191432086170122052c01081af07c2098c2e080a304560272051c1590611024626582fd1dce345432b83dd012101ee12a81a30cf606947aa4041802a010203bc1a50d1d009600a8025008305fc77c40258996194c0564015a28e0054265816b0016191c33e867b1c0236f4070807b02860594020803502a6028c7f88077004a0d84229407780f6191c26581431c020594020803501463fc40a9816b00160d84068402589d2005407284d10a0e496c03b802481cb132c0728fb3039e3d52051c06d0cae19a4112825680f7005433e864701c219ec036816b040e18f40a6800b0cee054c6b0859b049e01ec22980d1177a096203dc3dd09da067c03d813908b901ee24a840d00f6048407f8ae301463e3a0bfc17305590056329928d099619c419e90df1b7a005472084d10559005626586710cf601b40b582070cfa4a3419e90df002a020404e924d02ca07cc0a181a0802b4a342658671067a437c700806d02d6081c33e90f50b2e05fc0c781810c2e0ab40c1804110fe05940d680148307132c338867b0cfa43d40ba81f2830319ec130825503e60f5c81a417f89963ecc156417d8566103a08fc6430c9207ea08dc2791af2322208cc11902360a2c13f8d1a82374a7c69641199a6a313205dc261023602ec21c40198016007c00c410d855a07ac0cd40e9808207ca073c2b113b62784213906f116502867a0834114a20bfc82c80a101cd031e69b819719c102ee1a3826a816f306c1968dbc816339c41be817d0405013e26581730651006e230921880270db401580130d0213bc34f861701760534005835900363edc00180e90d3618fc25482430e1500ee0ca804e8037002c00f811e8027004c005801b1a2219f405d88511c96185c92d84ed0076031c5018cd51295006e05d801310a219f472588bd007601a42a7801b0162169c063816b089e1ecc0e581608163214433e8e4b02d600ec10a8fb700d2390405881cb02fe04bc08c83da8163380487c8160803702ec00988510cfa392c01d8fb7117a01a472f8f01018e1ecc0438c672069004e33e854f0c2e02ec01580b109d213ac0a1810d10b202cc92d88bd02ea3edc24f849b151a1a440e781d70826004c72f8f01144a319c6dc90348027185c0158859151a02ec31880130b4e1e0c22783cb00361ebc11c40138016167422a8013016d043605884e90a9e02ec0b588bd021a060410281fb0d1a1a3c3218621039e07540b082111cbd0606058828d005613ac0058ec51a21043645e828d09d6153c30b802b02d6002c6e1925b0c86306c0fd805d1d8a397c7808a250a0e07ba058c67d0176185c2a7816b0306066408680b117721a3c3488e7f040902c645e867d108218840588e5f1e02093c0c04199917a0a3433e854f005605ac00581991cbe3c04283824f030202c43468205164e1162058c54f02d602c42f583ff130213b2058ce690162118432541818302070c33b83d08387127424d84950752117c34641998a9e05ac45e828d0056002c8378621069e18ac34680290b4e124424f849b040a19dc1e88b2707c2080488281d8830700ac42c867d0a9e060c29a921909d9060e30b919c82eb1a3411b919d05a903ce8bb868e817702ec673816b0016185c001801f1a2203cc4cc89f513c63edc17e85210a5a18e4105868d13d6187c20c835e81e7002c34d840081d3000c074869b13d902ee30b80bb051a153c015816b01e6437433e88bd030618841a7906f04521a3401488410b4e0714248849f0cb208141f0814b02ea06743258aa90041060e05d854f0b46397c283824f01d607140b98e7a81e7197c2a780bb0cfa1a347db88bd0c42168c109850701d502ee2a7802b02d602ec31b867d0d8a0bf445e81c3238102ee0058d11005619f4362854f02d608a40798859030618c42f189810175060e01580f310b2153c0b582290cfa) (ReplayFast.packedGroup 6 0x1c1ad80008027001c15b801317be017c10e40138cf20adc18c800705520912008c0071a99003e003838b05260a5c5b5400d800e0002005c007189500263418007800600241bc8f55141e001c01a8fb70ca600540078013001600340e8802506d227bc2038ac907fa004425284f1020200b45f38070801b005400582e1002627bc0b784068013004c1184007801e00ac164867b059600248238017000e05dc8bb800d0d1d004e007816b003200ac2ac8013045100660b5837924963f642ee8003003e006c00c8305045a013408581e48037000c1bc8fd90bba492c00a801702d6002c7db822d141e0af40698681094613bc00d89e713aa03fc4f6892302aa024a00dc057003627944e889db1b42247a00dc01b15c624744e7841f0201006e3ed810b13a6040448d4017801e0a7c12a800f053e005c16f80bd003619ec337812a8037003c14f80070016023c00a812a802f003c14f816b06ce1af4007829f05be001c0ad8004802705ac00680628023002c20383fd048e0cfc00181551b12275a007c011002e003c020803b0056004c83786170d3e058402e80210036197c00e868e8037010404d40138076010400883750026003c015800700162164428869f02c2380400d817105da01143cf40118076185c0208ce700220074347865f20f5007601d801720de003c020801c802300ec020801101f200540098ce7002e003c015800700162164048868f23a60c9c0ef40118082339c00b800f0076002c01485210a5a3edc03e8d2f05f6004400480330cde208c82884c7012e013c8378a03251606ac1af8051010a000c039899c80a308d403a8d5c8067005c00780410076004c029879f20de0072014cfb705f9005e020801706ea0de200bc03b0082053c00a800f0336014c0098ce71f6e00cc01580df0f3e01a4003816b0016185c34f868105fa0bec27185210a5a004400b80090052082c866862301da0d7c0a4800300de254418180e713bd00ce0078041007600ac003805119ce066c7db861705f60c1c01940518076003c020802b000e1a7c6de8e4100670bac42c400f808200ec00780131f8a0054015800702d63d5432981b519ce053c07c86bf0a0e3edc42c924304a20c545a68178801f010401d866f001e096c1a7836a801f0104337803b0056001c005800f062a0192007c0410cde002c6888041007600ac003816b069e18bc42c82530c6a00cc4238051016219bc66d8003001d01960f881ef03260654040807919ce344401d802b000e05ac1a7862f10b2094c31a8899108e080a020c04106f1014e00582ec808b0194248865f04450106022803b1fb2194c00a86170cfa014c03b90dd042601047db8507021901de01d8015005643940e281bb0a0e04e402083490c1a06fa022c015007600ac003816b001621647aa86170c82191415e805302d201148728309038a183c1fe833f03760354097837d0692000c038c419135d011686e8fb7046100ee12a803b000e1f9c038867d008a214418c4045808a01c401d867b1f12024403b4071861601c404440918922127c88d8ff480e3072435f80f319cd011601d804500e1022601d8071800e235a022c045056a19fc33d804519ce03e40a7830b014204541794045800e1f9c01dc0070076238412a80890076002c03881f1008901c605e8070811f07b46a1408984aa01c417b80bd06cd01c6005912f007601160038d42807705ac35e867b06d619bc1988fd88043078c010801d03b5006e003908f01d20592007c01f1331001e022801500e20a841468089000e094c3cf80dd00e20a84003828d0112094c005879f0d360212003c01b0a3a0244290808900e2185c04790fd02d60644546800f000e097c6de8225220e02c432f809d0665006e04480710c2e023c87e85bd02d601f48ce8a8d001e001c05485351b7a006c88380b1013a39c200dc01b00e20a84051803b00e2185c0478a8d233a02a429a8dbd0b7a01f40448fb7013a02fa051c07101120a84146879e803701c430b808f151a011400a82a100560a3433e801b01650276022807105420a3412d825301060c9c0754091811e16f4038802b02d6047c34f408f808a005403882a10026011400a807100560a3400580a2811301c402280150542004a022c0710c2e023c7db82a1012202247ec867d0c8a032c2468044812301c430b919d011e3edc150802b05360a340058013007619f4048809d014718bc688409da1fa03f40c58bad17822efc5d48b7f0c162dc2048c6910d1e2a3424b80b2811f01c40488c1b02c2185c92d850100e2185c04740918122002c03881ed0c2e0a8407c823f0cfa1ee400b808e8123002c03881ed054206ea047c157151a4722038c25500e2095433e8343037a1a3a03ec16b046501c60388347018e01f404782a080e301f41508071011f0aac05b825c80e301f4150800b011e02bc15281b103c203540f780710175023e03e834721a6029203ec07d068e339c1a186910c2e1a3c24880f11b7a0aea03ec34302d60d34348407186860b8c348868f1fea0aec24d865d02720f7c742403b8c2e01c403e808f1dde00ea03ec07d011f0244673407d80561a7c0b040718136023c038807d0381026e1bf857309ba3bbc6ce408f82e6023c0f181c701c5023e044828d011e024617d82fd002e4652047c01304b61bf400191de80e3))) (q (q (ReplayFast.packedGroup 6 0x44020802d004600d402280f708f6010c00a403b807601060008033008100ee016827b0075010e09c80ae806b000400a90f1005a00cc0088367024202ba019c001004200cc00a4011804200540008011006718a43138006802300040108015006a00440288006802300040088023004202440308097076601340794011800200cc01180150022011c125826900c2005401080230066000400880470096092c134804300a7131c1dd800c8087010c006404b84961564046404780420054003836701ea0494047804b030a015a008c0230066008400a80f708f6011c02e80070272004402980f70116032a008c01508f60084008800680bb008c07b847b00020174030c0150ab2092c026808c80bb000400a80518496013e0069171058d011e000855921d20052008c1390021010e12585a91aae11342608ee08067005411e8a0104d200cc02181390171010e00a8021058a001a019c015047a008413282c50c52001a011c0330086026406f8021002a008c11d80068067010c04c80df00420054134824b0065010e000807101020a1a020c015001a46940614033800e18a41b3402382720142010c001254e155c010926f008e010401983a5009e010c1cc8fb901e6008c1b6857f0191013e027808100c6403a013c0270145013e0108034808f155c00a802121d101062ab839b00420204031803586ce0052010c0150042013c8ea4033a276118401f80810645008603d800c802b00540008021007e44ec8c180cc804300840064003856203fc20d800313cd00860108001063600d40198015025e006201ac007004200041dd84c1098646f2010c001002a008401e832480430054006803308a2000402780f3055203b403480b100420ec4138807680673e2400a402181120ec4020401b8582008200ac001003602740198eaf006603cc00d801501ba017405a83b3006900ce019804d008d00560198047002a0136226800c802b00cc00d8047002a048c0704015803600cc312809d0ab20054011926e802b005405080330c4a006c04e8559008e0bbc93785b700fe03940f6809d05923f2201ac06104ea00d2019c04d0662006c06c806b010a03cc07680a7044e00cc1d880b5812209d404440a7803602fc04e408d86361692042c04700c6020627f800c80d7006c953809c809b006c04e92a7000d006e00d85b9001a0e14937401b809a011c00d8065827a0b0431940639f3a0032027c6dd001901362a685b9008e0be409e862524dd011e000847b011a011c17c809c808f156423d8063009a003495384ff01860c5c03f8046809b0134027862501ba003422580f31d5e01741d981030121018e23d82f901190136167804c8023014400883b301010176026808500d5013e02e806300ca041402740638212040c031405d809a0174083806080130bd4001800905ad028609d80b508f502161d98084800f0f4c00380f280570e940798129023a04dc0998507049e035401580d30afe0b44068836d081a123c1b04079876603ca02fc09d00be0a1a03ac07f0d320db2039c387085e101202cc87700b101a606d80a700ea09c401a405b84820ecc01b40598fbe13fc1434033848201840268035036e01e200bc0e30145005600a801705e9009605091ce802f005c19c8fb70006005403f80e709fe480405d835b00d201cc1788058802b005c0798fb7002a235401280ab1fce000c1ae82cf00661f5c02d87b08067062435e8032802b005400bc0f30006039c077837b01f203a42978691002e035c2ee85e909e618f44f389ed0ea203fa074c0e901dd03e634d80e681df000c4d440e99ef60bd2073c00301ce26dc03f8fd7002a0d12073c509000603cc07480e701de0dec17a869113c617742f482da81cf002407340f3800626aa078c4c1089a0eea076c065009a0ec4042400980fe05ac00480eb86c60032004c7df057a0022074c5090029009e09c8026803b10c421b801c81cf1a741d240e588a6048c2094031893206ca003c0070061038e003816281c3001c08c40df800e0f1a033c00700cd0376003811a81b7001c18840a7800e029a02fc00700bd01b6003806c81b3001c0d34037800e00da023c007008d032600380c881ab001c1c440d3800e0dc2067c00702bd026600380988197001c69040c7800e051a062c007028102fe003813e817b001c0ae40bb800e140a046c007011902e60038110816f001c32d40b3800e143a058c0070f5102be0038d24815b001c90940a5800e33ba051c007218502860039032813b001c5ef409b800e357a04bc0071945024e00386848123001c64f408f800e332a044c0071b9d02160038dee8103001c6a4407d800e1a1a03cc007187101de0038d8a80eb001c6014073800e381a038c00716c501be0038e3080d7001c6f94069800e385a032c0071be1018e0038ca080c3001c5ee405d800e30ca02bc0071981014e0038d1680a3001c5fa404f800e3212026c0071839012e0038cce808b001c65f4041800e374201dc0071b8900d60038c128067001c6f1402d800e324a015c1ed004d00a60038390804f001c030401980320cba012c9690dba06240138003000e170c4598797116a086c087806b11d500861688ffc803f012c06d4001800e0624000401d8006273a00dc00708a2000200cc00709fe030c7c9838d0d0d005e003826e802b) (ReplayFast.packedGroup 5 0xebc1da8c14801b0004001800704e60f4c07982a91bba376c1d88c18800f0f4c0798007001a0044610400d875e0ed460f400787a6001c079400b808e000c005803b00bd002e00480f1000603cc004800f0002003422880651d5e002c06e400d801e011c00190d5001a0372007c009008e000c002803b026a14442468287019d003600080f31d5e435402d400b80860ebc01b40079bfe308c1d88dfc800b00640044003800e007c7c48007001607e4001800d000a1af40364005801a001c00f82690016092c3148004801b001c01d800d0c5201f2006c0070016007c001800d254e09a4125801d04920004020803301e60a5c011400d8006001c00f826900160924614824b21e24a9c010400b800e007c001803b0016003c03e862900b2006c006400f800e007c7c4400b9f12005a003c367000e003c001800b006a01b2005c007001e04c409c800a800f009c16582df000e00bc04f80071eb60022003c0270ab24a9c0dc82df208e0bbc0078007000603cc021845308ae04e41974027801e000c01d80090092028c1b381390031008623d8041006603cc07b8a72803b031c71f400f8076011c00780148037063405482d100760084143400f85a2063405486f90b7243c4132836703fa04dc0998249010e020c289802b006205e2003c03b06ce0074013801b026e000401485bd03660154003800e80530d9c00d8125003a0b4401d8413092a011200dc367003a009c1328003007600a4090811d21e2006c00080c51d5e092c01982971ab100a6168840d081e17ac24a81b2804f0b4408b813102f9007600e803b004e015401e8322804f00741b38131025a000c014401d86ce0994001801d0496009a00ec367003a111c004401d86ce0e9413280030146092400e83a920ca002200ec01d01e615fc1b691710011010e000801d006609fc538401d80de32b413f8ddc8007002402180f3000611ec211842f087601cc4b480fa8007011c00f804301e600ec1d28003070a0072001c01f24de16dc1738415074a000c216842101f6103c20581212295011e01d807c808b0a1c03e404380121054722404184d2092412583d28007105400f82e7074a000c7fe801d81e6007421680fe807713fc0044035825a05b2019ccab17c232b41e98078805b01d40044023909a38f2010cb77052205ea00fd06f01d641bc7c98133002b0d8c00040119bf60ecc6ff4007a34a024a000c001002a030400640018042008c0088033000200b401a803b008a03dc04a80410086001c051854d008e026c1778067003e089c02740478022008401d80770046010402180a3076203cc0008007002a014c77a40438076)) (q (ReplayFast.packedGroup 2 0x4400080b30516003a008c2c301490016023800d00121b7400281e9000e079c629862500763a9c68c80ac801f325c64a83b117b50036003803b00123e7403f8024801700140938014800f011c002800b025e001c01f803900760c8a003c0050016049c000812f008e000c1e980f3000e09cc00682a914e2) (ReplayFast.packedGroup 1 0x168009074a02ac02380150702000c01d805f1f12000c01d8047000e153400580bd001a174431280050b3a163407981fb012602dc31b80132006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25408 : (runProg 6 (evenMask 217) (s25408,get4 s25408 0) p25408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h32 h64 h78 h87 h90 h92 h96 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25408 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4226,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5213,Z883,Z883⟩,⟨Z2026,(R (R Z6783 u28 28) u92 92),Z2026,Z2026⟩,⟨(R u64 Z2848 64),Z7678,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z181,Z4652,Z181,Z181⟩,⟨Z1104,Z5445,Z1104,Z1104⟩,⟨(R u43 Z2213 43),Z6971,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z363,(R Z4868 u102 102),Z363,Z363⟩,⟨(R Z1305 u90 90),(R Z5655 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7293 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3525⟩,⟨⟨Z559,Z5042,Z559,Z559⟩,⟨(R u64 (R u32 Z1629 32) 64),(R Z6170 u16 16),(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,⟨Z2647,(R (R Z7445 u28 28) u92 92),Z2647,Z2647⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),Z5252,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2055,Z6823,Z2055,Z2055⟩,⟨Z2873,(R (R Z7746 u28 28) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z227 65),Z4740,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1126,Z5477,Z1126,Z1126⟩,⟨(R (R u107 Z2241 107) u111 111),Z7003,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3322⟩,⟨⟨Z387,(R Z4915 u78 78),Z387,Z387⟩,⟨(R Z1382 u28 28),Z5721,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2508 113),(R Z7325 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨(R Z617 u92 92),(R Z5084 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨Z2675,Z7507,Z2675,Z2675⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4408 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z5292,Z1019,Z1019⟩,⟨Z2081,(R (R Z6891 u28 28) u92 92),Z2081,Z2081⟩,(R u126 Z2973 126)⟩,⟨⟨Z270,Z4773,Z270,Z270⟩,⟨Z1143,(R (R (R Z5524 u23 23) u87 87) u102 102),Z1143,Z1143⟩,⟨(R u107 Z2273 107),Z7086,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R (R Z4952 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z5797,Z1493,Z1493⟩,⟨(R u49 Z2525 49),(R (R (R Z7357 u16 16) u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩,⟨⟨(R Z697 u16 16),(R Z5135 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1873,(R (R Z6554 u28 28) u92 92),Z1873,Z1873⟩,⟨(R Z2731 u125 125),Z7574,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4096⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨Z1077,Z5358,Z1077,Z1077⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6937,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z330,Z4809,Z330,Z330⟩,⟨Z1243,(R (R Z5556 u23 23) u87 87),Z1243,Z1243⟩,⟨(R u109 Z2314 109),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4996,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1525 26),(R (R Z5990 u28 28) u92 92),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2575,Z7406,Z2575,Z2575⟩,Z3760⟩,⟨⟨(R Z776 u111 111),(R (R Z5168 u78 78) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u109 Z1936 109),Z6725,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2810 u23 23),(R (R Z7633 u28 28) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R Z4158 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u90 90),Z5218,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2038,(R (R Z6796 u28 28) u92 92),Z2038,Z2038⟩,⟨Z2852,(R (R Z7689 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z187,Z4664,Z187,Z187⟩,⟨Z1108,Z5451,Z1108,Z1108⟩,⟨(R u43 Z2224 43),Z6975,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z372,(R Z4876 u102 102),Z372,Z372⟩,⟨(R u26 Z1315 26),Z5674,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2435,(R (R (R Z7297 u16 16) u28 28) u92 92),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5057 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6218,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2652,(R (R Z7451 u28 28) u92 92),Z2652,Z2652⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5259,Z990,Z990⟩,⟨Z2059,(R (R Z6842 u28 28) u92 92),Z2059,Z2059⟩,⟨Z2882,(R (R Z7764 u28 28) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z237 65),(R Z4752 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,(R Z5484 u102 102),Z1131,Z1131⟩,⟨(R u43 Z2245 43),Z7007,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3351⟩,⟨⟨Z391,Z4926,Z391,Z391⟩,⟨Z1398,Z5734,Z1398,Z1398⟩,⟨(R u113 Z2512 113),(R Z7330 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1815 107),(R (R Z6362 u28 28) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2679,(R (R Z7526 u28 28) u92 92),Z2679,Z2679⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4480,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z5300,Z1027,Z1027⟩,⟨Z2085,(R Z6918 u16 16),Z2085,Z2085⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z296 u102 102),Z4781,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1147,(R (R Z5528 u23 23) u87 87),Z1147,Z1147⟩,⟨(R u107 Z2277 107),(R (R Z7128 u28 28) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3433⟩,⟨⟨(R u65 Z449 65),(R Z4958 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1498,Z5811,Z1498,Z1498⟩,⟨(R u49 Z2529 49),(R Z7363 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688⟩,⟨⟨(R Z748 u16 16),(R Z5143 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1880,Z6594,Z1880,Z1880⟩,⟨(R Z2756 u62 62),(R (R Z7592 u28 28) u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z4110⟩⟩,⟨⟨⟨Z161,Z4544,Z161,Z161⟩,⟨(R Z1091 u87 87),(R Z5393 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2155,Z6943,Z2155,Z2155⟩,Z3080⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4818 u23 23) u87 87) u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R Z5563 u23 23) u87 87) u102 102),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 Z2324 109),(R (R Z7217 u28 28) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩,⟨⟨Z512,Z5005,Z512,Z512⟩,⟨(R u126 Z1554 126),(R Z6038 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2602 113),Z7417,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨Z821,(R Z5174 u78 78),Z821,Z821⟩,⟨Z1959,(R (R Z6754 u28 28) u92 92),Z1959,Z1959⟩,⟨(R u127 Z2821 127),(R (R Z7647 u28 28) u92 92),(R u127 Z2821 127),(R u127 Z2821 127)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u90 90),(R (R Z5226 u23 23) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z2047 u111 111),(R (R Z6808 u28 28) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2857 64),(R (R Z7733 u28 28) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z192,Z4684,Z192,Z192⟩,⟨Z1112,Z5458,Z1112,Z1112⟩,⟨(R u107 Z2229 107),(R (R Z6982 u28 28) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z379 u16 16),Z4885,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1325 26),(R Z5682 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7303 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3575⟩,⟨⟨Z593,(R Z5066 u78 78),Z593,Z593⟩,⟨Z1742,(R Z6258 u16 16),Z1742,Z1742⟩,⟨Z2663,Z7457,Z2663,Z2663⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4376 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z5264,Z996,Z996⟩,⟨Z2063,Z6849,Z2063,Z2063⟩,⟨(R Z2890 u128 128),Z7782,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z249,(R Z4759 u78 78),Z249,Z249⟩,⟨Z1135,Z5491,Z1135,Z1135⟩,⟨(R u43 Z2249 43),(R (R Z7043 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3372⟩,⟨⟨Z395,Z4931,Z395,Z395⟩,⟨(R Z1408 u92 92),Z5743,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2517 113),(R Z7337 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3652⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,(R (R Z6493 u28 28) u92 92),Z1850,Z1850⟩,⟨(R u49 Z2688 49),Z7534,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u92 92),(R (R Z5313 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2095,(R Z6923 u16 16),Z2095,Z2095⟩,(R u107 Z3028 107)⟩,⟨⟨Z300,Z4792,Z300,Z300⟩,⟨(R u32 Z1216 32),(R (R Z5535 u23 23) u87 87),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u45 Z2299 45),Z7141,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R u26 Z471 26),Z4963,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1515 u125 125),(R Z5832 u102 102),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u113 Z2551 113),(R Z7367 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3712⟩,⟨⟨Z756,(R Z5158 u78 78),Z756,Z756⟩,⟨Z1885,Z6658,Z1885,Z1885⟩,⟨(R u126 Z2762 126),Z7599,(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z165,Z4604,Z165,Z165⟩,⟨Z1096,(R (R Z5420 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2178,Z6959,Z2178,Z2178⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R Z4823 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1255 26),(R (R Z5569 u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2330 45),(R (R Z7248 u28 28) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨(R u107 Z542 107),Z5023,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1575 32),(R (R Z6062 u28 28) u92 92),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2612 113),(R (R Z7424 u28 28) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3800⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5180 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1967,(R Z6767 u16 16),Z1967,Z1967⟩,⟨Z2840,Z7654,Z2840,Z2840⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R (R Z5230 u23 23) u87 87),Z960,Z960⟩,⟨Z2051,Z6813,Z2051,Z2051⟩,⟨Z2867,(R (R Z7737 u28 28) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z206 1),Z4712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1122,(R Z5473 u102 102),Z1122,Z1122⟩,⟨(R u107 Z2234 107),(R (R Z6996 u28 28) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z383,(R (R (R Z4907 u23 23) u78 78) u87 87),Z383,Z383⟩,⟨(R (R u26 Z1330 26) u28 28),Z5693,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7313 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3613⟩,⟨⟨(R Z612 u92 92),(R Z5070 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1772,(R Z6278 u16 16),Z1772,Z1772⟩,⟨Z2671,(R (R Z7491 u28 28) u92 92),Z2671,Z2671⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4398 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5282,Z1005,Z1005⟩,⟨Z2067,Z6853,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z7788,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z262,(R Z4764 u78 78),Z262,Z262⟩,⟨Z1139,Z5499,Z1139,Z1139⟩,⟨(R u107 Z2269 107),(R Z7059 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3388⟩,⟨⟨Z399,Z4943,Z399,Z399⟩,⟨Z1466,(R Z5791 u102 102),Z1466,Z1466⟩,⟨(R u113 Z2521 113),(R Z7344 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3660⟩,⟨⟨(R Z692 u16 16),(R Z5129 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1859,(R (R Z6538 u28 28) u92 92),Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z7569,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4504,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u92 92),(R (R Z5334 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2099 u102 102),(R Z6928 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z322,Z4804,Z322,Z322⟩,⟨(R u32 Z1221 32),(R (R Z5539 u23 23) u87 87),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u45 Z2308 45),(R Z7173 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3456⟩,⟨⟨Z489,(R (R Z4974 u23 23) u87 87),Z489,Z489⟩,⟨Z1519,Z5847,Z1519,Z1519⟩,⟨(R u113 Z2555 113),(R Z7384 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3724⟩,⟨⟨(R Z772 u111 111),(R Z5162 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1889,Z6719,Z1889,Z1889⟩,⟨(R u126 Z2778 126),Z7612,(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4628 u102 102),Z175,Z175⟩,⟨Z1100,(R (R Z5425 u23 23) u87 87),Z1100,Z1100⟩,⟨Z2203,Z6965,Z2203,Z2203⟩,(R u126 Z3201 126)⟩,⟨⟨Z356,Z4850,Z356,Z356⟩,⟨Z1299,(R (R Z5577 u23 23) u87 87),Z1299,Z1299⟩,⟨(R u45 Z2336 45),(R (R Z7252 u28 28) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3505⟩,⟨⟨(R u107 Z551 107),(R Z5032 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u127 Z1611 127),Z6086,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2617 113),Z7430,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5197,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2018,(R Z6773 u16 16),Z2018,Z2018⟩,⟨Z2844,Z7658,Z2844,Z2844⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R Z5214 u102 102),Z906,Z906⟩,⟨Z2028,Z6784,Z2028,Z2028⟩,⟨(R u64 Z2849 64),Z7679,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z184,Z4656,Z184,Z184⟩,⟨Z1105,Z5447,Z1105,Z1105⟩,⟨(R u43 Z2214 43),(R (R Z6972 u28 28) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z365,Z4869,Z365,Z365⟩,⟨(R u26 Z1312 26),Z5656,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3545⟩,⟨⟨Z565,Z5044,Z565,Z565⟩,⟨(R u64 (R u32 Z1634 32) 64),(R (R Z6194 u28 28) u92 92),(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,⟨Z2648,(R (R Z7447 u28 28) u92 92),Z2648,Z2648⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨Z986,Z5253,Z986,Z986⟩,⟨Z2056,Z6824,Z2056,Z2056⟩,⟨Z2876,(R (R Z7750 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z231 65),(R Z4743 u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,Z5478,Z1127,Z1127⟩,⟨Z2242,Z7004,Z2242,Z2242⟩,Z3327⟩,⟨⟨Z388,(R Z4916 u78 78),Z388,Z388⟩,⟨(R Z1383 u28 28),(R Z5728 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2509 113),(R Z7326 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩,⟨⟨Z618,(R Z5085 u78 78),Z618,Z618⟩,⟨(R Z1782 u102 102),Z6326,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2676,(R (R Z7522 u28 28) u92 92),Z2676,Z2676⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4410 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1021,Z5294,Z1021,Z1021⟩,⟨Z2082,Z6892,Z2082,Z2082⟩,(R u126 Z2978 126)⟩,⟨⟨Z273,Z4775,Z273,Z273⟩,⟨Z1144,(R (R Z5525 u23 23) u87 87),Z1144,Z1144⟩,⟨(R u107 Z2274 107),(R (R Z7097 u28 28) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3397⟩,⟨⟨(R u65 Z437 65),Z4954,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z5798,Z1494,Z1494⟩,⟨(R u49 Z2526 49),(R (R (R Z7358 u16 16) u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3680⟩,⟨⟨Z724,(R Z5139 u78 78),Z724,Z724⟩,⟨Z1875,(R (R Z6562 u28 28) u92 92),Z1875,Z1875⟩,⟨Z2734,(R (R Z7578 u28 28) u92 92),Z2734,Z2734⟩,Z4098⟩⟩,⟨⟨⟨Z158,Z4536,Z158,Z158⟩,⟨Z1078,Z5360,Z1078,Z1078⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6940,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3052⟩,⟨⟨Z331,Z4810,Z331,Z331⟩,⟨Z1246,(R (R (R Z5560 u23 23) u87 87) u102 102),Z1246,Z1246⟩,⟨(R u109 Z2315 109),(R Z7179 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩,⟨⟨(R Z509 u90 90),Z4999,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5994,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u49 Z2576 49),Z7411,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3761⟩,⟨⟨Z808,(R (R Z5169 u78 78) u102 102),Z808,Z808⟩,⟨(R Z1939 u102 102),(R Z6732 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u127 Z2815 127),(R (R Z7643 u28 28) u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u90 90),Z5219,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z2043 u111 111),Z6797,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2853,(R (R Z7691 u28 28) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z189,Z4674,Z189,Z189⟩,⟨Z1109,Z5455,Z1109,Z1109⟩,⟨(R u43 Z2225 43),Z6977,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z375 u16 16),(R Z4878 u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),Z5675,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u64 Z2452 64),(R Z7298 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3569⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2659,Z7454,Z2659,Z2659⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R Z5260 u102 102),Z992,Z992⟩,⟨Z2060,(R (R Z6843 u28 28) u92 92),Z2060,Z2060⟩,⟨Z2885,Z7776,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1132,(R Z5485 u102 102),Z1132,Z1132⟩,⟨(R u43 Z2246 43),Z7016,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3353⟩,⟨⟨Z392,Z4928,Z392,Z392⟩,⟨Z1403,Z5735,Z1403,Z1403⟩,⟨(R u113 Z2513 113),(R (R (R Z7333 u16 16) u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R (R Z6410 u28 28) u92 92),Z1833,Z1833⟩,⟨Z2680,(R (R Z7527 u28 28) u92 92),Z2680,Z2680⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4484 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,Z5303,Z1028,Z1028⟩,⟨Z2092,(R Z6919 u16 16),Z2092,Z2092⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4785 u23 23) u87 87),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1201,(R (R Z5529 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u107 Z2278 107),Z7138,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3434⟩,⟨⟨Z455,Z4960,Z455,Z455⟩,⟨Z1500,(R Z5818 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2532 49),(R Z7364 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨(R Z749 u16 16),(R Z5144 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,Z6630,Z1882,Z1882⟩,⟨Z2757,(R (R Z7593 u28 28) u92 92),Z2757,Z2757⟩,Z4112⟩⟩,⟨⟨⟨Z162,(R Z4592 u102 102),Z162,Z162⟩,⟨Z1093,Z5397,Z1093,Z1093⟩,⟨Z2175,Z6944,Z2175,Z2175⟩,Z3092⟩,⟨⟨Z348,(R (R Z4820 u23 23) u87 87),Z348,Z348⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R Z5566 u23 23) u87 87),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u109 Z2326 109),(R (R Z7228 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩,⟨⟨(R u43 Z519 43),Z5008,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z6042,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2603 113),Z7418,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5175 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1962,(R Z6764 u16 16),Z1962,Z1962⟩,⟨(R u127 Z2827 127),(R (R Z7648 u28 28) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4244,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R (R Z5227 u23 23) u87 87) u102 102),Z936,Z936⟩,⟨(R Z2048 u111 111),Z6809,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2858 64),(R (R Z7734 u28 28) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z193,Z4694,Z193,Z193⟩,⟨Z1113,Z5459,Z1113,Z1113⟩,⟨(R u107 Z2230 107),(R (R Z6992 u28 28) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z380,Z4894,Z380,Z380⟩,⟨(R u26 Z1326 26),(R Z5684 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2483 u111 111),(R Z7308 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3578⟩,⟨⟨Z596,(R Z5067 u78 78),Z596,Z596⟩,⟨Z1754,(R Z6262 u16 16),Z1754,Z1754⟩,⟨Z2665,Z7458,Z2665,Z2665⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4380 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5265,Z999,Z999⟩,⟨Z2064,Z6850,Z2064,Z2064⟩,⟨(R Z2891 u128 128),Z7783,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z251,(R (R Z4760 u78 78) u102 102),Z251,Z251⟩,⟨Z1136,Z5494,Z1136,Z1136⟩,⟨(R u43 Z2250 43),(R Z7053 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨Z396,Z4932,Z396,Z396⟩,⟨(R Z1409 u92 92),Z5744,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2518 113),(R Z7339 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3653⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1853,Z6506,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7535,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4494,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u92 92),Z5324,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z2096 u102 102),(R Z6925 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z304,(R (R Z4799 u23 23) u87 87),Z304,Z304⟩,⟨Z1217,(R (R Z5536 u23 23) u87 87),Z1217,Z1217⟩,⟨(R u45 Z2300 45),Z7142,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨Z472,(R (R Z4970 u23 23) u87 87),Z472,Z472⟩,⟨(R Z1516 u125 125),Z5838,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u113 Z2552 113),(R Z7377 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3713⟩,⟨⟨Z758,(R Z5159 u78 78),Z758,Z758⟩,⟨Z1886,Z6694,Z1886,Z1886⟩,⟨(R u126 Z2769 126),Z7600,(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z172,Z4608,Z172,Z172⟩,⟨Z1097,(R (R Z5422 u23 23) u87 87),Z1097,Z1097⟩,⟨Z2180,(R (R Z6961 u28 28) u92 92),Z2180,Z2180⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z352 u87 87),Z4838,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1292,(R (R Z5572 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u45 Z2331 45),(R (R Z7249 u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨(R u107 Z545 107),Z5024,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1578 32),Z6066,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2613 113),Z7425,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5183 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1996,(R (R (R Z6769 u16 16) u28 28) u92 92),Z1996,Z1996⟩,⟨Z2841,Z7655,Z2841,Z2841⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5231 u23 23) u87 87),Z971,Z971⟩,⟨Z2052,(R (R Z6819 u28 28) u92 92),Z2052,Z2052⟩,⟨Z2869,(R (R Z7738 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z221 65),(R Z4733 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1123,Z5474,Z1123,Z1123⟩,⟨(R u107 Z2238 107),(R (R Z6997 u28 28) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z384,(R Z4912 u78 78),Z384,Z384⟩,⟨(R (R u26 Z1333 26) u28 28),Z5695,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u49 Z2495 49),(R Z7320 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1778 u102 102),(R Z6282 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2672,Z7492,Z2672,Z2672⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4400 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z5287 u102 102),Z1008,Z1008⟩,⟨Z2068,Z6870,Z2068,Z2068⟩,⟨(R Z2942 u125 125),Z7791,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z263,(R Z4765 u78 78),Z263,Z263⟩,⟨Z1140,Z5500,Z1140,Z1140⟩,⟨(R u107 Z2270 107),(R Z7061 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3392⟩,⟨⟨Z400,(R Z4944 u102 102),Z400,Z400⟩,⟨Z1487,(R Z5792 u102 102),Z1487,Z1487⟩,⟨Z2522,(R Z7345 u16 16),Z2522,Z2522⟩,Z3671⟩,⟨⟨(R Z693 u16 16),(R (R Z5130 u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1862,(R (R Z6542 u28 28) u92 92),Z1862,Z1862⟩,⟨(R u113 Z2719 113),Z7571,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),(R (R Z5335 u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2100,Z6933,Z2100,Z2100⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z323 u23 23),(R Z4805 u102 102),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1224 u23 23),(R (R (R Z5551 u23 23) u87 87) u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2309 45),(R Z7175 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩,⟨⟨Z500,(R (R Z4975 u23 23) u87 87),Z500,Z500⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5854,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u113 Z2556 113),Z7399,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨(R Z773 u111 111),(R (R Z5165 u78 78) u102 102),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u45 Z1892 45),(R (R Z6721 u28 28) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2783 u102 102),Z7613,(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4632 u102 102),Z176,Z176⟩,⟨Z1101,(R (R Z5426 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2204,Z6966,Z2204,Z2204⟩,(R u126 Z3202 126)⟩,⟨⟨Z357,Z4852,Z357,Z357⟩,⟨(R Z1301 u90 90),(R (R Z5578 u23 23) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2338 45),(R (R Z7253 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩,⟨⟨(R u107 Z556 107),(R Z5033 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1614 127),Z6094,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2626,Z7432,Z2626,Z2626⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5202,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨(R u64 Z2845 64),Z7667,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4230,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z5215,Z921,Z921⟩,⟨Z2029,Z6788,Z2029,Z2029⟩,⟨Z2850,Z7682,Z2850,Z2850⟩⟩,⟨⟨Z185,Z4660,Z185,Z185⟩,⟨Z1106,Z5449,Z1106,Z1106⟩,⟨(R u43 Z2222 43),Z6973,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z366,Z4871,Z366,Z366⟩,⟨(R u26 Z1313 26),Z5658,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7295 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3546⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5048,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u32 (R (R Z1646 u16 16) u28 28) 32),Z6198,(R u32 (R (R Z1646 u16 16) u28 28) 32),(R u32 (R (R Z1646 u16 16) u28 28) 32)⟩,⟨Z2650,(R (R Z7448 u28 28) u92 92),Z2650,Z2650⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),Z5254,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2057,(R (R Z6839 u28 28) u92 92),Z2057,Z2057⟩,⟨Z2878,(R (R Z7757 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z232 65),Z4747,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R Z5481 u102 102),Z1128,Z1128⟩,⟨(R u43 Z2243 43),Z7005,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩,⟨⟨Z389,(R Z4917 u78 78),Z389,Z389⟩,⟨(R Z1385 u28 28),(R Z5729 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2510 113),(R Z7327 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,Z6334,Z1784,Z1784⟩,⟨Z2677,(R (R Z7523 u28 28) u92 92),Z2677,Z2677⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4412 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z5295,Z1022,Z1022⟩,⟨Z2083,(R (R Z6907 u28 28) u92 92),Z2083,Z2083⟩,(R u126 Z2983 126)⟩,⟨⟨(R Z294 u78 78),(R Z4776 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R (R Z5526 u23 23) u87 87),Z1145,Z1145⟩,⟨(R u107 Z2275 107),Z7098,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),Z4955,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z5802,Z1495,Z1495⟩,⟨(R u49 Z2527 49),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3682⟩,⟨⟨(R Z746 u16 16),(R (R Z5140 u78 78) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,Z6574,Z1876,Z1876⟩,⟨Z2750,(R (R Z7588 u28 28) u92 92),Z2750,Z2750⟩,Z4104⟩⟩,⟨⟨⟨Z159,Z4540,Z159,Z159⟩,⟨(R Z1089 u87 87),Z5368,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6941,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z333,(R (R Z4814 u23 23) u87 87),Z333,Z333⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R (R Z5561 u23 23) u87 87) u102 102),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u109 Z2317 109),(R Z7184 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5003,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u32 (R u26 Z1531 26) 32),Z6018,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u49 Z2579 49),(R (R Z7413 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3762⟩,⟨⟨Z810,(R Z5172 u78 78),Z810,Z810⟩,⟨Z1955,Z6739,Z1955,Z1955⟩,⟨Z2816,(R (R Z7644 u28 28) u92 92),Z2816,Z2816⟩,(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4238,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5223 u23 23) u87 87),Z932,Z932⟩,⟨(R Z2044 u111 111),Z6801,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2854 64),(R (R Z7693 u28 28) u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z190,Z4676,Z190,Z190⟩,⟨Z1110,(R Z5456 u102 102),Z1110,Z1110⟩,⟨(R u107 Z2226 107),Z6978,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z377 u16 16),(R Z4879 u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),Z5677,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2457 u16 16),(R Z7301 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3570⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5064 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2661,Z7455,Z2661,Z2661⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4346,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5262,Z993,Z993⟩,⟨Z2061,(R (R Z6844 u28 28) u92 92),Z2061,Z2061⟩,⟨(R Z2887 u128 128),Z7777,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z244,(R Z4756 u78 78),Z244,Z244⟩,⟨Z1133,Z5489,Z1133,Z1133⟩,⟨(R u43 Z2247 43),Z7022,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3357⟩,⟨⟨Z393,(R Z4929 u102 102),Z393,Z393⟩,⟨Z1404,Z5739,Z1404,Z1404⟩,⟨(R u113 Z2515 113),(R Z7334 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,(R (R Z6454 u28 28) u92 92),Z1837,Z1837⟩,⟨Z2681,Z7532,Z2681,Z2681⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5304,Z1031,Z1031⟩,⟨Z2093,(R Z6920 u16 16),Z2093,Z2093⟩,Z2999⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4790,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u32 Z1212 32),(R (R Z5533 u23 23) u87 87),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2294,Z7139,Z2294,Z2294⟩,Z3436⟩,⟨⟨Z459,Z4961,Z459,Z459⟩,⟨Z1503,(R Z5819 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2549 113),(R Z7365 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨Z752,(R Z5145 u78 78),Z752,Z752⟩,⟨Z1883,Z6638,Z1883,Z1883⟩,⟨(R Z2758 u62 62),(R (R Z7595 u28 28) u92 92),(R Z2758 u62 62),(R Z2758 u62 62)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z163,Z4596,Z163,Z163⟩,⟨(R Z1094 u87 87),Z5400,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2176,(R (R Z6949 u28 28) u92 92),Z2176,Z2176⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z4821 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1253 u96 96),(R (R Z5567 u23 23) u87 87),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7236,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3491⟩,⟨⟨(R u43 Z522 43),Z5009,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1572,Z6054,Z1572,Z1572⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5178 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1964,(R Z6765 u16 16),Z1964,Z1964⟩,⟨(R u127 Z2830 127),(R (R Z7650 u28 28) u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4258 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z944,(R (R Z5228 u23 23) u87 87),Z944,Z944⟩,⟨Z2049,Z6811,Z2049,Z2049⟩,⟨(R u64 Z2860 64),(R (R Z7735 u28 28) u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4696,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z5460,Z1114,Z1114⟩,⟨(R u107 Z2232 107),(R (R Z6994 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z381,Z4898,Z381,Z381⟩,⟨(R u26 Z1327 26),Z5687,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R (R Z7310 u16 16) u28 28) u92 92),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3589⟩,⟨⟨Z602,(R Z5068 u78 78),Z602,Z602⟩,⟨Z1755,(R Z6266 u16 16),Z1755,Z1755⟩,⟨Z2667,Z7459,Z2667,Z2667⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4388 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,Z5279,Z1001,Z1001⟩,⟨Z2065,Z6851,Z2065,Z2065⟩,⟨(R Z2892 u128 128),Z7784,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z258,(R Z4761 u78 78),Z258,Z258⟩,⟨Z1137,Z5495,Z1137,Z1137⟩,⟨(R u43 Z2251 43),(R Z7054 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3380⟩,⟨⟨Z397,Z4933,Z397,Z397⟩,⟨(R Z1410 u92 92),Z5747,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2519 113),(R Z7341 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3654⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7536,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,(R (R (R Z5332 u23 23) u87 87) u102 102),Z1038,Z1038⟩,⟨(R Z2097 u102 102),(R Z6926 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u107 Z3033 107)⟩,⟨⟨Z307,Z4801,Z307,Z307⟩,⟨(R u32 Z1218 32),(R (R Z5537 u23 23) u87 87),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u45 Z2301 45),Z7152,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4971 u23 23) u87 87) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1517 u125 125),Z5843,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u113 Z2553 113),(R Z7378 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩,⟨⟨Z762,(R Z5160 u78 78),Z762,Z762⟩,⟨Z1887,(R Z6715 u16 16),Z1887,Z1887⟩,⟨(R u126 Z2771 126),Z7601,(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4624 u102 102),Z173,Z173⟩,⟨Z1098,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1098,Z1098⟩,⟨Z2201,Z6962,Z2201,Z2201⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z353,(R Z4841 u102 102),Z353,Z353⟩,⟨Z1293,(R (R Z5573 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u45 Z2333 45),(R (R Z7250 u28 28) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3500⟩,⟨⟨(R u107 Z547 107),Z5026,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1584,Z6074,Z1584,Z1584⟩,⟨(R u113 Z2614 113),Z7428,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5184 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2006,(R Z6770 u16 16),Z2006,Z2006⟩,⟨(R u64 Z2842 64),Z7656,(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (R Z4198 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4314 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u87 87),(R (R Z5232 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2053,Z6820,Z2053,Z2053⟩,⟨Z2870,(R (R Z7739 u28 28) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),Z4736,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,Z5475,Z1124,Z1124⟩,⟨(R u107 Z2239 107),(R (R Z6999 u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z385,(R (R Z4913 u78 78) u102 102),Z385,Z385⟩,⟨Z1360,Z5699,Z1360,Z1360⟩,⟨(R u113 Z2506 113),(R (R (R Z7322 u16 16) u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R Z615 u92 92),(R (R Z5080 u78 78) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1779 u102 102),(R Z6286 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2673,(R (R Z7502 u28 28) u92 92),Z2673,Z2673⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4402 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R Z5288 u102 102),Z1016,Z1016⟩,⟨Z2069,(R Z6885 u16 16),Z2069,Z2069⟩,⟨Z2946,Z7819,Z2946,Z2946⟩⟩,⟨⟨Z267,Z4769,Z267,Z267⟩,⟨Z1141,Z5503,Z1141,Z1141⟩,⟨(R u107 Z2271 107),(R Z7062 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3393⟩,⟨⟨Z402,Z4945,Z402,Z402⟩,⟨Z1488,(R Z5793 u102 102),Z1488,Z1488⟩,⟨(R u49 Z2523 49),(R (R (R Z7353 u16 16) u28 28) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨(R Z694 u16 16),(R Z5131 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R (R Z6546 u28 28) u92 92),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7572,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4530,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1065 u23 23),(R (R Z5336 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2101 u102 102),Z6934,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z326 u23 23),Z4806,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1239,(R (R Z5553 u23 23) u87 87),Z1239,Z1239⟩,⟨(R u45 Z2310 45),(R Z7176 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4976 u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u32 Z1521 32),(R Z5966 u16 16),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2557 113),(R (R Z7401 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨(R Z774 u111 111),(R (R Z5166 u78 78) u102 102),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u109 Z1930 109),Z6722,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,Z7618,Z2787,Z2787⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4636 u102 102),Z178,Z178⟩,⟨Z1102,(R (R Z5427 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2206,Z6967,Z2206,Z2206⟩,(R u126 Z3203 126)⟩,⟨⟨Z359,Z4855,Z359,Z359⟩,⟨(R Z1302 u90 90),(R (R Z5581 u23 23) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 Z2356 109),(R (R Z7255 u28 28) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3517⟩,⟨⟨(R u107 Z557 107),Z5036,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u127 Z1617 127),Z6122,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2628,(R (R Z7434 u28 28) u92 92),Z2628,Z2628⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5204,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2021,Z6780,Z2021,Z2021⟩,⟨Z2846,Z7668,Z2846,Z2846⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5217,Z922,Z922⟩,⟨Z2032,Z6794,Z2032,Z2032⟩,⟨(R u64 Z2851 64),(R (R Z7688 u28 28) u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z186,Z4662,Z186,Z186⟩,⟨Z1107,Z5450,Z1107,Z1107⟩,⟨(R u43 Z2223 43),Z6974,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z369,Z4872,Z369,Z369⟩,⟨(R u26 Z1314 26),Z5660,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3564⟩,⟨⟨(R Z587 u16 16),Z5051,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6206,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,(R (R Z7449 u28 28) u92 92),Z2651,Z2651⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5255,Z989,Z989⟩,⟨Z2058,(R (R Z6841 u28 28) u92 92),Z2058,Z2058⟩,⟨Z2879,(R (R Z7759 u28 28) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z233 65),Z4748,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z5483 u102 102),Z1129,Z1129⟩,⟨(R u43 Z2244 43),Z7006,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3339⟩,⟨⟨Z390,(R Z4918 u78 78),Z390,Z390⟩,⟨Z1397,Z5732,Z1397,Z1397⟩,⟨(R u113 Z2511 113),(R Z7328 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1789 43),Z6338,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2678,(R (R Z7525 u28 28) u92 92),Z2678,Z2678⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5298,Z1025,Z1025⟩,⟨Z2084,(R Z6917 u16 16),Z2084,Z2084⟩,(R u126 Z2984 126)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4780,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1146,(R (R Z5527 u23 23) u87 87),Z1146,Z1146⟩,⟨(R u107 Z2276 107),Z7109,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3432⟩,⟨⟨(R u65 Z446 65),Z4957,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z5807,Z1497,Z1497⟩,⟨(R u49 Z2528 49),(R Z7362 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩,⟨⟨(R Z747 u16 16),(R Z5142 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1879,Z6586,Z1879,Z1879⟩,⟨(R Z2755 u62 62),(R (R Z7590 u28 28) u92 92),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z4108⟩⟩,⟨⟨⟨Z160,Z4542,Z160,Z160⟩,⟨(R Z1090 u87 87),Z5387,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6942,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z335,(R (R Z4815 u23 23) u87 87),Z335,Z335⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R (R Z5562 u23 23) u87 87) u102 102),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u109 Z2322 109),(R (R Z7192 u28 28) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5004 u102 102),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u32 Z1533 32),Z6034,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2588 49),Z7414,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3763⟩,⟨⟨Z812,(R Z5173 u78 78),Z812,Z812⟩,⟨Z1956,Z6742,Z1956,Z1956⟩,⟨(R u127 Z2818 127),(R (R Z7646 u28 28) u92 92),(R u127 Z2818 127),(R u127 Z2818 127)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u90 90),(R (R Z5224 u23 23) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z2046 u111 111),Z6806,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2855 64),(R (R Z7695 u28 28) u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z191,Z4680,Z191,Z191⟩,⟨Z1111,Z5457,Z1111,Z1111⟩,⟨(R u107 Z2228 107),Z6980,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z4880 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1324 26),(R Z5681 u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2476,(R Z7302 u16 16),Z2476,Z2476⟩,Z3572⟩,⟨⟨Z592,(R (R Z5065 u78 78) u102 102),Z592,Z592⟩,⟨Z1731,(R (R (R Z6254 u16 16) u28 28) u92 92),Z1731,Z1731⟩,⟨Z2662,Z7456,Z2662,Z2662⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4348,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z5263,Z995,Z995⟩,⟨Z2062,(R (R Z6846 u28 28) u92 92),Z2062,Z2062⟩,⟨(R Z2888 u128 128),Z7778,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z247,(R Z4757 u78 78),Z247,Z247⟩,⟨Z1134,Z5490,Z1134,Z1134⟩,⟨(R u43 Z2248 43),Z7023,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3359⟩,⟨⟨Z394,Z4930,Z394,Z394⟩,⟨(R Z1407 u92 92),Z5740,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2516 113),(R Z7336 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,Z6458,Z1849,Z1849⟩,⟨(R u49 Z2682 49),Z7533,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4490,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z5307,Z1034,Z1034⟩,⟨Z2094,(R (R (R Z6922 u16 16) u28 28) u92 92),Z2094,Z2094⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4791 u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u32 Z1215 32),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u45 Z2298 45),Z7140,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3439⟩,⟨⟨(R u26 Z469 26),Z4962,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1506,(R Z5828 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2550 113),(R Z7366 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨Z753,(R (R Z5157 u78 78) u102 102),Z753,Z753⟩,⟨Z1884,Z6646,Z1884,Z1884⟩,⟨(R Z2759 u62 62),Z7598,(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z164,Z4600,Z164,Z164⟩,⟨Z1095,(R (R Z5419 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2177,Z6950,Z2177,Z2177⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z350 u87 87),(R (R Z4822 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1254,(R (R Z5568 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2329,(R (R Z7238 u28 28) u92 92),Z2329,Z2329⟩,Z3495⟩,⟨⟨(R u43 Z531 43),(R Z5021 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1573 32),Z6058,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2605 113),Z7420,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5179 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1965,(R Z6766 u16 16),Z1965,Z1965⟩,⟨(R Z2836 u87 87),Z7653,(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z959 u23 23),(R (R Z5229 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2050,Z6812,Z2050,Z2050⟩,⟨Z2863,(R (R Z7736 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z200 1),Z4700,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1115,Z5461,Z1115,Z1115⟩,⟨(R u107 Z2233 107),(R (R Z6995 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3281 64)⟩,⟨⟨Z382,(R Z4904 u78 78),Z382,Z382⟩,⟨(R (R u26 Z1329 26) u28 28),Z5690,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7311 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3595⟩,⟨⟨Z609,(R Z5069 u78 78),Z609,Z609⟩,⟨Z1756,(R Z6270 u16 16),Z1756,Z1756⟩,⟨Z2669,Z7475,Z2669,Z2669⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z5281,Z1002,Z1002⟩,⟨Z2066,Z6852,Z2066,Z2066⟩,⟨(R u113 Z2928 113),Z7787,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z261,(R Z4763 u78 78),Z261,Z261⟩,⟨Z1138,Z5496,Z1138,Z1138⟩,⟨(R u43 Z2252 43),(R Z7056 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3382⟩,⟨⟨Z398,Z4934,Z398,Z398⟩,⟨(R Z1411 u92 92),(R Z5789 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2520 113),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3656⟩,⟨⟨Z688,(R (R (R Z5112 u23 23) u78 78) u87 87),Z688,Z688⟩,⟨Z1858,(R (R Z6534 u28 28) u92 92),Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R (R Z7568 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),(R (R Z5333 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2098 u102 102),(R Z6927 u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u107 Z3035 107)⟩,⟨⟨Z309,Z4802,Z309,Z309⟩,⟨(R u32 Z1219 32),(R (R Z5538 u23 23) u87 87),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u45 Z2306 45),Z7158,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨(R u26 Z478 26),(R (R Z4973 u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1518 u125 125),Z5844,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u113 Z2554 113),(R Z7381 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨Z764,(R Z5161 u78 78),Z764,Z764⟩,⟨Z1888,Z6718,Z1888,Z1888⟩,⟨(R u126 Z2775 126),Z7602,(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z4626 u102 102),Z174,Z174⟩,⟨Z1099,(R (R Z5424 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2202,Z6964,Z2202,Z2202⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z354,Z4846,Z354,Z354⟩,⟨Z1296,(R (R Z5574 u23 23) u87 87),Z1296,Z1296⟩,⟨(R u45 Z2334 45),(R (R Z7251 u28 28) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3501⟩,⟨⟨(R u107 Z548 107),(R Z5031 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1610,Z6078,Z1610,Z1610⟩,⟨(R u113 Z2616 113),Z7429,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5187 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2017,(R Z6772 u16 16),Z2017,Z2017⟩,⟨Z2843,Z7657,Z2843,Z2843⟩,(R (R Z4200 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4316 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u87 87),(R Z5250 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2054,Z6822,Z2054,Z2054⟩,⟨Z2872,(R (R Z7742 u28 28) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4737 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,Z5476,Z1125,Z1125⟩,⟨(R u107 Z2240 107),Z7002,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩,⟨⟨Z386,(R Z4914 u78 78),Z386,Z386⟩,⟨(R Z1381 u28 28),Z5719,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2507 113),(R Z7323 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R Z616 u92 92),(R Z5083 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1780 u102 102),Z6302,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2674,Z7503,Z2674,Z2674⟩,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4404 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R Z5289 u102 102),Z1018,Z1018⟩,⟨Z2080,Z6889,Z2080,Z2080⟩,⟨(R u26 Z2962 26),Z7833,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z269,(R (R Z4770 u23 23) u87 87),Z269,Z269⟩,⟨Z1142,(R (R Z5521 u23 23) u87 87),Z1142,Z1142⟩,⟨(R u107 Z2272 107),Z7073,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3394⟩,⟨⟨Z405,Z4949,Z405,Z405⟩,⟨Z1489,Z5796,Z1489,Z1489⟩,⟨(R u49 Z2524 49),(R (R (R Z7356 u16 16) u28 28) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨(R Z695 u16 16),(R Z5133 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1869,(R (R Z6550 u28 28) u92 92),Z1869,Z1869⟩,⟨(R u113 Z2726 113),Z7573,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4088⟩⟩,⟨⟨⟨Z139,Z4532,Z139,Z139⟩,⟨Z1076,(R (R Z5337 u23 23) u87 87),Z1076,Z1076⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6936 u28 28) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z328,Z4807,Z328,Z328⟩,⟨Z1240,(R (R Z5554 u23 23) u87 87),Z1240,Z1240⟩,⟨(R u45 Z2311 45),(R Z7177 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩,⟨⟨(R Z507 u78 78),(R Z4994 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1522 32),Z5982,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2558 113),Z7402,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨(R Z775 u111 111),(R (R Z5167 u78 78) u102 102),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u109 Z1931 109),Z6724,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2809 u23 23) u63 63),Z7619,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z4640 u102 102),Z179,Z179⟩,⟨Z1103,(R (R Z5428 u23 23) u87 87),Z1103,Z1103⟩,⟨(R u43 Z2212 43),Z6968,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 Z3204 126)⟩,⟨⟨Z360,Z4856,Z360,Z360⟩,⟨(R Z1304 u90 90),Z5654,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7270,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3519⟩,⟨⟨(R u107 Z558 107),Z5039,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z6130 u28 28) u92 92),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2645,(R (R Z7444 u28 28) u92 92),Z2645,Z2645⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5208 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2025,Z6781,Z2025,Z2025⟩,⟨Z2847,Z7673,Z2847,Z2847⟩,(R Z4224 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25408 ok25408)
