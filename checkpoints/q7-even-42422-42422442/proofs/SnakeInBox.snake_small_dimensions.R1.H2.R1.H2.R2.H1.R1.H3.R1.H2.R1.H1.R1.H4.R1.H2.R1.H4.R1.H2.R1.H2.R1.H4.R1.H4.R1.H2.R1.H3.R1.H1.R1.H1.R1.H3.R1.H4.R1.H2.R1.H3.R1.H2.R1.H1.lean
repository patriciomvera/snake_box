import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s34527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 127557308317776) (lf 57349)) (node (lf 97318390292621) (lf 1144027563506122792) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551622) (lf 1728702) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224444023324234301610) (lf 792723705108496420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 122606285029384) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 1098966279136378888) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 16375873652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114910844559503) (lf 1117002671837872200) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819341483) (lf 116009215361044) (lf 12819341483) (lf 12819341483)) (node (lf 1728715) (lf 6125057699778824273932) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 8560090982201348735014) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2342938) (lf 15033794656) (lf 2342938) (lf 2342938)) (node (lf 125908377215173) (lf 14161330214) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 8560081961807954444302) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 129754184122416) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 1080973873275338824) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 1098994321514725456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1044926383753330726) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 1062972116733624328) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777863) (lf 6936723444023752441864) (lf 1777863) (lf 1777863)) (node (lf 64329148440629) (lf 7674638258362913259556) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7674638256168252833928) (lf 116557896908816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 116009618112550) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 8707655913298387664908) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 8707908129171172032550) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1044957720908464176) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 129751902421006) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 130853829984306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 7449403407) (lf 7600959383852160712768) (lf 7449403407) (lf 7449403407)) (node (lf 6510223377) (lf 1099009165123027054) (lf 6510223377) (lf 6510223377)) (node (lf 1144046262788374758) (lf 1071953479075741744) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 103915996881045) (lf 950367282910494732) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901717) (lf 8560117987306438590472) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 8560136017098110894116) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925125) (lf 9150395787665754980368) (lf 12147925125) (lf 12147925125)) (node (lf 17047224511) (lf 1826976) (lf 17047224511) (lf 17047224511)) (node (lf 1013431976714698912) (lf 8781587004781436207116) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14020088509751603462204) (lf 8781695107665167712298) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11208507526) (lf 136353267253326) (lf 11208507526) (lf 11208507526)) (node (lf 114912455598217) (lf 1099000916571226162) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 8560027921910960783380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260721) (lf 936853188714823740) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 9371900865823608832078) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322158224) (lf 6493893499862860808200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510992464) (lf 12617777212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398543) (lf 105564055535656) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543157) (lf 1004399483456716814) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 9003074032256896827400) (lf 761883) (lf 761883)) (node (lf 991351) (lf 8781695104366632828964) (lf 991351) (lf 991351))) (node (node (lf 14564139157) (lf 1409064) (lf 14564139157) (lf 14564139157)) (node (lf 106115288670369) (lf 1099000915631702052) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 104464343220238) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 8707709976285125509168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727649128485) (lf 139654620758136) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 950367286131720252) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 9002839851673342902292) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 13960200272) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 9003074085033454960744) (lf 1106053)) (node (lf 130303739125925) (lf 1144030862041055272) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920480632667160590) (lf 1062965523690389572) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13429788193594314408036) (lf 104464611803172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299827) (lf 1004393985495842824) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 6493992579054663139336) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 6936723459416915230756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97317584773261) (lf 1117015865977405536) (lf 97317584773261) (lf 97317584773261)) (node (lf 16845873331) (lf 950356288330924052) (lf 16845873331) (lf 16845873331)) (node (lf 1663131) (lf 8707601870102859120652) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 8560118003799113007142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953329809) (lf 17047060606) (lf 12953329809) (lf 12953329809)) (node (lf 1026930679425286276) (lf 122608298573866) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 8560136005003482988558) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 9002839868166017318962) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 7379562419573154644020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7583965263) (lf 1062977070374420584) (lf 7583965263) (lf 7583965263)) (node (lf 8523751535) (lf 11141382182) (lf 8523751535) (lf 8523751535))) (node (node (lf 1206973497100812292) (lf 1597480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101716973740181) (lf 14161084424) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 91268592222216) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 96768029491236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 12953559221) (lf 122607358967856) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 7231952416195958210572) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 129753513033766) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348921001831055364) (lf 138551351017536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 1098994319367241776) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 792721505279934484) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 103366441533496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 9371846814931498893376) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192721) (lf 16376389748) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983758) (lf 846774597218435122) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 79174434898054) (lf 15033720928) (lf 79174434898054) (lf 79174434898054)) (node (lf 6936804533563976614036) (lf 1062965519932293132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 8560136001704948105224) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 1044939578161299492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087049461892) (lf 9298023783451228373008) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187618913452080) (lf 1004400584444756004) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 8781713105571002810380) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 130853293113386) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786663461) (lf 131955623329876) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 950367285863284792) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 91269397528596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 107764756545596) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 131953275011216) (lf 9298167936022699835476) (lf 131953275011216) (lf 131953275011216)) (node (lf 1080987069898621072) (lf 6493920521460625080328) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488242360368) (lf 13154648132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398537) (lf 138551552344104) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120705081) (lf 1004403881503293454) (lf 8120705081) (lf 8120705081)) (node (lf 1007691) (lf 720654015100207116) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 129753378816036) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 13825065000) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 1004399485067329574) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925315) (lf 8560027918612425900046) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 12752126000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31339370061833) (lf 900825483422728232) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529797) (lf 1062972120223285308) (lf 7315529797) (lf 7315529797)) (node (lf 1925227) (lf 9002857866071852417044) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 16376119412) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 9003083094431732973676) (lf 1597573)) (node (lf 97318390243469) (lf 1144037459110920232) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 14161576004) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 11007164452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 950360685572194312) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 7231862342004387381256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 8781397866791225835556) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 1135043458626453624) (lf 114909770817673) (lf 114909770817673)) (node (lf 12013887643) (lf 950367283447365652) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 8560036924712169029644) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 1071961176059789350) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123158188531856) (lf 116560312827956) (lf 123158188531856) (lf 123158188531856)) (node (lf 5302198343) (lf 1099000916034355242) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 8707745986390446866446) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 9002857882564526833714) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 3288686607) (lf 8855392017465150701620) (lf 3288686607) (lf 3288686607)) (node (lf 44535523123217) (lf 15570985064) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 801737501433020464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79174300680324) (lf 13087703092) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 116009215295500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 6936768480020026228744) (lf 1826967) (lf 1826967)) (node (lf 112434676543674628493180980) (lf 9002812838871671652388) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 927820693310341136) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 116011631378500) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802136) (lf 8560136003903971360780) (lf 193520556802136) (lf 193520556802136)) (node (lf 2056427) (lf 8560090984400371990570) (lf 2056427) (lf 2056427))) (node (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135164195684672269221896) (lf 950360688390766642) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1044923084413141012) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 8707746009480191049784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 9371873836529263165504) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353743) (lf 6493884492663606050824) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 846777895753318456) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113259362508934) (lf 16107724912) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857884217955877012) (lf 14966423564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 8707745983091911983112) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513108) (lf 8707745998485074772004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416376981) (lf 8855364976076177129488) (lf 12416376981) (lf 12416376981)) (node (lf 1441187618913452080) (lf 950367284521107492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942147) (lf 720657313769357326) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 7674647272159237783600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31339370061863) (lf 131956428636256) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 1062965522885083192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 6936768486617095995412) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 8781695117560772362300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289920812058490978322) (lf 9150666047623862812768) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 765699906710355976) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 1062977066146562152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520417992845) (lf 927847081589604387) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524279119913) (lf 950367283044712462) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827037) (lf 8559928838321111941132) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 8560054953404329705510) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 16643981352) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1614019) (lf 116011228774438) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 855775198195269646) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 8560226095687728234544) (lf 3260675) (lf 3260675))) (node (node (lf 89464347826477860678582280) (lf 1080969471201902632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249124504285802479684) (lf 12617146428) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040960235) (lf 114359142055956) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 114362363281476) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 1144050653250650152) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1044957723055947856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 828753601639153702) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 1004417075240370184) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 90169080578056) (lf 974919) (lf 974919)) (node (lf 68727597867123) (lf 93469494558756) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7674566190327676371080) (lf 98965710602256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065187482) (lf 1071972719723921428) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369941) (lf 6936768482219049484300) (lf 8389369941) (lf 8389369941)) (node (lf 1121530463204868280) (lf 107763280150566) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 950362887279837232) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 107764085456946) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 7449485327) (lf 9298167918430513791028) (lf 7449485327) (lf 7449485327)) (node (lf 6510223433) (lf 1099008065611399276) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 882802294725836848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 94567664820356) (lf 13087801408) (lf 94567664820356) (lf 94567664820356)) (node (lf 134702859493557) (lf 950357387305697292) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002143725928598) (lf 8781442887394336833544) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320629) (lf 8707691955289546227748) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243039680132456452) (lf 1134986279256391696) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 139101174472877) (lf 130856044986478) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709622460577) (lf 8707745985290935238668) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347548) (lf 8560172049193664806954) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026919682161262724) (lf 139651399532616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 950367285460631602) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 6567779561946705330196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 127555697705016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 62125695639569) (lf 8265069196502723313736) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 76974940848136) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695761) (lf 1098979474886524984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854093) (lf 16912449603) (lf 26939175854093) (lf 26939175854093)) (node (lf 170432221610034) (lf 1004392886386851854) (lf 170432221610034) (lf 170432221610034)) (node (lf 1777865) (lf 8707908112678497615880) (lf 1777865) (lf 1777865)) (node (lf 9298262528114529304756) (lf 8707800041680603316260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10805747849) (lf 9150666003643397701648) (lf 10805747849) (lf 10805747849)) (node (lf 106115691389105) (lf 1062965521542905892) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 738678309348737038) (lf 1990885) (lf 1990885)) (node (lf 210015244730486) (lf 101166881374256) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 57728185999399) (lf 136355548954736) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1098994319904112696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 6936777493816350752788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244349) (lf 130854501072956) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9731907719) (lf 3506553) (lf 9731907719) (lf 9731907719)) (node (lf 1089970077883973778) (lf 1004379691844468744) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632900) (lf 846764700003172360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1071986464424575084) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 97316511015049) (lf 1080971125838446656) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622837) (lf 1071979316391034894) (lf 16711622837) (lf 16711622837)) (node (lf 1810587) (lf 792721504743063564) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 8560081975002093977638) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 221195) (lf 12886310976) (lf 221195) (lf 221195)) (node (lf 5704851525) (lf 1062965521677123622) (lf 5704851525) (lf 5704851525)) (node (lf 7852597349) (lf 6567833601843698991118) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 114361021104176) (lf 3350935) (lf 3350935))) (node (node (lf 15772000427) (lf 1008919572671741992) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802430476) (lf 116012436930640) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846282987) (lf 129752305074196) (lf 16846282987) (lf 16846282987)) (node (lf 3424585) (lf 129755526299716) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 129756331606096) (lf 90119)) (node (lf 130304007577771) (lf 1080980466318344232) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322785372643846045710) (lf 1827006) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1941613) (lf 801730904363253796) (lf 1941613) (lf 1941613))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864371) (lf 950349690455752712) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 10738532360) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 6272640672762163413028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520417976457) (lf 1117009268907638868) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819341467) (lf 950349691261059092) (lf 12819341467) (lf 12819341467)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 97867675353126) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 19193348110) (lf 16107536496) (lf 19193348110) (lf 19193348110)) (node (lf 117111478853765) (lf 14966636582) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 8707655914397899292686) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 130853695766576) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1117002670294368328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 14161674320) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 1062940782262845478) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1116999919636250640) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1071972718918615048) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 8560036922513145774088) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 8560081973902582349860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 123154966773776) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311925) (lf 122606687879206) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553499295956) (lf 8781442889593360089100) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599027) (lf 8781695105466144456742) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1062965522348212272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 1360147563826987022) (lf 7822320312737077985344) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 7583965201) (lf 15973638254) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913796814) (lf 1098975076840013872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647183) (lf 14228414548) (lf 647183) (lf 647183)) (node (lf 134702859460773) (lf 950373879980359692) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 101164197019656) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 8707709969688055742500) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 9297969740255699828752) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 950350791846445092) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 114358605185036) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245805) (lf 9003056036550084984874) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15436406946) (lf 138552290541646) (lf 15436406946) (lf 15436406946)) (node (lf 128107668906181) (lf 14161428530) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 9002749779680795328532) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 12752224316) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 132503030833297) (lf 8855446074954330406990) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360086160) (lf 6567680476157833232392) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488510992432) (lf 130854635700334) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175837705) (lf 116561319460904) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 950357387439915022) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 129751499767816) (lf 680011) (lf 680011)) (node (lf 1040503) (lf 127554355527716) (lf 1040503) (lf 1040503))) (node (node (lf 12416458889) (lf 12080021544) (lf 12416458889) (lf 12416458889)) (node (lf 869299194305118384) (lf 14161313828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1062937482520002574) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 8781496952580097933360) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31338833158153) (lf 139654889193596) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 950373883201585212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117020816129425608) (lf 101165002326036) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 15570813032) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 129757942218856) (lf 1138821)) (node (lf 130304812884139) (lf 1080987063388209192) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 1062972120760156228) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 1044925284241702948) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 1004396184519131144) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 6789140484234552836104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 7674593222366639472676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114909770817677) (lf 1144037463741677664) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819259563) (lf 950360686377500692) (lf 12819259563) (lf 12819259563)) (node (lf 2056347) (lf 8781388846397831544844) (lf 2056347) (lf 2056347)) (node (lf 136905641107641) (lf 101166210285606) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813457) (lf 105565196386356) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 1004410480452206634) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 103363622961166) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 101167015591986) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 8265006135112823734324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465169) (lf 1071984268823871592) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 792727003643379754) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 1409187) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 14966390792) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 8560054936911655288840) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 6789203550022498926628) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 116010826072120) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7674674273965792755724) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 130853024677926) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348927598900822020) (lf 139650862661696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852041) (lf 1099000916437008432) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 801728704534691860) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 936853188446388280) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 3288670225) (lf 7822347334334842257472) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573321) (lf 5239505895649074839560) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 1044932980823097394) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 15033172035) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759972) (lf 1071972719187050508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368585) (lf 103363220307976) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 12752027684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237139) (lf 7600959357463881646096) (lf 1237139) (lf 1237139)) (node (lf 175926223011896) (lf 950360687451242532) (lf 175926223011896) (lf 175926223011896)) (node (lf 876647) (lf 129751768203276) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 134151828045866) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31338833174565) (lf 136353669906516) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 950373882933149752) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487591464) (lf 93468420816916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326259) (lf 8560226102284798001212) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564863632) (lf 9150666041026793046100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 696403) (lf 81372987424776) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 1062963872007028816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605750796) (lf 139651063988264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8120639529) (lf 950362884998135822) (lf 8120639529) (lf 8120639529)) (node (lf 614427) (lf 6051171644292049518604) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 130852890460196) (lf 17114783987) (lf 17114783987))) (node (node (lf 972865490509791368) (lf 14227767336) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869298094524989600) (lf 950357389050527782) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925283) (lf 8707601871202370748430) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371))) (node (node (lf 57728186064937) (lf 927847081589604392) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436383245) (lf 1071972722408276028) (lf 5436383245) (lf 5436383245)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8560226106682844512324) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 130857722298476) (lf 1138823)) (node (lf 130304007577765) (lf 1117024657037197352) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 14966882372) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 765703206855852070) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 950362884595482632) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 91270471270436) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559497) (lf 1144050657881211000) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845791403) (lf 1044951121959649300) (lf 16845791403) (lf 16845791403)) (node (lf 794717) (lf 8707610877302113878028) (lf 794717) (lf 794717)) (node (lf 1121531563521802424) (lf 12752044070) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 303139) (lf 123157382692916) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 14161362986) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 107761669537806) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 103366038880306) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 7449485355) (lf 9298113875234985246772) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192783) (lf 15571083368) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 828759099197292592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 122606285062156) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 7231916385199915925512) (lf 2023623) (lf 2023623)) (node (lf 112434676557187076642734132) (lf 97867541135396) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1243022085866012676) (lf 1008885487810969616) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091053) (lf 116012436684880) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802128) (lf 103363488743436) (lf 193520556802128) (lf 193520556802128)) (node (lf 2072701) (lf 97867943788586) (lf 2072701) (lf 2072701))) (node (node (lf 810742502000967812) (lf 131954818023496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485861384) (lf 950362887414054962) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1098966279941685268) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 107764488110136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 7583703057) (lf 8855392024062220468288) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 7231754255613330292744) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 936849888300892216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113259295359110) (lf 16644333688) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002857885867424645268) (lf 950340894765252622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711950553) (lf 107761266884616) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 8781532974780047196196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10805764233) (lf 9298086833846011674640) (lf 10805764233) (lf 10805764233)) (node (lf 106115691421881) (lf 950373881590972452) (lf 106115691421881) (lf 106115691421881)) (node (lf 106994141370981130044981282) (lf 6493920524759159963662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139544861982818492) (lf 97868346441776) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 1062972119954849848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 7674638249566820237332) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506487) (lf 127555966140476) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 9372026976508780085344) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 792721504474628104) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1071984265401319528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97316511015053) (lf 927847081589628992) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023593) (lf 1004417075643023374) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 6789194543922755797030) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878685320413320) (lf 16912449576) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630403) (lf 950367284655325222) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 7674611224670521081870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8707800048277673082928) (lf 3285391) (lf 3285391))) (node (node (lf 1400875) (lf 1135012667535654952) (lf 1400875) (lf 1400875)) (node (lf 12249052440094292082700) (lf 14161510460) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846266603) (lf 127553281785876) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 9003056050843736145988) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 900818893063913524) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1062965524495695952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 846768000148668454) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 1044951121154342920) (lf 64325255864341) (lf 64325255864341)) (node (lf 1540295949653000262) (lf 6272640657369000624136) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 66528306159701) (lf 6567833613938326896676) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7674638247921714299016) (lf 105562780467216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004373065121946) (lf 1098994317488193556) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1024093) (lf 7231916387398939181068) (lf 1024093) (lf 1024093)) (node (lf 8523849851) (lf 8560226090190170095654) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 1004406082808283184) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8707908115977032499214) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 114361155321906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 2886000655) (lf 9371954894725486215220) (lf 2886000655) (lf 2886000655)) (node (lf 7583965257) (lf 1099008066416705644) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 936845490254381104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 950360685840629772) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 9002803816279254106120) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 9002839860469435924516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 1143993478645350416) (lf 12147925139) (lf 12147925139)) (node (lf 139100905971885) (lf 130856850292846) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714764496) (lf 107761535320076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347516) (lf 8560226092389193351210) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 116562057658446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 1044951123972915250) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 6789140490831622602772) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 9003074058645175894072) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 8855365006862502707272) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 5460875831733246869512) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695729) (lf 12349341752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898509) (lf 16913031292) (lf 44531361898509) (lf 44531361898509)) (node (lf 1396180759429398566) (lf 950350790370050062) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 2040025) (lf 8781695088973470040072) (lf 2040025) (lf 2040025)) (node (lf 9298276040562678857908) (lf 8781587017975575740452) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416458901) (lf 9298239956233342550032) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389089) (lf 1071972720797663268) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 747685508603494414) (lf 1876163) (lf 1876163)) (node (lf 210015244730478) (lf 7231970450385677025328) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 57727112241161) (lf 138554572243056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 14161477688) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 9002812830075578630164) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277117) (lf 134153036005436) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 950337595827666952) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 936836692550746120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 1099008062188847212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 1098994317085540366) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 936836692819181580) (lf 1827019) (lf 1827019)) (node (lf 113643491687329514818043960) (lf 8707655927592038826022) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269907) (lf 13423181896) (lf 1269907) (lf 1269907)) (node (lf 6778593349) (lf 1071972720931880998) (lf 6778593349) (lf 6778593349)) (node (lf 7047258181) (lf 6936768483318561112078) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 8781695110963702595632) (lf 3514795) (lf 3514795))) (node (node (lf 1053936882281627786) (lf 1080977167783411752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 130856045232238) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 130851816718356) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 130855037943876) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 130855843250256) (lf 155659)) (node (lf 103915460059301) (lf 1117009263874179112) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551566) (lf 950373883738456132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 828752502127525924) (lf 8389533805) (lf 8389533805))) (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834789) (lf 1004392885984198664) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330671253) (lf 6125057697579801018376) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 6494001601647080685604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 97316510998665) (lf 1135023667417153620) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685041835) (lf 950350790772703252) (lf 12685041835) (lf 12685041835)) (node (lf 1728667) (lf 7674584201973245181964) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 855785095410679846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2342926) (lf 16644407416) (lf 2342926) (lf 2342926)) (node (lf 1026937276696404162) (lf 1004399485335765034) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 96766553096206) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 134152230699056) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1117015864433901664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 14966980688) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574823) (lf 1071947981517602854) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957195) (lf 1144021517400522768) (lf 1140957195) (lf 1140957195)) (node (lf 103916265447603) (lf 1071979315988381704) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777815) (lf 8707610875103090622472) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 8707655926492527198244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 131951059927056) (lf 3422724115) (lf 3422724115)) (node (lf 173727132655668) (lf 122606956314666) (lf 173727132655668) (lf 173727132655668)) (node (lf 1843423) (lf 96766418878476) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 9003056034351061729318) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773132748219717271556) (lf 131954281152576) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729796874309) (lf 1062972119417978928) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 738678309751390228) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 8707709980683172020280) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 1360147563826954254) (lf 8855337980866691924032) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 62128917192777) (lf 15973736558) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 11812470832) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460757) (lf 1044951121422778380) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 7231970428395444469768) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 9002857874867945439268) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295670933) (lf 7600923328666862616592) (lf 14295670933) (lf 14295670933)) (node (lf 35738222010417) (lf 1004393987374891044) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 8707908114877520871436) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 127554758180906) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 126455045701766) (lf 139651802185806) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502109321) (lf 14966734898) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 90169885884436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 7674728343549600366652) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607889) (lf 9371954909019137376334) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670224) (lf 8707502788712033533960) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 1556640) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44531361882121) (lf 123158389325864) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639541) (lf 1004400582968360974) (lf 8120639541) (lf 8120639541)) (node (lf 1007699) (lf 130851011411976) (lf 1007699) (lf 1007699)) (node (lf 16712130803) (lf 8781713118765142343716) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139169) (lf 12885426216) (lf 14564139169) (lf 14564139169)) (node (lf 869299194305118368) (lf 14966620196) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 1071944681774759950) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 103365904662576) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57728185999397) (lf 136350985551912) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 1044951124644003900) (lf 7315480645) (lf 7315480645)) (node (lf 1117024664621465800) (lf 7674692292762348781588) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440961) (lf 15839248492) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 130857453863016) (lf 1204357)) (node (lf 130303739125901) (lf 1117015860944044072) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858300559) (lf 1071972722945146948) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 1071946882005975076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 1004399483054063624) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 6936714436824497684488) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559501) (lf 1117024662070427760) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819194011) (lf 950362885400789012) (lf 12819194011) (lf 12819194011)) (node (lf 9224371956932425629850) (lf 90169349013516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 8560136018197622521894) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15101075617) (lf 109963242962996) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276495052932) (lf 1044957720505810986) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 1071961174449176590) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 7674692309255023198258) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 9371810779537410097204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 1071984269629177960) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 1044928582776586282) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743109) (lf 1597612) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996995749) (lf 1004380791624548364) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827015) (lf 6567833598545164107784) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 6936777502612443775012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 810727101253877776) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 116011094507580) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 8707691942095406694412) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089211) (lf 134151559610406) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499013) (lf 113263120072776) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 14161412144) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 828750302298963988) (lf 15638257831) (lf 15638257831)) (node (lf 3457321) (lf 12752191544) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 7583703081) (lf 8265069192104676802624) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 720652915320127496) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 1098976176351641650) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927820697673220230) (lf 15033983072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759956) (lf 1071979316256817164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885013) (lf 1044939576282251272) (lf 16711885013) (lf 16711885013)) (node (lf 139104664330421) (lf 7674728330355460833316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237127) (lf 8855337954478412857360) (lf 1237127) (lf 1237127)) (node (lf 175926223011888) (lf 1004406082002976804) (lf 175926223011888) (lf 175926223011888)) (node (lf 942187) (lf 130851279847436) (lf 942187) (lf 942187)) (node (lf 1139548161054572732) (lf 6789203556619568693296) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 1004417078461595704) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205353373736) (lf 6567833605142233874452) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359031) (lf 8781587031169715273788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 131954281685136) (lf 9298239993616737894484) (lf 131954281685136) (lf 131954281685136)) (node (lf 1745107) (lf 738678308946083848) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 1071971071261786192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750792) (lf 109964250415176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953542185) (lf 116011228577806) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007643) (lf 6493893502061884063756) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 134151425392676) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878685320429716) (lf 15033172008) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 565315) (lf 950360687585460262) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8781388847497343172622) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 8560172052492199690288) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128457) (lf 954868679756480552) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315529741) (lf 1098994320172548156) (lf 7315529741) (lf 7315529741)) (node (lf 7315742763) (lf 12751896596) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 134156257230956) (lf 1204359)) (node (lf 103915728511117) (lf 1135039055815114792) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532717199) (lf 1044949469739245648) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 792724804620124198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 64325524332597) (lf 950367282642059272) (lf 64325524332597) (lf 64325524332597)) (node (lf 729159) (lf 8707601867903835865096) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 7674611236765148987428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114910844690577) (lf 9664004112) (lf 114910844690577) (lf 114910844690577)) (node (lf 855787295240175770) (lf 1062965520469164052) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 91268860657676) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 8560172046994641551398) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 14966669354) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 8781587005880947834894) (lf 15906676901) (lf 15906676901)) (node (lf 3326229) (lf 1044939579100823602) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 3288653839) (lf 8855446060660679245876) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412305) (lf 1071986467847127148) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 846773497706807344) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 94567664820362) (lf 12886237248) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702322573461) (lf 1004393985764278284) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 7674638242969750470664) (lf 1630359) (lf 1630359)) (node (lf 139104933028083) (lf 6936804524210208047140) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645083369476) (lf 1080943082922639376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557138605) (lf 127558315409512) (lf 106115557138605) (lf 106115557138605)) (node (lf 193520556769360) (lf 12751831052) (lf 193520556769360) (lf 193520556769360)) (node (lf 68727732084797) (lf 103365502009386) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026919682631049378) (lf 136352864600136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147973) (lf 1004406082942500914) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 10738630676) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 8707800052675719594040) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 35737416572945) (lf 9371900858127027437632) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 8559919828922833928200) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913457) (lf 1044936279357980728) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 3825623079) (lf 122606285078542) (lf 3825623079) (lf 3825623079)) (node (lf 1843417) (lf 8560226073697495678984) (lf 1843417) (lf 1843417)) (node (lf 9298276040563618382004) (lf 107763145932836) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12416458903) (lf 9150539902853831098384) (lf 12416458903) (lf 12416458903)) (node (lf 106115691421873) (lf 1044951123033391140) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892581) (lf 8707529813608332689422) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 7674674293757002055728) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 138553498501216) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 1071972722139840568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 96766955749396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 9003074060844199149628) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083120300038) (lf 3449251) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 9298276037806919712880) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 801728703729385480) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1099005863165591656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114908697059469) (lf 1080969471201902627) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 1044957718626762766) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 81373255860236) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 6936768496512700645414) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 17046683688) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1044951123167608870) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8560054940210190172174) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8781587024572645507120) (lf 3293443) (lf 3293443))) (node (node (lf 1342130965958639626) (lf 1144019866924613672) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124497688330010636) (lf 14966816828) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 15906726091) (lf 8781713109969049321492) (lf 15906726091) (lf 15906726091)) (node (lf 3375433) (lf 127556503011396) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 1008905284121002036) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1062972121565462608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399415980) (lf 882796797167697958) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1044957718224109576) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777875) (lf 6494001586253917896712) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 6789194542823244169252) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7674638256168252850316) (lf 109960827043856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126003272882405530) (lf 14161182740) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 7674638245168773726220) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 9002947947960004640806) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 950367285326413872) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 8781713106670514438158) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 127555295051826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 7449436199) (lf 9150666023434607001652) (lf 7449436199) (lf 7449436199)) (node (lf 5436416017) (lf 15839420524) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452495) (lf 1044931881311469616) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139279) (lf 13423370312) (lf 139279) (lf 139279)) (node (lf 134702591025317) (lf 1004403881369075724) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 96766150443016) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 101166076067876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 1116987275252531216) (lf 14295408787) (lf 14295408787)) (node (lf 1135012671898681516) (lf 134154579869812) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8302034753247350751392) (lf 8560226075896518934540) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675216444) (lf 8781587021274110623786) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 1062965522482430002) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454243881) (lf 6936714443421567451156) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 129754720993336) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333628944) (lf 8855446071655795523656) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353681) (lf 720654014831771656) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 1044938478381236284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854089) (lf 17046986878) (lf 26939175854089) (lf 26939175854089)) (node (lf 170432221610022) (lf 1004393985898496014) (lf 170432221610022) (lf 170432221610022)) (node (lf 761931) (lf 127552476479496) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 9372026932528314974224) (lf 12416360585) (lf 12416360585)) (node (lf 106115691323553) (lf 1071979317867429924) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876131) (lf 792721504877281294) (lf 1876131) (lf 1876131)) (node (lf 210015244697710) (lf 7674692308155511570480) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 31339370061861) (lf 139654083887216) (lf 31339370061861) (lf 31339370061861)) (node (lf 647243) (lf 14966784056) (lf 647243) (lf 647243)) (node (lf 9150666052579048063176) (lf 97866467393556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309885) (lf 936856487383924804) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286643) (lf 1004380791356112904) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632852) (lf 1044923083607834632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 15839002732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97317584773263) (lf 1144021520621748288) (lf 97317584773263) (lf 97317584773263)) (node (lf 136352328261812) (lf 14161133582) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056415) (lf 1044923083876270092) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 96768163708966) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269899) (lf 13825835086) (lf 1269899) (lf 1269899)) (node (lf 5704818693) (lf 1071979318001647654) (lf 5704818693) (lf 5704818693)) (node (lf 7047258149) (lf 7231916388498450808846) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 127555160834096) (lf 3211529) (lf 3211529))) (node (node (lf 97318390292645) (lf 1117005965339246632) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 130856850538606) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787)) (node (lf 3490121) (lf 134153572876356) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 134154378182736) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1135023662652096552) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182758518798) (lf 1044951125180874820) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389501029) (lf 846766900637040676) (lf 8389501029) (lf 8389501029))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 33538661834773) (lf 950350789967396872) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 6272631650169745866760) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 6789149506826970382372) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114908697043081) (lf 1080987068958376032) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685041819) (lf 1004396185324437524) (lf 12685041819) (lf 12685041819)) (node (lf 2056395) (lf 8560027917512914272268) (lf 2056395) (lf 2056395)) (node (lf 136905641238745) (lf 7674674288259443916838) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 19193348110) (lf 16912842876) (lf 19193348110) (lf 19193348110)) (node (lf 954873085387358340) (lf 1004403883382341674) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 97866064740366) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 6936804531906789441586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 1117024660526923888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 1062977069569114216) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574799) (lf 1098969579281874982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957189) (lf 1335336) (lf 1140957189) (lf 1140957189)) (node (lf 101716973740197) (lf 1098994316682887176) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 8781397851398063046664) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 8781442902787499622436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 173731159187508) (lf 116010289201200) (lf 173731159187508) (lf 173731159187508)) (node (lf 1827023) (lf 97865930522636) (lf 1827023) (lf 1827023)) (node (lf 2072827) (lf 127554489745446) (lf 2072827) (lf 2072827))) (node (node (lf 10773348927599102173218) (lf 136352327729216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535120437257) (lf 1071979318672736304) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 747685509006147604) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 9002857885863061717048) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 9298059838636526469184) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 16376291444) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788341966) (lf 828760198708920370) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113809185431687) (lf 15033172003) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 1044957718492545036) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 7674692286165279014920) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 103365099356196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283269) (lf 8265006115321614434320) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187618913452080) (lf 1004399484933111844) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876645) (lf 127552744914956) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 129753781469226) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 126455045701766) (lf 123159530176596) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595131529) (lf 116011228921912) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 6789149498030877360148) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 8560172059089269456956) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 105564995944592) (lf 9372081009808703979598) (lf 105564995944592) (lf 105564995944592)) (node (lf 8855446076609906933904) (lf 78074452492296) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 1044942876427747396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398541) (lf 136352529055784) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543145) (lf 950360685974847502) (lf 4362543145) (lf 4362543145)) (node (lf 679963) (lf 134149546344456) (lf 679963) (lf 679963)) (node (lf 17114800375) (lf 9003074047650059616292) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139145) (lf 13422362664) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305052832) (lf 1004396186532397094) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 10738581518) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 936853187909517360) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 57727112224777) (lf 1008905279020367912) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 1062965523153518652) (lf 5033730061) (lf 5033730061)) (node (lf 1117024664621449416) (lf 8560136008302017871892) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473729) (lf 15973466222) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 134155988795496) (lf 1335429)) (node (lf 103915728511141) (lf 1135030259721961512) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1098994320709419076) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639725) (lf 1098968479770247204) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 950357387037261832) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 855774098280972296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8707610890496253411364) (lf 16443662515) (lf 16443662515))) (node (node (lf 97317584773257) (lf 1144046259834699888) (lf 97317584773257) (lf 97317584773257)) (node (lf 16845889707) (lf 116011228626964) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 6494001588452941152268) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 103365233573926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123708011454609) (lf 113261777895476) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 1071979318270083114) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 12751847438) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 8560136024794692288562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 3288686631) (lf 8265096207105371308084) (lf 3288686631) (lf 3288686631)) (node (lf 62127843434569) (lf 1099005866588143720) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834702) (lf 11409817642) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 774698310208405636) (lf 12080930868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460787) (lf 950340894631034892) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023647) (lf 6789194527430081380360) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 7674647265562168016932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7748434236364146507923) (lf 864770297587630096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 14966833312) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 101164465455116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056435) (lf 96768432144426) (lf 2056435) (lf 2056435))) (node (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 14966718512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 846764700808478740) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 7674728341350577111096) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3260781) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 9298086860234290741312) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 6124949611188743929864) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 11946688562) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113259362508938) (lf 16107462768) (lf 113259362508938) (lf 113259362508938)) (node (lf 9002839869819446395028) (lf 1098994316951322636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777877) (lf 12751798280) (lf 1777877) (lf 1777877)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10805764245) (lf 8265069165716397735952) (lf 10805764245) (lf 10805764245)) (node (lf 175926222979120) (lf 116011228758052) (lf 175926222979120) (lf 175926222979120)) (node (lf 876611) (lf 134149814779916) (lf 876611) (lf 876611)) (node (lf 1139548160517701820) (lf 6936777509209513541680) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241189) (lf 139652204838996) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 1044951124375568440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 6789194534027151147028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 114361826410556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 9372026969911710318676) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 747685508200841224) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 13959954512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 136352529481848) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023605) (lf 122608298344462) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696388744587329562) (lf 7674485122781442850828) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 1144050661371822310) (lf 6494019617145101828134) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 972878684649324680) (lf 16107044904) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 581699) (lf 950362886608748582) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 90169483231246) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 107763951239216) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999369) (lf 1008911876090232872) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315431437) (lf 1099000917242314812) (lf 7315431437) (lf 7315431437)) (node (lf 7449960491) (lf 107762072190996) (lf 7449960491) (lf 7449960491)) (node (lf 3227973) (lf 8781587035567761784900) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 134156391448686) (lf 1335431)) (node (lf 130304812916909) (lf 1135043453861691432) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1044951125986181200) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 801732003874881574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 950373879711924232) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 8781388844198808289288) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 8560054952304818077732) (lf 2007157) (lf 2007157))) (node (node (lf 6493974569610265067656) (lf 11543904272) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065187498) (lf 1062972117538930708) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 8560054939110678544396) (lf 761941) (lf 761941)) (node (lf 1121531562716496056) (lf 8707745999584586399782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 352291) (lf 136351522422836) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 1004403883784994864) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 9002947934765865107470) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 12752142386) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 7449485351) (lf 9150593965840568942644) (lf 7449485351) (lf 7449485351)) (node (lf 62127843434513) (lf 1071986468652433516) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 104465417109552) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 94567463469188) (lf 12885450816) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447589) (lf 950356287794053132) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023575) (lf 8560081958509419560968) (lf 2023575) (lf 2023575)) (node (lf 136905641320661) (lf 8560118002699601379364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 1116971880478474256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139101174472885) (lf 129756533358700) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 8560172032700990390284) (lf 123709890896033) (lf 123709890896033)) (node (lf 68727329366077) (lf 12752076842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 138551887888456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 116011228872754) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 6493992585651732906004) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 114361557975096) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 8707493781512778776584) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1062950677867495480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 170428060811302) (lf 950349690858405902) (lf 170428060811302) (lf 170428060811302)) (node (lf 16711885001) (lf 114358336749576) (lf 16711885001) (lf 16711885001)) (node (lf 9150688575524852891828) (lf 8560226089090658467876) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416376969) (lf 8855446040869469945872) (lf 12416376969) (lf 12416376969)) (node (lf 106115691421857) (lf 1044957720103157796) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 81373390077966) (lf 1925349) (lf 1925349)) (node (lf 1720444884832141422) (lf 8560118009296671146032) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 31338833174537) (lf 139653010145376) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 1071979319209607224) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 6789203541226405904404) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178813) (lf 129754989428796) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205152083120300036) (lf 3473785) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308920467) (lf 950336496316022792) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 828750301493657608) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 15570567272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520417992841) (lf 1080969471201927232) (lf 88520417992841) (lf 88520417992841)) (node (lf 136902151184565) (lf 1062972117136277518) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 747685508469276684) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 7674638259462424887334) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 221203) (lf 12081004596) (lf 221203) (lf 221203)) (node (lf 1613893) (lf 1044957720237375526) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8781415869095107444750) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 9002947953457562779696) (lf 3318163) (lf 3318163))) (node (node (lf 11611234443) (lf 927851479636181032) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802479628) (lf 116011631624260) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15906726059) (lf 9003074038853966594068) (lf 15906726059) (lf 15906726059)) (node (lf 3408201) (lf 8781713136357328388164) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 1116991675178090548) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1071979320820219984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399366828) (lf 936839992696242214) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 1062965519663857672) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827033) (lf 6789149491433807593480) (lf 1827033) (lf 1827033)) (node (lf 68727329415221) (lf 6936768495413189017636) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7674638256168252850312) (lf 113259361976336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004372394033306) (lf 122606553661476) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 8560081960708442816524) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 114360350015526) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 950373882396278832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 9003074035555431710734) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 129754318340146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 7449436175) (lf 9298239976024551850036) (lf 7449436175) (lf 7449436175)) (node (lf 7584096337) (lf 15839518828) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 1062946279820984368) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301739535) (lf 13825761358) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025301) (lf 950362884863918092) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 97865662087176) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 7674692301558441803812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 8264952072126085890064) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 1728672) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764448) (lf 8707800028486463782924) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050138345532) (lf 114360618450986) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 335911) (lf 131955220676686) (lf 335911) (lf 335911)) (node (lf 128107132035269) (lf 1098994319501459506) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 7674584206371291693076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 134152767569976) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766673) (lf 8855392031758801862734) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670280) (lf 6051171642093026263048) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 1098981673909780540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361898505) (lf 17047249022) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 1004396184921784334) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 8781713103371979554824) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 8707908128071660404772) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563844233) (lf 9298275985030361579536) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171361) (lf 1098994318561935396) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925351) (lf 801728704132038670) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 8560136023695180660784) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786647049) (lf 138555109113976) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 116011228954684) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 6936804515414115024916) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 1071971073275052112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579237) (lf 950340894362599432) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 1062937482117349384) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 15973220462) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114909770817679) (lf 1008916280780783688) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819341491) (lf 14966439950) (lf 12819341491) (lf 12819341491)) (node (lf 1826971) (lf 10738565132) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 6789203551122010554406) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 19193348110) (lf 14228488276) (lf 19193348110) (lf 19193348110)) (node (lf 97926681115941660810297348) (lf 1098994318696153126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 7674638246268285353998) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8781713125362212110384) (lf 3227913) (lf 3227913))) (node (node (lf 103915728511147) (lf 1135020364117164072) (lf 103915728511147) (lf 103915728511147)) (node (lf 61028197523471) (lf 134154580115572) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 747687708834709540) (lf 15772246187) (lf 15772246187)) (node (lf 3375437) (lf 8707908152260916215888) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p34527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452e292914aa2ef11f44098819110620d4438888d110e1bd43ab864d0e7145d62e58870a2e701fc03c8024a2e309941b5516f8d521be28b6c6df219d45ae235837908f145a644587cca0d741ac3e65167a1e621ba40dc88b1036126a8b2c6eb0dda15ca8b1c7d7064d458627690ea891f133c247515f8a4a115c268853aa2bb0a1470247eb8fda1faa8adc24f069d4566448880b90be202a8abc7210ec5455636685210e99454e35286f8a2a30cdc17a836aa29f0cfc1968366a29b1d6487a8530a29711742a05149828a123a8a3c4c70b7e1bf2296c4c3088a14b28a2c4710a19450e2d685e0a283406c012513f8c8a2cea89ec455083d447e196911ea277182c3928748a273163c0da5123a246060289bc4490a6544d6290848ea26742ec1a6508d88da42323cfc7ed0f3d44c67288e5f0532381a897c0830bc144b6285874ca2570a7c759512985b2449e43a87d0a24b1ba43728572a24705cc87550b1a1620602890c88311021cfa88fc7270e9943963f087e90f2f222c41a8797106606042708530a15b43948754867a15a2222357c6af0fb221b443350fba1f61e5a88ec4130c85446e39587290ae5446623887290d291e4e2368792a22f11b4247511588da122a889c835106544461c880c307ba1022887c5f10cda427a886c29d1ba9442e28f874ca213093c1a650c18baa430281ac5a70b1240d2883c0bd0309441635c86c50ae5440e128834ea2031b9c29486b50d7a1c843b090ff8c6218d42b950fd89b605b287dc88b105543a629290e88fab1fb43ea50f9a03a0d2c41988350fd143de26b85db0e2d432e8658812a1eb20ac879c88b111143c638d901d1056222c44490eaa1df1c6c87550ed90564072875c6e30eb143a6266851d0a7d439e3ac90e59112222c871c7e106954386314875aa1a7145485490cf1102125c86950df8dc6433a862c52521894376128834ca1b70e541eb50d99106220286bc3b321ab204c3fbc8830fed434e441882d0a61205643a8814a1a311ac25e847d0b9a4072867c71b21521d64866c8812197220c44650c98e5a1b9c863c529067e1d8a862c4d32171430e2d38760901b203444050c18dce14a42e785730e5618c43b050bf88da1b0c2fc8572a17b1ad435e8572a1771fa40c0879d906a1e7285cc51f0a7d42de25b8712a16b1be4859c833106a21e2858c34b215f1e5c856c88b0fc142ae29486e70ec542a638d873c8c3f149430f41a9807606a22dbc5b70b6a12e2853c5fd0c814296842868f004615ca0e3c19d0b6e071a057c093015d428e2c485dea143162c2ef509f8b12186a84ec5910e9902e613280b5816a002c05c504f8b6617f4827509b896e05ba84cc67b0b1216b42ef509789b61b9c38a50958b2e1b4a849c5f1045542462d6905e8a73128425185388fb721543ed508f8b4e1902846c51d091d422e04c81faa113406c05b508780120322842c1a105561a3c13c47f390521fca841c35904d941e63269078a0cf193483350818732009283fc36d08ee0dfa83ec12b029141ee0c98585053e069a83cc5eb0c1141de04380d9015141d63258618a0e7192c2ef5071899612e2837c58b0bc140d633685e0838f01a40e34719809a40d2388c71109461c62422c86d108941b60be817b00491e1643e8784a0d7222c43750698ace19023b5c76b000d1f0e43d87c290d71ac409b877710d5419e2f5859f109718243a9c553109621ec41c474b8e9613dc3a9438d86e20e32832c0690971418e2d385e090d3169c2ef47738fe2215443441358ee61e4409a50618336011c10d81b2a0bf018c0e24851802a05223bcc77910a120fe0cd804f0b3606e23dac7b50aa61de441f505d86e6019420b85b1073d416e30c90598be617d428648658f8621ec43250578bee07ea3e3c7730f8d41563d78782a0a70dc4027859b071141461b8804f0b360e2a3c9c4cd09211dde3bb87928f5f21ec3d7504f838a004c0fd478990521e22826c7870fdf21b43f7504b8336013c2cd81b6909b21343d2c86d0f4920ee2c0803703551dbe3b7883b0aa541262fe81fa8c3f1474264853c8c3b18742ab861e92bf222c3cb40d18b261d22067c0cf002603424aac68f05661b5a4a5c94b087a10ec2128950929725544a6842912952556221842b14b525064a089550d5a257a6f3d049201d37066f38dc105423b026f3c29f0546379a4f2c9e50b86288a824d0150c9a405a823c09f0a1941162d985f10c91410e1a7904190e621d43f245398a4a14e43b0850708311fee42f87fa8bcf149426884590a7917962f385550bc940fe0ea81c9192540f629284d30a7d40ae293902aa077024c10080ae876b0f0c1da84b8a07317f43215037863a0f66398872f0ae50f4e1ec84a107a540d61b884890b2e0e322fcc5fb0bf21432819c4d902dd40c626c81708b9b20b42e5c883102515162e685450b952036441882c87e70f741f9477b8ef62032817c4d10a4a112c81484f50a7540b6292844b20570e5420f5029872a1494225841aa04f1cb43b250258e4e1d42323cc9d195e076465b46458c8e157c32243178eb205ce3ce8835112505a60b984a502d10c5618b850b0629408e2c585dca043183c30b8572a03f0bf40b6501d897a1444298501b812202542864d03825609e2648c1930351314e6488033005a314a648cd030052324280cc0450161) (ReplayFast.packedGroup 6 0x11e2824c09920914a2e93d90eaa5131b7c3ac52878c5a1d7220ac5f9082a0f8a942c39508354a0e8d491fb0e9917361bc85cca5031b7c8a6527f8722100a93ec043070d49ee44992798f3a061293bc4d30a75173628886a3203a173423c5275880e45643ad527388f6172c416852e8ef71dec43047f7875e1fdc1f852718dbe49be38d8758a4db1814333526b8b761c52934c5970711499e8ba8478a4cb147c2a046db8c56101a36ac6db0ab21b52931c4d30a85498629785cd08f9497e2d981c4a4bb134429d525b8b1a0e22929d2530de9496628e84c90a75495e3028660a4ab013c2cd81baa4a712641d752518c72493e3908760a447488c3b0524d87ba1002925c4b30e2949264028400828f445488b81470711491e2598716a48b01341c452438c521d72920c6270801438687990e0a47f1c6c870521b8b1a0e12907c76d0f0d48261ca83cea3c3147429f513d905643cc81f50d1808642fe2c98388a14b00fc021848ca0f3017c25c504f887e39ba81fc6e30ead222e214860511070fc4200887d900a1ffa43dc6b7217d122e236848a90eb136c907487389b248221d9c4bf076521b612b91e090bf1b8c8d048558a224342429c1a121492126150921a907b149c89e41a98b0e06a241dc57720f120e60cf904e906b074c81f4829832620ea138c19904e107d60cb81f486ff0db41bf41a78326069a0d5c193035511f6235847c88f311ac23c41a58326069240ec83510391ff641a87fc8edb21b43b6478f90da1e3a3bfc86d0efd1e8e43e87a29007217c40147ad90be1eb240fc875103d209e43a88729043220c4104801910620023dbc88b0f6d1f7e3ef88488f0320a43c0479190aa1e42411c87b10451dae43d876a904b21ec4294553907a154a411c8390aa513be41384ee90432094277449b9042126a40fc81f09352076411849a8ee3207424d40078ee2001a3b6c76d000d48f6155923b8d1e04b60968278a34f14848d350c38a52430a85cc5292171422e0cf908aa0bf067482f49558b32255291cc5b32071409e29490268377066c0dd41b9833606e21c2c37107090e2e1b8838a8d2b11c434a412f88e604ba0dac19b036906de0cd81b68367066c0d945418a4a150229fc5250a7d14f6292853c8a77149429d41c5833a07120e1c19d038507060ce81c0892711b4249448d88da1232248c46d09210f8e1ba83e2870f0dc41c3438986e20e2220dc5270835150e2928542873f0dcc1cf41fb833e07ea20ec527083910662938418883f149c20f44218a4e10823b4c5290ed11d8629487608ecb14a43b24279834209e2681c1a11a051d8e29487628ecf14a43b352378e4242aa88cc6eb223142460ce9090a46b052c0b543b3887a0eca919c43f0c0a400a918c395089e0f5a917c61d245b181473e522b87ba0fc2914c4d7244f176c3875167a2ce1be2912c5610bbd469e23686c9234d430e37690c2a4471b2435d90fea443182c8b2521f8b52178a90ec527072a12e290dc29b05463ad290cc4771751485e29284d708ae150a3f6c7ed110d1fde3fb8800a42b12fc40952138b1e1782409c531105a220c409916aa42306fc787520f8dce0be4906c7130e2e1ae4860520b8b82470a904c45b010605ac25a83d6a40f0bac902c6e10df1480e43886f4906720cc41a8879238544e60cd9138a4031b0438951ff90ce0d228fec7e1069947ee39287230ae51fe643a87f8a38f471c38851f78c2247da8fcc3210e9947de3058572a3eb147c8af51f38dfa21bc444c88b11121d628f8c52521711f1643687c4a3df42cc37e51ed8d8247ae17c871087671714037837907654526267914887ef028c1fb51e9900a1fd223dc46b08f5122e24583810c35479e85d8346a3cb188481547d190ea1f448d051e38be245928f0c5c11ef928862e085c51441477e33591dd90e621d442d51db8316179a89ac4cd226947661738257069d475e38b85ab097147468e8870ea3ab1b9c38951d386f20eba8e8c66d05fe1d2a3bac00710521dd28e7c2e7069d45263669148a39b0c540be9049833e41228e5c5890ae5123e2368521091d4726041845b023d471e336874aa38b096472251c38dc20bac37e51c185fa05a28dfc4c50a6146f626c80830242047c04780b7009201148ddc3d1235712d40b548198dfa189c8d588768fdb20d440c478d8fda1e32653ccdb192e073c6534805911620128dcc72706621b043a651b78dbe46da82bc19f20ad46de31486690eba46d68798856a3671b9c88091b18e1e446486051afa2d21f8289ac46d226946b624b82dc86a320dc3f58350a35719a442ec85f10b942de25290b6a3531ba42e7870ea34f0e0424551358d7e44d23e6c2dd0f9a222c3f0834ea29311b42909148a34b125c8d046479df207bc32347bb8fda1eea8cec2f32339468e3f5834ea34306fc16e519f889a40aa8cec249069d466e44887b990be1ee28ccc1f30639462e23691489103462c4405197a1b21f8a8cad1750df104fe0a3813f0049464e2908750a3230eec25c518f8d7615ca85ac4c5203a1aa485a514d8a2a1c6c8a6518d89da1d628bbc51922ed462e4418870a2ef1c6c36f846b09821a8c8bb5189862e06028abc52922ad461e27b84f90631461623586a308f9460e0c09181a15e0d3a8bec52522f945fe20980cea2fb135429f517b90ce0d328bcc0832061)) (q (ReplayFast.packedGroup 6 0x500e9d5874ea803455c37681c2a7ff03cc086841aa7fb131421f9354a7f719b48514097812e03228e6c26f065a1c848e693b7a30e1d3a8e6c7210eca17c4196826f239a4eda9dcd3b90f354f762ca93dd036d4fce2ca81b6a39b4734196872127f61d3c9f9820305ea0d8a9fdc32d04de461a930c4bd24c14736137832d230e47329fcc78d106d4fde17591eea39b09bc196915709461c8491b93150e9e4fcc0cf80d106e212349fa820323994fd6196836702b60d8a9f9c26f065a0c529f8c18d23e106d62cc81b4a7df44ac2ef51e383120d9a068c32d22ae128c3908765246e4c543a780d123c5473619687210eca473418c40d18a421b240689114a7db0a346fe53eb84fe38429a9d3530df94fa60ed8e84a3df13142e091ef0a614f9e17181bf1c314f9600d8148a7c700840119164a7c316540da53df808a05229eec00f002245929edc5b320bd4f662d486eea7af148430886c90e914f5620284dd0a5d4f4e3b287670dda446a9e8c513087e14ba9e7c049279b023c05853cb812602c29e4c68b08261a0a9e3c5130a614f16025804f09194f0e2b185690c854f062ab86428ed31bb42d98768a77f0e041ea53bd818606129a6c6e1098a4d349ddd3270a61488e3a792230e990b6e0ca819905b54ee642e8666a68b132c9a253b7862a0c640be81faa76b145429753b38342067c18a44e38f36202c3cc80bf0722207c2718402a7631a3c9d7c5910da54eb6810874ea75713dc27c831aa753002405853a78b6e07129d2c80526fd4e8e1f08024a74308d416e539f89960f5a9cec2351c494e6e022804909194aae316839107ba4aaa911c7212442488a956c31b255a0c529abc04726ad4e6604780cca18f1cb486353978b924e563ef87aaa727129425a83d4a723159c36b536ba7224dac14582871c0d4e466d58e49053a380a9c7c28905b14e3622d8120a7171be44408740a71313e48c3831b04f2006c0fd53878b9201c49c2c781108d4e0e2098464a70300f4058537f87ba10129bec6150e9d4dee28f9314a6f305ec13c5315a2ae1c84375874d262a1d3a349c69304f1490621d83dd072249022a0c4530a8129863158a60a5f34be437e537789a211641eb53758d4646529b9c4d108b2150a9b8c5bf1ced4dbe30a874aa32b465423c536d8f3a1f4a9b5cdaf050a36929b4c6d51d014d9e8038f9b051a3b729b2c7a50f0d4d8e35286a3145d4d8630a822ca6bf158436b41bb809616640dd535d8c523f9a8dbc5bf236d4d6e30a8224a6b301341c6534b89be14c299ec6e3265f1d7487ad0f50a5d0ee61e483b9097145d62d585a9097111f68ba847ca257162c9974bc197824cf48958f92a67b0a241468ec697833bb49a58fda969b2d345e052b78c524ada5dad33d0a5d2d365a6828917694d5e2ca821f03752f0672f8bc11c994ac626085170d521b8495847ed8fda42a24a1c6a91285459e35287598e36459c3ac53558df24d4e859852ea6a31a44681534f801607ea5f7c7270e9e415c18e4bc1850a383a5dac29f1c052d365a68e4896c311442a04b4d851a381a5a4cb4917de2d341468bb496932d845e0829f16912d86144828516c1415e1069056a69b138426f9188a6970a147d1534983f215ca3eac7d511294d1e26086a30a324ac2894c3a91cd133a63719129111d31766748c5d01c635729a2c395089a0f5a9a1d0e506954d062e28cdca67f0cfc8138639019e02f46c7533d911220aa99dc3630ce21d2a99cc6a30df14cde26b85db079d490e3719242a66b436439e533381320092998c6c10e214cbe2c4874aa65b16ec123866aa65713d429d5329a03a4c9e949882aa64b010c1c640ed80de03b2991c5110a5d4c8631c8418a63f094c05e80eca29b1b8c8a6531d8b4e446a98dc5a70b1615ca98cd11b0ec14c5e3e991270f3a45864479160a62b164436b53138b224c462f88572a47f43cc91f52c1817e4b04202530f83be3d62986cf6f08ee3752985c63d0c7615ca984d117222a1d240a190bea60f131c36f930587ba0e4431384011012202c40f889109ca1d5a981c39f09714c061bc8ff8a5ff02fc93f52fd88f245d437a52fb901e1e7c0c152f9903a21e297bd0ef0dc6207c44752f58a3e46e2979c5610da54bc62cb8384a5df02f46c252eda22614c2975c14d01094ba6098816ea5cf12cc1eb52e5872a1062902c2e524094b8e41387f924a54a9e30292a707e14b868898532a443184491052df894612dc0b552dd80920e1a96dc4b702d94b660248597071549ce28884bd08720de493952d78b8a470a96ac0c108054b4e2e28960a5a31b9c38b520d8dce4832967d0fb0a5d4b3639092cb8dce1d8223dc37908f51b6e1c886daa593166c1c652c7896e05c2962c80b10614b0e213924ca58313ac0bf52bf872a119295ec5f10c354aee3569014a3c313248f052b989a2115c2a152b784a6199a95ac80b11221d72959c5a70c85435e1bc851721ae11ea958d19508f94abe0248388a55b1a4c68152ab880245643ab52a9889a4a12953c4e90e714a963938748a5471cb43b152a18ec218840c28405253f202c3cd529d8e364a2a94dc7270a194a6638d8756a52f147c29d529589d21d5a949c95f21e645868b08180a5231c6c36f875686270c4c2864317817a0c5c0c2528f88d60f5c1e9838f06ee1dc42e58478a51b1cb428650d5a1aa) (q (ReplayFast.packedGroup 6 0x69c01680370aea15f42c28581162e08341198b8b160e2e445d5c48926b12c5e58b8c28972b2b44123821b044608dc11c8ab5282e2ab2568cbaf172a08045684b95975e300c2938529174a097c130835d019e44fc5ca823f15fd2e962948340973703bc0674b3b80ba009258bcaa1162e30ec605848927712bde0678afe95e7149c294866d0c89281e10d8b6493fb192ca0149fb8a4e14a44fbc5fd284524ce29385290bfa169c324421b8436081c568421b95a2087c1088933174a086c5cd8b3b0a4e13f427889f713fa0acc4fd87511756040c39b8939017e27fa4fec4ff09fa0c724fdc4b1093e0ac4153816e93ef08444998b3b0a4e2b8407880ce9267087c59d9425140e4c8ca158527095a127c9a681850f36257c405882b126624c44fe8103021603c457b8af30cba10e44fd942d13ed24cea148933285f144c1ee852f092a100aa16c5db07ad50ae2938529140224eca14c10b01e2109c57953238a4a25b2503d425140d284638b87130b9e4412504c4bd2645281e10d852709fe13f4294852509e2127c5038a11140210d418e82b10566445ca148a08940f086c10f84ff09fa14942788a07063a0acc3a8929d141d281e10d821f0a4e13fc27e84f1093e0c7415882b30ea2445c94e89ff140e10d4a14c4bd2646509e87d8184a84b08c45ca54238b661922a10c9ef084e27aaa0fc23516cd24ce29385251266109c498541b8e6e25ca59dcab3040e08445928b2904662ceca0d8b28a83b149c294864b0c89506e118822f15aa4f6c591541980660692a0bc5270132018c0694ec989b61c5a666c293052e3b12647cc8f03ca078c6664c8f9d9207bc647541583c2079c6575413805a3242a08c5f70406422a9cbc59f0afa4e5ca07511d8be216cc337911ca81f00cc648540d8782414a6ebd40d1bae0a74755540d850e0a146dd54098c5a1d6aa02c68f04f1408e2b086b720454f3601e80ef27993a6e14b82811d35296e213843914b5500e2f88618a803106421093f581f611a29f4cdb51c220a5c72d4df19be23b7414b8fb6a7bb133429086bf22294ee61e3858d00860e2a9bdc08310e605ac2eb84b5071a0f4299dc5890b221c3a98ac23904823bda971c4c327694ad62618534a0cf15dc8335241898e16fc97151cd8866189c200d1570eae125c24c852f258a10028abc8911126202c8898401092a14ba7cac62724821b8c95a4e79899e01fc0a1816a993b130c2228bb4944f010c2c683c7071124262fb85950412186a477ce791c82196c73948ed840e011c05b485391a216fc45e40b98e42455c376832d193a02e400f856911da1d3c3a588ef10a60d8c1308a2690a7156c2b48853230d23be8ab86eb246e0cb4476874b193a02e42ad87210e9e148436b851f00321bb436e81c527de0bd428788ef11aa22a49fb88d091df241c48488e50b820bac0df8f0891db327405c837122ae128c25992370e421d9437693fb11da4c542ad85690c360cb400c801f06ea147c321938906ce0d8c0c4816326f523b698a8745193a02e41b88023239a0cb48ab86eb0966128c3908765246e1854336866f26760f3c17a88ed04f23e5496988eea713080c9d55315993a02e48ab872106e215a4011855b065a1bac2518765246e4e2498a8279091a4fd4338861b04060c529c4d1570a52327405c837509521c8428681750c0615a400f8019065a1d9431086ed09660bd41b283630312091c33886430192106c21188d1277206029bdc0c907aa11a420d4c93a6f63adc74681d719254dee9bd81cb03c6328a9bdccc1039a3c22790c85d106135c6290838c993b067c19681a1062932262c985970e951b2e4d985c112cd09a64b785bf12cd034606881e103aa07b464240d18d96079c0e78c9c81731c8419694050aae48dc3b291570dd61bb405c836301a23c846b882690e9a1d2c81082f527111b2e9f48c8884d31c84196855706c60d9c8ab86ed0966128c3b292370b221b2c2cb874f26f6478c27a816307aa09a4321846908364e24112822d0126421e84380b0a7130cb48ab86eb0e424e22790d12b21fe4fba6b8c6ed0dd635c43a585f120424f726b8c599057a1b5a4f2c00d0161034619687210a42455406842698c72118434540b9a8020cb48ab86ed0dd61b743908765246e50142ab912b0172500c134902104be1d3c3a586430a1e147c34b86cb0b2e35c479081bf13c93c866888f2107de3c526b8c32d0e961a5c390874f0a3e143c8ab86dd0966128c3b2923713ca50242e185c1037e249c6b889b4a8131c848ab84b309461d9491b892513b206fc2e289b31ae30f3c20980bd1ae127964b1896f12e225b417293fc84d309a4a00940522ae0cb42ab86eb13ca03448c382790036289e0fd93aa93cb1c843b291570dda155ca018189065a190c4b0912b096648dc365874d0e9613d42ca8593281a27949d5908b0836044c510cc7d1c42073470549e592c228844f28a26a80f380c70b81cf1c9509a6a02826928071c848ab832d0aae1bac3b2867104c2502205cd40304c202e2a01c72122ae501419685570dda12cc3b2940f0e9e13d4a038201065a1c84a01540f8aae185c2c880b50e9a03cc08684f50836190aa06c4b30946113c1e7540b88ee2812a04c74f0e961b2c9c45407a2ae1bb425987210eca02d413293ff0c85501619691570e421d948b285f10bfa) (ReplayFast.packedGroup 6 0x3445cd88351d1a077c6514c1d86e20dcc26c83d498334e4c8184bfd86722fa612f836a861b0c342864bd78e4e1d3a5e9c4cf09192f361b88373010613641e84ba588aa2e925d3c4d926f52e961ba837326412e8630a833b0e952e6e0688cb71d46073477c4b9786e20dcc99b4b8f899a12325c6c2030c352e2e36084db05f24752062c0c507c2106a5c4d4030c3217cc3b04b87888649b23a0c44d2411122628e848c871712241c5473b8e76137c3a04b8589aa42e25c1c51516fb4c9c2994ae18f3e22549434aad955a2e145d3823f15c12da65bb87bc96cf01245aec5930719069e0d38a7d12f12d5e0048b478016034a5a2c1a1033e0c72597c09320ad2c9634a8572950b18042b947bd950a1ef257cd0e5069d2bd602393f295df12f49dd4ae981fa033a572c68d04e12b7e0f0896095bb00cc4754a7d868629f254eca9d03552b662c78ad5808206da568c071158f1e043d44abd8abe186a552c47713992a862c281ab024a1a3454ec7a10f8609c2542ca85153a077c5ab4a8583c22a1254cc03120ed2a361ee871b23992a2e4938a8192564d3449149338066021c475c8e503551ef65a38a8d03ce2e820d3c32f11d6069c15385290f7a13fc27e831892630ac418e41a7834e2b9449947bd8f7a0d02475c933048e069c4988a81151607244754a8b834e24cc5c18a81838607042d6805d15022d5c542c1ed15092a060f081df15a124ce4998a7d974a300a53cc5b3038524ce4998baf06b20d845974933975e24cc5a281a70a4e14a4130864514f229f45458bd716ba2a0461681ef15e62a92540c5ad038a006429385290c8a067427e84fb035e084c2ef8601220a2e6c5404a8b968a2b540d3893314f208fc5c4835d164929f60d38a790a4e14a41308645034629f454c8a8b1542079411f8b8c9517069c293852904c2191454c85ad038a017454581e3154308fc5c34a8b847e2a2a54cca9917ad29e6130825f03fa080c1008a78953307940f18c2d159a2a9253ccb650a4e149453c8bd3157a0fb42328bcc94f3149c29281e503c629e402e81c50b5a2b1c61483ed08ca306253cc5270a4a29e455083ed08ca2a6253ecae915b207940f18af5159a29f2499cb45034e149c294893304c2191456e4ad595aa0d745774add96d22b7457c8b7d04762e3a56ecadd048208f456f4add95ba08fc5b34b6983fa2da45c1824115d2072c56c4b6996fa2f5c0e58b5c92672d140d38ae1172e2da40ec8ba1048208ec5d3893317092d160d385270176033c12f8b97168a2da40eb8b8a973713f42578b9584ea1a525a2cb4515fe2b825c5ca8d01ee2ca25a2caff168a2bd45bbc5ad03852d160f68af314f92bfe03181c095132a245b48a8d039a2d1a544ca890392074c5424a899512077c5a24af780ba0712579c05d03812ab65c58aac95cb2f740f481eb03a22aac6198acd17052b46555805d038a16b46194acd80ba27ee2d681c4926324c4112893313f623a2498c5270a522bcc82288e991d224c45a281e116ed24c60ea81c916ad23a65a38ba1039e2da2471c4fd09e24df20d3c1a712622b341a185270a52238c56887db0f8223a45d74ad1834e0d0c13d8324959b149c06a80bd15ed24c660181a70a4e097c130835d019e24c405e8ad49263149c2948645019e24ec49889350c52030c57c48e984ba192c3228c450a4e14a447448eb968a08dc5ae48e98c5623a2471c32f17e91ef61ad8b40893f0e8422f41a791d6127c19781a701461ef4111830b18051ef63de8ba509fe13f4197831a8f7b069c1018b410f7a04544714a018e3614541ee8427080123ae1978ab491d318a450048e5a6ca02a2471cc2507da30fa3dec5250321127e19784ff09fa14a424f82a70f7d127e19784ff09fa127c5d2831a893f23ac0d6819b065e13f429284f1093e08240fb8751156a0ac4139830b222e2cbc0c88acd01aa00943de88e511d243c44714acd8a4a12c424f819100f205ba55ac4ff09fa14a43df4a81838a00642b948eb865e13fc27e852911d5281e3c480a891d70acc3dfc34106311ef629484b1093e24ec475917302dd086e02e925e834f0cbc56881a70a4e086c06a80dd15ed086e56881a704f6281c01681a50f461ef4293852904361914325825d06860d04601421b8f7e31120d3c7bf15a2091c10d8527034e08941118ab5011e2a040698a8b00c608bc5444ab58a4e14a45569045156a2b7c1178adc956b08c4a0f4aad971e08c457c4a818a4e2e6a233c0d5019d069e3df8ad1034e08345668a790a4e14a48228ab5046a2ab404c8afe834f1efc5688247140e086c13d85270a4a08b404981a70f461ef45408aa5186e2e5457c8bfd15ca2fa4325865b0cba30b460f83cd020e119a5f4c0bd04b92b96294834306812a06049852713f62b94544823514fa033c0788a8095cb27ec5ca8b83046a2bbc1858ae50a520b541a082f515d12e562938aff80b6034a0d3c1a715fe16045f44b178a4e14a432247bf95a2281c5ca87bf18752bfe0c981a9034a069c83d80370afa160458b47bf841a09ec3df8527046e08e489f8aff019e035407a8c1d04b944fe2948343227e0d04577513f8a4e033c07894171645307632b8651183930ee5688b8b1729302e32a8b918b3e17225c5c527046608dc11c8b6715be018c04780d2960f035405847bf83261efc3d281a9034a)))) (q (q (ReplayFast.packedGroup 6 0x81c05754fb8ce21d82821c5c12086470aa7cc59307091fee26387faa9ef1b849c554f584c64e32a79c395089e45ba7cbcf971bda0a2c7654a6984f64d8c3548a68a9d71a5ca7554f188a2496297ec4c125f9200e40183f0a3a710ec8e954ef89a25386225853a87ef0894111860307ed05ce0b99288a5ff414ca708388a4a7061494f92fe8ff711e440b85cb0ff621c492954ed8b821bdaa75d0430df153a618d85ff8bfe0f8a8c0c24f05d24602a73c6a31e45539642c866aa5ff10ac201508d887a0f7497f4a6d8aaa190a51fc4c9211928c65368a31147d538e268839508960f42840c373210153862c98224a9bf110c129877aa9bb13249cd949ea9b709ac7c054c7a3f6531aa24c6df21cd51163c2877c96c3512450a4539a88a21c20bcc63908a22d8429c853a82ef0ddc34b8ee080b3114c30f400780b205dc0bc80070f2204caa6cc6e105d21be2a6bc5890bb95356124825114151f3650786e1049206fc3e654d38d461cf2890c34b21621f8c2769120a9a3061416e94cf846a0d3aa66c24f2301511e28d9446a997113c81554c98852030ca2054c78e9e1d3435d9020a98b202c40b54c38dee477433054678c72519aa60c1210826045aa5fc04728d14bce2aa92f2a97b3e9c14e8eba9baf375c75a8f870516377a536ca310d5229b2a5dc55b0ac6177aa5cc4b928f61bbca45c55529151b2e2b1856d0dde1b2a616c56306e615a41ba8c2ca96f15742b285dea96b15549ac54b384061872a58c05b01914e36041938ca593013c96454af8cde1d82a56cc89070952ae2ab855f0bbd52a615d94a7809606e2a52c3cd0bc9477e21d91dea94745d485154a18382070c03385b6a93f13248469269091152761e090a50711526e393831d165e1d3aa4cd0f32485525e1ac8e64a89f0e647ea43f98336067c11143f587ea13741fc453f867e513c29f5495a926164c28687310c31496e1df925a855304ac1548278a30b13048c254938b2617d430c54918b2a06e2a47c5f70c3152362c592f30bbd522e2af8618a91309841b554878e6e402aa42d47b275d3c8e38d8f229cf7181473d548384261872a40c59728ff01241c65463a8f6518a791cf2324e151f610c861ca8f715642b38618a8f30f74950547787ba109c3169157a2ae1d72a3ac1bf1e3d51ce063811ea8e309941b4546f83ee0c6aa36c83f07a551ae21592a0a8d316640dc51678dbe459aa33c455083951964af9106a8c7164436851618f324582a30c35b1cc1517e390874ea4cf171428b837924cd409e19f9026a8bb109c1f9545ba1e643ba409c4c50a261aa44095459853a3842a2bc60d0ae5515619f8364a8a718e4390876124421d3aa28c33f06c54afe1ea92bf07a52ed638d8bb4a89f128c95146ff8b264d62062c39501890f9686c85cb0a361304351847907ca1bfa518c6a30d4a28c21f2c3e50e714e462ab9390a89b066c164544b8b760f5a245c4cb0915512612b825b12711f9e42e87e6a88f0c8c1a590b10fc613b4a22d0d906461a9439e51978692465c39d477b8c5651043bd8666a887110c31594410ef62e1aa20c62b26fd50fe8cb834ca87b002400580c8a877134422590daa30302f48c0818482ff0f7405f817f253e100a8efd1df0df9439e85884ed21cd222636f834f23061f842768888a8731a94a1bc6050e75465617291948d970dcc23784b884d31b2c2e28268a86b02ac0568024a46b133c09e9234a867109421c89bca4cf130493354319efa19e47c0542d873a117aa15c273025f052c09752db89464b6a035c14d00d549266678fe303ce3b2a8d5c4a1235541161cc806a983b020c8228c1ca2df0f5c1e890d58b1a0e3280fc05b007a02124a7c4d9203d2086260916e9033110c21f8429129d1bfe235851710411a9e46188c500491a6e32585bf0d95154e31385530cd2125492488568aa71b7c40c4077a1aa0eba03ac6a70d3609c43e38552800301d400080768def1bdc24b86fea19f1b7c28d86a50646433aa14c6df284b189ca11c75d22b24dfa933d2670dfd507e0a6807d02d54656263851706f21aa48ca5417889e4a12a0ac6eb04f14ff6268844b0a794fee28d837926e94fde31384290ccd4fce879881b27e3139494453a38a2e11ea9bdc6e127ed173626185cc882b13d420a50d7897e435a5c6c5f717194d960f29414a4c314449304a5b887e296a666c29b19993e962948fa4a66f0cdc761438b8b2e0e2a993c5a727f523b604988eca64701040d9528789a647520d4c193035112262648488a4db13549f841bb858e06ea904c51f24ed469e26591a6a39b0cc48aa513f84ea446285cc41f083a0e749d1507b8a5a1114418885d0cd541c60c691e0a0af1bb4375911b21fe1d927eac46d20e13eee286841581361052441c3dd1105222e1ee851b111521f643e83f09f4b11bc1b984db0dce12e2761c6c10e953ae67dd8ec3052a0a7c75c4ec39f4a3f5414c8ec29f773eec77382911fa941162b1855b0bc62f342ef4f23911a436439c4ee18992147488a4c3786ea15a41b9856308a630da748c37106e6158c2ad84d108b2177c1e74ca784be0cd41b54c299852329c0ed81e71d2130ee1b8856d0ab6133c2469115028a1b4a61bc641083130b632084208a17142c3a7490f8c5618b44874c2999b63c8c0e68ee0983f144c9fe4bcd88b62f325cdc1b9106b) (ReplayFast.packedGroup 6 0x518aa7dc627133d518e2a991c312c920762e68553260a1304235899d0106136422d86e112ca0bac8d091690fa621bc40e86fd071e512a982d149134127d6051946293e327d44f889eb0dbe4c128f2c44f23c94c1621d93048927445c24984cb20a5535682b8762a9a3154c2e6914b134950a670881c91c514ff60258148a71b4e3472d438b809a0e2a9fdc7e922264ad29f8c4450a694e3672283451cc14d2e36f87d3224e207444793f090f321bc9a58878a2c71f0c8b1484f8fb6213a3cbc48d24d2445a2a9c55307421bc43cb85e504d239da3cbc5cd0aa64e348a584c712da1e5ca87869712c62e844b052c3900a4b0a9c6c55307421bc49c685e527cf171473b538d8b9a4e342a9914b05e64f9ca8c89d6a7cf0bcc263824915f14bb697687e8a3e71b7c8f9538d8b9a0bcc2a985c507421bc4390955b1cee0cc4861912b0bc521ce06194288aa721cc2e6851f09aa14f422984230bce452c5c289b912ce26cc13489ad05e6154a439c8732a914a3e6418e11039a38a204dc02520da406c286809b0231410e09d93fc974f045c090844f01a521ce5d385cd2abe0ba426c86f110e6264c294896d05fa2caca5093e690e70ba439391490662271c43984c113a20ba44b694d520852e9e5d3928f269a543c4cd52df898a541a947c5cd229213149a690e529a24a3a5d3c2e91cb61734aaf9561174e1bc417e4ba785d21c9c1988873098a2be4124825112dd21ce26c808308b6396c5d3814125be46ac439876107a219d4024938c974f116c26c8083174e45bc15f84b327f653ec3a55561aac21732a9bc4d9028654daab0d1490de20ba4aad555faa3e26c2a83c7e10fd24d2e87991132695518e08b81210176108c20153fb88b62e848de53c79e4219a28a5c51f22951b363668a3ea68f13149e3528fa03a273a8efcc890719464e366919294871b8452192d68b9b001c2e689a8a377189c3228e7e948721bc175956493d3098c11645cd8b9a001cab08a430d4613048dd89e92a061b84a8393faa3771a8c28d808308b2130423584d50dc24a3caaf85bb237527a65219561268e001c5228605148a1a8c37885e513d2170473a94631ce1290eab09347000e294cab48a4313da16fc30286e105d609348ef52f9a5f245e2ab4d3730b99559e17585c10dc2470c4379565a2d24682a1cd43929d9558e4d285c112c950e643890d928715586aa385ccaabf020c37c86f505be16ec8bc84b526ed4dd61c8842507614d1e8f085cd8b9a4d1a8ddd2fd10de0ddc40d838f07a117369ba80071342173435180830dc246ecaaec2eb12c920ce2e08832aab70bf472d55598b26164488a5375800e4d1c26285152a5a20bc41393752aaf26949bd8964a6eb13149ba898b0d4a48129bac14512ca470c96b85bb10e626729aac80529914d1e00389a28b9b26842e6899c87270e4c43c51bb89b21454262934726ea4d540988377084646ea97cc4b522dd461644788270de91c7e370935488f749c486591848727444ca9840758a2e130423586e10b8a499c96b92f910de21c41c9916921e6172c16c928908f61c7c03a555580b6009299cc4c12671554e3519502a3bf131c8ef52a78a364a9aaa8c45b07a14b5e26392d6aa371a8c903542b939a0de44db534ba6964a229fec17b28554da61978960800f0ba400347cd84a2092450a40078f9a001c26a86e1299a24a4a8d89db04a20d3c3f087e512be201441381852992451c05d89c3136e4ff427a90288f9b4da400382e90f994da617484c5000e43941a78a7d849225ca16dc079286a0472003d51d05b64da413d8007138e0b6ca8e84cf08da29f44b6954fa94206fc714554d8ab60092aa5c57d035555261a08e64aa8f1354a8d55458fd60d3216dd36904f65514003c6a30a32130423586e105d253649ba934710de0db401c895f22d2206c0c0818505b6001aaa2c4d523c20ba4aa2951b299a2482aa2c4d52a8a108c2a1554593921814174896b04ae17041a787e70cd5550e28d8605224155060fb831c8a9309c42a481aaaa7f161c0d5522f865e48baa9ec0630191542e1bc950b222154ee9cd80b0aa730fc40bb8738aa6f0e0c852939b278a0142a9ac24912dd54ce0bc863908a213d427b841909661d82a98c4c52a59461628c9184aa5f116430f4797a9b221bc3cb8878aa5b1454298552b8a2a4d562629354aa4709448c15521881e12e284ac48d212a445a9b4d52326d2264ca90951d8a361314a8e54d1905645a44af94d0a6d347849b455298a361cfc27483f0aa4f116c34555259c8a320c0ef8e10aa475484a23c2ef288d54864cc95212a1f144c2628531105645a4417882705de1314370950eaa434da48f089d4aa3f1314289951d8a6220ac41b895f22d21faca68c2e929a151261779448aa3711742a155038876540aa8cc24911114da69b489912a321bc436a86a51d0154669b489ccaa2f18144e85369aa2e1a8c3789368aa2f1bc4a8ac6d51d021aa44cc54d18dc25342a87c2d92a1e544e26282e9268553b617894ecaa234c1c525550f85121be22a9c3dd04ae154aa86c39124a528a651482f113d1542ea62950080eb049403a550986f25402a83c2eb13e154161c892f8aa07145c1bc85bf0ff55406260851708f14d8e0a6944e94d3349465e80d71b0928e65349363147153fe1a08faca4a702fc1ee9252a9fb)) (q (ReplayFast.packedGroup 6 0x54ac11685f70c320e04a4590a307a954ae41f94c38372163c1ea54398d4a50e2a46c9d5132627444de948d12d920ce26294c313b625cc4198534a987131437085152a5614bc352882f132a258c413920aa91b1a9431586050b82530a73cc08309b20e0c73c8143092252349c955a78312097c50c54a38d4a54aa50cc32b06d5284e041818904be048422784590846045ca7a84d9234e1484a9b9149067202ec91a846d037208b41118099229e00940a68063294656945098a0d1432144c6ef55a58dc2568e4ba8969284a25baa51ca89294620d29fcc08309b20f441ea845b01ea177c2d6806a81d74fe407541b3a92208a40d94a2f8982131451755a182ba4a3aaa6c19b2a9a06e2acfc0412b3b163c0dc559b88e611b40a455998de6311a9ebd3d71efa194c7bc53d78cae1954800518f8a424f5c8c78748ab2f0b1ca53559580aa00a406b8070a31715dc2d183ad0cb217227d3c06f087a335a7c4c4cf23153aee75d8eb11f220a447c44ebb9d763b1413f8fa69d7709f41428ebaab27131429a5591837e0912962c6e90dca15cc85e92c4ab1f18e4966558d9ef23edc0ee8edcab1717dc2f9831aab13106420e839d0191561e00981c4ab0b136c38955838db22e3c3695581806202a2abfc2bd28d155f60f0940eaaf73a7475b81d51d0d55e6390910a85bb1b8c16e433b86763b0aabbc513088214caabac5210e421d22ab9cdfd1f7e0a5c77652cf88da11c436c5295868601d2203c441259e441a202c407080a126494a55498dce40f493184f70cee1d82960c4e7030d137621a92c11056552426e48f391e60612788c1bf1e214b8639687609bc31c242c592f30bc5377e97092429b77377c6f0829f1b7555c629086bf223d55be310950aaadb1174931435184b60d4489b556b85c20d1aab4c5d90ba6446a97dc95f03094b06402895f258103b612a80ec91e71e6c479880b092a101a26ec53309ba4beaa20c5150a654b568ca882b25a9507e2149440882b142420a53a3897e4e8a80fc0ef203d4c1e26c941e89c710a498344318862138a955c425255555962e9870eaac70accab0c68f0db1556e0678d98a48f128492355578c4e541aa8cc2df069d4b5605f84352a3214d427084dd092a060c94f92d4aa7b0264a9e554989c214ca97dc0bf25f61012977c25b25dd4d0e2619342aa3310d42999195105554461709342a66b42c41a584ed266a1f8aa87c82b2a0f257c879875b09da0602a82c71b06460b84856507b8b8641eaa7fc2292922088aa7ed10721f614caa76c5d30e2d53462c886d8a8ef1ce414a873ea8a31c6c39f4cef99de038c6bf540988e611c413c5279a812224c0619278a89b1c6c3ad53d58736106a47bc433018618ac47b5355818627aa990c5db07a54b869708892a613006400f83730192106a962c5d50e2146564af9153817e0612121c0bd049e090a43cc4c510f145162d786ee818b113c0625141808e53f266ac2e9069d295e224853494ab1b74a274a518b62190a525c5bf0cc129260d0944c948b0bbc8a94a4184c251424a9c0c312a528b67e78737200528ae12c85c11b0127c6a32882a91ef23cc0c184e109d614bc962840491eb15cc1ec914491e71e6c4af880b10564f52478c4552641207608581090d15175e3a7874d0c221b5a2e6c39b1079026e66a8ed7039a3c6a03ac09b103a154c2e685d70a3e13545c2914b0a7a1b84211845300ea465452a951114a501d62eb84d5013617345c2851f0a7a108c22985532296207447a8a2b0b7e23dc9838a4b11e223cc03a48f78dc2131c52a8a5108d60baca8248f58bae173428f84d50a7a114c2a98b852296026c263881d14a6295c47b88f500ea27c22f3c6a92a05026e2a985cd0136147c2f3899c90e712ac0a69140903b21cc2e685d7170a187c2118453103928ae26389f08baf175c2a989a290e717342a9852101362e148a585e70c3e2924522842308a621cc520481d8aa653444d59307133d175e2eb881d0a56026c2a9881313410bc62e282f10df920762a98513103a13149dd89aa903b1734295809b098a144c21c852f105e175c3908827099e14841d084c5240a1a5c98445d78aa614ac40e898a8137154c04d85d7103a28ac37882e5145947061a08fe0945b0bf4a7f4a29a2ea177a04dc5d71452144c378881d013647042a986e1098a269421f852f105e209c51682e526a928b6297882b21e6490c51651c18106116c26c82fd238205c425a916f11c301341e8409b8aa6207404d8513098a269421f852f105643cc92189aa81372f3422d85130b9a1484a9b8083246a11b426c84c50aa61bc417e8171096212d40a683d70b7614c4393882f0136209c8e188e0a897144ca3b4a298aa626722ebc553134620742a986f10bae020c514955a88fb131428886a908fa53b29aac82113414d2e3708c1e8baf20742eb85530a26555a963d3551055175e2e684c50e42154c37882fd02d227bc3b086210c724b1c26c845b22f212d41eb83d10bae4c9c38c804d1ae21d22963c5131482030c213937f258a14ba521d11921fd01d6175807493df128c963481d8aa620749a58a4313dd4d2e40e84c70aa610e429a882f104e4b5c4b2485f85d6217c8b4934b10de0e3ca2591c2a8c71b8417591a0a60b052c09d816a903b17342a99305098220744d289a3087e14d441788272ac6) (q (ReplayFast.packedGroup 6 0x17b40fa4bef838e071403384b8974f2e9c720939d1ac92e9e5d38239048238525d3cd5d046e356a5a4c013001602125a3c20915b12b1e5a48ac7168e0a7c1428dda96932d245d38ec5051e3ab25d3c28705423ac25a4cdb91b7a0a246e14b47958e37641468de8958f0a8c14e828b1f2104d61518583035611dc09a87a687931c341e485e48f9f00bc3e7807087ff09940c483ff23792ab60c5917c94771364840802500fa0f4251bc18d22f905b60b692eb02d128d60b4949d0c3d284e509829705163e2a509cde304fe37724fcc1cd03be3bf24a6cdb50516393a47ac8f5129a37141438eb2929b0a741428ddc91eb3b1c6f5828b1f25217e66583a91f910ad615a8d028fa70f7c210447d8cbe0eb44a641878106062412f818711ea0bd4195847d022e10544198ba6882b002c20a447d8312097c1958367067e4dcc3e9885f11ea307417a82df07fe284c0c3808309b202b40558aad29e60524419815108fa034c2398129023e472421189f9146a0c74393948d13a528d60fc830f11da0f8c51a84f10a4620d48ba93ee93f328344fc80c32b4928d65f7850d0daa2d22419c009002a052498347d391ea307417a8a13030e0624041825f09b228d451b930702d6052c13c85590ac21f4c419838c946f020c0c4825f030e284c47a82f5183a28d4090844f022e53d426c812b1a0615642b085df26b20f541cc8b47029128d6056907d155928be43789e7a2d2518a42fc32b11ea0bd41ff81870312097c9b9836713ce28dc517833f1476518c893888f01061364921885f08b628d2556c08309b24c1c0b5814b28692866502822c88fb0714a5a847c940b522c85148f584be062404190310296284c0a68c1d286a05a40c38ba70016329c0a443ff9426061c0c4808304be30741ff814b029a50d4a7a81170242108c22788f5098a0624041825f030e284c60e83ff029a052ca1a85130242113c211811729ea2814297882b105e45a441380bb03122864a31896e94331314370920b229e568a502c4c504be0484211852f105e209c2628a0514322724a8d896e943320bc4138a0504be20bc41386e1241625ac99c82df143128164ed920b12e523d605d84b713b227044e58a0514122784415833f100a1d9c310937e87ff0ffc004825f015a20ce005818901062e9a23ec1c7038a16b41ea4415813253fa1ffc4150aae0624041825f09b2061ca79816b026245e417a8149002a006c239812907c623d416f825f155a11f4419843f0dbe13143aa85130a6a1c7c41585c121e64fcc4b495a307fe1d72419c9c10dc6144c1ee843f0c4e455a23ecaad0a5620cc399852308fa14a49464833906627848a789de90672ab416f847d229e29544194aad85be27644ca92b1139128164e086e3284911f64ba89cf13c211f44cd4415831245e417a82df010613640b5818704be4d640dc8415072e0f541e885bb0b5a108c5029175151225c4289871e940b11cc0a4471f8dc239e220ac18922f20bd40dc808304be13640b5818729e6052400a801b082a0ce438f88f581a6472238fc1890106097c0c39179038a13640b593590bbe20d41e9842305be0bd45024415831245e417a8415183a284c04184d902d6061c0a48129025640da20ac18922f20bd4041825f09b205ac0c393590292006c239812902562ab400a81c5037253cc60e852b1426083438f845b239245bc2568ac70a461a1c2fe841511e92b1e34385fd229e192238fc20d0312020c12f84d902d6061c9ac813122f20bd416f8c1d1426177c41a83d307aa108c25984ad0e3e281641989708e3f0bd48fd871f0dae1d2a38fc2df0ace1a541f186970a1a143c38f926114092ab60dc81890106097c26c818729e6307450994f5045a53fc2ef85f707aa0f8c2b98619096612b439186950e8a1432509c1870312020c26c855d0aca003c010838d14260bd43e9814902d51f4e04184d9096a1f4c9c94a13810613648188c19096a1f4eaa885de830f097c0c48083030e1f4c5568169028a284a556c25f03121f4c0c382f5142722bc195856f033e066c2ae81a1044a18543698b4c8fa7061c041825f033606742b2855d0bbe20d44534187983a061a3e7cac70351061e0c48083246a11b412f84d9142602b4055943521024c1c0c38339234e14849fc8719204a185410687d300c61f3a3e9c521031205349838145010648d423684d9208a03d41eb90a30ac245d413c84ff29351f3ea508a791559061e041818904be48d450994350f9e05348bc82df260e051405680ab210254bc26c81870fa6415c4ea899312da1a94a4681bf08b647241e880630e323c7282bc51301061364370883308b60f5c2dd8e79898a4d4a3e9c1870106062412f9235142650d43e784d9260e051405680ab210205348bc952b05be54bc211811f07ae0f4403185bb07021f4c26286e10dfa21bc8b4842728c625a252ac42713851f4e4ea896d08da2a24a2791750bbe518c893888f24e2275c19f90568f9f113ca39418789b2020c0c49235142650d49838145015a02ac840952b04be0624236808309b2061ca5081c30b5a1ef44b84187829a45e416f80a30106136482280bb01ea031c1e8861f06ee25c45448a5523421f3c3e988010f3a061c27089c128ba274a5b4cb692941284e0c48083246a097c26c94f5022e284cad382f51cf20caca7f80992102) (ReplayFast.packedGroup 6 0x515e3099456ac4315e41d4907eac3b134c387488b87220de444555638b32558a19bc2f70d820cda9d4c0d918994a0eabf870ea4df023c9d493988feb0b0ca344771a5060dc49ee449baa5a125c93743f3884a0e44235851706f21dc440d849b10021fd440583f2a5071334941561783ba3bf2b09ce7f14f238a2ad4c25122f51f9e3f386668b53261c936898712f2585cb0e84d50a3e14ec12d9613130a56a44bf962112fa112c4bd94650a2e0de425f88ab115a1f84408834d069e4e8c23c832105be0b84098869712ee0b4c3a585950b51588612d8405232a26243f08b8b069e0b844bb561384b6584c66a897b0fc2112cb0fd19512f9587626a851f0a7625e406a824f130611444be80bf232a1f841a68321019e36146c7867d28be0d02b0bd6172c37062c48b56198d7e1d32b0bc9872c2b13548f856138dc20ba412d914720823352b08c1cb1ead583e1bc8f6eac1b103c322560b93e255dab04c1450921512e371944aa1db541c876560793e24072aa2c83704a25512b02d2fb0472541ab01d1132aed0b7698b82dc880b10dc20256018d8e28faaffc4d523e225ec95c861d1cfa260c3028986abfb10a4302871b28a257ee313935310fd454e34b8f88880b10148a954f789821a8ca7b517ba2f61d6a9bac4510a850fce9ba806d07e557e638d92ab8dc64aaa992c4d322be115c2ed90f70a3a1c442599324abef206c4089508abbf577c93e8168abeb114cacb4a6d8be229b495e55f38dc210c62188184abe30b841a35325879e52742cb932480ef12fc1bc8425072201daaf7c5db09b63b242598711079e0f5c35f86bd26493bfe743828b1dfd0ad634782b4abdb38840f28dfeabd71ba42e78716abd332bc64f81c91915579e5798e18a2bb391c8ae8e50abcb06248b844078a26101a98ecf0903c23bca6edc6e71bb64c743b155e38a5229e4a508503259557860ef8dfeabbf01341c355dd831655b2941d3dd0d7e14846449282a6db46849b6910687ff116c1ff55db889a4b922a0c18f0a81488e29087212445576622b9258abaf1adc87f417982f218e4aeac4f72595574e2f886710c355746ac480ceab9f0124844476b8b1a4aba046c197011a01543b555cd899e4452ae5c105016941fe01c907eab93049457255c788ee39a284fc67b213d5716259870eab871c3c3728278ab83159c36c55bf92321a9449441b5858606d2adec477007221ae092868d051e21aaaddc255239d56e60c58074ab6f051451f44058f3e22543cd880b017e189c20255b580c6033298fc33926f927d6223878ba63e02f497d878a87e70e441ee89f507e549d63169274a367136c8d951b18dce46c23ddc7bb101d4fee9fd834e8eb3130435186df0eb156ce5cc8737175156c637392a2828f147426486c71dc252d40a35159a2b24932ad7c18f23c10c4e1888312a9c3147426494e0ab5b004c058413f827e445aad5c5210a1956a626a851f0a761afc9ee9135028642ec92d8710ab4f18b473f55a58316431219dd0210675568e26d82f902dd565e0c58db8aaa305a496d83cd1d9129d638895850b7629d2a97c6e90dca4082a8dc6c71f1153d618a831b02f65012075c0eb0a6552f62fd83e2a96b163438754af8aaa169c36c870ea93f052c87e549d89ae0f5a514c58f145134fe2cc95969a0b341476c82111a7d341610c82131a09026ea4e8e8b03b6026aa4ec1a303ce026aa4dc6df0eb9523617985c50dbe39e2120cf1f04823662629c02f18a51da63b481c2a90f162430c47298e521a02a3fcfd91e6a4cde11e8f0ea65b146486bc6a322d942ee8f0815b147d41e61259590848b093431582448277052c09d90ba94eb4b6c4f7813100da435a19bc337266e1c441b586032659024604880b094d733e406b8c7294a3053483c4a178d5a285a51ec1570b6d250e2c088ea928325044a18920946328c453a8a3d0d5a29aa2fcc4b90bf22942a39c3bb010921ce0a5887292871a8c4a148218dbe2082a37c6750e513e1ea43900e9b77528478748499b762124a5e4eab853e3aaa75ac2891d753ab675a828305323ab275aceb5051a3e1a05cc33f017151b6012906d28dd517622d85db28da20d2a12c0790106055c98153f98ce61ca29f9c16502aa12e2991c20f26454e762c0940ea203147c88053938c4e10dc38d8b8710ae4d4e40290f3249a12643ab5307a1e649c2976c1f700494bae21f8532a5830b8c8d052b1a3fa100a908d4a12421479e19091e6a51b20ac4af93bca50313149405261a5da0d32905c0c30322359a880d101241147f6404880f103e1e7c96051e785d20d2a8e4c2e9220546de12891b6a34f08a41608226a31b01a40e251018e421b9ca5791010e910d1e1a3917da15e4ef28abc6e725c11ca686087292595453e2b086d8a1770be487e50a5864655aa851c7e121ca42ec8798497231916a63a687110e2616a48fd50818a3e41f630a90578e4e0ccc3a75045aa0e47f27c8c2e123cd3c7685287969d8b1474852949e9d6316243884ddb8dce1d9a54ec5470a9a2a72542c46f08e214042818a849b6736cc6d78e5f053639426d9cddb1b5a0a546d94ddb85260a8472c46b38b061aca6ecc3bf070936e626a85428ee717942c5923d05561a3c2ef917509961b5a359c47720fe1dcc3594d5b894a2fba2a4c7b10f4a1f142a44ca78b1a51fa60ec08b1833))))) (q (q (q (ReplayFast.packedGroup 6 0x53762d394dcaa4716341e85509822a14eaa6fc47108da162c38486d6a9bb11c42378589262152d633894438be2190a9f8c05501ba01c299cc0452b351d1e3a39338a7db00f42378473011e55529cfd0531a7e44529bec3ef18094ce62c892cea63b15542ab8640a2d70fb46044ebb9e5a403c0ed8ce69d5b006400f80c89bd33d2c6e1c23d1e5936f625f916a8ebf12cc3af84189a771bb437594569a5b0de44c64d2b9a5634ec7f883ed1ff134ae695900307d6352a695c3e92c91219e1a788670eb52ba61ae8ae901fa4c740c88d29aa660d02666cd2b1a5234b2424c8491b8633346de82991bd13aae7558ead1d754c7607e835d04d934a61f48d289d6b005400d80c89d573ad475550938c82429c8494dc39092333414882951b854c368bf853aa6130e8485f430f8a3e500a186c30f06194ac601480e500e1254e05e8952a5370e1497894b4a44b4c2c96650f58a2a131487a929091f31a8ca84489da44a23e4129889ca44b094412788a09ab7023c07a84132b691ace33b9382807300e43594135896e356a01bc0370269250e019894288fb03a423e5215806204da20ac08f08293d5e1298f56a4170264a5852038b0656f203bc51700ed3b162648ec4a26f144c90a50df8dce587283fc28f2b91314e0368c529e13160c83f4c3786ea3c22003c733000d30b661680ca95eb30dc06545ff808255fa10fc21f15e9027e04f85fe974b2e94065477b88521dea7abc0c128850bc626382f09e370304a6f4f09a612032a77cc4c327e13bce28f937c9d6f1474a6e4e918dd216b47644e8d9c8a396c0e88e289d171fa4889913690d71cdc4354e87a0163ba40f38ce29d0b01245b3939f217d39ee75b81db1d0d35960e981d12bd13306145828f1dd932be9868f849947328c6578ea103aa3b5a657c1cf03923dc2651cf1b1dee07847454647995e330432381eb03d2328a660ccaf193e3bcc0f68f08995f359465781d303aa3302657cd65195e076c7ab4d6583a207640eb8cb6979b35945e6957b03a207647514d659aca4c740ee81e51df135967438e8503d63a325e6c1c9039e58425cbc5572b8125469f68dc4921f109c4a849078b02504a477c8ef120e194432a8e70920f38fc3268e3c91ff124429148fd837e258a327ce7f1cde193c73e48c18ab2489231fc3ef1f9105fe0c59546819705fc4608b970196593446688db0de200442b4856d0046007c2ad8019031a30ec31f86d10d4e1b8445288bd2536234430c8e7a914b130423583912bed18fe1b886970d4a1a8c4589609118905fe45c8b970196229446688c10dc20ba40bf8799277905fe46d86f1104e4ce461d88c481a7547446d40cb9182032c06988b901722334a2588de81a7032c93688b88197032c460817f01a5154e26a9296886b147c556417fa3ea22f4212817f11361174b1e417f884a0e4486f817502fd034e00f80190196034c5cb88c1086a2f342a988ff0dc20f740618391098e10949584553aa3e2e5a21ac3432415032e5cb88c1086a23f431f80b90196241c47c855325aa2282065c63f017210d45cb856900ea006400f80cb1182158c44d80bf2c8118fe21a85690ac618fc460801f0032034c487965691fb10d42b485631d2218fc9019523172e230400f801924da23f431380750196227405f8d64aa4749b447c5203972e23041a188d111be01d4202889a9d2310d4901490b8946493a21acb97121610d446690df02ea1bc4370818105d21e644af88270fc22344b1f914711363a4445e4da385d2548a21ac4351171242e21a88a5972e547c45c44358312229405c8435118122962b48563017218fc6d188a524da242a6d1d26d120d2296460862706e23fec00f80191b46032c07880ff1a9a0fac8024435886a229448784dc886b10d447942bf89120afc77055a7a22a0b1c2464401884e100294dc18d25712e5e5cb88b92536235486488deaadb063cab6529ba536569c0c69650ab4f007cad3801901961d54460862d11825954b2bc0c31ac959562b485630c91569eb2888d525361d5446085690ac6063cab6863f2b4d594e0c79372a5372e5c45c50df8a4a0dd4237851f2535363628c90de972f2304061834311aa59442b485631b1a1b9c97086432bba2e5c44d950d1179363600c8563003e034c46085690c920d046c688dea1bf0c8c86f5651ac9a2332b27d0ef112a1fac88453f790ae4fdab26c8c1251b109c289928d0a654b1e2138513258e14cab25c08307a9543ea8792b4880318b428983dd080159261f78d42ac8f135c1ea48f3818618b44794a8d8a262a3281fc627207d59160618182ac83190cb204d8d8c5a3632a5dc4d906e20dcca5d83ceac871a8c0c68e809b47030c6d156418c563592b1fc25b069d10d621a84331141480e90191f0ac7b0dc492c8ff106f223129e1d0cd28a1480e25193c3249d1cf639e90d9240558ee0378cd69d573aecb1d8eab1d5958ee75d82951d5958e646696338a2a58cab1bc627111558d617090b0a1bf1ab486f56338a2258ba5cbc457172d58c622d8b96a25344a473b562f86e20044011801f00321a9c9ee88daac5b1cdc1f8562b8d8e5822b14c6e1267130ee28e8c3aac13133cb0444fd8a0613f425c562789e213cc8ba484d8bd61604304884d2825142e27c850aa76f1c9c9db41b5841e06d2b12c32d06561872b11c10b0169) (ReplayFast.packedGroup 6 0x2dbc5828b7506ae0d1401887dd0fb61e243e0907715b602648248209035a2de4012865b00b609740718a86859f0ab40d18b93059e412411a82d515da0c2c57142cf83462e4c0cf827b08de11cc0d681f7004a0b3c02d849d05be1e3a167c829059e1f743c4854f06161f12414c23515d51f1e11a8ad28f8b0b5411a8ae28edb07440f58b748a9f2c3c54c8aec855b0ab416f82c903462e4c13d830b0a9e58f45a7454f8f4e1f6c1678bde86af2dbc167c34506490ab619782ac85872c541f78b10855b0b7c0d18b930bfa067c1568305059e20e40d582df048e2a72156c1a3172617f40cf824705a620e454e81ab88e211bc98d41a3848e028c0f9876d055a0d5c0d18223035619cc3e38b6283570d5c0d18247014607cc11188291305068e3b687c50b660d5c0d182c3034207cc12380a308e211bc159854f03552a765e6896091d70cbc4bc435785861db411883570b660bfc82f8aec86af08c411781a305be1db45b88adb06ae2c82414c2c310520bfc6004829963a068c13d882916c658f43d487890116094cac048298146068c16181a10eda07cc123847108de11b41598829035e08a42f894dd0ae616cc4758c2f16ea07444b5847715274b2460348eb893a0b7c254871503d656644b8482985860acc0d581a2858311b496441ab89e60b7c281846d095212744bf874d188e1c4c4c386a31309068e16181a317b60a9c5b141a385861db4045827b00660b040d181ab16160aac5498b1b0b0a23aa0d5c0330342022c13d8bdb05561f1ca6e8a932b021e1c3d288290356161461c4a9384b225823e3cadf18610abeaa581ab0b0a30ba0d1c1a3058607cc12380a3055e088a160c2c3055e0b040d182ad0eda07cc12380a30446260c3378c3c858300cc045827b0b0206acaf487a0855f0a9454942ad858609ec16082ad054a0abc5b18bdb2c7a1e843d78c1d18791ece019803116050abe16182c1054a0abc15681a10eda12a424e94dd0e2a2c743e38c1716a62f2c61081e10de611b43d9940b18091ece23684a7093a1eca3e3c1a129ba11b4253849d0f8e0fac3d98c068f8f1f1c0f081eb16951f1e3e38a9385fe2f1a3e3c7c715261bcc54e957d05fe2d3a54ec65f08da1eac3ef85450b8e0fac1d085a3046253e457893db16e52a4e17f8bfe8f8f15f42bc8b5e85830b0458e47b396ba53e402183d685831f1c1608be307da2f9a160c1f30f8e0b0c13d846d0f662a4c15382b325922a5c60b8c210582301254bc3eb22d52a4e018808b08da2a4c07383eb07da56045ac8c09184e1e1c9dc87a5153e077c0d24a9388da305c60d8b5312860fbc0718c0527722a5a3d9c27b014613cc0f982470f8e08a416185030f662a4c54e82ab0ea2261c5ad8c1b0e6e30825adc0310116039c1f6958116b21e1c3d2954a953b2f441f68bca952707ac4b047b38b7611b44bf84a70952127415382b325921c541e787b3130a25ec3798379181d1f1e61182c30eda022c01880e701521e1c3d281a129ba028c13d84a9093a1f1c549954b16c60a9c1598bdb0e2e56d46234a938342537461847c7834217c40f9824708e211bc11181af0ae616cc3e2c22f17010b0e1618bc28f672f6423b8bc88edb08cc62145518b0a06aa161c1f30a0a140c13782c306420c722a7c1af262208a22a6c47108de4c4a1abc357095612742a680f702dd1536279849d261a06422a3c1d516a90b0e161854d0a8e153c97482b7045e2dba2a7c22f168515263e2907e8a8f0b0c045827b034600cc2a481250a8e2c2a2a6c2c3011609ec2a6854f16162d2c01881250a91153e2a6808b04f6151c01881250a9208c456b93db04662d6a2a4ca9d0a9207d22a3c08b04f62c3458182b900662c6c2c281ab0f42151cafb454d8586153458582b7161915360458197006204942a687c90f8e1ecc0fa854f15261dd22a6c1250062022c0cb827b04e215442a681f50f621db4549c05303811f2e54882b715250b0e045819704f60b0c2a387a12c7a1f2c018812516f641fc13885510a9a0b540fa87b10eda014c92f91a696f7065c3e487c70f6607d42a7822f0eea014c92f8b808f971f2c1614b398b6615ca3e5c2d5160a4f6c2a5c23115a5151e3d787c303ea08c42a6822f04e2049456993db16090b0e119808b04f62c645f5812505862d6cb1e87a10f5e1f0c0fa854d04e10b0e045847108de066c1618c4120fe1f2c3e387df0f6630640fa8b39186a17a42a3854b045e165410e857316f62fec2d68357185625e40f586f304a2171ab1ec03303ba06928d3cb6f16fe0b0c5a1478f895605ba160c78f0582469c1f78a9ea34f028c12384ab093a58f48d3816eac7b25840f4961d87de2f42974c22f16d90b063c78b930336537497482c1056257de1198b1885831e3c97482c12b831414281831c85830b0410e8b0b14fe07a44b052e989561274974478f84f62b64ae482132b8257dc23b80351726022c236961d2b021e1c3c78138ac3b092c4b555f78d2e12a424e83eb2bee2e7a3dac7b503e958461198b92abef19e438994a4ab83066cae494dd15b2084c5c995c1163208cc58455c1ab8214142818930abd31ebc60c55c987de30f2ae0cad9055a0874ae083ef177957061f78bd1159a56f616a8b78ab6b1bcc4c253fd88da11cc9fe505187424142acdc04316b955ee2be81cf0b461722aaac6732705)) (q (ReplayFast.packedGroup 6 0x1a52541c0f3273129ee0cf830b1649285626684b893eb12e44a1c061019123662c785de90d74f3466546cf8d9e445a42ac2331c5d212ea9185e490733af41408eb28b4b34fc2d245478a8e3282406c4cd101920a61b980cb174a3ab431c8420901b1f2c361870e8fe71314352839324091f7651791c28edb203439c44a5894a1db485b47d98182270a3e5c58d0b1644523e3c00d01091f1603789f48f833a2c88447bfa87e1cfa3d9d05b0b2a088a3c7c6e709a64a1c3b6c58b0e2d151e2a38f0c8ea716c41cf465180c64e9a2dcd3db1e1d169641f85992b051676025959c8a9f20fc246454783ce3a221abc32312ed0ade14a829310a9097654b937d1835068e07f819083330d5c12e827b0332068c3d982b70a0612a43b081a50f4e1f6c5f9832506860d04600435783324da2167c58d1bb10ade0d18b62855f0f0493e42ad962a30e423b8c088347068c16095c91821068e0d18b93041225840ccc25d03462e4c25384a903320d5c0e982ad055e0b3c10485b915b22aa2157c35703922d8a156c35703a6072423682ad055e153c54142ad86ae074412e82ad046e2f52156c2ad06ae097415382bd09e60b0428183210ea230f415b823718810ade0ca87370afe23641f78c0d1772169432885eb0d1a212a156c35703aa074c0e881a317261f2c1568205056e2b645e74357970206660cc81c30b5a2bcc161c2c303c2077c54d42c3950607b45aa419985862bdc0cc81a317260b0c16784ab093a0ab415b816e855b2f9c16083ef17c106660d18b9305860ab412e8199033e561c1ab8aa320be08e453d435788de11cc0208b3a83330b3c0f481ed06ae00c415982bd17622f3c0cc812521220b04573854717910d5e018835717b230bc153909105822efc57d8c0f033204942a3c08700aa41dc1b6920e86af13cc28183210ea20d5c84882c10a8e58745e4454788da0a9c2a38bbd17721cdc552454780620664092854708ee160c4358c3c8a8f30245788737010e015483b88d9241d0d5e2368bcf184e0a9c39b8bbb24062a4a167c19f08e211bc2fb85950ae50b0e156825d03462e4c236859d0b5a0b0c0f481ed179e30ac15382bd056e2eec61781990d1a0b3c104904b12fe11dc60342cf97ca30bc28184f30ea2309c32885eb0e6e15fc30488d90ea50b0e2d682ad04ba068c5c9850309e60b0c5518a9b03d61f2c5488321054e0af45478aa703321a341678209153e1d4439b88d920cd0b3e236904b12fe11dc54a42c383462e4c2aa8041036e11bc239819f00ba4bb2156c25d03462e4c0cf846f08e62c6415682cf0b5a2c4c0f68a7f00820174012809905850b3e12e8b1915ee29fc0f68b1321220b0e11c8ad2855b067c238846f08da2c0c0f081df162629fc2d693b9058617dc8e5425d963a068c5c9825d055a41241978bf2855b097416781a31726067c123904901460cbc11694dd27b62e04157827b055a1ccc19387d90f4a50645b142af8392151a156c2ad059e1ecc0d18b932092091c051832f045a067ca6e93db170209ec5b181c909e612740d287ab0fbe522c325866f0c6e30c429d8c23286655ea156c1a31726067c1239049059e028c197822d0bfa11c4237857328ae15342c9903905a2104c1858bf907d62fda12ec2cf04ba0c843e082ad055e2b5c56d81df0b662bdc53d42af859e1ecc0d18b93048e028c13d808701b241dc3c387a5055e08b441c8b4312862de2157c19f29ba0abc2a685b3168607845ba42af84f60abc53c8b42855b1f0419082cf0f66068c5c985fd033e091c051827b08e211bc15690770f0e1e94a0c8b430b6620e42b9822d0b220b441858b4e855b0c842fe819f048e11c42378adb0b6620e42b9822d0b220b441858aec84bb1f0412e832f14f22dba12ec2cf0f6609740d18b9306ae0ab413d876d054a0ae441c8b7f16d62a845a1476d90722db21abc2cf0f6609740d18b9317b6067c23683570392074c0ea8b55150653742a7d3b916b20fbc5a8435784f620a415282b9046a2b5c5718afb034a1e843e1907e859f09740d18b930bfa067c1678357054e0af415b8a790a9e2ecc5f68b0d17ca2dbc0ea88290062067c2fe82cf17ca11bc2368473013241240d6802520fe014c02d87c90f961fcc3c080e32c4201c48288be08a9f153c28284f306ae0adc15e82a703462e4c0cf85fd059e140c238846f0eda1e3c5898b1b03aa1f1c8248209035e2c543a8865b0e6e285487f8b0106b61efa3c7c2b7057a0a9c3c787c1846a2bf23c7c19f0bfa0b3c13d850309e641241048751188e1e3c5dd8bbd03aa506a3c7c46d024a41fc3e487c30eee1f5c90a832708ee1cdc9648c088edb0d5c53c81a317260af4153827b16fe2c145b5876d209208245bc907f0e6e458a3b6c03116fe2dac56d907f20ee1e243e4454f86ae0adc15385050a060c621abc25d178e068c5c9819f0bfa0b3c12e8bcf048e11c4237847306ae08240d781ad17a215cc32d85b316da07544b7823515ce0264012805b1522038c48a8b2b01fe1a2a1abc3010bfa067c238846f20922b9c1858235059a2db42cc8b38859f11c423785a70b1e15ca156c83916dd097615681a31726097410283051072068c5c9830116e20b545db425d94f20ab40d18b930bfa067c238846f04ba15cc0d7858f0eda258212ec2ad03462e4c0cf827b08de11cc2d3876d059e) (q (ReplayFast.packedGroup 6 0x27344e58369139e43bc447912728c625aa1b4c18906d136960c684d50a5228dc279897f06d609f4a508da49c1f1364703c08329e52fa62dd8ae690a300fc428808494bf498c17d90c908a6297c32290132c4a2fa430e4e058c0a2f0a3b1d3cb04490da6396833f0ec60da41b284b713de044cb129179020a577c6954e0386725222585c14116150cde42e83369bc748fc43f4b3984a62ce2530c0092b59297e530862d0c52297a537c44b0a8529865308a6e9bbf1b9c99d8b889bb355dca2d882a9b9f13d4283874c9b9b1c4437286d89b8f169c38b4dbd8ca63d7a6dbcf6506ba3f0a6d9c44929f9295e88390fb14ad1b6e06186da9b5f42cca6c4dad837e0b9cadd87e10fd245a488991ad0a6136ae21080ca9b4b06fc1758f0a9a1f062449d4cfb8892377a661c2531c89328631482512089327e2ed8ae781062b9a627c9f128812f3e21d8e6e96b32f3c5ac4c35839e327a60bc22d04465564a474c0d813e0c325e7d0532b4d2f0e38d86e321d6223444790d9224e1ce439f9477271d2e06061927496db189c38d851b0c0a0f749a987ff10fe54e2533c6290c56299a5acd3c5273e51a42494a2584f22b1a2e6c6370b99288e023959c943f10e495a4a1d99963b1c0f38fd2943742f43a54745839e3c3a38fceff1b8d18465ef8bcc8baf0fb466644fd8e4e2fdc88f42d78e8a0624132832d1702287c33c84fd024257945e782fb16b218442f1861522a24f8416f926d12c22a242eb82d717821c7a3a2c18904ca2e0450f867909fa048419695e505f62d6430885e30ac218548a88c0c8baf184430a87450e8630d45e144fd943e0cb4af282fb16b22e0430885e30b56158490f82650312454403f815d02ae059cb1384fd0f2e175a38fca1d143610e428985c50e3d287e5c08615182e09940c49151184e2db216bc961143e288c51285131782130c21c826f0a5e20ac8b481bf05ad305e5c0861504ca06248a893e1182d310e267815d1e3930d6267846d273642225c0c32d0e9609940c491512bca0bec6218521272230d4345845517021a0c05c8648988709940c49151065a579417d8c350d1611545c086830e9e517c39286489883059ca124b818e9615542b08b810dad30d6196874b2bca0bec0c4826516b2454489585e317022f0a552caa51f163acc14c8fa296b3116c5ac82fb2bdd2d660c48265030e2d62617ce81054636d2552caa51d7a0a347df4c2b8c224f74892804d245242fa613caff15e6045a610ce7d19fe0fbc7344c1b9d0a0f4a60cc0570b464e1a60bc26512c2306460d8f7d039e079c77e8c171979306e13281e103be072466e8c171e4d30661328ee31d5207b40ea8c991d26305e083805d24be1a22606ca1304f12f565ea8ee3193207b47544c059c2239dc0f08e4496bf0c742848b5f20d93006393831c97ff0dd45af4bfb89ea13e40504bf789f20c725f5cb7717cf3da45f2cf13045e3cda5efcbdf17aa2b345f28f5903923c2a5f2c1cb2c2d2f7e75e8ea903d2074464c8acd1d252f6e4b08bd997aa3af475481e919312f565ea8cc303ba32f25eac1e3261d2f3e2d68acd20be047a5e5c37306ea10640654bc7818626f25e1c5610b9e1b5a5dfc4a12b892eee17b9330976f4d3c0db4bb38a2e36f25d8c6870b4e1a2a35dc5210e461aec3a64b5f86e62d7c0654b818a422dfe1968bd696f7109c4e04b7996f207540e98c5496f3313c0f68d1096eb314468781db1a3d2dc67178e450462359a509c01b14252dbe23695aa96db25847228e2916d6075489c8e7696d750a47224b5f88aa106a5adc00f004205225acc45b23792d5626d95eb217a4b14ac24b53802a00240a44b51a24a1c4a5a7c43b06f20fd25a5c4c50a5d2d0e2f8866d211d284e00680b69073284c41c8dc4964b2c945a18dcf05163d325a1c29704fe3732592ce9d1d3636da590c00b27c92c662e790bc853755cc58c82990536371258ccde305463af2587c24701d2037467749e5867e0d9a3b3d0c9067e177c43486ed0ecd24ee19f8e64926b24d4af68e18926b24d472a81cb1c1524d60e781d91c09242e63681cf18dd0b5648591f084fb525c13e833506ca0cfc12f891512ea09f419a949706ca396c37180bd220e359c3cf8aff112a38a43ae82d5047a393c1858e2e86ab16dc57b4293926a24848bb893a84fb2c641aa949712c609f41498b251b660034a02429580362792149c27d1a060ad42ac94a716410a46371871b062d0a0e3148b0e850347840a4427d968609f4724829305220a547018d3f1c9909f613f828304fa0a0472f8e071a7e36ba5a1ce511c8e457414382891b5a34fc72c42939c8e39241498daa964b36cca348b24967715848344b39a8ca18a442b8666965724d430289388d270c54349831a964b2c947288e07052e36ba592cb251c0a0a746d64b2585220a4c6d24b21a2622c8414f82951c092c8672c82911c1d2c6e2ac81b89633525c195836496271ab47404b0fa36a2e1a585c18900fe05a2581c72d21852bb639694d495cf13649184adf887e495a56dc19102d12b6694c91b50cc12af61a687e10fd22a9e879911309352a9613f82831dd92a8e25984a32c952a8626b86e7244d2a7e7709245147d2a7622892629537136c17c9200953302640664a979c7631ec0718cfa952715f40f38c909523015c0e68070951f155455e4a878d6a) (ReplayFast.packedGroup 6 0x35c054545f9f9e51761f48fc8a89f44b46c5543f874211821f9c4bf07e54d3e7e78d33231f0fb41f5934ea27f455c31a86310e5a441489f9457231d50e6a088d8aa1cf1b8c873542d882640e2a14c4b5096641bc78754259996030406b80df1a663f3c10884510cfe28744b454238162024c8de541ba9f626aaa05c85f1fa54f9628f945ea70f094c128891a94df13445374a738c524e1a52cc42908762962532ca730c8a3f64314862b14c94f862328fcf27c2255c2158a6294e7298c53986450c5a3f629f0c46510323f3a871d19521c54f2e1198f34a77311449cf486b81ce0384074886aa76325c43ac8972a75308fc79a539f819e362c9ccc0bd0186247a9c7c23f1b154e1e4ee862b13894e161bc89b8a6fb086c787523f845e08c4119923ea6f3246c05f899ea6df269c35189a0a317462c4e053698c3a4c6c7eb494b9296118c7e75353935226944d0899d0c0a0de49a7cfd729f23f2299fc51b28a121ae6c5886b1a654cc6314892aa637260c30285a8a627545c4ea53119212165479a9403261f08cc7ec52f98316020c22c92f8946b1224264851d14694c362439058a607074c74950e1a1c221fa6dbcdb71cc12b865709644a5d3056c55252c58c3617d497252b782564f7a950c18906d54a6694c8fa885e341ac1785299a8c23f0a3eac6e324861f5496051f188da47c249ac05d126949fe1188d8aa11f094c847503fa1e640fa5b6c42916d949f61269590a4eb18b421580c1284549ae8388978a4af0634730523f9fb216e62dc8d8a8dfb1b8417486fca4634ec441c52299ea60a2c7545227899e5282812c3330c2a40923e5c46d289e50b425c45df8f96177a90fc3ef1fad154e22885529a873fc496e8d42a4170ccc82b93b320410b6e46093d8823f0b6c08f518b8a3657f285ccbcb21711ace08086b2826b12ac09a4b9583b6462a549c02d15251cbe3978b94894b12dc25240f781ee482a90ac57d2af926861b489a0a41f012492d52058c6a18c431c80cb0ae5480e96686310c6a563c06590bca40304048bf4c5d8a3253da394cbcb0e5121ce25888728ee71c243b9409b80da026a535cc5d14d603749d451fda8ca1f828f8d01b2a7547b68fe91a698cf036463351cf849e55aa300c63303f21802208c411097134ee31c845525c234ec34351a787ba469a8e5cd8b237b08c479a51938e4e464a6d5c37306ea36aa615c6bf185543fe37391bd0d6e43fa0bbc177286d43fe87f915680b3062c02c430f8dce134c99d830ea31f0cbc1168229035e07e453d513ba7ba1afc1b88c2b899a46a4290913b226a30ac393918e876b4f7489a86bf099a11b429486e7259a55d48ea870f02a20ed481a51c78dce455c55091bd2bad457617c84db0d8e0514b15816925b645728e1c0cb08aa2f2a8dec4cd0d86175438751b5898614c28d6c1c728b9469e212927ea167176c85951998c72455a8c6c31526f20c6a8bdc7e922264baa8b5c6c705f242dc8b551778c4245ea8b8c23d1c8104fe26686c7027d45ae36381452c560be4ad18a270e21458e31c92caa2bb289c38a515188da556482d5131827a04ba896c23b1e1d282e0df8a0aa2370e0424848f38c0a23ca87dc4f9225942ce041845b29392a6e0a081ad0591182e39386c105f22a6c8f68331237217548e3874b09f2182c33c8b4517964492782c6e90dca515a2a2c1bf1e0900062a2938500011d062ed84d70e81423e3148f82950f053403c817084eb1c9c3728275150d42262818505233141be25c85b7231941a6935866aa0a31c4c8378716a09318a438d95a8a08b0cbc4c35013aa8a40727dfc6292b513eee199936e9f174b247e44f4d8c72467a5f4cbe90cd524f612491ce8db7093c49e442f885e1b6a79bc59307a5397e927860f22c92f6e70a8e3d03b631ca5a4c03d169202c20bcc179019605fc37382f910ea4c947648017003a003c0cd819f1cbe455c33a8bda9e3b02c41154eff943a258274ec19102d53a6e0b18e609d17089451182289d1300540a593029d0b0894a5f822882db06440b64bdb816202141138bda9cbf19e433695d524ed396617390f890530dd44144e518ac2381a726c1bf1df9392688d92ca9c8f4f042f04e078ace190a6d2c5c30cd132762918fba983f55142984b3987ba030c9504b0b8a3e4b3439086c121be40d43a44a8d84a210fc33448f3887e199a3dfc2510c0a1efa462c6050cc51f9e39990810b510ffe3f3834886d3230c462836924da271c54682d71242110405c89cf07fe0bec5aa860b16fe23cc27a89bb0c66576c20384c3135d18061ef8600951b0da493689c70a26272421f80b916fa273a1ffc36924da271c05c89cf0a26272c26293ba86d30ffc49089cd06d20a444e7436987fe248499f836887ff0da40c483ff05f6391c8b843ff86d2297c4e389cd13960ffc4d7843925c620bc41392d712d5297e0c4954686d327344e4836914be248422190c9139e181459c4a5f939a0da486489cf0e36272417d84db0c0a146c0c48a5f138e2a344dd8bc30dc6264464e8b0b1c0e26ba1b4c9cd1392181428d89cb06d20b7c17a896b13221b54a1c86e10d4a2f0c1908c1f139e271c19f818d0a7e4eac1b394b320290da64e489cd0c0a0da449084431b4a273c877889110ba4ada6d2c9c9139a272c1b48e471242146c6d28db3138d391e195897e86d3)))) (q (q (ReplayFast.packedGroup 6 0x268c79a823b1fb10e8e13389810e8a34cc6658267136202541318f65014e180c30a89d50a360e8c21184550cf219bc4de8fd31fb20f741c883a9047221f420143a384ce1d14699809504c6029c30a89d5199626c446488cd17e23f3ca1983a3075634ec97b89d68e8b099c4e889b117e62fd44b685c31fa6179426d921086ff0fac7e44267812a05fc04a826706fe476c9b984590a3a040c7e783cb1a650dfe133809506fe34cc285c1031cc10dfe133837f1eca02548c7845301f6362c3a291bc84cf0dfc7b2809504ce13448ed937308b24a5c28e8fcf26d2142c07880ad1b1640bc8b78397237a083481c8fd71fb219741fe89be8a173f3c7b28d3307da3f5c285931103f2088a285c619290e3cda133cccb04ce34cc04a837f1eca142c3b7c10b1cc11d1611a82391e1e48e47ec450ba4b23f3c96e8fc9074e26cc32f86570cba3f4c7ec8fd70b12169ca6b85f124121862133c26706fe3d947c58ccb0052025406a918f01460dfc7b2850b01fe4784053820929f23b1c7e481df03521ea43c480a900061f3c1bc86a1939216f612889a08a170254229837f17e62fd43b7811686ff02541bf91db26e6116428f80fd02123f3c9b48d8b205e34cc1f68fd70406522c79a94b5081b08fc7ec437f812a0dfc21a936886ff02541bf8d3302120434056821923c23f3c1c3945d1fad0dfe04a918f012f04547304095812a3d9404b8981081a34cc1bf93cd007a362c05881f723790dfe2068d3306fe02547b28097124621ac7e78ccb01ba362c04793cf01623f24004800d004e01140238deb1d8e077c0d487a70f22142c4d8844d0199142e1bc89c70272133c248827b280a23d2206c37f012a3d9404b892310d63f3c07180d91996362c02d840d294e11347eb8a990cde4c3c79a440d812a3d9404b892301b2362c73080e319960dfc4358fcf1302029c3378fd901ee4f2a1bfc097124602547b2825313a1025e04b8917012e02547b2886b1f9e4ee4133d3690e6616a204bc267012a3d9404b837f22be115c28e8fcf079634cc9e687ef23950f2ea5383eb1fae566c7e4437f812e02547b2837f1a664ee42de437f8a16025e1bf8267012a3d944358fcf012e115c22883cb1a664f3401e8d8b016207dc73092ff02b23f2475b80bf13760de44d643cb812a3d944358fcf012e114413380a301b2362c02d8a991e6a08a4337930e812f02547b2886b1f9e1d1404a8f6510d63f3c1338bf317ea025c699803d016207dc73092ff0a6e05640c68fc920363adc393935304b626cc1bc89c8812f02547b2886b1f9e252c06c8d8b081a099c02d8e610a6e028c5f98bf5012e143439394b103ee1ecc1144267812a3d946658267016a34cc071891684cf332c04a8f65079634cc13386a108ae3f3c3f78f8ba47e3cd23f7c1f7041a02c47eb804928b91a8666583cb1a661a841bfc925012a0dfc7b247459cc214dca3b4267812a3d942de826708a21d146c580951eca2fcc5fa82311cc23cd43b7cfc30a6e30323a2c267012a3d942de845124dd099e04a8f650b7a252c13386a1812a3d9406e8d8b011e421a2ded2591f9e4b744358fc9123a0de449043cb999602547b280e30796142c8af84570a3a3f3c1f58fc925923b1c0ef89148a174ee48c743cb812a3d9466580e3124a0dfe126891484cf24949c38267082608ec8e542679fb2409c998423b8826362c11a8f0f1f8616cc19f90a6814f028c7eb94d50459025604a898124ae099a052c91f0c5a24aa04ac0a5014e248c11d837f079634cc9e6803d1b1602c40608095255226f21e5d4a71fae19c41018af328fd0dfe05280a7124608ec4b68bf317ea26c45a4843d1a663f3c33f867d1fa653cc2e281fd13a63b1c26d81cf1b7508ee4b68ccb06fe34cc072823b1f9e19f47eb437f999608447638a1d039a0f2a11dcccb04c20fb406b8fcf1cc2068c6c540a7814a192c5f98bf5014e08ec1d084d122be115c28e837f0ce219ec10c82132b363f647e983cf1a663b1c9cb81cf28510dfe052823b08ae3f3c0538fd7273e08041f68d328477029c05293b916920dfa053c0a51996029c8af92b908ae3f3c11d8d3307da03947eb89150cf6084c50e423b999608041088f3527562ba46c580df122a08ec50e83cb96ee3c3a053c0a5014e19f410c837fa4b24d3a053c0a51fae029c699821106fe287433f876b28bd0dfe48a8967284a10f46c58fcf279e19fca0540a79fae02941f693b91f9d02965f9949713a2231c465892313024f842218fcf08d20e844b6850b07820f341e58fc91fa615ec2de85c113a61d14101821904263cd46998ec7014a029c0e781e51e1e3ea410d8fd90bde07d43d887a50fde1dbcaa5837f0d423f6c381815724391d164e8896d0b82274c7eb931307de19343a586c11a663f64a5f821b0e8a3b1a285c96d13a2110c7e78ccb0a1608641098d331d8e287406b81cd1b164244787450b999625b45f98bf51fae4c4c393874b0a16415c2909517063a3e2c69982111d8e28740f195238ee63ea27c5cfd701460fbc7c5822aaa2f07f41008a1d1a6653f61df863ea66f4cdc7ec54fb839e3f4a9cfd4fb279a40bc9cf54fb9fae34cc11583ef1f924b24a069258a9ef1c145f754f39fae028c11594d5a0a618faa53c3ef1f920f04a4ec3ed1f9d525e92b826ca31f49648c78fcea8ef53bc9cf5461810e) (ReplayFast.packedGroup 6 0x80479a93cf0d663f247ec8a83047a11a478783a121222e447e9403d88fa142c23e93cd1b1600f4a118f6488fb3d9423e876f91da011c79a87ef24fe02c223ecccb1eca3f5c763802d03be241c3d487811d361dbc7b2847d07421d169f887449d37332c7eb8f651d8e077c48387ab0fbe1ea43c0802d00be14ac05a8225012602c40248fc907d23f3c74d8fd925523f4c32d885f2af64fc47878d5b1b154aa6339955508d2362c1d093f09d37332c0ef89070f561f7c2c0823704723c3c6c590911fa6217c5c8440d881a362a059ce9b1f5102be7b2803d020e4aa405780b31e6a49fe047927ea55314ac083820d1e6a08cc7ec866f270649fa937cf2127a1495e33792bca47f077c3e780550e8948467638ccb00aa3d940ef8fc910be1f3a8e5c5890cf2186c95e85f7231f4ea47ec4f3783be19b47ec8961041a4f2a605c57d03be00b43d487ab0f021f7c9f88c0b1b163cdc7ec48439d8e15f46658f6503be11a43378fd917e23f2442f8c0b10861e8c0d4512d9d8e3d949078fc90b0e14ac33c84690742077c01694130f521e049f88d8b1e6e3f641198b2f1e6940ee5f98bf50ed63f4c0f281cf1f523c3c0ab805d02ce4e9a80fc03d020a40ec79a85810ed63f4c80f83a107823f246dd81a91fb21eac3ef8b90a03f00f4082903b1e6a407c0428d8b00ba44b23b5c67f079a100a23ecf651fae3f3c53283e927e23f246c5876b1cc23f4c34580f108f92e567638ccb17e62fd450e81cd03c619fc7878fa9079252825c8c64d17212a0e325867f0cee3f4c7ec83a917210e8e7638ccb17e62fd41f48fc9150628740e683a30ed52a0e2118ccb005a241c3d487ab0f021f7c2208a830aaa16347e983ad172a01c4787805303892a0e0248ccb255e0e341d084cb00e2014c02a80571b163c3c84890db150542e622080a8904b00a43c48781104a02a2548c0290eff5184a2293f088bf3b1c6998ccb0052164c1d0845f01ca3f3c09a83bf0afa3f4a22fcd3304763b1c01480a90f0e1e943bf8a931fa6117c6c5909115223c3a22fc67b171a3cd47638d332b2a08fc0e6845f1fb1422e665802907423b1c8458f6501c6077c48387a90f12427e3c080a9000601c2845cec7199600a41d0805f0a560fb47e783bf1fa6287454987a90f1251846c586b31fb219349cb50279e6e4c3a69dcd3b1e692b562ca821315a93f0e90a81e10f521eac3c487df20ee302c6c58fd901f63cde33793829dff08f475bcaff1e1d36ee359821b289d21160f688450efe302c03893f11fb2015c6c5911d1e1d34ee1178f0f046216b482f8d8a940f34cc7b280e3006a3b1c0ef81a90f9e1ea40018a068e0b0fac7e74135826a3f4c54987a90f1251846c58e6115d23f0a09ac67d0476017c2958bf317ea16245c68f351a7602a43c387a5282607340f18f0f1f5242642d681350e0a0ee269dc0d501ae11946c5841321224cda5afc0fb0109252e76381a9242a07247e98acd1e1d21f669980351eca017c2958ec710fa1ea43c490771b160eac9fa8fce90fb06a490a81c91fa63c3c2c49142909b044473048478b4e484a412c003256118be0f682331e6a17dc1d4857b1816210c42387a30f024854aca8ec71b1608248454403822611a2133c64b00be14ac1f68fcf0cfe19dc7ec826707f6118413183ef1f92414c77f42678bd63f4c2cf85771996017c1f78fc920a63b1c50e8907109a4e5c3d087ab25c620943ef882b0c5e4c1c2e3423b8116021ca1c8f34812b14ac234949c80bf0254133823b08063d9443e805f129625b45af821f1d8e07840e48fd31e1e174457b4b5f88b63f3c7eb952714270fa45138fc89297100c7b2823b04ce332c4a5896d043e077c763494b999621f404a805f08b6100c7b282670d0e25b40e9845f94f23c3a02fc87d080608ec13388c9119a02544d8845f020e03bc01e8fcf286617344a590bf1f920e947e985890cda0f6441e90b900be284c106945704ee2d7a4a5cfcf1fae1a2c1f4894a97e3164c957445f9996025411d82671362117c532c3ad074e3f4c4a5c76b1f9121f611d80950ede3f3c13389d108063d9411d80950cba197c32b8fd71fa63f642c492bd041a3cd43f7c2310e8b362c0788e6088bf1dbc7e7440384ce025420182631301100e11d8095021a3f3c08280f304ce2fcc5fa89d1087610a44d889bd282e13d428383df0806086484f95cf07a5100e1338fd70e9e4c4a11dc267012a34cc11d840300f625b422f8f650e8a274422d8fcf07d63f245138fd30d12075492f8f0e8e8b09344b6445f880602540878e60880708ec6998267012a100c22f845b13023f3c1f68fd71eca1d143d9c2091f151d167b28ccb1d8e077c4b6445f88063d9411d8267012a117c22789bd13a22994128862b13463f6491f90c71e6a16bc81c445f84ce27442018f651a663f3c1f683eb0cbe195c7eb8fc91fa63f642c99403168602e412889a28807025404b8d3304ce02547e783ed07d63f5c7e4840304c619ec4b6904b1439100e1338d331f9e0fb47eb83eb1f92164c11d89d1085226f420195d32589100e6658bf317ea084c4b68ec7143a07341d1c3c31b7508ee6998267074608ec4c0809507563f3c07d8d8b02263d94053866f04723f621d5c3ed07d63f5c8688fc884770e8c13389b1012a274421d8fcf022603ec22f8f651b16274412882310472)) (q (ReplayFast.packedGroup 6 0x25401c805f0a5601cc01e867d08060eec08984650846091c3018983012e1884333960310c1025e30e8fd9012e10843e984f50a0e427430d4097a8223bfc79a40958072017c2958073007a080c79a8dbb1fb23bfc9c7408d8432572a039c039007a01cc2ca8041036e01cc01e87b31ec901ce7b28039007a3b1c0398fcf012a34cc01983eb1f92289c8688fd30742197c90a81e1272e1ea43d58fd90f121f7c83b957b0b7101ce7638f65007200f402f852b015e34cc019807307420f347e9857d1f8501ce763805f007200f40578d3300663d948688fc9129621f43d4866f0f123f6483b8d8b04663cd407b8e60807300f4039808d0426087c6998193007a01cc0468595042619f4a41861b0be602d404b8038816b4b248aa9254807301cc01e867d011a165410995d300be14ac07a9483151e00e495f84a3249e01cc046803d0b2a084cae98fd9130618a44c440398e66484c89c88d9036e412c1d0827b0de21b040258fc91fb600e46f5408d80e600f40468fcf016a34cc09a8fd301b2117c1bf4135999602347e780b51a660394039803d0476029c76340d98cf616248a18b8d1e1e3cd411e80d8816b0234039803d043202d40798d8b026a05ec1e980490b2602dcae98093231d05ee6c58fcf007a017c33d910f1fb240ac1fe843f137d04d601e8073011a3f3c665805f14ca10fc4d9867b143a259a046cccb1d8e00b4039803d011a34cc07a845f1f92161c09a40f580e600f433e805f0a56025c23440a7805a2394549408d821a086405a407380be3d94039808d1a66029c7e780f502f60f4c96484cb21b602cc3d9803c82f7029c0bd8073011a34cc0c9c70520963f220bdc073011a34cc0538f65007a16540cd82090e0a3cd47e48371259208cc7ec866d0b4e500c35d902081eb414c1bf40a799963d940468d3300e603d41d0817b1fa607b40538ccb1eca01cc0468d3301c603d40bd8fd303da0e8448b803d00be14ac1048a911e6a409c6c5417b807a3d9433c89091a7503d66658f65011a34cc0718029007a01cc2ca90531f9203d47e9885f0af621143c3817b24ae18bc7ec417b841202a40458f3481eb3d9401e867912123cd411980d9a06a3f62059c42712f902367b2876f00e73d94665803d17e62fd476381df00e6035404683a101663f3c06c8d33140e20947e487a906e2164c90a940f28323f4c2c2827b07863f6c38c8deb11ea0a5c0d0868f1f521c2491e86d722ea120c2b9827902f6416206ccccb00e602341d08ec71eca03647e981df005a03d454940d99eca00f41d08ec703be00b45f98bf51e6e03647e480f5282606942c28fdb0e3237ac47a82972a4503d63d487810e89036606a923e81670e8406a8f651d8e077c016803d016634cc5038fc9077e3f4c2be9215108a1ea43c3909e81673d9476381df005a03d46c593f10efa1e8c0598a931fa502ce7b28ec703be483c0d48fc8811b332c0468fcf1eca3b1c0ef89670872017a04acf65007a2cbc7c5408d80e6332c7b28ec7005a00f40468d33012a3f4c06c9214812b00f4039808d1a66332c7b28ec703be00b42c4867901b2503c0d481a50b0a3f2413d8fdb29f242fc9229023001a09e447a408d81aa2fc407a8d8b011a48447e9408d9eca472c10691bc80e7332c7b28ec703be01cc69980e3122901ce7638f65199600f402f8073074202347e7886b084e10fc48f8925072a3cdc60d408d9d8e3d94295912d1fa6302c54940739eca332c01e805f00e63f3c4358a65123901ce665852b225a210c7e9403d9fae00f4699949d007a34cc7eb808d00e63b1ca06863e80e7017c039808d007a34cc7eb94a70a561dac7e984230806192c33b8fd9012a079405940958b3e17ac0c9857700da4e749cb83ef0f421eac2618fc90ef21f7c29a804324d220ec2e3882f1fb61fe434c83b106de208a046c073012e0e8c01e8d33199600a40398fd704ce02546c580d711320fbc7e483bf1fa611f40f7904b107e3ea40fe82bb054e518479a8deb1f261e0c092808c88fb035c48a4095999602547e9847d03b63ada23ec267012a01cc02f852b0d663f641d18fd31fae15dc1d08b9110821ebc4b08073007a34cc7eb81fd183a3cd2133c073007a34cc7eb805f0a56099c234409580e600f46998fd700be19fca7e8094874700f469980731fae017c1d18267012e02521d1c03d1a663f5c845863e80e700f46998fd7293a01cc1d1884d199510363398846874701cc01e8d331fae3d941d1840d07420fbc7e483bf1fa607b4053c0a71522362a206c03d1a6653547eb43a39a6600a47eb8f651d8e077c9ce80d98f521e24a308d8b014f03fc7304073807a34cc7eb949d00e6332c01e8d33014e08b4a06921f1f91029e0398ccb007a34cc7eb8f6500be14ac48b80d907de529c6c58fc908d2118451393c880e700f46998fd71eca00a407183ed122e3f3c1f780a704523f241d083bf1fa6196c2bb81ed183224945488f0f089a362c0318a98807b3f5c02f803d00e604340828fcf07460844825945c80e700f47eb805f0a5602d410082111e6a3b1c03993cd08fa3f3c28585811fa6073c9be840c8b03284c7e7450b8882245223ed03b203d01ce05a82111d8e080479a852b19960e8c0168fcf172a241c3d4878108fa362c02a823f1fb219dc23483a100e511f605a82111d8e241c3d587df0b02) (q (ReplayFast.packedGroup 6 0x21141958982981726cc702898c96a32d445f8c1770bce2f0c8f0836924c6108c54e8bf105f629d434b8bb3102220148468c0a97e305dc5f68bf096a305dc2f38bc323c20da48628bed05ee0cd452d8b5098170cac4be4bf1865625ea43ec60510f92fb65e1817707420cacaff4b918bce05dc5e190c517212f0e0c6817697230cac4c34b518c3a4c6c980897a94b74bc490d871094b30ca40bb4a1588b2565a4a5d21b29f21a2a0bbc5e702ee56941908a151356278c28d8a5b13ba181452c894b1335296e2f395dd02ed285652d85e702ee0c844d495dd142a2692589c3dd0722109440d87ff07e1296e0bb8321031605fcafa91e126e6296452d8b13209226543f689c894b7276c4e18f95136d29661978177031605fc441c61d263639f2421c9c3136e276ca15862711051f8e4088bb282ef05dc3d9c73314b505de190884302ee24a448d892b209224920bbc84306421ecc4d589e313ba262419781770fc629623d9c84306421ecc38d8b51134a438442247b38f6626a25c0cd8d1391210e2f38321172224a44958843123e11445ac9259123a24843f68919065e245a421c9290e360c84421842308ae24741c88b8090871c6c48d925910862ede99282df2159210e490846b123a0e444214b918bce0c845a889a913562e442288b5924b226744d0843d06f21fb47f8898b25e2486c8f54b919352267c2158b9108ae2674846880b112243ba5c8d3792ab52d662288a9d09a64c942ed816321b51fb628d87ec962726346c689ae9507319c62c47ef87de3dba39ec1cf1951179e190873d0bce1fba441c39111051fbe49384350fdd1fb61bc84bf0d5a1fb423c47ef93be2c4c4f045e797220cb45c8907117221fbc39e832106d22d64b2985e713c626e4aa9817f13b9179eb2983691506179c0bf89da96b324ac5ac892897230c8439e87ef2b722e425cac18b23c12e46495891b289224623f7c7ef171b0cbc4c24b1382fe57d48c589d88fdf0ca43f74a8386864cb44d047ef8fde1cf41908a830a3a2ab4495851b22a645b2541c7ef0e7a0c84adc892b265a24823f7c73d066256e4494473d8e7a41c454187330fde1cf40c683690652265c36a8b1296bf36d4ae38e8095071fbc39e832d13bd1fbe39e926d15061b541b496430fdd2d663518a370a1e0c848b64a8386521cf23f7c73d031a0da49369515066a16a239ec73d16a2269a39ecb5113561cf45a8833312f11cf65a883210fde49645ac86df1352262c38d851b0d4a42a443f880521e64a44541899d098e423439e899f0b7e11444d24a8388ae112c54147ef96b22d4419087ef13512d665a888ea91130bbc4444b5186421eca2f3c9b70bce2662586c0bf2ab52b46857956a9533131c05f95f295231b9c26990df05721c5a547c5bb0d012a0ea0d89a494cb0d0418f4a5da78643ba52dc3330b5105de221817694b3096c1a64a458a4a122476283b71fa928d628e951a8d9f135428e81450d9e28d251ecc731c7a079c7004a258bce276a50acde31089284e30282510692465c3f086ad100a272ca6480591381281e4cb851b0c0a252e1709120920f45f4881488184ae096c48a4177a1b205dc44048d984a2226628d87bf8f7e13b48994881908a50dc4cd86ad139d21f648c8bc3125505de30290d902ee21ae40090d92a51217e34b8a3f146121361358e3e908b181499f4843897e4bda420c85b0cd51fbe4c589a105ca1fba29cc71b0dbe14e45224821a88e24623f7c71b104222043f7483b81c2039c625482581ca33b23f7c51929a51ecea3287e122111eae4f0862d138100b601681e7075a2b4454947a58742178a3b5c00d008a289229ac5350ed51e8e48789568f0f17dc1048595176d1e0e25084b326751de652d8a5d084a298a186c52906191dbe85e8b508ed73f2c66383a91f891d7e21f8a588e8b01040dc4705899a1adc38740f781ee2e62359c4190ebe0e6c98c4699a442493a34ac5911d6118fe30b8e5e8c5f16b49f74097812e3a7c65881e71ebd17ee33985fa8c37040c9c045fb8b4e50b22e3c3a108d116e602094688b4704bc8b9413580ae04d22c0c36104d9151e2d386450c824c742fd928520c514d629a8fc7075a331229ac3a5074e3322285c5a30afa171c9ca940e8953151c25481cf03b63232254cec119920734786447d88da285222fc4a3294110362fe92b2880713245ac43fd837e25ca1e5c4531c8d0ec6a9a89a487574e1c03943818ce6288c1c043a3854e1a521c0d59f02350dfe1bf824f049224521bfc9650496246a1b7d36f13510a5e129892e84cf1584a57423ba5061c5a0dbc58f10d106a60cd9105297d06962d7864883271364a95417b8952140c3b04135805201c207bc199157d03d696483bf24b1036604284db14a102d65f68be108ee2c32057c5ad0e1a53da04bc097191a07b4760409783c2077c664409584962492046c3a1071101ce492824f1349017e02d8b5e807b0f342064039807a00e40398ad5015e02547e7809700e600f401c808d1a66017c05983eb072a11041e5843f1f92245c1c0898301f2574c41e40af812a3f3c04b8ec7007a00e4039808d1a6600cc11d805f17e62fd410190b91e6a1e1c3d283eb1f92289c1e28fd30afa503c0e781e51e1e3ea410d8fd9047e362c51e905e812f00f401c8073011a0eac6994095807201cc0898095122e) (ReplayFast.packedGroup 6 0x56c3b292a305aa12cc37686eb11d6463427a918703f240e4a0a8eb527c6106c9df8468981755fc5ba4bfd84be2fc6195836697db275c9ae89d0978708d47b44b919cc251646da4b8d907e34fca34848d001a50148c34b75899e20fcae68491230e050c58d8d0281234eac26795cd222e20fc02692ad0122088a5a8cead18590b562f287670aaa0b52589d3b328d92b7e20f8731200207b47bc42d58ece428416a4ad1887e2b7c79094408f8f00543e34aa7ab0a54bc3a54a9b8496393253dc2fb14f52a4669f85b902d129ee0c48bfc94eb158c2b48641179529b6314932e86530ca492144018e36100252dc6151e3a098c9ad4a5984c62292524d17510691d260a282f90e9128c60a282f90d8e58ac82982d2859706840cd82ca8ec71d8c116452d8a5a11142e193c6942b4fac7274a139c522bfc6b34a0785d6396a4dfd357297e1d2a47ec64d1ee923ae25186eb21291a4e0fb86928c6718dc3198a1a914b176ca9348998d2e14848fc4779837e3c4a285c1cf0a151d7e25f91d28e631d7c3bc44038a3a100a014c02928c103d607a90528c031cc4300488782da2a6a442ca5f2b7106f612381bc90ff01dca4447058dca1c1243ec0771de50b460b682d0859b05b416642d382da0b4a165c16d05950b260b682c8867b05b419e474782da1d1a426c16d26451eb603b95788e9305b4524473b82da418227ec5fd14f50d7e2398e8886a7076c60c43318dd2475a197cb7916e90cb619684fc837b06f46b24329a33649f20b6c33106be05b4194832f13110ca6190832f065225e4851834b05ce25821a3c87f154e221a162d0cd0e7505b61af83530dce0d1c1a180770642136c17c87ad0e9256148b590f7058a05b45d288751186396445347ad868e0cbc3d689868f7f13848bd47ad8642260c3c7c51504a21efa1a9c35317191d26007801110e9150623b8e38886348148ab435f80ee0d7a1a9c07706a60d7e197898083e30bac96b85c500de21dc3d681f086a74114a9888370fd6479c1a3c32911d50b960f581d11c410b56265911a854b499c4b0417798be316c1458c6280ef0a940bb872d068e0d7c0c795af00ee147c19c82d705aa43142a08a6d0e924e44321855526bd01de1a3835f2b5e063c15281770e5a0c8403b84d30dce55b4ad892cb24c60d4c229878f250e1c5c36c90c31c0d01dead7836908d6594c51b95f502fe143c1ff82e5097e0de4218807713be270430290c70dba2c4a03bc6a92aa616fc03b89c28863276451889bf0dc22292172c9b7136a26cc35684c105ca1b84302938a87ff265c4cc898d2aa626521afc347086a0d1c15281770e5a0c840bf835f09a64b2c6ef8621086221341ff89a5155a57d450a851d133e267444589a087ff18841708aad2b2e57d450a851d084621f4302825107fd21f64e489bf13661ab488894c5176521364ca86052bc6208647e8f288863276c55695f5142a147452c89b70b8625ca1afc17f06be10c4adc89a713b20b845094431831621f21afc997131626544cc82e92a850d1e0bb835f08620d1a3d9c0bd04a6360a218c32b219226121a3c7b306be0a940bb8321086224a4493891b1232134cad882e1068e24946ef83ab0c0a3ef48418f80868f246c1709533123e0dfc1a3443182ee0a941af872d064210c4410884d07561fbc05e92cb0c42441c3cd87b920f22592426c9a713be281c4ec4821931626544cc825b113110c61af8177054a1cb4190953310424e64883895f0fc2473c4d3899f0dce10c2410c72d132e263c373939908630f74a35435f88620d7c39983390b510d7e152817708621bc4195833f12ee16a435282e51042187498d90151f7a1b541af91e0904354cc9cc80cf1b1d10c615287b3086224a4410891a88630a941908431230226944c589a905ca1b8428d86a50c0a3c6c9c58c5d133e131c4d094e1133910c615281770de20c84a9980cf017a21344c589a9133e1b84352842b110a26742638430910b115caec86d51b2d213617490e31386511c4c747ef95a2441a2f3cd250fde3e02152c3310bce0a949b9884d02ee2214548926308a640f427b92cb2186391a52cc9cd13b626dc4e184bf072244448f491d2910b0ca42f382a5109a21f403a922f13b121f64d4929513bd21360bf82a49087554c49342a5854a0cbc98d861d0652179c1d5884c8bcf0cc42f3481587d634923f1c2e705d225c236dc1bf1df5179e0c583290bce0cbc30e931b0756536a2f3c18b054b05dca9980cb065e13542f38a9111560a922f3c1772a660c84194832f12f2179c1a6834b05d21b6a2f3c7e12c3e245a1f9c26d1edd0cd673482b987de39f2152d20d21820ae4152911882ef05dc195898917da179c0bb8321102a1f8c43e926323c243141b48a5907e622142f3817717da20543f1887d0642498c8628a5923c20da41bc82f7066a296c30e931b1ff10fce81e850f23c20da49318423218a24a422989c310864c6c371825f07e52966211891d136e26cc229871b108a57ec4d64885910a114c3f689952c6e263a442c7ed123121f63f1881502ee0cb40c78929124a296428d887c8fc720545f685e702ee55b448e9071031a0bec1b49263153a11ac25f8423123e1b8c53a839110361a5c3f1481597da179c0bb83211786498c8f0903d08460da42878bf117222d4460582fb14ea1a5c5d98815110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1484048918706b63a140fb8193210202e416f8a2f036229ac54041b18dc226fc80c936b1815064e9c085b926c102468428955001a1d8a030c32b01221054030808105be50f4a589299016253fc032820903260d6c1858c831c8a33fc7088e4f01c60a144964193840e2452048c081065602420b2c3970736118a048c72701220d6c7228d67047208d4b0940918122070c53c81c7183616d418c850509fe4fcc6b08e370472398a048cd8f17863c4a032c74b2afe08b2030c32b012210540408c5905f650f457f94b100ca018406785271d6a02e4936816506b60b6c2f2819303610b6e26c883326c654ac35d93d9106906c6a58943d0bca11a441a95d12afe373a0b2d26d0172059429f8b3b263a1b5c13c9187223d064e98e8b9a82cb11b4267876709720b6c41a409185f60204048835b017230b4393832b03262c5c53c8b3b263a451443481650dae11b4267852123e2415c1fc90210b6212e40ab81510a9e20d20b2c08101724c744348b3b228a29e458b8727065643ec3a58b45204216c434981650659064e040809106b60cac5d3926d0c5e070c57981c1038e15542b0800903721ef40c9846d244d064e004836910662d4c36b838d08d22b7c0c9416584122daa048c2fb01021c9c05c832b05be49b40b28315231a306c3478b3b012206c20b2c08101721c9c1958165162e29e459d931d228a429c43485b10d260c6428293f306cd1a4ea048279001a052c0dc84b902ce20d20b2c081017230b4393832b0d26461c18c850509fe0594267876729420d9c35d815502c6292490546eb92ae1f5449f416581021c9c1958693063213fc282926d01720d9c0b294a10a7d1a4e040926d01720caca048c1b06ce058c0ad853f0ece123c5448773106919163708c1917d914fe16f81b186d21bac78886e1036230641ffc62913a106c64eb88eb13b902060d8832b0102097c0c789e507fe0becad7836905be1a4a1ffc1b101020cac12f818f13ca0becad7836905be0bd40c38a5f07fe14fc4ef8a25136d14fe356853f0fa2278229fc519098258a443885cb08f21d649c240818362063404042af83862ddca5085550dd24b3c38742079ed2333c0718d348327339c669847718d505f60528c99039232a2052ccbd13f23aa2040c2fb05ea06c40be91e106d20d6419f852506560b7c36a84d5146e36e42798081055e02940a88b2116a64064a54804b18b229ac2aa85590b2a163c14089410dde12e40c992b926ea0d7a0c9d60d1bce25744ad875912b102960d8852502fa0cfc26a8db9146e13cc04082af09f213dc27a91e106d20d64195816b029a052c62c819325724dd41038a6b0149081e10380470dda0c72052c941123a0294493950b123d064e16f8693235636e40c984630a7e1084535931d008e06e20c9ca6f032619140238a6b124a4cc41268f82855f055c02081b90aaa15643778a5128e612e2040c1b109aa14940be8a3709e652848f086d506d20d6419f832b05be020495c82af251e1a4a157c2df02ba2d24111830b158e0a4e4cc89970eb2266a040c4d50a4a52848f08081026205745908b5320320abc62c8a6b106a24e414989368103135429294a11b72478436a8081251e2e444b14693a76225d2040c15701022d243e38b1b07fd020604083bb29721d8a0bec2f502f914fe492891d108624a2157d019143105f60d885250656135429f817d17e2098413e9071146e0da427984f5230e4eaca5094b303fa568436a8db909aa0abc8d5816b029a052c064827911822cec6148421143a3a1c75d873714ce217a157c2af0daa2d7a0bec17d0d25316620a80c8963708b4563947b04f11d9630289e28d27006c34946ed963609e229fc4d506561cb429f92a306ce1d946dc84f5230e4eac25b86ed282a1a44130920102d60054006903920520212348c6910551306e0e181c10ac22dd600a827885e333a487741b183620bec1788aed96ea25b2178c2df03620bd417d8c1b18b21f444ef8aed030e0bc262cc99b13c6278435284c528c641ac9034c4b8faa274260dc97512e225cc4b184c522cd0bc660d899913be1b844db82f12581306e60d87d18e3643ac37187d1111d306e4cd89e113721b8421c94a296eb2dd44e94b8da69a25d25b4caf316d12dd64ea946313ae449c447927095db1b842628a39105e209c37c936d2b7d28e626285312a62138426f912313c528be4f089270dc64db20d8c33f065606c412f91e28363432419f92a30dba06c416f897126da249a37dc43f13b11bae37586fa8ecf133c3b34a0d83aa31ba3b3cb8d16e91bee3bc8a0c8dd70da428889271b66276216ac2691cf1077e51e81e103be31f20d8c2f5036225b44b187f312e506c619f872d06564a8c36e84b309461da416a86eb06d24ecc16f876704c220a4576836702c6306c51c86fb0b8a03440d8952b13611bee2608a2f0df5306e1b48c19a16a302e9b689188ecf0cfc39692a30ed2432436a83690982302c51c87671e5a403c2e08a0a8ecf0cfc95186dd0e5a1d943108769219216ec3b3858f0b1a4c9c37d887710ba3cb47768ffd202a282c0e483e90cd1302e36e8369216a2654475c51123dd1bae12f833f0656478a16ac2f506560cfc9d990c905aa09844148aed06ce4a8c309818902b623ac8c39415001a302c3b142d5867e1cb417a84cf21920cac687893b02c6) (ReplayFast.packedGroup 6 0x1fa44029113285d0d861db83c509710d764ed832313290d660cf9348867733740e68f2686732d9461981e715550cde9eb8f83201a197c8024331866219643298f7e866323f47b9409b8136335a196c9631326266c4c58997131a144c21c948c86570bb41778970859b38cc0f68c7684c3145438d83470e71097e3548a1680bf0cac02f4061849a369202fc05f04be018495041b18dd2371a048c0950651020629094c680bf017c936808100be55c4864832d067201840488261012a0b340d842759d5a36aa0d8c615119a275c5aa86e30c0249d44de40918102432402f806101221b04165805f01020ce40308b51154d0246040805f2ae2432419681b116a202441ae82cd13a2275c05e8253211e110c13a409189b61c9c19c806106c64ecc04894f50d7a07e410191250ede2dfc9db87172476589a196c05f24da020402f957121922484495932912450ca68fd93ac8633133c41f93c528d2573213acd8522fe3de2040c08100be49b44e9805f24da248c8838799224e518c4b640818632017c936808104ea1c9c1b0931f0a420b3213bc4df224509d6196835883973a440e141b184ea017c18c82772ae20ca416680610672431405e81b11c06072c5058a1286530ce40309571218a380c4eb836906d6091c6db8e5b203a277415b883108920cdc4cd427580c2017c7018277218a0ca444f8319067224ac5a881b109b61bac36091b904ea2eec85b962706750ca618c805f04ee0184ab8892b1242380c25e8511124a4cc4030805f1c06249421f933c84ef017c936832900c2017c701833104ee582c538427780c20ce413b436193ba27449a689d886630ca418c833106b327844e982838dc60a0c67d433186320ca4196839b13ad0cb622489f12b250ca602f926d15160c6605c805e81c729a454180dd01c633ca18bcf0b1952078c74942db87d23c8a16ac6050eda4f42166d60706d10a0e26f83168503373438b4245988e304423b8b1c810324ac9a6892680bf02044b98081122a017c148897480bf0914040897300be0634040891512de0a0c4b6424586560912040c32b010109f634b82cc841b1ba426b94ec810302040c6805e8103083403082db09b6020413095eb03862a6c494892312561b8c878931725820da48b58918810309f4040829113b6072e05e81ca810309f4040892884fb0c644f1420d80be0634106824580c22902106c72d067e43240308769041a0b520e5c6290651017e195805f036309f41b0413ba83e1eec122405f83620cb487490c9207a13cc030807706ca13e427b84f524c621fc5a8805f039601dc292846305020d6202fc077287a0d9c02f813a850301dc5a284db082a0ad418e81f9050212d425b84a50842418c38b42818a4a136c0b88331007e1f1c8828280882b1c4c38884b30dd2178498e842086b3136c96d816921fa56148288415094a453a0e5c06100ee0dac81e84f909ee13cc29284db2942498caa881cb03fa24c41ac441589b64b6caa880d91692414444381ad0616522c115413b82762d1426d816913de05c40a09585029a009415a954086cf3ad4a1e805f050205a2196c32d065624a4030948913b60d9c4f1839ba486224c3ce910686cf43240d8436180c20daa1acc4db15221c44389959f13dd0cb60d8806106564324a448319052202060408923124a43bc314889110ba23ca18cc92b13ae0a0c4ee42d5924e277c4e989d9050714546d9405f819e112c02f41b180c20b54141887f03620b6e16d89e1124e0a444ef42db95da28e44f3882a85ab0184195945485070b5449d897113c2249c4ec89df01020a0c87742d580c20cac13bc36b140e09f2106c2eb0a89072e0308e291c22072c72d420983b23852103c4a1096a05c20f8c6df0d46461493841df8c1e40848929564830f06fc12581f081df55bc4b44095803a003c05883f88103093404a4065947a077c63681ed1c15018610386970102018416b82df05f649b4032896d12e24d2c4b7406585f6020403082d7030e062493682f5040e097c05c832b05be01944df957f0082048421182090a260b544cb89d90faa2782032c5e500ca06740e18af303822bfc2da85550ac2158c3de8015029a047c36b84cf0f9501962f2872711d220d40ae807f00f2059c0ab86cb041a019436b85211885019603f85550c2e1bbc3a78e8500ca13cc27a80ef020e0c64620420d8ade1a3c836812f25da3002104c9931896275a103c0810412447c29083690a3e0cac3a5835b00c229ec17a818729f2083410382772922012c5af4207840e0da2106c32b0e96097c6138c1b041a0cb213bc061010229ec16b81870bca1c9c19590fb168a447c28f84f10e96373c12f80b9106a057403c816702ae1b2c13b832d025e07dc8b94277906a0c2c11180ef286a041c13b8ca305b6408216ac6e105a90826104818900c10c6620d841d0736429a16dd3d50e6108265fe8060840f258c4b689711026259a030c2f500c1071e15d849283272bcca92417d9b4e07546d840a582fa02944fc930280c30204030835901220cac39394f504061d3c28f836105be0bec048827d04c21c9c05c832b0e9e4edc290868f06d21b5c98e8645145d0246195911f27121d2a030c2fb0656020403086151f76064ca1e9081017202440d8c971171a25b20c9d57f0ec50246040872700c24c7c19586151f76)) (q (ReplayFast.packedGroup 6 0xcfc46a80eb0bba214c80740eb85b6032407580cb089652ea16dc0eb019657d407580cb08a230da076d0cb11f103ae02f88b9031e236c07680eb067e23341a884c51796108c6d7852e81d703ac0658639031e032431080ed119a0d442b6855b0da20dc419f88df1ffa0b6c87a40eb919a03b426280eb0c420c5c468825104eb49bc47940eb831e236c6d58bcb00be03b407580ff00e903ae064818f00be23341a880ed0ab615a430c856d0da20044011801f0032227435383710d463ff480a8dab01762f2c211860507de03ac45040ed919a03240c780cb06e215a42ad8903122212f40768619121a48cc9e8860504a220c47fc885d06f223cc4808621089e09d2076c8cd0192240c25e818f1222032c1ba836511461104a96882b106e43cc3c683671b56576c05d890101da239a1b3c0c90196188431c944d12250d9606491c3174a1884876891286af032446a4351831e144428a8904867f063c06480110046007c00c88db11aa1a8c353431791b6063e18b818f0192237c46a934d11990c5e0c7831715ea2d4218bc5530195063e0c788cd00460064008801f0d4e02e445c901d106e1fac06488d510524724468418f819654cc064818f0f5a1a5c0088023003e006446888d50d4e540c45e418f8a3e53ba064c05f031e03240658371062e233419f873306a222e4468962f087e09447b78f7906f2113c45e4351867e0c5c46688b906ea03241b980cb27fe091c399818f06e22344b17843f141220c442e83510dce493c3108a8d0cce180c695844f1152170c45e4351831e29d40c780c9020230b219fc317119a22e40c788d111b610fca2088370fd647644544317819257d4065418f819257740649631117a03245d288df119a130cb1993ba8193017c2b685710ab6063c18b88b91136236c1708323019258e446683512a0a234421888de81930c5c45c818f11b60c8c06580c90ad2156c03b8a9d113a234430c860504da3d8218bc18f0192032c2b4855b1136236c4588317153a234430c922c862f008c00c8011003e0dc4b1586a72c0e23320c7c0c9218a233439980cb113622e4b17932911be1b9c9288b8b11a2063c45840c98192017e02f80b28193064426d80cb06ea15a41b9801f0ac600640648c37084240a422886411f4a1b9c0aa905085eb136c84d8ec8845308a4059422b845602ca16ac7212c310a9622d932084d7428c1a541bb929a38420c7c4bd0a2214c441b87eb04b61f040c4c2b7069d030625e851105a902ce059818f219206244bd82a50166063c17d80c1010605a48bc84d7150e083485b8961038a06ec132c1bf062d0626059826513022624371818f0312260c261844504d6261cab8897f0a2229b2132c18f054a06244c180b3018256bcaff90c524c625fcb29861d2636114c1bc8ff912fa4bc4167846921be26220c7c2a50312260c4c2818f130216a4aff955306c9063e4c284c50312260cab38960831302cc0608189031e261405982fb01820b5c4c3826506d605b44bb90c9131243bc371888f224e0d9a0c7c0b3031e260406082d7130e0bd4940898885eb0a9406080b305ea0cfca3842f58166063c4c080c105ae261c3f980b305ea25da152c0b3031203020c7c0c105ae261c13280772b5e063cab6897f2bfe26141b586a305be0a92059c0b313020d5c0bf80c086af260c05989810b520d5c4c283650d460304a8183b686af0d5c4be80b3130216a4399807712f2030420a845908ba25ec4c1861d263611a44c486e71fae0c8c4bb92e1028e18841e244698b522db431383c4882b02cc4c0835712fa16a4060818b2bba57fc30f89830c560f16445897e86af0d5c05989810b521ccc0608453078a187498d9002878b02cc4c095330182114c8e08357816626040608357130a0f14aee8982878b02cc4c0843b01820ede0c595fe86af02cc4c095b9018102ce1db80b306ae26241db83c5130a10544c38469229a03042618c9f12f50d5e4bc83b7078a2614396835712fa458c234c43f130510b625e90e523b10d5e3968415130e22b4455842d086625ec4c184d70bb64b2c55092d10c6a18c487f82df220a25fc1ab90f8882b10fc4c184152b1e02ca20ac8ad115610fc4c18c2b12fe02cc80e882b1312030487692fb0c4202eca65843912f50f16a8f8978876f0edc4c48979082a25dc23489872a3e261437383b505c225fc504882b106e257c3f5834f078a0612234c979076e262420a89770646510441b87eb06960bb44b04415915a22aca8f8985171621d44c38983288220dc3f591d912c1104e34b873720d10f1612880c3130649444be43b7876e0f145c18986878b4524994897e876f25dc371931706cf4b044b0426b8a2a2ed2060c91713e203044c09577122d0636174915a8183063448b80c1130a0d9caff83650b521464351843d06f24b4c3fd40c1831a0d9c06084d30b521ccc9ba8882831b16a448b80bd031a4a744c4418d922e093c1a180c12a661cb44c1826b031a261496592ef0826110c7bc418da302245a060c3c5076e26244be89170182033c0c68415232a1f8220ac9170b52093c1a188ad11560d3c1a6832312ee0ba44c28875130609ac977418d92f206346b343c592fa245c96a8980876f25f448b862d076e13744c043b78b521c6c93c436592fe0d948f04367831a25e21b2c97f2c36460493543638fc2) (q (ReplayFast.packedGroup 6 0x15b438a40818bfa0d42008c01101010ca6008832886b300441ac41df8022077a349c011162518ce00886328c8b0044359463f80221a620d4c011035118be00893d28c4f0044724461d802244fa08fc011023d186600891c68c2b004487f45dd80223c1209fc011027d16d6008863e8b53004450845a38022286a2bbc011163115ce0088a428ae300445aa456d8022449227ec01109f915a600892248ac70044a2b455b802247da2a7c0111bb5151600892228a7f00448d94539802246c2297c01128dd13fe008887289bb004488044b780224fe2252c0111475124e0089568891b0044a29446f802250d2234c01120d910c6008930a882b004443a43f9802247ea1ecc01122090f1600890bc876f004443d4375802243021b9c01122c90d96008903686af00448104351802215ca012c01100490cf64da8759136d0bd628c94e684d309a44ec85c313690b5e008815d0b4507ee11589e903f50a661d085e082bf0a640af84cd05ad057e1a8815f00be0cf410e816d24610b5e00883510b220a640b680170d6e0b5c2f881b10ae50b5e03b805f06a216440af833d043a522c30c85f505ae0bd40c893e885eb20e40b6807706ae1c5c17a924725b62a8c08894010e6237c21abd12f247605ba16bd48b00be01dc0af833d043a20e418383510b220a642368483292a12c425782d702de44bc38b435182be017c19e821d05350a660af805f067a08740b6829b1072097e2c8956082bf017c19e821d042e05b41b282990946136c0af86d517b22a9417f92a306ce097c4b5429986ca0d5c02f833d043a05b414c83510d2a0a021a8c16d0daa4d44552429980be0cf410e835706ca05b438b86d5154a0a642b08d028533017c19e821d042e0d940b683570e2e1b5455282ff06a20a64105837308e22fbc5f24373843a05b438b86d506e90a660b684af0e2e1b5414c436580220edc266835700be0cf410e820b042e05b400b87110e0a1a5438b84af224a340c2f8837306c90ede02f833d043a05b4a3d948506e90a6614c8bdc86eb340c552437386ea0c0c1b9437183220dc472d42e385c20b8c4b243759d523d6413f8f5286e73eb41b5827f1f4208cc7994371832228521abd47b06ad0dae74c82331dd507760ee81e919090d9e03b832112ea25cc869896c86af00440b68d030b12017c19e821d0416005ca4583d906ae0c7c27f8aa5275e5344380814320da4d8c2f0435782da340c02f833d043a0c0c1ab436582da1d1c98694d086af05b455293af29a21c1c243915117ba2d9413f8bc485332d9414c8c4886a33aa47ac82991f090d1e5ce921916110cfe2bb835285af149c23282d718490c5e00895eb28ad0b6e243852285af206416b842b10321e8a16bca630882243a069c077221502de01f88e0812318540594017858a22bc05b9447012202dc28a80d3064222bc00b82e111a65444a8293350986237434b8aa1117505d628a84c50a7102de05b88d681a702dc457809111ae0c8c06988dd0e5a05d4b1a40d38646067c0cd82d6816f024405b80d32a3e234a05bc091115e005c46180b7097a5442069c8af0336068435f913525d2034a16bc3470a2a514455e8603048e053a00bc8af0122005c191878f119d005e00b88d681a7066c0d080219c22393c1468e80802f005c467809111ba428c8ec88a6802f005ca8f8090802f234c048819b0042003c00e81a1002e22bc46783b502921a9c47a84bd0a220c8460f40b7833e066c007801d0642296c059409191920b1405b88af01a6225c396807702ea024446b8323049e3e42048c077016e1cb40ba809105ad05d60cf81a102ea0c7216bc2c5115e0b848c140918a3e01dc12380910165034e0c580d2844b19f411540b7858a237446480b7115e091c112888911a622bc03b819b034223d45e086bf16b5089646b83230e360b848ff90ea81d702c411540d3a3c201dc0cd8021001e06840a480eb158d032e6608950816f034c2b7819b0aba068445788c900ee063c11282d7158e032c05b86d72412042c04a9622816f01dc0c7800f003a02da112c22505af056c8f08b5a844b01dc0c788af0ade066c007801d0aba068456386d9016e4782069c0d3115e232411282c580be22d205bd259016e042c04a42258336067c0a7860303423aac34b82e111ba375c0598b5b090e024446b8323058a43ba048c0110ade15942ae8aad0121063e1fc80b2829f089405940eb8ade157436c90c50dad034e03b88c8819715bc2ae90c523c21b5a064c6e324e902e62aa93c080d74bec3f040238022067c999401f873a031c03540199326147cad284d503162e148a5853d23b6114c4cd8997131a263c271899480230044064926d119a02e446f934d06ad004600888d111720dd406480eb0196149c00c872116de05d46d183568033004445c88d104a222e446f80eb01920d5c8a488891161004607580c90a420d5c065852706e20dd4237837329e2004416b88f12386233431084c50a2601d429884cf10561234879814f09721b7400c84ed0eae237a00cc0cb01d653c400888cd06ae131428985311056257c5ff80bb03050046059801106660322008c01f0ad200440fd80eb0192148483e40118022007c06480b101d6008c00c80b30c2a08ac8c9954c81930d5c07580c918762334069805f117103ae16d856d0192156c0c786d10ac6) (ReplayFast.packedGroup 6 0x56c57b81c5090e54dc91a8013094909fe13f86a71f3508de0de815f041608841248237092e19b430c87190e4a09fe3b3827f1a4e0fac7cc47679f660fac697472582da1c24383c05f05f918663928248892f125c10b8f7c892f08dc0de82210492125c7808d11051a3c9438c83eb1e2917760ae8834892f08dc0de815f05e2082c12485dd07d608bc798828d092d17761108d46846f08dc0af86791e3e057c33686790416401411e8f3e846f057c10b8603046e50c47b842379e4e057c105822f046e3cec3378f408a7f26ac4d489a31402267a0dec05f02da08740de824905fa20e20dec15f037a19e430c8747043a085c03b805f0a7e064426d81110e0e19420bbc17701ae335c06fc0e101b6314206bc0df01ad05de0bb81dd99de03a441241bd843a092403b805f037a06440dd41bd8c321d1c0af821d0442085c0b6801700be06f417e85dd0e121c2c3448a7903ba1c7e41a865083bb29e40ab816301060474328905d11d212e20dec1bd15e6184432841bd84922c9408d8aff0ca206f40ee871e8c330874145c0cb049108ce4728c9082bf057c105821d042e09243b186190ece0a2c6e58233045e08c46fd8dc927b6355a3b3c249042e08740af861904163a64119822f04623bac74993db1add0a2e1248217043a057c30c820b05163ccc119822f04623e8478193db1b0d1d8e105821702da0bfc60d8be68eaf23fc286473180ca1946135896482bf057c0b0815b02a2082c10b87310e8e2dc47178b411c8a19441178e288e63057c0ad83330e620c8610e83208e6351ec15447258e4a37a41468f33047a3c0a392cfa1051a405a38ac26b125d057e124833302bd1c1e5b488348e0b311432a8c328e03149ca9046fb978a2d941468c488d4f09fc7db4619a452375229fc21d04dd14ce42a8e7e80a3050c028402182b6008224bcf3917563d0a190c0210491032e0658eb306423e8a219cfe91d960a8c6f6434b985e3842190c2a31bb90b6603b826b05b2293421b894685b31124219894484df06ec124426b84920b84190826f05b209ac4ba832104920b8416c826b04de125c1a5892a892f0c8412482550fdd0d2e12482e105b209bc190826b069655ac3f087e9066645a488989e3234a54b21a5c24905c20b6413783212a261864135816d048e095c4ee834b1372020c8d690b286970c8412482e126860b66137824905c201dc19090e713ad04f609e802484df092403b826f05b2274ca23833313a90b6619983212a2609bc12482e113be14541a595110fd201ac2619113017626d429986fb1e9a2dea137c16d0e5a0924170801700ee0c8485884e1066609bc4ea9121266a1a5c35689c7099a4c4c38090aa84df0924170833306420d2c3f491130fc245a485884e10a661c140b6801706420924a8884bb05c2125c16c826f0a7e0d0c03b86a68e0b0924170832106961f848b49511092e0b6413784bb0fd2444c85884e10a6643e4199834302da005c03b89cd266a1a5c29c86a7887e1a9a30cc32104d62782124c07702da09244c9453f8c2a14e2124c05f049205b44c5424982da0c8429f899b214609241a6453f82da14fc4cc8705132e005c1908707097a130c4c8898d0c3223644ca470782da14fc4cc851506424984124c24912c514fe0b68705132e005c190923705fe0ed429f899120262652382c3212a251c0617f85388df31254961885681af2c3c67780d71a3904d6a2281348ddf011c020811a8af733cc11a8d1486a715ec1d48352862f349c67a828f1a9d05d602f89a5062e04c40ba951f13b105d64ee831702ea04c4377914926522722377c9dd062e05d409889db22d643c44e44175862e04c44ca89dd0dde27640ba89db05de131436f887925be42d437c834b13921c9c44c46ef932a2774377950513b51bbe4ee831702621bbc13589dd062e04c419087270a262bbc4e485212c311bbe1708994862f277494987e12b7625ba059c3170165004600880b286b30d640594095812a02ca376c76301651bae52c80b28d271a4c059461d8c3a02ca300c60101651b5e81280b2823f047c05945dd8bba02ca368cfbb016516d62da80b28d973a2c05946c99d0a02ca35bd0930165158e2b180b28d67341405943f787ee02ca354d0570165185e43e80b288df11bc0594613974202ca307c8e301650d5e1ab80b28c1b183c059421d843a02ca109c213016506b60d680b2842f085c059420f841e02ca110c22101650cce19980b2842308440594215842a02ca10cc2190165082e10580b2840b081405941fd83fa02ca101c2030165080610080b283f307e405941ff83fe02ca245c60d0165098e13180b2845b08b40594227844e02ca23cc61701650bc630980b2835f06bc0594223844602ca055c0ab016502b605680b283ef07dc05941df8a3a132403b91350d7e4f7435d82f101a61d2c0268725217e077c2454329865202ca178c07719121b24770427d982e02ca0a0c0770d7e4f746448a9e82631aa449289d100be2694ad289db03162774098899523c22e02098d5a513b6062c2698a3505f2272413e813102824be44d993a328b6204213ec2f90a3605a44b7808321de0b9c4d9888d05e20de425f85cb04de09f423c46a980be274449295b913b11a9e4e88995134a0d744d282e12a220d2c24b87e122d246844b74189906e49843f581888d33)))) (q (q (ReplayFast.packedGroup 6 0x100c4c889990ee2265c8df84e109be05cc0c14403a4f6126a1f2d2cd23aa06c431d83c486a7144c9754123abb2048a08fc56f023d0b2e16586988523011c14841b38366088a017c02f06a50e060c5899286fb1cec4df433d80be56e201dc03b2a7d018e0ce80628103067c040432b8916180200fc079003d0b5629082d485eb1d2400b42cb8596005a0d0c1a10d1e0d42149c7212156480c29c92cb0dce4742148c27b0ed5099e322862e83e719d41c041f18b5e099a0eeca7302e905c61bc87ff102258b45d941419a863fc405194f903e1048e0b8814103ba0c8c091932516b20be44c741238282077419181710c9607cc4dd89c10246263a0f9c1410e36457c27a845701a603541a192e506fe18843f1886683e34b2411541dd82e2050438d915f0a1e13d422b80d301aa0d0c5db81dd25ca0dfc8bb41dd9376435c4e041718192034a0a0c45723ea034c0a089c30856270c06a8b0c828347d40698b5903ba5332069c17f0522114448f8457123a0e440b880d305f224640a095051251050648e8141124212fc0f840d382fe225c0b884d300ee57ac14989290a3e034c35a86bd03e50a4e0bf829108ae247422895f9123d0a460bf817109a6149493b84f30eaa0d0ca5083410ef224520fdd4f925924b741c2855703f505c60bf8243052205c43f389288523090c32587e7125249c4447882705221474adb915f0d2e247426394d8852324a40918920848705fc49340d389a601dc069874b23521c8c2ad41f38ab60fe43a741f183e2139c272912283e31b8c40f916083bb277c1798972826713dc5fb41238e3649c4446888f0b961b7c13d846b098211ec351875905ea07c41f288f92a020bcc303812306fa04cc3ca87df0b92168440f4171a19e177400340df8c5a49ec3ae40d78b764bf2063cccb19ce1cdc671409b887a291a02cd53300b2017c2a989ab13520a4448d402380b6008a034c0d719ae120406f405988a2192404d817100b2114404c80c7287a01a403b84f52b1219d437680f503b9026e0b880590132031ca1e94b100d250ec04d851d070e0772076c0ed24e107762288d2a8137016404c80c7296250ec0b884510aa650f4a99807703e649dc04d86ed0d0a1884201824305263e9c0ee424392ea25cc4b88619000d026e228927700b2026406394b1287654f42a9943d2a6607f41218387013624544b9896712d625c421e8379000e2ba47ee409b81360a4c21e81dd936a26bc17981dc8527249c179833c8487091ca1e84c90c3e1e5c57481450df60cac647896282e3016404c8451018e54f4a5882030f0e05c435395d082e30d0c2289533168650ec41a925912960dfc4b3960f12d5047e1ec872e818f1144acb406980b2026484380ad08a2016404c908701e2187c8a58a9d018e23b49e6953300ee008c26a814b02d64c140b892b70daa0b7c5a682931321016622895330da60e54034857300b227844dc83430dfe56e449540598da60e543f3845103e6016425286212936223444885cb0f72496412195971252247447c892080b31f9c2b980690da60e54228819f13be26d437f89270316047c02c89cb2086265c19187ec81bf037c63046ff849e1bfa2b9c451094a17f431086d3072a01a454e84b309421f9ca99819f24b2252c1a1818b06fe1c542b989212c1e24722b9c94b0ae626dca15843d1ed51c5649589b90dff02f421e8d7e80d31b4c25a84a109661494253906f040207f41318247072a1f9c1a195330c961bfc33a87150de20d0403447158c4207cc3f1834f067a1f843db82428dff114425246fb869e47f419e46d388a2106c353c4f50c93135429d4619a93622543f5919d11221ee412185a88bbb062c48c45a9831624522b9c71b0eb622543f5888d0b96093c884886706460b7c38985a90d2e26445d9898c867b247448a8927125624a426385c50e3647ca0eec33d1371035e06b81dc839331bc63981c918d9129620f841d09424caa047c0f904d9018e04780630049125e234831c890312045878cd689032c3c41d40818b4e020223ec96d2a3e25c2205c40b29790dae02f82490fe6269a110c10f0206089a10ec01302da005c2378025044e03f40504217a80a0ad4a4f420b83ee00920deca151cb5057e41a8163179901a676580691fc502ce26d870e80271d8c05981bd044208740af848b05e2004c10b847d0902082c1b5448182da005c124866d0cde16cc2b986491a1a4d9c57b83eb1daa1bfc9a2924488fb004c0de815f043a088438c847d0cde343476a83eb1db911f610b8013041608741b542178026087410b8ea886430dcc970427f86822faa11bc5dd179902ce009820b043a085c7498e99045e3aa2033c715019e29aa009c067037a056c009832080cf08740098aa50491004e009806680d33c4c2858d3480cf017c328401382da057c0de87470026087410b81e1039e3bf4048806700d22da2033d3650122005c57b856125e6136c0594013846e004c033824904fe0a34807427f846e004c7ce4067846e004c03340698e16120436a40678e8e01a403381c080d3128c25794a080cf019c034815f05e202440b6827f29a21b4c619847c84ff15840e141619a3e0fac7b6401382be05b400b85ad0ac611c40de821d0492004c55286fb02c25282009c15f012216b433c81bd044205b400b82490e3209fc38486d51bc2) (ReplayFast.packedGroup 6 0x3aa09cc6e70a3a20340a38a9f002e185207bd505229a4a0400c84bd124e45ac49040e184d6037602f891a816b140c27985990981018e16085050a06068c0b68063056202d407080dd173a0fbc07b8ab681bb037407081a300c60ac4163816d0a0a140c24d80f791da0c7206ec1a302da018c15d82b101ee038409c805f01ba23b4ae040dd83320d1406e8be08333180c4f981eb03d206645608c07152a0f3412e419987d20fbc5618ac5079a29da09ccbc921122e4c47683ef157503de28185050346018c158816d058e13cc26f875081c3068c03182b102da1414281831d0346018c15882bb0f0e2f445de95bd094e12745bb8af307a902d60d18063056205b4282850303fa0c72031c1a300c60acc0b685050a06137c05a80e1172607f44768b9d17460fbc55b40e1834605b403182b3211103761f78abe816b068c03182b302da1414281831d016a068c0cc8063057a23b455d80dd0f0e2b2206ecac101ba0fa456140dd80be0f34562865b03d625bc22d845703222ac205ac1a300c60af42e5406381ee23b40d1816d0956018cae082a72065018e05a806301ee23b45c98ba903364fb425240b5842203da031c0f70346018c1a3816d1732140c23684f3043e1d445d187371399018e07b88ed1726011c0d1816d0336140c25384f3093a02d45f0805f043e06bc3a88c090e6e082c12c823115e24fb41e88473094e12749f6806307aa2a545b9857308f502d607b81a302da037405a80e10272042c5964139833611cc253849d048a0f42070c1a302da066c23684a7093a248409c83d117c64fb40708aea827311b449088ed1726068c0b6819b08da129c24e805f043e06bc09c82310ae62bac9f683d481bb03dc4768b93008e068c0b6819b0a0613cc02f821f035e082c3a882ad08ee1cdc12c80dd27da152a06ec473094e12741ea83d114fe15cc1b480dd15a6018c582847b83a62d844f943699656252412b895a84b311cc253849d048a0f44085847a841703dc0d1819b043e23b40d7820b27da2e4c1188afc848b01ec237420b88da129c24e83d507a215cc35041398272095412c8a52827327b412d8a0281ef068c0b683a10336129c24e80f707aa0f44105836902722adc12294dd0cf22424b088aca8273066409c4369841611b41b4849d094e03dc1e883d50cfe15ba122c46d09e6140c3a88ac909362732105c1a3093a129c07b83d507a2082c2b883468417091c10540f783460e841228ad501ee0d1c105c20b03322b3a07bc46d0a0a05b44d08ad501ee140c09c8199068a2aec15384df8f0e0c7209cc27b156e2ea45848b9d1e1200c43f88791027103de0b680f684170d1c0cc820a848b068c0b6850309e61d442368245139a30f424dc49b07de303c39b8be089372afc39b8ace84172abc23b8ac08347066c24d85a10082129c24e959f079e082c102807700be1414280847300fa009405081a309bd156e2ff87168417168402094910936156c2d08041033611cc114807d0415137e00984de8b43017c9fe84ab206616842d787870b910ec612683b08b931414281847108e609e418e45af893a129c1ea85a10ab6126c11484710b1e0d642e982fc8b43127425383d527fa126c12480130b96537ca0485a10b5e0fbc2e445cb895640ca2e4caaf159e0a3c55c45af962a30e41478bbc8b43303c588828f177115ce33985d11509156e24d84a7093a156c1ea83d10ae319fc02f856f8426137c08a826c8ab701044268503093614140fe819b0a0211cc03e80250142156c57486928ab7126c56a84df95622cdc1f78b3089374ce41088047094e127424d94c289831d3c967449b894e1274acf83cf020e1cec8a08b9303364fb49ab94bf09361ceca5f84a508061304150854a898308c4575449b8a0613cc3a8846d16122e645d195b3068e126a252c23115f5126e5d482a11465122e75e8eed0de63b8a169c2d31092100a240cd771aea194c6b9447b96622c0423b8b3c88d701dc28f8bd6844b0894111440380be0d0a1efc67f0cf208b21c0c7410bb6113426b90db00861dc48ef43438032262a133c6390c7d060e213922a82e7079c5b14141a2c6141c31c845511e21ca43c182668033006448c94cd05ce258a00cc019132e0d0c03a951f0701006600c8995028246644c780c312c601ac49e401982e6060c00c8998830705cc4c980d507be1ccc0b989930c96050429484d31bbe181461e94a1104105ce0c1814102e60d4c418885d0c4210fc415895f002e0924128866711e6180c4cc874b0d6a1af49de8431131d05ce06a81410e5a05cc4c992cb07bf265c2ee929485070e3c20f417382e6060ea8f899682e7455c0a0c99b028226540b98183131a1114314950e830705cc0a089951336060c1418918830705044ca817303060cb64158352830705044ca899b25f6555ca8380bb23ca263a0b9c99b02e6266487788950fd605044ca91d912c505ce00c8141132a24641cd899a8283266c0b9899301a6048c4c6843d01aa0924a86898f00b2114492c89911a5a05020b9c99b02e602f40618919131e060c4cc9281132e0cb4415952d0986327c4c6432da526266a0c1c99b02e602f448c80c3131e115405d90a3068614ac00b81831056541cb028621069e467c20e82df07be15c41964183802e092480e89910ee24d1c4cb4173802e092497d882b203a)) (q (ReplayFast.packedGroup 6 0x13dc27c851d21564b2c03186b90d8a10c4039822d029e024c185901905f20b22039c6e72ac60af438b840d0639018e01e84f725961474279811f0272432405c801d012a1b9c26980770a5207c403192c902ca52fc364903901d6051c1d58343010224a4191807282cb567c2ad414780d214dc53540eb882e02644fa4081875626944d4891b088618143d9917f1ee501ce0398d1880c7047c09c803d09ee4b2c28e84d303e242ac86480b9003a025403b822d029e024ca40938120322984185903929c60714031858b20c5018e41a896511ea006201ec11f09a601dc29d8063007a08b40a7809322ae102c0cc403da2ae134c373803d0e2e018c29d903d01020554380408189a61b9c01e8717003a0af408f8077012a02e409c8063010208a42cc85291ca21b6439691f08103027c0cc40739ec20fbc7ad403d807a00742cc800f0e12134c29d811f0272025437380770b4a1b2c2b0862720a210342fd902e807b0074384800f0b321ae403b84d3023e14ec163803d16060d4201ec55f0e56189c01e80810452011c27f816e80c70074007809500ee05ec03981ab01d6018c4234073823e007437384d300ee1c5c03980b5857a02d2039cbad09a602e43738717219202540a382c300e6094414b414782c640f209cc07727c9047e09c811f09a602540a3853b0172118c6ef872100ee003c00e86b50dce4cec19490c302ca077ca4083d5207a4b340b181b08273134c373933b003a003c04a8ddf0d6a15a208fc4d3028e025408f8077027205dc1114199861a56c20bbc5291bbe303491b41398e5a051c09c84d30dce1c5c04a92cb2186510a0a3c09509ee0c3c965413989a6025403b813905aa377a09cc4d30a76007405c800f012a377c2ff8709259a1ad41ab92c908c616c41ea411f89a61b9c99d80b9001e0254279847102f614ec218811f00c6118a08fc17b09a60074007854d036211c4373933b086216cca6e809500ee088c6ef801d0d82140c855830b017213cc81e80cf00ee058c41a89632732047a05ccb952bea134c04a95a51bbe04e400e800f0dce01dc55684f925c2394405c86d905f21c5c0d88081029e558c1b2413989a6025409c8ddf218a0454904413980ee4f9400e80950dce134c03b813924b2498c29d810f01fa042427a84f709f24b2c0a394171ca202e436c81770e2e02041159563063905de03b8709057a4ddc115839706b1051e09c926302121b9c92c84d3253634aa09cc0950dce134c03b810d022a1164229903d09ee4b2c72880b902721c5c0d88081242608aa09cc453022a40f427b92cb23c2007404a8e5101720be436c401d812a134c86f801d028e13dc96590c30272150c9b983ca8273051c27b92cb027242ac86f90c30a3a01dc00e84d3012a1eb46ef86e7022a04240bb85d909fa08ac9648d2a82f3202c2044177a43634aa0a3c139003a134ca84903c82731b9c970807721be4a1c00e84d3012a1eb46ef8139029e08a442381af23b60a9c0994139a1be025400e85fd0b4e57d432140eb8bfa17c40a7401d81d6007494390df012a01dc17c82fb0e5a4b2c8319035108e156411686ed05220d0a075d287012a03ac27b8581207903ae84190aa803b4a1c86f800f012a17642a790830dce025486f85d90ba6003c249854f0c4e13f494384d30f5a377c03b814f045206bc00e82a7026640f200ec09521be003c24992870bb2153c1ad826d0ba6189c26987ad1bbe1b9c03b84fd029e0be40d7400f812a134c03b819b033e005c00e80eb1bbe08ac0a7800f02124dca075c6c10f59007600b819f033602542698077161604e46ef814e801f067c0cd800f003a377c0754139802e2c2c03b84d3012a235c467819f0336003c2ae86e7117604e46ef8389028e08ac461860508760de40868fec8273134c04a826d002e159437382f720a1047e5758ae3050a2b5a04dc95306464de204ad0c9013605e4a99817f012a100c48d891f06fe57c204dc09b012a134c08f8017052605fc494411fa2ae18c431a86e725ea047c46b81388137432404d832302f2100a09cc3d906ea437a04dc09502fe246a04ac0d5013605dc09c8323012a006209cc6e70346134c09c929b01aa54cc05e80cf1b2650ac26e92f5002d05de04d80d5012a100c12787ee8137035404d8095a2ae01dc31a863102ee066433a809508290666269807721be066496841778c6a01dc336867121be025435c85628137026c39981a301aa54cc37384d300ee14a4201872d22ae033c31a8631041619b4338866f2676437c968927724c64b3c0d084f902b6058c9f98753063a29843c3817684170354a9990c926f2033c04d87330dce068c26981392536082c11891411b2633cc1f78da08463026c399820b01aa100cad88077046208b4049830b203223d2118d1570c6a54cc201801703461b9c26980770a52552429790df25a20d7ca02815b11e9082e8ab8635002e068c06a95330dce134c03b8529041608ac0a78a612a9214bc33b839f25a249dc27993f28417455c3968017034604e403b81af045214bc33b90df24ee558c5fb41afa97e288c86f409b834654cc37384d3035e005c39682932192026c59c8a4e835f182c20a805f11f5068e3738aa122be13dc96586350c62485c87b85db08ae01dc17c815b02c6100c1e9883f0b2e068447a4199857a0f6400e800f033e) (q (ReplayFast.packedGroup 6 0xd9c00980270e12399400982212491009ea02814b056a136c10b822102dd006e025816d003a01dc00d8709042e007e02f81908037017c025816d003a0bfcad8940502960034a0482b509b601dc0c8821702d61c0c3e3921d003605d45a082d9004e39ba00dc16d003a306c3258013009605b400e9405001a51a400d830500ce085400f406780ee0644025816d003a501400694690de20ab4025816d003a01dc0c882170e0650140a5940909b60ad40b587c700260d84039401f8162089a00ec16d00ce004c41f873b003e007417d807280cf0924033807f0375019e199801d0102019c325815b1c2233fc025870909b605b43788b411cee0abc12c4067803a01e400e801f05f609b41378081003e012c00e870905f60574033871f09b605b419982ae8103012c00e870905f6085403f808102ba1cc2040c26f00ff007403cc2fb00ee007c0c840678a4e1ef40334027a322036200fc16d0666012c00e87090d2e01e400f873b107e06d43fa8205001207040138367065e01fc04e822f0026020478c409d8026179a03fc013013a179c0ea81d31955009e02587f500120704013816d0b32004c9678205036a20fc39d80d50e121c0c29492e100a24fcc03f86ef081e1d4c1d085e70af602cc04083ef1e8d02ce7fa8f19034a3fe419f8cd2813b326c77881ed1ddd01fe970841716ad0146970811729822d5a00fc01d05f6014400f801d05f6136caf1804b00f21c2404e407989b605b400b80510096007438182fb0b7201fc03c815708d204bc16b801308de07dc113826301f202845fd850109f6141c1f0831f0bf21d841a04051866600740ae804b1a7e1c2417d84db00a2578c04ec651052e025465481e71e4d0146025869706ce05740ad8d3f0e12136c0b68339055e4a3a00fc24906823e5a00ec333016603843738ec902da005c025858b0a9e0c0c970872d0a5201dc9678013003a050413186150c62148c64e850d03e602741f1401d80be004c025816d003a1cec41f81b50bce0ec4328401d81c21b9c764804b0b1602cc39690c3225e1784009816d002e153c180830325c214a400e8227015a049c0a48b971c1e190a00ec0e10dce3b24025858b01661cb4861912f0bc208540a8801d0706014200ec0b302a2003407086e71d921cb4861804b0b1617840b681cb25c2136c124801d003e20e20a8c0e10dce3b24025858b01661cb4861912f0bc205b400b854f06064b8429481270292383c00e414981c21b9c764872d218605b400b804b0b16153c180830325c214a40599131076e4d8c27a821c824f012c0b6801700ee40c40b4812705b60edc0a440e180be012c34b81cb02a2038427b84f914c90546199820503fe18441b340e18666072c059805f0096136c0b680e10b3206d418c834117d60a02070c01300be09243288265044206f2059c05f009601dc0598adb1a7e0dc412440b380be05b402585b9049201dc1b8404b80be0384059804b049200860108aa481c302cc025828a8167038405987110d22083a070c2ff2b6205b4a04801309b603840ba820f1a0615642b085670dca1784389815b02a24874321864f16820ee2107c24900960b1a070c0e104c609fc025820e84ff05b460d804b09b6340c37282c30e25083e124807703220d2a070c30505fe2faa039c07703223082025c333009605b4a048309060e083c41f801309b601dc03980e10e2202ccae186830d1612bc348801b08161d5a070c2ff040a083c5f5407380960bfcad8820f040a05d45f5804b00261cec0b6883f041e08142f384db0e2202ccae181a504fe1ba400a81c500e6058c15c82c880e7004c0408b790ca1012e102820f02da20fc39d8013009601cc2ce87110166056c0ae86e90dce05d466180e1022e417c2f381a504fe0204164cd4b0cb6351a13fcf470cb63d120d2cff90cb63fd2040c3ef045e3ca2039c20502da20fc39d8013049201cc18b81a5010230741f787b11bde15247cc4081810209220d2c013202a0fbc7fe404b840a083c0b684db002e14e413f8013177e05b40598711002e136c29c883f0e7609240258317034a058c19a41a58666083c26d816d002e14e45df883f00261a0c310868b0e7601dcb2381a501c211849e480e2834b01dc22a826b0a7d012e10780130d0605b439d94a90096056c0ae85572a560b240d280e085931a2c03b80d508c24f2453541a5a9820692163c2ff08650b0e328815b2b410ace0e78efa8563149c20842ad96462cd458f850b156509de1178e2c82bf33341f585d71f61018e64981e500c5050e0af8970827b04f432c86531dc904f676c864d1db503165be84e104ed02de0a1813c813b406c04e8226803f03141ca844f002e02dc00f8024853701dc4d1836b13510a5e0df86508523034c495425d804a027604e904684b3142c714424585360922118c0030f9d082e2c285871fe506c60cd819f029d06bea74850c83572694214899e81b7359c06d8cfe8347076c741419986e61d820bbc1771de20734655417783ce073c64d414783ce073c652411f994a073c66c40f783b637fa075c92901ee24aa05cc603151d02567718e9303b63262040cf9f051e37e2039cf331b960a3c7a5406383b207bc642403d9d1e3b7c0ed8c94801f4324007401d9ca21b62007c00f01720254136400f81720074007809509a601dc08f8139007a) (ReplayFast.packedGroup 6 0x25bc12884db0dce229c52b88f715f2439448a896905be0b8c86e83e5003225cca96882b1062257c42e8181030a13b405d81cb09b603644b7896d2996259c518844512d6104c06041cb8dce18ec31e83d92b0906d607780d908f905c607788a7026225c40b886e10fc60d2c4b580d912da144c2628531216a20bc00c882729b21a5c309417181b225b40778973114e04c4a8e89708263105400040ef80be259206cc0d90a3e03bc556891481df017c0988975001e25c4077896f01b204e43018965114e096c22185b50c42199c43187eb00be003c4b880ef12de25943f1963e826303640b8855300be036428f817129de259c098843d01aa2594453896f04b606d44b881df12d60c7c1bc83f2836b017c4b78967236e2592098c05f01b2147c0b894ef12ce1d544b2852b039624540988453087648244b885e50d3640020b8c05f0eaa036428f89650a5625a40b881cb122a04c48ed8f9512cd05c64b480d90a3e1c9c17d86030c2e3c6c4b740ef81b247d44b388a70f5a04e41a5863f04ce1a5c077896a81b3017c4b981b512ea259487788930f3a036488381ca81b306d40b895f501b106d602f8965001e25c419e91811229036602f896f12ca09444b4897312ea1c6c4b7860501b105c602f8973036a25c44ba871b12ca24544b7888121de22543f590a5003228d44b585191122217487986e3069a4624202928b09d625a405d8443170e05c4310902d12cd06d64b9805f12ca001c8c085a88353390c2a08da883230644161405180a200ba0c8c2a3042905965ba81c4824f017c4ce8323136d033e02f8410813732fc63582870369014614f829d1bf900be776816d05423712000c09b002e136c373800f0a52100c8cc91570c6a18c400090f725a21c4c25b866d0c2a1c4c093835f005e20e49ef822c805f017c389859d035251a40b28b5702362b6a000d5b122ae026c26d86e7002e000438785390cda0c2c1b34001819e03543848051042e026c0d282ad002e136c149861522ae18d48cc86e70a52192c37882af02de31040ea81b5005e000417f83a125e1033e02f805101360dfc0d2405180be005c26d82930806003c8cc809b2b62185406781910a520abc384872d0dce01440aa8163046e20d42069355284251e44f54237a2ae466400b84db05261b9c294823b107e166400482a5259e1d4c25c40518806003c00b84db0526466404d95b10c2a033c0c891570c6218d43738237047606a40b28050846f017c00b84db0526100c8cc809b2b6218540678529055e06ec11b840d12c9064602f8191081d033e185956304be053a04dc05f002e136c14986e7001e100c297870f2332185420b82630322033c04d840f056a558c6a8829d1ab1105e02f826308230644107440f80be033c04d8d5f050e0a146a88d3f1ab110360078323141e4a344ff440b88160a1414e81cf280e0ad46d8440b9bfe0a1414e8e17056a369a204c72d0dce1874855414d829a41921fcc8370fd633521fbc2f91d910f8e00b8b8b11a50f7e1fc830087973ebc7da83ef19990ee6574841a876f44dc1509272873f1c4438b86e907b1019e07082170c9a0b62009c01300cd0e2e0098534844b004c11240b5802602d21c4c01327190e0e0098ec28363004c0d84381802612a20d7c013035d0dd600983de86e7004c1c040c78026031a0fdc01303f504ce009813286e3004c24b418f8026063a008c01300210ca6009832886d7004c3764369802618ca04bc013012d0d9e00986ca86cb004c3644361802628721adc0130d750d5e00985a284fb004c13e41b3802606ca1a8c0130d6d08a600982288697004c2a2434780260fda19fc01311e90cd6009958a845b004c1164333802628b2197c01316890c7e00994ac863b004c246431b80263ae218bc0130c1d0c560098ab4861f004c644430d802644aa111c01304450c260099186860f004c6e04305802634c2181c0131d810c06009874c85ff004c7e442fd80263d6a17dc0130e9d0bde0098fcc85b7004c7e842d980263f62115c0130455053e009814e85af004c7c742d580263742169c0131f190b260098fc0858f004c5fa42c3802637aa15cc0131bc90ab60098bf28537004c18d429780263d3a148c0131f950a2e0098f5e8503004c77a427f80263d72137c0131d7d09ae0098e1a84b3004c71a4249802631e2122c013196108ce0098d88844f004c18a4221802635ea10ec0131f9d085e0098fd2842b004c7ed420f80263982102d14905f907fe427832683e7004c384874a8397034c4ba41bd837a017c0e5800f124d06f602f81bd03970a4448d41bd80be54cc06e9399030a257c1bf87e119a900e60098038836b004c66541a580263d920d0c01329f63b1a0b7c0131e1d05b60098ec682d74a7c9de40eb81d6248a0a8c0130b66356ca16822a82930e841c54141854e306a093c58b0341012e82992c900963f52070c0131fad036681f93f681973a841428f508167004c72e40b180261d2a04ec4cf273613fa031c0631926027461a8c8a813b079c73d4081888611044e840138026017c1358333053501fe32e8e4480f300cc11940218042032a03bc4ad0b620eda039cdf91bf619346f940679eba36f47b1404b89464b9a013cd9515d239b200ec72f06a1006e12282d280270ccc025816d003a5014006946905fe56c418286970036))))) (q (q (q (ReplayFast.packedGroup 6 0x5d414d823b00320b841a787bf230508eea8f802722ba08ec49042e389a20362102d25d01b107fe144857f0e6e07fc3044175924a083417d89d102ea0814390951f004e054c17142fb886a081610289db041a0bec4ec80070316547c4e842fb82ea003c8b589d105c727240a1901c840b08341ae803882bf057c1e5405f80be0812161c05f2ab906ae02f81aa811f017c04742b580be14fa157c05f06dd0a9602f936e8537017c1d5429380be253a0d3c05f034d09b602f831484d3017c136426780be267a12fc05f1345090e02f89a8846f017c4d5420d80be26920fdc05f116d076602f88b282ff017c1a0405980be34a40bf81d909f213dc02c829a83b3114432441cba7b606ea097d4a9001a06e4153812e837720d406040f79442079c07b412d9c22320c94781e713f639da075c333200d033e02f80eb123502d605a812d00be024430580c101621af435a8001080616e411581bb0bb647d457981d902c60d04067840b1c1106ee04880b10c1616e40dd412d8fce017c04886a901621ad426d860b000204b41a08308825b340c09640b589b6024405886bd0d6a182c00b83170396098c0b8822d045206e42dc800916ae045c0fd80b1016a1c0c0f993f30ea61a0a096c05f025a3a720ddc09101621afc30587c710a2136c04880b10d7a1ad43058403037607eeaf58358837702c40b1908503750766106835883970244375417985f2009a0b5c24d0c5609d437c88f282a7148435f830082a3020c06c40b787a60362013c0b7004e2704afa80b7004e27040e58927049e054c228953302a2278409180d9017a10f47bc8fe115d236620a9c05f04da03044ec81cb124e093c05b84d5004e2704293844302d605e42258b9f03f6436c7b8816302a60d547aa81d91ded07ee02f80b70396009c4e08927049e09b44ec8443017a03040bc844b1afe50f45cf839509aa149c0fd806d22de212c28e85df10d245d497283e1128507ee49389d908861e2a0bcc7c501b105ae0608e3b089617941348e3c82a302dc01389c108a236e205bc9d3016e27641a988370fd6072c05b89d904a21f8c1a74143906e1fac05c40b793a6009c4e08527016e18840a189cb08da05ac0a889df0a2a05e4493845503f6036426185311056257c0c280bb107a128425a839d0872098c9d3931483f7072c01389c11e9a02ec03580b882f3582c4e9416b93a605e44f0414393a612f42888143277627820a1c9d3203a20dc3f5882d100220ac4af8511097a02dc0e580271382050c4ef8185017602f411c8f4d124e0d3406c946708720de489b83db2c59050e01389c111a6494418e84b309ea23c42038926816f274c01389c102f2278405b8f4d017601ac0b540b793a605e44f080b713a605e44f089cb203a20ac4af81851396036401389c10c7202ec05e892708aa519c21c837907c207ec7f740b793a60364261815113be54b4415895f030a02ec05e8927004e270422a80d9099e11b431c852711a6519c20f85cd09ea0f8425a84b3073a10e405b8e6d17a6445c83790530b2e098c2f1814282f3428c0b5c1cb017324f40604027804e4a344e94027804e02e44ec845708ba0364a868926817302e449394c9101e1e7c88340b9804e11640b580d8804f0fec01387ab13c249e42768178804f02e4013862101864dfc407879f2b2e441c49340b9885227642158242804f02e44ec81cb04a218ac06184291fbe009c7ba40b9818649641ee89cb0a2e08dc06c8391084a469c1bc84bf100e202440087f907e202e41d742378396030c8af84f70ec21b740c28799224e03043f191a082f3030c93c964515c213a43cd849902f1085612580c08397017c4d341b5a5ca03620b5c16b085d06261d980c080eb017c03a41518e42473400b834a81df017c0774127a23a0542077c3b10181036607780d9036a26cc4dc8189001e26d4442823681df03bc48e81271362112410a89b50396313c4db4215824e03bc48e89b1089206d412d83f92b25049e0da80d91372003c4da821501df017c06c81b5137203bc4da800f1362049c1a18a31135e08ee21680c0824f06d411d89b7024e236211dc0ef136a072e0da80d913720ed44d7800f1362407441b87eb1056257c45d93bd220626b416f84db07c903be0da833d2abd03660e580d92c2a03ba0e5c1b5136e030417387d081b303bc06c818b00be24741cd89b3046e26d411d81cb068508ee05e92f5253a26da11bc1b5042b460448e40ef836a26c40c480ef136503660da821501b232844d940d9836a1f9c06c4215836a26dc10a89b1046e26ccb2780d2846f06d482489b6842b06d44db871b0a5606247df89b283bf129c2808b3317f20ee45cf41cb8fce049a0dac05f1339062602f80d9136e557c4da818906860004a8289b88313557c4da88bb0262557c4da8189146226ba0c4c9b101b226dc87889b881b3557c4d888bb136a44ec28989af0c16017c45d8343000226e4a2589ad01b224740b8c45504c602441b4868681b312f480e824f0311030606c896d0182582c48a40c182e225bc06c80c112ea25b4289928d12d24a4c4158a1f237e259c64f897082e30364060897512da03bea4c832c818303640b8896f01de25b412881b5018212f4261896b12ce0ed44b985151b66245421f83530c0a4a34418896910ba2fa2060c05f036a03bc06c896d02e2) (ReplayFast.packedGroup 6 0x2840f582cd03aa579a050ce5503d2074463e8af31c4101760ce821f022e017402081b306e211a428380a1208600921e9c0cf07060e5a1e8c36b02e9081611d8204879f0e6400f80d88287526ca268142879b0dbc25c43b985c60ee21e5c2430c3d0f1e0678383083d0f0e18a80b687830c540ba43bf87520cf2098c13102e90ef606783988777033c20f43b9848614f21d9c273019e03621d8c0d921aa0e5a106c0cf083505d6106817500d702f4127806b03620d3a06ac2950049021606a8084875f0354a1f43ab81aa171a134c0d508c9033606a80cc8243035413440198242006208cc1190031047608e801887070e0c00c4315862a006203dc07b003105460a88018874f115400c43a188a6006207fc0ff0031042e0858018822b045400c410982120062078c0f1003104060808018821b043400c40f381e6006207ec0fd0031043e087801886d3117400c40fb81f60062088c1110031044e0898018820b041400c4107820e0062055c0ab003102b605680188207040c00c40f981f20062131c263003102060cf836880eb01d4040400188120002065c0cb04fd03de03680f68307144c0c1420b8afa082a1cec58f295102161d08084870b0e841c2438787420e1a1cdc3a10bc903661eb80d887330f3c06c439787a203621cac44d01b10e361df80d887170f0406c4383889e03621bfc3c301b10dbe1dd80d886d7176c06c43658ba203621b1c5d301b10d662ec80d886870f1c06c433b879a036217dc3bd01b101ee03d80d88597132c06c429587320362149c39701b109ce26b80d88247048c66b4095812a0cec0f3873c84bb09cc099424381b2116400c423b88ae03620a1c14301710796556801883231cdc05c414b8b82030208dc6970161027612680c080d301a4041c11b0031017e964804f0b36017a03ece3104b20a24721401f8086007c2cd92c900bf35c48a48318803f289c02181910e32165c9348d71071a020c1e0913501821c9c00f809100be496404081e51db9007e041836b2292005c89a807d0476007c149846d096202740a5825d0455007e041801e8477020c8fa82688323289c058860d08f20244acd90d1091e133c04183c102ba056406081910c3e009c040848b03cb3edc0f2900083231afc165418b98e62a5c0728cf882a70f4c06c815303160d0c65a418b874a0eb4659415387a603647b88cb7074e3db20a1c0b5004d048e80083a91fe1037e8058ce307523fe2069c44104bd02060408018817f1b9c000813107ee0be40cd8bdf018102e606f80b913c64a4c41580bf13aa4d34062802701a655dc21c8019193e0362069c0b913c602fc4ea8a55018902fe05c89e30dc6090c06f805901a6048c4e180bf24a6036424a836e8173037c05c814313aa003c02c92b9004e270c06c8a9900ea00620a1c0df0172090c0a9801904c6050a0a9c24301be4b548c089c32332009a0a1ca7d1c89037e05c89db01be270c0a191bb13c5050e0a980270486037c4e189db0286006421b87d90c5647249d287e082a7090c06f89c313b6050c00c8437001e27543ec83630475050e121818b13aa276c1a988370fd608ea06fc0df0032054c0c5814313a9062e05c8243001e062a0a1c9db0486037c00c819101b2050c77c4191889e02e4827415393b6278c0a9824283174a5401340df81be278c1cd89da81bf037c4ea800f004e460412141718896036206fc9db13e20d4a05cc19113c61b8c05c818b003202f41cd80df02e2276a05cc19113c6090c4ea90a3017107de0c580188323090c0c889d50316003c00c81f3a302009a0c8c24311ae064417d87cc8323064429581df81aa007a0c8c2430a52235c00c951f004e04c437389db258e270c21f819101b24fec0d8c2e7018106461218ae7089e0e545bb80c107fa077c17393f31e0d05c602c89c280a333ac11a8d00805f00bc0288190816b02d40d880910da21b0400b81f706c902d60d8809102e207cc34580b50da21afc452881d020e036496c835c82e306c404886d1052a02d4360817106c90a560d880b501221b443608365297e0304049938117b106c605a86d10d82100c35f826304220a549ef9405067d05c613181b102e20e0c00080b10d6a1af40fc88ed06b215dc5d88683020e27dc0dd41f7812202c435a86bd016a07e40fb88ed04020d642bb9381037616cc341437389b203621b7c39123d90da62fb82f10641047e08f803c86bf165c967401d87b215b400e435da252320a1aacbd501810d362d585a7083d01fe737807f1cf90d2eb2380d886873dac1d48f708683096412481ed01650cf61ea80d8866710fc21489bc863b091418e828a838f0af40e3432d849231d46388c7d190231fc2f6865b03fd0c7e69f8281845a16440de4117822e29ac00c41db83b60a0218ec3a905f90c5e1e9838b01b10c5622d80d886130a7c2a842ff847e33c20dec22d291e088a06ed43b01b1033e1ca80d880330374067892b003206f40ba8153a5261f8411d40cf803206f40ba800f004e1b848e482e90fc21f94483895f104e247c0c29147017640bc06c40198032033c17f8019112e054c0ba913b124224ac491944b123e0dcc06c91370d2e1b420a9c2ff0e4e00644958923266243b40a9892085ff009c540801981ba225c491801905f704c414dd51f004d0066491801f003108ee8ec80c08033)) (q (ReplayFast.packedGroup 6 0x4b242cd804f011a0654025851d038e030401386cf03ee03d492c820502e205d423380bd1455012e0ca804b0b76030401380b380d2097c26287dc80d3518c8d7893c809700ac0ca92c90b36013c04682cb00be069c160819b0166528406081df0c8e55fc0e3815501de13dc27c8315025e012c05084b3052a059c0128563015601a2077c0ef017106568b592c8832703f47374191854e04cc0e3418ba59214742cd804f011a03d410281750b823ee20bdc26302e903be01380c102ea28a407785c1042e3df41098f8682cf55fc1d14069845202640344165818202e401385c11f0d055e3f182c2824b08ec0ba40d3866e05d2023c0d30856011a091c0130522195417b412186d60e541d9408f811e02da074c32f0039039e17183d281cb01640ba40db8c960482059c1df02a102c666f865919b5028614980d8811f111c091407f8cee019203ece0d1ce6073c712406d8b4e0a62032c0c1006201941398b41167e553a032ce6f00ca10ec0ba40659cde10f4131802a806300ac018817500ca2d0459f8e6f0cf6030473e806d00fa0fa4734834306fe5284947407d806205d4737843d04c501b60ba867b1cfa098c1088cff01b603941f78c831cd2010c02d808506850196015803102ea39bc1318065017202449328681012239f4058844108560fb41f488c9137a33fc7348637061e0044a404065806205d41318e6f088210ac01881750082097c023c05904cd010600380268063009c023803124ca192c73780410666019473f86571c8a426402e8213019e030420f808f251d0196018864b061a21a2020c031061a192c03240318c96009c05c8047008200c4032c8690c9d00c605c8027008e01043259403290e17d4018405d8c960e6a023c14b1ced00c60188e6f066610645e780ce8083083c2c4858b00c900c6737854308760b8a015c0c1003300c402e8041008e01b40ab80a1005601f40e9826b1c26387c0748019015a087c511957f1c460a9c713865d0372385a03ec02b0062011c0ab80a100da010412c817d043e01fc511402b8062011c0ab80a1008201f412c802b06ce01fe71f82bd054e390c0998190805701f4023803102ae02841ce8da90056017470a8057032a010471582590cf2087c1e48cf9011601fc7188133050e049420181ad057a390c88b907f16ba1f2471c836d0ee901fe018804702ae02841ce8da9164e2ca412c82a70ee6100c1508e4280fb00c4023805d03a601f4711867901dd01f602e8031008e055c050839d1b4e0104135860306ce08a413d82bd054e483c7138e171c3a15fc39b84770d1a1ac4432907e808f0104073817502ca011c114807d238a041a03ec0b300fa039c0ba805d00fe3912059c07d008e01747118e3f03a2395a03fc65d1c3e0744729407d8082011c0a7816501ce05d4018807d036e5294327407d808e0594018870d00fe00c40208047029e059459f807c808f011c10f80b2808f011c67c80310b1205940bd833b02ce38ea0bdc0411c56017470a80e700620a642d3917082cf00c41a183eb1c71011e073804682cb010402e8c7118e608bc63740e780820174018864b02ce05ec6388165049231cc63780e703a2087c5118c7718fe0af41538c81037231d20bdc05d16d600c40bd866d008214cc722417b8062567c3258041041e38bc73e80a10bfe0a9c74081b91c9d059e02080310ce619e40a7836719060cec05082a702ce089c03e817b02fd0106020818b1905039e6268c730032039c63d418b80ba38a40e98e4482fb062c00c41658392055e0ab81cd03a638020abc05d2bc2385208bc093160d010602080b380ba2daa020c04101430174746407f86760dac03f817480fb055cacf81a70b1e45d417c87a480830104018957f168e02c405c820f00cb39f439b8e8080bb00c456680310b5a417c08b819311da2dc2023c24d02e900c6602807d00ca00c43c38aff00b900c6032803114f223ba018c03115e60192018c06500fa00c40508341008e2bfc08b4047808e23b4abf832d03da39c473a8e4b037238b2032c0a1006201f40be80b30bfe059403281b303aa06a471141b98bda07fa0d9ce7103531cdc05880b882fb02cc2ff81650082019410f8595292252a413d817d0f0e06a40ea82768353385c67b8e130d1a049404582710f921f0c3c487d72b020954192407d806202841538141016617fc0208165292201f20b2ce2703aa39d203ec0a1054e00c403e8c1b054e20fc0b28e7119fa0fbc733416583aa33dc70e83ef1c4501f605082a70062011c0dc855500fa04dc059c0b303da283209bc5590aaa0592059ce2103a631f203ec0310142057457b817d00ca0a84201406584d607540594031814238f40328bdb1c2a073c70085ff1c86010403e821f0b2a524467c94a904f60a9c6d48e31024a00c483f87c90eee04dc23a959b035101f60e78e01036638ac2ff8e430af2096471f85ed0e6e0704718807d0d1a07fc19385c10d5d07060d982290bfe390c12c8e3f0e6e0a9c1be80b883671e1c4768cf90bfe390c12c8e3f0e6e02e4952852125920fbc71c4191a54a06420cec3a702e901960ce8e3104b2028457981c114f22bfc03281170012390410f957f1c7e23bc72185eb03fd0676050814115e60192050c19d014238f471981ef15e631ca0cec19d05ca39540ea8e18833b38f41048e328143) (q (ReplayFast.packedGroup 6 0x13a438e809117661fec40b906710050246048811a8263000444787f9031102f60728001008e02f4233817f1b1d04960608125004e02d405c85151b5a000200ec159003904960009577106e01fe3f5818d0001011e02381210002077c396824f23023914013807f25950486000960b04bd011e00780270002460400080e508ce02f402382671b322a6409240bf86e60ec205dd159028501a61718542800303040bd801900d202fc0008513058a03c408580bb0262009c26286e10a6220ac417895f03024ef42738267103e05dc14140bb817e000408180690a5608dc0b9934d045210e40908026800305ec0c7819d000201a429580b5040a02fc11b80b90e3605cc94584230176020a0cec20502f601a40ce80830176009c28984c5284e14c20cec0bf00d2108c0ce83c1256a20ac40282670186469a102c0bf02f6063c034852b02a2030421c8a1f105e209c0b992d7043d02fe03480bf053506c68ce80c0817f01a405a80b90de205ec05f817f251a08144e2819d036210e47b382c9068a0c8c0218faa840b01a405a80b90a2a1bc49dd95050986010c0bd815107a20814018835483630544090406983ee08bc0d8802700d203020d8c22f0362232409889d7016a02e438d822f25261f8494594cf05b908ee0f680c0845f07dc12f420587a20812114c42704cd089e35283230dee0e4c12f4173846e031412f415782ae009a00ec173003908961718398843f04c40134175852a0cf20a2c64b028901b6325806c8247192c0914047808e05d20a1c14302e9085e3258298841f192c1d54121824205d2104c64b04d1077632581dc80ff01fc0ba4205878605d205fc0bf02e907fe325831e816b02d40ba41f98c960a020dec64b037901d63258074800300040ba41278c96049a0d5c64b035507be36b817483d7192ca2141e9865605d2048c09102e9075632594aa83a7192c1ff41d18c96151a0e4c64b1bbd071e325942c838b192c43441c18c960d420dcc64b109506de325905a8367192ca4341af8c9628120d6c64b296506a6325948a8347192ca5b41a18c96524a0cdc64b28f50656325947c8323192c5c4418b8c9648e20bcc67502e905de31c817482e7173c0ba41678c9619020acc5d502e9055633d817482933e1c10b4145a59607747c1413f834205ba097c0270b82085a096c0d9014230a408bc2950389040622f92e081d30c8c20181f901d103de5bb8eeb1e560734672402b820600aa07ac37302a20e5a071c10f016d034e76e8f1f039e4002066c36502e9031e34480d2813f099c9c98236813718ac13340818f4e1f6c19340098012030200ac14f16ce088a004c009071a0e2c0188015012901660bb8c8703463a5a00ac03100120bec1c5838d0029010e0bc8402802b0ce4a508c3102e62aa2006ca2101ee242a005c2ab247a501400a93a6801300c4021800b021604541169309009a164c1c2800901ea00341ad9149080609e419f40098062010c005810b022a08b498482230b260e14004866f0102044408a810b06ea0d5423684cf02aa05fc60180588017002c0ef804280b30dd4060809b0b6e0252021c03100b2010c004812d0181016602c802724b64f9c060405980b200c40638597011a0e1400686c7280a027a063c03100b2006c17c802f0805027e19f84030d8e0b4204dc09b018102169b8802680b3021402c409b838a0252042c04d090a0e1a02cc04d2612052401892a50172496c02c80c100de031c0ae893501090166026808d0ab20e1c23f925b2612002c018805904c608b4083835501360aa4136409b8062098c0dd804d070e11fc23694a080b311b424f852700b211b41168107294206ea02cc175022603042e194a11441002e0188059013605d404f801f00160404116814f074202b492d810b025d002e02c8031013e026c0ba851f0a4a108c1bb86030b2602341c2800b009201342369135044628fc36680270d2e1d0c201833f03220c4418581af04a60e8204fc09b02ea01642118377048e027c3018593011a0e140269135147e009c34b8190816718a411b409f88d6016204dc7e700b302cc0ba836900b202e401880cd0cfa19fc060806f01c60124112809f0135038e04683870b2e147426491e1018e056488b409b833e02e429280090016010c02680c70b2e0e14236851d013604fc9a080268137100c189809a819b02cc0ba836900b200c408082f1011a00240058049008603340714101845a053c02481168167059c12380b30172108c0188377028a012402681950742040406085c30c0a146c3358859100243641f892a707ba1a5c1338a3f06460e1416785750b26062a0cac0db02cd06462df92411081062e6a28edf1266366a0a2c08d0b2e0e1c264851d222e164c05c80312176181418d81450805059e32580310246164c2c6822d029e01240498b07074203d4083812f837648e44774123811a01240de40b38c9602e4211803106ee02cc046838500921474264827d048e03042e1860510d6539207ac10b022a08b42c981bc8167164c05940ef9eae099a059c60501c1013e11b8b6d04cd004e09180130cbe195c16d4031806220fa025c39502e900c6964804b03fa45ac02780b3281a00c2059c145032205a2027d2c922d6009c060804f0096077c13181750b8202ca027c0c125920514b0080270a3a071c175818a8097) (ReplayFast.packedGroup 6 0x3fc67c40038f0e17dc101802d0b7600cc002801f04fe054c65a80370b262a4c0f3800302e61e9c3d487330fb61e04038808d064e0134166401f800a15f43c382030b76002400f8023006f15f4053807915ba4d9414e8285053e31a46568cbb02564212011c005010e03043c382030b76079c41a8aff18c1007e04b8245063a0bf41188078800b080c0d28787165e080c00281f90e6617dc00f802d006e021c01e8023010200ea011c78704060a74142805700b635fc6e9803f0045016e07d8d8480af015c07d8d790256354a02bc0cb0256374a01bc57d006d00162be8005010e00de03c80c902a10016101802d000a088407d827e800b00b410185f7003e00f42be80051afe04446ae40058066080c0cf80fb01323ddc14f830915ba1e8400287c300b600dc6e9803f004a04ac5728f50807b3dac07d8d7c805b055403d803d040617dc016801f1edd00b601e8b2f0f0e080c0aa8131084616ec037808300a6348c7538cb9014e000c01640538f0e080c0e5403d82aa050c7c0806f00f608040fe80b1028600f469c8ed10afa014c07c821b1b223c5c04381cf00f1014e0a184230b760acc668403d80f608040fe80b1028600f4684811f18ae00b4029805724be344a08fc1fd0402050c01e8d0900f60a4c058403d80f608040fe80b1028600f4043811f0afa01e4064815114f2051a08fc1fd02863ba201ec07b040207f405881430b76047c6b580f927b600f4060411f80f608040fe80b10286038408f829d053e04f407c93db028e030209ecd550e32367a08fc57d00f608040fe80b102862b74001802d023e31940878d62823f050c2dd80f927b6047c06040b18262050c21185bb1fee352409e806f0afa0b444998add1b3a000c07c802d01610b46070829d053e37d438c901085670eb405b407b85a216ec1bb8423074a02dc098814307d601ec10081fd1a923424149c21b1a26073c060407b80de0b440a18155074a0fac69088ed1d4a108c14985bb06ee02dc03d80c124be0aca168cb2f02aa080c40a42cf819e089200fc01f0b2605ca166d10d1d510b2680d8b06808f011c1ac836307bd06862c981a103e606d2161c51d1dc2002429d420984120024067834a810b2e2c2014001810a00020a2c145000104be097800080db01b4000409f813e0002077c0ef0001026e04d8000816702cc000412382460002027c04f000105960b28000842f085c000420f841e0002009c0130001052e0a580008413082400040b1816200020eec1dd0001023e047800080bb017400040db81b600020ffc1ff000107e60fc8000837b06f4000407580ea0002160c333000105ae0b5800080cf019c0004127824e0002039c073000104f609e8000813b027400041ab83560002155c48100010a6e1a9800085331c1400041eb83d6000213ac275000107560ea8000852b16f4000406180c20002149c33100010a0e20980008503559c000413b8276000213ec52d000109e63b2800084ef2b4400041d383a60002138d07b000109b6422800083a3074400041c9839200020e3c1c7000109ae271800084d31d7c0004263918a000212dcdb3000109665a78000838b07140004257a83a000212acad9000107060e08000837306e400041b7836e0002129d553000109468db8000836706cc00041af835e0002127ca4b000109368818000835b06b400041a9835200020d1c1a300010926a64800083430684000419b833600020cac195000109063bd8000845f507c0004229970e00020c8c1910001087e9bd8000840b48cc00041f393fa00020f7c86d0001062e0c5800083d3188c000419d8caa00020c7c5c10001063612d80008313095c00041878c5200020bdc625000105e6326800082ef18140004173a0ea00020b3c4290001056621d800082ab197c00041438cb20002098c6530001049621f800082431984000411b8cca0002076c663000103963338000819b41cc00040c98b86000205ec5bf000102ee3348000816b0934000409184a2000203fc66b000101be22180008097059c0004047861a1ad41b18328803b129c5548c11077e30c2000c01d008e08dc000804b0192099a025c01d01ca048200ec07f01820004025843d003a093c0378f7919ae05e40aa8a27159a401469593cd048101fe00e8001009610f403f840301820bb407680270b8a400203fc001009610f400e807f2c76030203fc0c105ce09ec0608001009610f400e8187037e2bcc0218f06809700740928047017a275c000824f009610ac4de80cf06e601fc1e780b921de030444a82e7234501fe00083d103e5012e1b9807f017a049402589bd003a0244066817901820eec82f94748123049405e801d009626f4067839901b200c457980d3018101fe00e8001049e3de2025c125008e02f44eb807f000100760928047017a275c0008423003a012c4de807f8c5a49d424c80ba803b049402380bd13ae01fc01380b501720004127801d01220d3a00ec0bd00fe009c0928001075e136c46482df0236100c0f4801d073d046e05e8125016a02e4023950513ad03b60928047017a275c05a80b90002093c19183490123516c3f0407f817a0004092804713ae093c36f84c70122271c03f927101724524290840303de0bbca75407f80fe2252048c131024a011c05e89d701da02e41bc85170846232c46392890286)))) (q (q (ReplayFast.packedGroup 6 0x268412f84cd024a00dc248804fa22a0aa409940418046007c020804982ba0c5a020c29f1db900de004859303e6004c14f8eda805702e400f86a5004e1ab4000800f005626840278ee10092002498481a0805702e400f86a5004e134c356860300020c8c161800f0a3629744e740258446008c2018025006e016c015804100ce02440a9406780d6040c737404180d6008c085810706b900ae02d8223080600940358023017200ac08581070376019c139804080cf069c19e8175096a129c9d3405b806e100c01280090b2607cc0488f74806f088c201802500d602ac05680230846016c2c98b67261206840f982cb058200dc30d812d0181016e2118159005701ac01580b680af056409281ab059e097a029c1bb020e328a012c02503e6164c00f800105f202e4b0482a4804b02e428d82230146008c00f860300020094037805300ae20041fa834706ee0f6c1ee8267019e06d42108171279a00f419e82cb0549015e0378859042a0392029c06f00a6200442c812100ab0324060405380de09641fa89a106ee5822012c2230146180c00080ad004a4c24029880104b258244d0405382b22164028c0610181009605c851b004600941c180c6804b180c16f826703560f741a387ff100245a44028859045e493407284992741008e0d481b30b1215ac2f885f30bea00940ca8023035e189c0288091028a085c0254051816602747c14023836600940ca80a30be215ac2c485bb003e06a430180b9000201ac03782150a3601fc42c88611002444c1fa83770046189c01fc027054a2d2c770825e804708540118f82804b06cc2fa85f10bee15ac2c4801f035206bc10b8627004a084c06d803f009607747a48d4d05b23bac7fd808b0b0e0a7c56e404b870606d201fc0c10012289c0da81dd01ed00960d481b30bee06bc2c482170182007c00081bd073a00c43c98025016a34947978dd51ede022c784904d2b010096035824b195e268200fc0c10002007c0d981af0bee17c46248c47202e3d2c0578dc2803f02740008025201e3e147968213039e3bb2005c06b0536097a000c01f001600042c5869705be017406680c1003a4bcc2d682bd02a2029200fc69705be00042dd800b004e1bdc43b885d0b1606bc02e80cd038a030400e92f30b5a0af401f80b902ee091c076807f0846007a01fc00b000207542c581c503460c8200fc1dd1dd23ca41dd81cd01f2338a000c00100160b7c05c80c1004e063c00f803f0806012c11380388097002c00080c105be1a5c00e801f007e1b5420180b9004e063c37b887710ba07dc28e861f0632108c1d08381013a02ec191809a807f0af404a4037857e002430f401f8d2e0b7c05c800b004e03040c786f710de43cc00092710e0e0af400f82791d0e00960d481c2803f002c38381a714f2009c060818f18620402000c00b0d2e0b7c000801d8182092c00e4001801605440b18000803b02e40608027031e1bdc0bb806f23ba01fa005c00b0e121c0c1fb400b8e121c2c028800b06be0072005c01f001602e4201802504220654029817701c1009620180b9003e002c384870b004a2e5c01b803f00ce01cc14e828700aa05dcab18f9e807f100c05c82470c4207c4025800f00720c8c4d0825f097a09d2012c0510172007c00587030e121c2c361805703e6100c384805b091200fc01c8025016e0e0c191825f04ce05ac060405b84ae005c381870b090600c419f822b247a0c4403b84b880af100c05c80570012496401c832325c2097c05981252009015e05c8247171e122427b850f007200943b0832304be02cc15a80c104fa0f4a02acee31dd605e4774405180aa1b0c005801f00a217fc12387030e121c2c05c840301820cfc91e8a4500ae180c0c881a903e605cc57b813f0646097c11b851b024a09c420080d304ce0dbc15887d280af030420180b9048e015c19182c7294204fa02bc25f0a3605dc1028271187e0f3202ac01f0bfe1c245cb80370172100c060833f2ac204dc09f805382ee3ba414e8df880a317fc5b182ad163a0a74201401f8e121c2c38c8051003e057400e405180a2058c5a040519866304c25683bf1555007e384870b1a7e007a012c03d011d007ea5080c102ba0252005c0170e061c24385801f0b22066c0f992cf02e6534406385f300120144201805326ae002c2438045036e406c1648129020e00940a681ba80171c0c384870b067e122491e84b9001606ec083820f06dd014e381801f0e1216440f980c70012100c05c819b29a20644301869703fe122401c8323046e098412f405185322eba00fc70900a202e40bb8f811dd2007c80540518e1217fc05c81771f02338c11d900a807f05dc06f403d841e082201bc59102e500ce0878e6e804701ac0594005810e01e2001c003000a007e0f080c0800b1e1c0168edd000a04443c38e10800b1e1c002801f001232641d48ed4803f000c0ce8b2f0f0e080c01685bb003d0016001819d165e1e1c101802d0b76001400fc08300a63b6a002c003033a2cbc3c382030b7600241c18005003e062c068802318be08d4642402398a635bc9f8877d0f0a41dc028401f833a3b4c64b8d6d1a1600d40f6877e800b1e1c10180ff0376049c70640038f0e080c7548b2f0006080c0168d1d000a31440888cf8800b080c0018b2f005a34740048d1b0752079c3e7805519da) (ReplayFast.packedGroup 6 0x1d5412f82b5000a3764009913d143d004e0a8801280570364004833c804b097c09280c48047108c0ac8068803f05c429e84f5041900561218e6e802709cc1c183d303420812006c0b9218a009a005c69502e5001601380050e66002c0bb8fbd035e03040c78fb88017009c174825f004e049428d8177169620c442e80c1016a063c03f40058e660002001c04d070d000600280c1000602e40008b77037e05bc79687371e510016002800b000601bc05c80010019002e0028031000202e4001800b0182007c0028149177e0324009800901d6036401681050455002e00180b90002002c01340138172053c016800d801203aa002c0c10006000400682f9000202e4001801f000a05dc0708403002a008c4d0846d00264454a5484f10ab200cc0fe809d29421b6a011c40302ee4aea00ac003017200140bb80e10002030400a847500460be420186ad1dce40240f3829d19c205746fb402382ee009c152818f2011007e13980c90291005600289a10002000c05c817701c23b840b284cd222a13c412f8125002611b4060851b002a091c13880db02d6099c067838307310056060822d029e024c0228b072942014a009c0c10f26059409740058172000c0008005001b009c05c800b8182063c0a440058de205dc07083230085000e05c8001003e008c001859504260014005801329520032009c0050006084c011802703de0302006c0310f26030414a800d054e05042018745064609140ed828a801b0a5417c840306460b541478296801700c43568403057603040c48cae800b000c2ca80310426000400289a1295202746574005800600c42ca8023000252a40f984910f26128c1658027032202f4059900c8007008c00f819b035200143108003001600242c981730bee00541818013032a00340124015801602742c981730bee00240018023003e0004015801502463a8c7b881a1053e0b04adb84028057002c2c981730bee001400480030046007c0d4819501b600ac14f802480573a5c11f8d6901fa382a012c0db018218842c280211a2e0bfc07c905f18aa0734688402192662b7404582ab01f2417c02c400d860e0a3415482d68017002c0018023013a3df2005c00b032a080c12380030046007c0cd80b900021ab4352802b004e00cc010400b832a080c00f802300060094005800503520032012c5850b063b3a006c00d1d9e34dc0128f38801b00dc6838e97011600d40069055015100de01d87a10f5e3d14006c5ef047a08fc0fa808b19e2417c688400b8006001400f860301720004035806f0a3607640fd80c1049601fc42c886121b2444c01f800b1dc2003c4d082370d561a7435681e902f609b441187d70649000e001814b004d000e00182f90805000e0028131033a008c00f819b0172000435686a5004e00342c980030066008413782a3051a0ae415482d2804300840b64033817200040204003801a164c05c801f0d4a009c3568023000206b4001803d006d003605c801f0d4a009c356800502620674011819b000205cc2fb800d006600840b6804186462684266804f0f25008635280270d5a00f413d829f05460084154879305aa2684089807880670014098800d02e617dc2f4801f01721a7c2cf819d0af2008c019829f05460c5c0ae82b88067180c7508ecd1d2a1acc1b6819701161ed2006c01f03360024006826f05420a246df82a91d5d003614f821c800b00342c981f3000a008c0d481c30182036c614810f00f900360028247003e02e4000800d00d601bc114851b10c2444c01f86f10086000405c8603003e0034002824704522184889803300de146c035803f0d5a26840208792806701bc0398070801b00140ca8203048e008c00f86030172000400680330846039442b8861100a444c02486ad00cd00ce28d80c1048e015c072885710c22014889803f006603241398399019e0924133403380563b5c105805a801b008c006803302b2054405b400d800a030401181a9022604540e1800c80f30304201832306c100ce00280c1032a008c00f81a9017200cc20186a5064600ac01382f7019209cc1de94b4806700140ca8203003e09ec01981f31fde3b6c79e8d410b060092019c27b0182065410180230aea016c0648033016d016e79d8d3d1dae00960458adc800b008c00f81a90c0602e40008025165e06f42ba8593000a100c02d8079000601ec04080911ee10206060818902c101ee02b851b1a7a0a440908ed7182a3fac56e873510ba0f9c04484ee80f301acb0482f90549016e00080b90352007c0118025165e06f42ba85930c06108c02d807100e620c442e8077842a08a2039c51b00d6108c01f80c10016092c064800f02e2027a038c51b00d604844309113007e002c00782370dc6095202dc423000a2cbc30180030242215c43088052226016c048804900cf1a8c021405b9a3e3dec75181c712663602002cb2f0c061ab43528027006e108c01e80030242215c430880522260124191830505160c0c16d8189038e0014119404988462684770825f25c64ed41c18495249a099a01ec06b13423b84266849102ba00f201bc6a5004e1ab4597802b000601ac4d084cd0922056c0ae809d02f900ae015829f1a0e3b5c1f58ece805701241834025817200940158323007100ae1118025005602e400f86a5004e1ab4011819b0002)) (q (ReplayFast.packedGroup 6 0x4b3437380170c7618f41e283570e1e11e4036400d800600741c184c7017a0034820801a803f000400e851f03c9000600080b8801b1bf4006401b8362003200cd26100190056a8f800c802709440064011a7f60032007d19d0019002e126800c800f0b9c006400585c20032001c0c1000e056406490010002001c05c8005061a000a002c007003a00140ac8192800f000400e8005018202e4067800704e60f3c1ac8363001603e482f80f307a6017c007804b09ea141c13287090601003e00080b900be1bc40e083b507c618ec1f29359078a00bc021400b800202e40678273079e1bc41e3820d03a213d41f18046800f000400380cf0172009c007837300160f3a007c0751cdd002e0678005003a043c07e81b90021001e000800a800b00040078005019e030405c8007003a0dcc07a8019079e16340788011838a0f1a007c001001a03040c4801d000e02b405c800f09b6033c0a880f5079e0ec42c6836305ea0042005c2e3252e02e2003c01d000e002c060809d001e033c0a8837301b24244052400f82b23de2005c11d010605440b181592b1a0302003c001000e017c05c4005818201740024007803a001c06780f4800f056404e8f78800b00340ac818901923dc2001c34d042d0006006806b001a00040028091000e000c1d08f78800700340bb8001000a02447c081f70005001e00281f700460012001c00d0e6600040d48091000a07ac0038027001e07747204001801a00140bb80030002086410080e10646004c171801d021a042405580ad01e6041400583b90806007c1cb816704ba22fc06a4013801a0564035800b800204340848e6e8003002c00080c1001a00140078159012205dc064807f10b6209c96b802680030034002800b001e0074001873304860004060802705e6057c0d78013000d002e006801d0006024400281770016090c17180c1003600544e280e7021e03e400f401b801a1ccc000800505c6024428d81770e3643bc0c3888d1122436442e873904c61a5c2dd818f044a492c013400b801a02440bb8159001643bc0c3889110ba0392005c00d02b20074048800502ee1ccc00a89c50742002c00d81f71cd5006e0d480248017003400e800502b2024402a8177002a27141d080c100061ccc7ff8feb052234f40d4820304260dec19181c100423b5a001c00d00d6000c0fb800480070034399806b00020014004861f0062002c1c280030b2e006a005c0050012187c17180290016054408c400b994e002a014c029000a030417180090c3e00c407c8b5721aa0ec403180a1022d00a60068005077213e427b84f505c6002401881770e66007c02580cf034203e407980d901c208ac2c685a701d20332012c589042d0016002803880170544103802a800b0014399800b0dce4b840128033000200340bb8733005a3ef41a281771f7a3e04084811501fa043c53c8d4b200636846718f2902b200a40eb81348067003400281770e66063426d81c901b63e02012c00d000a1b9c970862102ee1ccc012818d0452218c3f58033005a39f2019c00d031a5462005c005003a00340bb8733000205fc0058fe51cca3eb4284869503e60d147f38f6903ba045407e841c801705dc399817f1fca0cd4005402d8d2a07ca012c00d0e6600040bb80651cfa396c1c481130426320c70881e301810076035800c802b030c1204013822a038a006c01504be00740068237004a099c06780130a2646d4418885d024a00b405c92cd0c420142012d28d04bd005600e800d046e003c019802701721b8401280350356099c01b8014806b007401980b9004a033c1d0815903ee39ba012c51b02ee003411b800f004e1b841c7802504ce033c26380bd04a6268428e803d006900961fd80ee803b003411b8025001e009c3708033017200740d58267006e03bc00ac1f7002900de0068237001e009c129803713410076012803b003a0e840fb861e803b009401d8033001a08dc28e80b9001e009c00e803d8d2e1a947c48402803b003c00e403b804a00cc05c851b001a08dc007802713420abc129801d001a08dc00780270dc2054407380dd06ee035a01bc3dd0a3605dc26380bd07221fdc1bb8ee10d2e00d637a886f10e2206c86c84e50e7100760ab801c8067147c006823703ca01bc09c860d08f21c8416281990c42180c0078027042a441c3cd885d0296046a012c01300660092016c29b1056257c0c0818509da00b2019c25f053620ac4af800d046e06040c284ed005a02e41da8b8b134200e41db8402805b136c14d883110ba20b486c86e7024a144c399817700021ce439f86970506425c11c802c804b097c14d882b12be049428980251cde096c019402d8b7609da012c013004a02e40bb827304be0a6c415895f03be00b4019c383277a099a016c15110622174416880104be049428980f501b20ddc2dd83f1030604841ed82670c42012a012c27304be0a6c4158805001a08dc37381250a2614a4162824904b6099c1c183e518464fcc737401384be144c013821f0181003601280130a3e1ccc01684d503ee00341dc853d04d60e84133402d8eaa02cc009851f00de085435495070c06215c07240138eaa02cc05c800102ee1c6c009944d1122217403b81f7005a054412183cb02d2081c07a804d017d00b60fb81592556093c13380270742498a009c0b90e36) (q (ReplayFast.packedGroup 2 0x644e2800b001e0adc0428026800f2f1c4de81bf0275000e000801d003e000c1c1842300120034009802727ba030400389d7138e074c00a4007813a108c0038010802b0324030885710c243cc3fe875d093209a2009c0150026275a006c00d0976136c013828101810036000801d00060e0c00680271716) (ReplayFast.packedGroup 1 0x6007c0048001000e0302000c0012292100c14d88370fd6001400540098182000404e80070a264a3414d89bb105620dc25e92930fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34527 : (runProg 6 (evenMask 217) (s34527,get4 s34527 0) p34527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h22 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s34527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7836 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1124,(R Z5402 u84 84),Z1124,Z1124⟩,⟨(R Z2017 u47 47),(R (R (R Z6626 u31 31) u64 64) u128 128),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2731,(R Z7295 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z182 76),Z3874,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1310,(R Z5968 u16 16),Z1310,Z1310⟩,⟨Z2197,(R Z6777 u16 16),Z2197,Z2197⟩,⟨(R Z2887 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z389,Z4612,Z389,Z389⟩,⟨(R u93 Z1494 93),(R Z6170 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6932,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z7517,Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R Z5097 u14 14) u22 22) u78 78),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1771,(R (R Z6398 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z7113,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R (R Z7684 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z5477 u22 22),Z1141,Z1141⟩,⟨Z2048,Z6666,Z2048,Z2048⟩,⟨Z2787,(R Z7315 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4036,Z244,Z244⟩,⟨Z1326,Z6016,Z1326,Z1326⟩,⟨(R u107 Z2228 107),Z6797,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2956,Z7428,Z2956,Z2956⟩⟩,⟨⟨Z405,(R (R Z4762 u14 14) u78 78),Z405,Z405⟩,⟨Z1519,(R Z6238 u16 16),Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z6978,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),Z7557,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5151 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z6476,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R (R Z7731 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1167 23),Z5754,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 Z2064 38),Z6702,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R Z2835 u87 87),(R Z7340 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4164 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1350,Z6074,Z1350,Z1350⟩,⟨(R u43 Z2245 43),Z6843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,Z7456,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z499 76),Z4835,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R Z2485 u128 128),Z7024,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3184 u64 64),Z7624,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5175 u14 14) u78 78),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1876,Z6528,Z1876,Z1876⟩,⟨Z2646,Z7197,Z2646,Z2646⟩,⟨Z3548,(R Z7770 u31 31),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z5842,Z1242,Z1242⟩,⟨(R Z2097 u102 102),Z6736,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2861 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z363,(R Z4274 u84 84),Z363,Z363⟩,⟨(R u27 Z1414 27),Z6124,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2301 45),Z6879,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7480,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1668,Z6344,Z1668,Z1668⟩,⟨(R u113 Z2512 113),(R (R Z7060 u16 16) u31 31),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),Z7656,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1002,(R (R Z5191 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u109 Z1931 109),Z6574,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),Z7255,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3614,(R (R (R Z7807 u31 31) u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7844,(R u65 Z19 65)⟩,⟨Z1128,(R Z5407 u84 84),Z1128,Z1128⟩,⟨(R Z2022 u47 47),Z6638,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2756 u22 22),(R (R Z7299 u16 16) u31 31),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3880,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1314,Z5976,Z1314,Z1314⟩,⟨Z2201,Z6781,Z2201,Z2201⟩,⟨(R Z2891 u128 128),Z7402,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z393,Z4700,Z393,Z393⟩,⟨(R u93 Z1499 93),Z6186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6942,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z7526,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z820 76),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R Z1780 u102 102),(R Z6420 u31 31),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2549 113),Z7140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3378,Z7695,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,Z5608,Z1145,Z1145⟩,⟨(R u38 Z2052 38),Z6676,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u23 Z2796 23),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4128 u14 14) u78 78) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1336,(R (R Z6026 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u107 Z2233 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,(R (R Z7433 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4766 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1546 93),(R Z6248 u16 16),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6994,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7563 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z5155 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1853,Z6486,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7176 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R (R Z7740 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1206 23),Z5760,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2069,(R (R Z6712 u64 64) u128 128),Z2069,Z2069⟩,⟨(R Z2839 u87 87),(R Z7344 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4170 u14 14) u78 78),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1354,Z6086,Z1354,Z1354⟩,⟨(R u107 Z2269 107),Z6851,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R Z7463 u31 31),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u78 78),Z4866,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1647 u31 31) u64 64),Z6308,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u49 Z2492 49),Z7031,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z990,(R (R Z5179 u14 14) u78 78),Z990,Z990⟩,⟨Z1880,Z6542,Z1880,Z1880⟩,⟨Z2651,(R (R Z7214 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3560,(R (R Z7781 u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5855,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R Z2101 u102 102),Z6752,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2865 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z372,(R Z4308 u84 84),Z372,Z372⟩,⟨(R u27 Z1420 27),Z6132,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2309 45),(R Z6885 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1676 u128 128),Z6356,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2516 113),Z7077,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R (R (R Z7666 u31 31) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1006,(R Z5373 u84 84),Z1006,Z1006⟩,⟨(R u38 Z1955 38),Z6588,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2681,Z7263,Z2681,Z2681⟩,⟨Z3618,(R (R (R Z7817 u31 31) u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7849,(R u65 Z23 65)⟩,⟨Z1133,(R Z5411 u84 84),Z1133,Z1133⟩,⟨Z2029,(R (R Z6650 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2771,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1318,Z5990,Z1318,Z1318⟩,⟨Z2205,Z6786,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z7408,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z397,Z4724,Z397,Z397⟩,⟨(R u93 Z1509 93),Z6206,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),Z6954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3100 u128 128),(R Z7543 u31 31),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z5121 u14 14) u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R u43 Z1789 43),Z6444,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7154,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,Z7703,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1151 23),Z5639,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2056,(R (R Z6686 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2815,(R Z7332 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4140 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1341,(R Z6038 u16 16),Z1341,Z1341⟩,⟨(R u107 Z2237 107),Z6820,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2971,Z7442,Z2971,Z2971⟩⟩,⟨⟨Z459,(R Z4792 u84 84),Z459,Z459⟩,⟨(R u93 Z1552 93),(R Z6266 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7004,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7583,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z928,(R (R Z5160 u14 14) u78 78),Z928,Z928⟩,⟨Z1859,Z6494,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z7183 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3521,Z7750,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,⟨(R u23 Z1210 23),Z5773,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨Z2844,(R Z7353 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4176 u14 14) u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1358,(R (R Z6100 u64 64) u128 128),Z1358,Z1358⟩,⟨(R u107 Z2273 107),Z6865,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2993,Z7470,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z594 76),Z4885,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6322,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R Z7037 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,Z7637,Z3209,Z3209⟩⟩,⟨⟨Z994,(R (R Z5183 u14 14) u78 78),Z994,Z994⟩,⟨Z1885,Z6554,Z1885,Z1885⟩,⟨Z2660,Z7229,Z2660,Z2660⟩,⟨Z3575,Z7788,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨(R Z1279 u29 29),Z5863,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R Z7388 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z381,Z4561,Z381,Z381⟩,⟨Z1428,Z6142,Z1428,Z1428⟩,⟨(R u109 Z2313 109),Z6896,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7496,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6370 u31 31),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7087 u31 31),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3323,Z7673,Z3323,Z3323⟩⟩,⟨⟨Z1014,(R Z5378 u84 84),Z1014,Z1014⟩,⟨(R u38 Z1964 38),(R (R Z6597 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2708 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3637,(R (R Z7822 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R Z5416 u84 84),Z1137,Z1137⟩,⟨Z2043,Z6656,Z2043,Z2043⟩,⟨(R Z2781 u102 102),(R Z7310 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3979 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z6008,Z1322,Z1322⟩,⟨(R u43 Z2222 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2947,(R (R Z7422 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z401,(R (R Z4755 u14 14) u78 78),Z401,Z401⟩,⟨(R u93 Z1515 93),Z6222,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2335 45),Z6973,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3104 u128 128),(R (R Z7551 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5125 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z6458,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z7717 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1158 23),Z5645,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u38 Z2060 38),Z6694,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2821,(R Z7336 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4152 u14 14) u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1346,Z6058,Z1346,Z1346⟩,⟨(R u107 Z2241 107),Z6826,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2976,Z7449,Z2976,Z2976⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4797 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1560,(R Z6282 u16 16),Z1560,Z1560⟩,⟨Z2479,Z7018,Z2479,Z2479⟩,⟨(R Z3179 u64 64),Z7613,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5164 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1869,Z6506,Z1869,Z1869⟩,⟨Z2626,Z7191,Z2626,Z2626⟩,⟨Z3540,(R (R Z7762 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1220,Z5797,Z1220,Z1220⟩,⟨Z2093,(R (R Z6730 u64 64) u128 128),Z2093,Z2093⟩,⟨Z2852,(R Z7360 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z356,(R (R Z4183 u14 14) u78 78),Z356,Z356⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u31 31),Z6112,(R (R u27 (R Z1383 u11 11) 27) u31 31),(R (R u27 (R Z1383 u11 11) 27) u31 31)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6874,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2997,Z7475,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z602 76),Z4898,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1656,Z6334,Z1656,Z1656⟩,⟨(R u113 Z2508 113),(R Z7053 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7651 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z998,(R (R Z5187 u14 14) u78 78),Z998,Z998⟩,⟨Z1889,Z6562,Z1889,Z1889⟩,⟨Z2668,Z7239,Z2668,Z2668⟩,⟨Z3601,(R (R Z7795 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3863,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1304 u91 91),Z5956,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2176,(R Z6770 u16 16),Z2176,Z2176⟩,⟨Z2878,(R Z7392 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z385,Z4576,Z385,Z385⟩,⟨(R u76 Z1455 76),Z6160,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2317 109),(R Z6920 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),Z7507,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u38 Z1742 38),Z6386,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2524 49),Z7107,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R Z7677 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5398 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1969 38),(R Z6606 u31 31),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u113 Z2718 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3654,(R (R Z7829 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R (R Z7839 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1125,(R Z5404 u84 84),Z1125,Z1125⟩,⟨(R Z2018 u47 47),(R (R (R Z6628 u31 31) u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2734,(R Z7296 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1311,Z5970,Z1311,Z1311⟩,⟨Z2198,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2888 u128 128),Z7398,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z390,Z4684,Z390,Z390⟩,⟨(R u93 Z1495 93),Z6174,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6939,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,(R (R Z7521 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R Z5098 u14 14) u22 22) u78 78),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1772,(R (R Z6400 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z7114,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3372,(R (R Z7686 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,(R Z5478 u22 22),Z1142,Z1142⟩,⟨Z2049,(R (R Z6670 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2789,(R Z7316 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z247,Z4040,Z247,Z247⟩,⟨Z1327,Z6018,Z1327,Z1327⟩,⟨(R u107 Z2229 107),Z6801,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,Z7429,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4763 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1532,(R Z6240 u16 16),Z1532,Z1532⟩,⟨(R (R Z2381 u78 78) u102 102),Z6979,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3137 109),Z7558,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,(R (R Z5152 u14 14) u78 78),Z883,Z883⟩,⟨Z1844,Z6478,Z1844,Z1844⟩,⟨(R u49 Z2579 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R (R Z7732 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u23 Z1172 23) u31 31),Z5755,(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨(R u38 Z2065 38),(R (R Z6706 u64 64) u128 128),(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R Z2836 u87 87),(R Z7341 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R (R Z4166 u14 14) u78 78),(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨Z1351,Z6078,Z1351,Z1351⟩,⟨(R u43 Z2247 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,Z7457,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z500 76),Z4836,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1625,Z6294,Z1625,Z1625⟩,⟨(R Z2486 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3189,Z7625,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5176 u14 14) u78 78),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1877,(R (R Z6530 u64 64) u128 128),Z1877,Z1877⟩,⟨Z2647,Z7200,Z2647,Z2647⟩,⟨Z3553,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1243,Z5843,Z1243,Z1243⟩,⟨(R Z2098 u102 102),Z6737,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2862 u64 64),(R (R Z7374 u16 16) u31 31),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z365,(R Z4292 u84 84),Z365,Z365⟩,⟨(R u27 Z1415 27),Z6126,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2306 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7482 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1673 u128 128),(R (R Z6346 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2513 113),(R Z7064 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),Z7657,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1003,(R (R Z5192 u14 14) u78 78),Z1003,Z1003⟩,⟨(R Z1939 u102 102),Z6578,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2678 u84 84),(R (R Z7256 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3615,(R (R (R Z7811 u31 31) u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7845 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1130,(R Z5408 u84 84),Z1130,Z1130⟩,⟨Z2025,Z6640,Z2025,Z2025⟩,⟨Z2762,(R Z7302 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z5980,Z1315,Z1315⟩,⟨Z2202,Z6783,Z2202,Z2202⟩,⟨(R Z2892 u128 128),Z7405,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z394,Z4708,Z394,Z394⟩,⟨(R u93 Z1503 93),Z6194,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2327 109),Z6943,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3094,(R (R Z7530 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z821 76),(R (R Z5117 u14 14) u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1781,Z6424,Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,(R (R Z7696 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5612,Z1146,Z1146⟩,⟨(R u38 Z2053 38),Z6678,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u23 Z2797 23),(R Z7320 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z276,(R (R (R Z4130 u14 14) u22 22) u78 78),Z276,Z276⟩,⟨Z1337,(R (R Z6028 u64 64) u128 128),Z1337,Z1337⟩,⟨(R u107 Z2234 107),Z6813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,Z7434,Z2963,Z2963⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4767 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1547 93),(R Z6254 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2435,Z6995,Z2435,Z2435⟩,⟨(R u109 Z3145 109),(R (R Z7565 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z5156 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1855,Z6488,Z1855,Z1855⟩,⟨(R u113 Z2604 113),(R Z7177 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,(R Z7742 u31 31),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1207 23),Z5768,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2080,Z6713,Z2080,Z2080⟩,⟨Z2840,(R Z7348 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4171 u14 14) u78 78),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨(R u107 Z2270 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,(R (R (R Z7467 u31 31) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4869,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z6310,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3206 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z991,(R (R Z5180 u14 14) u78 78),Z991,Z991⟩,⟨Z1881,Z6546,Z1881,Z1881⟩,⟨Z2653,(R (R Z7226 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3561,Z7782,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨(R Z1251 u87 87),Z5857,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6763 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7384 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4312 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1422 27),Z6134,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 Z2310 45),Z6886,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R (R Z7487 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1677 u128 128),Z6358,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2517 113),Z7078,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7667,Z3317,Z3317⟩⟩,⟨⟨Z1007,(R Z5375 u84 84),Z1007,Z1007⟩,⟨(R u38 Z1956 38),Z6590,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u49 Z2682 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z7818,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7850 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1134,(R Z5412 u84 84),Z1134,Z1134⟩,⟨Z2032,(R (R Z6652 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2773,(R Z7307 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1319,Z5994,Z1319,Z1319⟩,⟨Z2206,Z6788,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z398,Z4728,Z398,Z398⟩,⟨(R u93 Z1510 93),Z6214,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6955,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7545 u31 31) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5122 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),(R (R Z6446 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3418,(R (R Z7704 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1152 23),Z5641,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2057,(R (R Z6688 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2816,(R Z7333 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4149 u14 14) u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1342,(R Z6040 u16 16),Z1342,Z1342⟩,⟨(R u107 Z2238 107),Z6822,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2972,(R (R Z7443 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4794 u84 84),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1554 93),(R Z6270 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7008 u64 64) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3158,(R (R Z7587 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5161 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1863,Z6498,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z7186 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3522,(R (R Z7753 u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R u23 Z1211 23),Z5775,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2084,Z6724,Z2084,Z2084⟩,⟨Z2846,(R Z7356 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4178 u14 14) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1359,Z6102,Z1359,Z1359⟩,⟨(R u107 Z2274 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2994,Z7471,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z596 76),Z4887,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1652,Z6326,Z1652,Z1652⟩,⟨(R u49 Z2505 49),Z7041,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3210 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z995,(R (R Z5184 u14 14) u78 78),Z995,Z995⟩,⟨Z1886,Z6556,Z1886,Z1886⟩,⟨Z2662,Z7232,Z2662,Z2662⟩,⟨Z3578,(R (R Z7790 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3860,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z5865,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z7389 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z382,Z4563,Z382,Z382⟩,⟨Z1431,Z6148,Z1431,Z1431⟩,⟨(R u109 Z2314 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,Z7502,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z617 76),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6374,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z7101,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,Z7674,Z3324,Z3324⟩⟩,⟨⟨Z1042,(R Z5380 u84 84),Z1042,Z1042⟩,⟨(R u38 Z1965 38),(R (R Z6598 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2712 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3639,Z7825,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R Z5434 u22 22),Z1138,Z1138⟩,⟨Z2044,Z6658,Z2044,Z2044⟩,⟨(R Z2783 u102 102),(R Z7311 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3980 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,Z6010,Z1323,Z1323⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),Z6793,(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨Z2949,Z7423,Z2949,Z2949⟩⟩,⟨⟨Z402,(R (R Z4758 u14 14) u78 78),Z402,Z402⟩,⟨(R u93 Z1516 93),Z6226,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6975,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u45 Z3108 45),Z7552,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5126 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z6460,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z7163,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,(R (R Z7722 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1160 23),Z5646,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2061 38),Z6696,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2827,(R Z7337 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R Z4154 u14 14) u78 78),Z300,Z300⟩,⟨Z1347,Z6062,Z1347,Z1347⟩,⟨Z2242,Z6827,Z2242,Z2242⟩,⟨Z2978,Z7451,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),(R Z4798 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1563,(R Z6284 u16 16),Z1563,Z1563⟩,⟨(R Z2482 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3180 u64 64),Z7618,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,(R (R Z5172 u14 14) u78 78),Z934,Z934⟩,⟨Z1870,Z6514,Z1870,Z1870⟩,⟨Z2628,Z7192,Z2628,Z2628⟩,⟨Z3543,Z7764,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1221,Z5798,Z1221,Z1221⟩,⟨Z2094,Z6731,Z2094,Z2094⟩,⟨Z2853,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z357,(R (R Z4184 u14 14) u78 78),Z357,Z357⟩,⟨(R u27 (R Z1384 u11 11) 27),Z6114,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6875,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2998,Z7476,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z603 76),Z4899,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1657,Z6338,Z1657,Z1657⟩,⟨(R u113 Z2509 113),(R Z7054 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7653,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z999,(R (R Z5188 u14 14) u78 78),Z999,Z999⟩,⟨Z1890,(R (R Z6566 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2671,Z7246,Z2671,Z2671⟩,⟨Z3602,(R (R Z7796 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨Z2177,(R Z6773 u16 16),Z2177,Z2177⟩,⟨Z2879,(R Z7393 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z386,Z4582,Z386,Z386⟩,⟨(R u76 Z1458 76),Z6162,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2319 109),(R Z6926 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3076,Z7508,Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u38 Z1743 38),Z6390,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2525 49),Z7109,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z7679,Z3337,Z3337⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5399 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,(R Z6618 u31 31),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,(R (R Z7831 u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R (R Z7841 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1126,(R Z5405 u84 84),Z1126,Z1126⟩,⟨(R Z2020 u47 47),Z6630,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u38 Z2748 38),(R Z7297 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1312,Z5972,Z1312,Z1312⟩,⟨Z2199,Z6779,Z2199,Z2199⟩,⟨Z2889,Z7399,Z2889,Z2889⟩⟩,⟨⟨Z391,Z4688,Z391,Z391⟩,⟨(R u93 Z1497 93),Z6178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6940,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,(R Z7523 u31 31),Z3087,Z3087⟩⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R Z5099 u14 14) u22 22) u78 78),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1778 u102 102),Z6404,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2531 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3373,(R (R Z7687 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R Z5500 u22 22),Z1143,Z1143⟩,⟨(R u38 Z2050 38),(R (R Z6672 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2792,(R Z7317 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u38 Z251 38),Z4048,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1334,Z6020,Z1334,Z1334⟩,⟨(R u107 Z2230 107),Z6802,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,Z7430,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4764 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u29 29),(R Z6244 u16 16),(R (R (R Z1540 u14 14) u22 22) u29 29),(R (R (R Z1540 u14 14) u22 22) u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6981 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),Z7559,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z5153 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1849,Z6480,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z7173 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,Z7737,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u23 Z1173 23) u31 31),Z5757,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2066,(R (R Z6708 u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z330,(R (R Z4168 u14 14) u78 78),Z330,Z330⟩,⟨Z1352,Z6082,Z1352,Z1352⟩,⟨(R u43 Z2248 43),Z6849,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,Z7459,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z501 76),Z4861,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1636,Z6296,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z7027,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R (R Z7626 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5177 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1878,(R (R Z6532 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2648,(R (R Z7201 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3557,Z7776,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,Z5846,Z1247,Z1247⟩,⟨(R Z2099 u102 102),Z6744,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2863,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z366,(R Z4296 u84 84),Z366,Z366⟩,⟨(R u27 Z1417 27),Z6128,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2307 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3028 107),Z7483,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1674 u128 128),(R (R Z6348 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2514 113),(R Z7065 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1004,(R (R Z5324 u22 22) u84 84),Z1004,Z1004⟩,⟨(R u38 Z1949 38),Z6582,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2679 u84 84),Z7259,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3616,(R (R (R Z7814 u31 31) u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R Z7847 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1131,(R Z5409 u84 84),Z1131,Z1131⟩,⟨Z2026,Z6642,Z2026,Z2026⟩,⟨Z2764,(R Z7304 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5984,Z1316,Z1316⟩,⟨Z2203,Z6784,Z2203,Z2203⟩,⟨(R u49 Z2902 49),Z7406,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z395,Z4712,Z395,Z395⟩,⟨(R u93 Z1506 93),Z6198,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2328 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z7534,Z3098,Z3098⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z5118 u14 14) u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1782 u102 102),Z6432,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2551 113),(R Z7149 u31 31),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,Z7699,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,Z5616,Z1147,Z1147⟩,⟨Z2054,Z6680,Z2054,Z2054⟩,⟨(R u23 Z2807 23),(R Z7327 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z285,(R (R (R Z4132 u14 14) u22 22) u78 78),Z285,Z285⟩,⟨Z1338,Z6032,Z1338,Z1338⟩,⟨(R u107 Z2235 107),Z6818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,Z7435,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4786 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1549 93),(R Z6258 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6997,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7566 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z926,(R (R Z5158 u14 14) u78 78),Z926,Z926⟩,⟨Z1856,(R (R Z6490 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7178 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3512,(R (R (R Z7747 u31 31) u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1208 23),Z5769,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2081,(R Z6715 u16 16),Z2081,Z2081⟩,⟨Z2841,(R Z7351 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4172 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1356,Z6092,Z1356,Z1356⟩,⟨(R u107 Z2271 107),(R Z6858 u31 31),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2991,Z7468,Z2991,Z2991⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4872,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z6316,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3207 u128 128),Z7633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z992,(R (R Z5181 u14 14) u78 78),Z992,Z992⟩,⟨Z1882,Z6548,Z1882,Z1882⟩,⟨Z2654,Z7227,Z2654,Z2654⟩,⟨Z3572,Z7784,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R (R Z1252 u84 84) u87 87),Z5858,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7385 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z378 u16 16),(R Z4336 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1424,(R Z6138 u31 31),Z1424,Z1424⟩,⟨(R u45 Z2311 45),Z6889,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6362,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z7079,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7668,Z3321,Z3321⟩⟩,⟨⟨Z1008,(R Z5376 u84 84),Z1008,Z1008⟩,⟨(R u38 Z1959 38),Z6594,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u49 Z2688 49),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7851 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1135,(R Z5413 u84 84),Z1135,Z1135⟩,⟨Z2038,Z6653,Z2038,Z2038⟩,⟨Z2775,(R Z7308 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1320,Z6002,Z1320,Z1320⟩,⟨(R u43 Z2212 43),Z6789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z7417,Z2942,Z2942⟩⟩,⟨⟨Z399,(R (R (R Z4752 u14 14) u78 78) u84 84),Z399,Z399⟩,⟨(R u93 Z1513 93),Z6218,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2332 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3102,Z7547,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5123 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z7160,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3420,(R Z7707 u31 31),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1154 23),Z5643,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2058,Z6690,Z2058,Z2058⟩,⟨Z2818,(R Z7334 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4150 u14 14) u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1343,Z6048,Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z6823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2973,Z7444,Z2973,Z2973⟩⟩,⟨⟨(R Z483 u12 12),(R Z4795 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1556,(R Z6276 u16 16),Z1556,Z1556⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z7015 u31 31) u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3165,(R (R Z7604 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5162 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1866,Z6500,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,Z7755,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1218,Z5778,Z1218,Z1218⟩,⟨Z2085,Z6726,Z2085,Z2085⟩,⟨Z2847,(R Z7357 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z353,(R (R Z4180 u14 14) u78 78),Z353,Z353⟩,⟨(R u27 Z1362 27),(R Z6108 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6869,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2995,(R (R Z7473 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z597 76),Z4891,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1653,Z6330,Z1653,Z1653⟩,⟨(R u113 Z2506 113),Z7049,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,Z7646,Z3211,Z3211⟩⟩,⟨⟨Z996,(R (R Z5185 u14 14) u78 78),Z996,Z996⟩,⟨Z1887,Z6558,Z1887,Z1887⟩,⟨Z2665,(R (R Z7237 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3579,Z7792,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3861,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z5869,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2155,(R Z6768 u16 16),Z2155,Z2155⟩,⟨Z2873,(R Z7390 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z383,Z4573,Z383,Z383⟩,⟨(R u76 Z1451 76),Z6152,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2315 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),Z7503,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z5087 u14 14) u78 78) u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6382,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z7102,Z2522,Z2522⟩,⟨Z3325,Z7675,Z3325,Z3325⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5381 u84 84),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u38 Z1966 38),(R (R Z6600 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2713 113),Z7287,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3652,(R (R Z7826 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,(R Z5438 u22 22),Z1139,Z1139⟩,⟨Z2046,Z6660,Z2046,Z2046⟩,⟨(R Z2784 u102 102),(R Z7313 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,Z6012,Z1324,Z1324⟩,⟨(R u107 Z2226 107),Z6794,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,Z7424,Z2952,Z2952⟩⟩,⟨⟨Z403,(R (R Z4759 u14 14) u78 78),Z403,Z403⟩,⟨(R u93 Z1517 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),Z6976,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),Z7555,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z6466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z7167,Z2575,Z2575⟩,⟨Z3465,(R (R Z7726 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1161 23),Z5647,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2062 38),(R (R Z6698 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2830,(R Z7338 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z4156 u14 14) u78 78),(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1348,Z6064,Z1348,Z1348⟩,⟨(R u43 Z2243 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R (R Z7452 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z489 76),(R Z4810 u22 22),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1571 u78 78),(R Z6286 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2483,Z7022,Z2483,Z2483⟩,⟨(R Z3181 u64 64),Z7620,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,(R (R Z5173 u14 14) u78 78),Z936,Z936⟩,⟨Z1874,Z6518,Z1874,Z1874⟩,⟨Z2635,Z7193,Z2635,Z2635⟩,⟨Z3546,(R (R Z7765 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1227 u22 22),Z5807,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2095,(R Z6732 u16 16),Z2095,Z2095⟩,⟨Z2856,(R Z7365 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z359,(R (R Z4186 u14 14) u78 78),Z359,Z359⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u31 31),Z6116,(R (R u27 (R Z1385 u11 11) 27) u31 31),(R (R u27 (R Z1385 u11 11) 27) u31 31)⟩,⟨(R u45 Z2299 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z7478 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z605 76),Z4900,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z7056 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R (R Z3236 u31 31) u47 47) u64 64),Z7654,(R (R (R Z3236 u31 31) u47 47) u64 64),(R (R (R Z3236 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z1000,(R (R Z5189 u14 14) u78 78),Z1000,Z1000⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z6568 u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2675,(R (R Z7247 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3603,(R Z7797 u31 31),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3868,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1308,Z5960,Z1308,Z1308⟩,⟨Z2178,(R Z6774 u16 16),Z2178,Z2178⟩,⟨Z2882,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z387,Z4588,Z387,Z387⟩,⟨(R (R Z1461 u84 84) u91 91),(R (R Z6166 u64 64) u128 128),(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u109 Z2320 109),(R Z6927 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u38 Z1749 38),Z6392,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u49 Z2526 49),Z7111,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,(R (R Z7681 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z1122,(R Z5400 u84 84),Z1122,Z1122⟩,⟨Z2006,(R Z6620 u31 31),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3658,(R (R Z7832 u64 64) u128 128),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7842 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1127,(R Z5406 u84 84),Z1127,Z1127⟩,⟨(R Z2021 u47 47),Z6634,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u38 Z2751 38),(R Z7298 u16 16),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1313,Z5974,Z1313,Z1313⟩,⟨Z2200,Z6780,Z2200,Z2200⟩,⟨(R Z2890 u128 128),Z7401,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z392,Z4696,Z392,Z392⟩,⟨(R u93 Z1498 93),Z6184,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6941,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3092,Z7525,Z3092,Z3092⟩⟩,⟨⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R Z5100 u14 14) u22 22) u78 78),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨(R Z1779 u102 102),Z6412,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨Z1144,(R Z5503 u22 22),Z1144,Z1144⟩,⟨(R u38 Z2051 38),Z6674,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2795,(R Z7318 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u38 Z260 38),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1335,Z6022,Z1335,Z1335⟩,⟨(R u107 Z2232 107),Z6803,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,Z7431,Z2960,Z2960⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4765 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u29 29),(R Z6246 u16 16),(R (R (R Z1544 u14 14) u22 22) u29 29),(R (R (R Z1544 u14 14) u22 22) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7560 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z5154 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1850,Z6484,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7174 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,Z7739,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z5759,Z1201,Z1201⟩,⟨Z2068,(R (R Z6710 u64 64) u128 128),Z2068,Z2068⟩,⟨(R Z2838 u87 87),(R Z7343 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z333,(R (R Z4169 u14 14) u78 78),Z333,Z333⟩,⟨Z1353,Z6084,Z1353,Z1353⟩,⟨(R u43 Z2250 43),Z6850,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,(R (R Z7460 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z505,Z4863,Z505,Z505⟩,⟨(R (R Z1646 u16 16) u31 31),Z6304,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2491 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,(R (R Z7629 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5178 u14 14) u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1879,(R Z6538 u31 31),Z1879,Z1879⟩,⟨Z2650,Z7205,Z2650,Z2650⟩,⟨Z3559,Z7777,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1248 u84 84) u87 87),Z5852,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2100,(R (R Z6747 u64 64) u128 128),Z2100,Z2100⟩,⟨(R Z2864 u64 64),(R Z7378 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z369,(R Z4304 u84 84),Z369,Z369⟩,⟨(R u27 Z1418 27),Z6130,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2308 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3031 107),Z7484,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1675 u128 128),Z6352,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2515 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),(R Z7661 u31 31),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1005,(R Z5347 u84 84),Z1005,Z1005⟩,⟨(R u38 Z1950 38),Z6586,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2680 u84 84),Z7260,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3617,(R (R (R Z7816 u31 31) u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R (R Z7848 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1132,(R Z5410 u84 84),Z1132,Z1132⟩,⟨Z2028,Z6646,Z2028,Z2028⟩,⟨Z2769,(R Z7305 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,Z5986,Z1317,Z1317⟩,⟨Z2204,(R Z6785 u31 31),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7407,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z396,Z4720,Z396,Z396⟩,⟨(R u93 Z1507 93),(R Z6202 u31 31),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,⟨(R Z3099 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z823,(R (R Z5120 u14 14) u78 78),Z823,Z823⟩,⟨Z1784,Z6440,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,Z7700,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1149 23),Z5638,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2055,Z6682,Z2055,Z2055⟩,⟨Z2808,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4138 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1340,Z6034,Z1340,Z1340⟩,⟨(R u107 Z2236 107),Z6819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,Z7438,Z2968,Z2968⟩⟩,⟨⟨Z455,(R Z4789 u84 84),Z455,Z455⟩,⟨(R u93 Z1550 93),(R (R Z6264 u16 16) u31 31),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7000 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z927,(R (R Z5159 u14 14) u78 78),Z927,Z927⟩,⟨Z1858,(R (R Z6492 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z7179 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,Z7748,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1209 23),Z5772,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2082,Z6717,Z2082,Z2082⟩,⟨Z2843,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4174 u14 14) u78 78),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1357,Z6094,Z1357,Z1357⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2992,Z7469,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z592 76),Z4884,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6318 u31 31),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2500 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3208 u128 128),Z7634,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z993,(R (R Z5182 u14 14) u78 78),Z993,Z993⟩,⟨Z1884,Z6550,Z1884,Z1884⟩,⟨Z2659,Z7228,Z2659,Z2659⟩,⟨Z3574,(R (R Z7786 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z1254,Z5859,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z380,(R Z4360 u22 22),Z380,Z380⟩,⟨Z1426,(R Z6140 u31 31),Z1426,Z1426⟩,⟨(R (R u45 Z2312 45) u47 47),Z6895,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3047 u91 91),Z7489,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6366,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R (R Z7672 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1009,(R Z5377 u84 84),Z1009,Z1009⟩,⟨(R u38 Z1962 38),Z6596,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u49 Z2694 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3635,Z7820,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z7852 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1136,(R Z5415 u84 84),Z1136,Z1136⟩,⟨Z2041,Z6654,Z2041,Z2041⟩,⟨Z2778,(R Z7309 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3978 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1321,Z6006,Z1321,Z1321⟩,⟨(R u43 Z2213 43),Z6790,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨Z400,(R (R (R Z4753 u14 14) u22 22) u78 78),Z400,Z400⟩,⟨(R u93 Z1514 93),Z6220,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6966,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3103 u128 128),Z7548,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5124 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z6456,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7161,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,(R (R (R Z7711 u31 31) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1155 23),Z5644,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2059,Z6692,Z2059,Z2059⟩,⟨Z2819,(R (R Z7335 u16 16) u31 31),Z2819,Z2819⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4151 u14 14) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1344,Z6054,Z1344,Z1344⟩,⟨(R u107 Z2240 107),Z6824,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2975,Z7448,Z2975,Z2975⟩⟩,⟨⟨(R Z484 u14 14),(R Z4796 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1558,(R Z6278 u16 16),Z1558,Z1558⟩,⟨Z2476,Z7017,Z2476,Z2476⟩,⟨Z3176,(R (R (R Z7611 u31 31) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5163 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1867,(R Z6502 u31 31),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z7190,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3536,(R (R Z7758 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1219,Z5785,Z1219,Z1219⟩,⟨Z2092,Z6727,Z2092,Z2092⟩,⟨Z2850,(R Z7358 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z354,(R (R Z4182 u14 14) u78 78),Z354,Z354⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u31 31),Z6110,(R (R u27 (R Z1381 u11 11) 27) u31 31),(R (R u27 (R Z1381 u11 11) 27) u31 31)⟩,⟨(R u107 Z2276 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2996,Z7474,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z599 76),Z4894,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1654,Z6332,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7647,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z997,(R (R Z5186 u14 14) u78 78),Z997,Z997⟩,⟨Z1888,Z6560,Z1888,Z1888⟩,⟨Z2666,Z7238,Z2666,Z2666⟩,⟨Z3598,(R (R Z7793 u64 64) u128 128),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3862,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1299 93),Z5954,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z6769 u16 16),Z2175,Z2175⟩,⟨Z2876,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z384,Z4575,Z384,Z384⟩,⟨Z1452,Z6156,Z1452,Z1452⟩,⟨(R u109 Z2316 109),(R Z6918 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3074 u64 64),Z7506,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1731,Z6384,Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7104,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5383 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1967 38),(R Z6602 u31 31),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2714 113),Z7288,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3653,Z7827,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R Z5440 u22 22),Z1140,Z1140⟩,⟨Z2047,Z6664,Z2047,Z2047⟩,⟨(R Z2786 u102 102),(R Z7314 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1325,Z6014,Z1325,Z1325⟩,⟨(R u107 Z2227 107),Z6796,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2953,Z7425,Z2953,Z2953⟩⟩,⟨⟨Z404,(R (R Z4761 u14 14) u78 78),Z404,Z404⟩,⟨(R u93 Z1518 93),(R Z6236 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),Z6977,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),(R (R Z7556 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5150 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z6470,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z7168,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R (R Z7729 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1164 23),Z5648,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u38 Z2063 38),(R (R Z6700 u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2834,(R Z7339 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4162 u14 14) u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1349,Z6066,Z1349,Z1349⟩,⟨(R u43 Z2244 43),(R (R Z6838 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,Z7455,Z2984,Z2984⟩⟩,⟨⟨Z495,Z4833,Z495,Z495⟩,⟨(R u93 Z1602 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2484 u128 128),Z7023,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3182 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z5174 u14 14) u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1875,Z6526,Z1875,Z1875⟩,⟨Z2645,Z7196,Z2645,Z2645⟩,⟨Z3547,(R (R Z7768 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1241,Z5839,Z1241,Z1241⟩,⟨(R Z2096 u102 102),Z6733,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2859,(R Z7368 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z360,(R (R Z4188 u14 14) u78 78),Z360,Z360⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6878,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),Z7479,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z606 76),Z4901,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1663,Z6342,Z1663,Z1663⟩,⟨(R u113 Z2511 113),(R Z7057 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,Z7655,Z3255,Z3255⟩⟩,⟨⟨Z1001,(R (R Z5190 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z6570 u31 31),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u84 84),Z7248,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3613,(R Z7805 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3873,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1309,Z5962,Z1309,Z1309⟩,⟨Z2196,(R Z6775 u16 16),Z2196,Z2196⟩,⟨Z2885,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z388,Z4604,Z388,Z388⟩,⟨(R u93 Z1493 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),Z7512,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R Z5096 u14 14) u22 22) u78 78),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7112,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7682,Z3353,Z3353⟩⟩,⟨⟨Z1123,(R Z5401 u84 84),Z1123,Z1123⟩,⟨Z2015,(R Z6622 u31 31),Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z7293 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3671,Z7833,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34527 ok34527)
