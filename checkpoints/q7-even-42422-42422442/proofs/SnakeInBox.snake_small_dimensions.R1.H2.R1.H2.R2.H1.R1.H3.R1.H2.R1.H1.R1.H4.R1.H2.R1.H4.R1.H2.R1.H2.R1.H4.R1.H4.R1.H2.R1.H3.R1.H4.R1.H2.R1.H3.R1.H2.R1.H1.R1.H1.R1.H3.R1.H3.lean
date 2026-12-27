import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s13390 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1098971775351881770) (lf 90119) (lf 90119)) (lf 1423172670715232300) (lf 3547567) (lf 123151745237036)) (node (node (lf 55528894308389) (lf 1099008059235991612) (lf 55528894308389) (lf 55528894308389)) (lf 12249124504285802504266) (lf 3490135) (lf 78069352218632)) (node (lf 26941189349415) (lf 1843297) (lf 8264898033328603856920) (lf 828740400788733966)) (node (lf 29140480991253) (lf 131407344681134) (lf 819750793317302302) (lf 1044931877552914468))) (node (node (node (lf 3154370575) (lf 8781478938181588418608) (lf 3154370575) (lf 3154370575)) (lf 12819284142) (lf 3162407) (lf 1008901980485533742)) (node (lf 126456052383911) (lf 6510223437) (lf 3408241) (lf 801731996492808200)) (node (lf 105015240155307) (lf 1990891) (lf 864774695634239512) (lf 134148203511828)) (node (lf 34638441930791) (lf 13577380159482652917808) (lf 100060658843678) (lf 4563894308))) (node (node (node (lf 1243039680132481045) (lf 97861098766386) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 140750441922744) (lf 3359031) (lf 113257751363636)) (node (lf 57727112224777) (lf 16376332501) (lf 3219847) (lf 97860561813512)) (node (lf 131404458746023) (lf 7047274567) (lf 954846689523875864) (lf 1153019369732063252)) (node (lf 66524279136309) (lf 974903) (lf 954873077803057182) (lf 1071984262045827108))) (node (node (node (lf 14497022105) (lf 114354578554940) (lf 14497022105) (lf 14497022105)) (lf 57729796874309) (lf 3195205) (lf 123151745384506)) (node (lf 90068884532267569981440010) (lf 6510288969) (lf 83566373617688) (lf 1044949469739221000)) (node (lf 12886352040) (lf 128108541313192) (lf 1008889887468552216) (lf 828753594659684388)) (node (lf 106115288719513) (lf 1720445434587955310) (lf 8264961092519480180776) (lf 1153012772662378534)))) (node (node (node (node (lf 9518817198302440800262) (lf 936842186350690346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4362592303) (lf 3277077) (lf 927847081589604396)) (node (node (lf 10773348927599102173218) (lf 9445777905315035807806) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 131405666967695) (lf 3408225) (lf 114354578161672)) (node (lf 61026184060967) (lf 17181712592) (lf 864774695634173976) (lf 1071934784022216718)) (node (lf 33538930286613) (lf 7449976913) (lf 100059182432286) (lf 1153018270220419108))) (node (node (node (lf 122889) (lf 1044931877553012784) (lf 122889) (lf 122889)) (lf 4362592317) (lf 3309863) (lf 100063611633716)) (node (lf 31338833174565) (lf 794705) (lf 3506545) (lf 1062940778772611080)) (node (lf 97318524477583) (lf 7047258181) (lf 1008889885857579032) (lf 801734195516096532)) (node (lf 93696104730989123407757334) (lf 16443662515) (lf 105557411708958) (lf 130849266171940))) (node (node (node (lf 12282175639) (lf 9002866889763781591090) (lf 12282175639) (lf 12282175639)) (lf 581699) (lf 3522871) (lf 7379562420672666271798)) (node (lf 128104984289447) (lf 581655) (lf 3408255) (lf 936849882931986440)) (node (lf 8781505959233624260750) (lf 16577798375) (lf 7600923333064909127704) (lf 1098979471933243412)) (node (lf 66524279136297) (lf 70926621024313) (lf 123151745384478) (lf 765703200144965670))) (node (node (node (lf 4362330137) (lf 134148203774012) (lf 4362330137) (lf 4362330137)) (lf 99135754527527676485877828) (lf 3457353) (lf 7822320312737077985344)) (node (lf 15704899755) (lf 15101272277) (lf 900803493189894168) (lf 1071984262045827080)) (node (lf 92487031319405306755432466) (lf 16040960235) (lf 92367030124574) (lf 1071947978161569828)) (node (lf 34638710399027) (lf 2105473) (lf 7600923341861002149928) (lf 8560081977201117233194)))) (node (node (node (node (lf 2751668233) (lf 9002947950159027896362) (lf 2751668233) (lf 2751668233)) (lf 4228341807) (lf 3359007) (lf 109956263641132)) (node (lf 88859811120685952419553314) (lf 130855776862350) (lf 3514795) (lf 96760244764680)) (node (lf 61026049810471) (lf 876647) (lf 83570937135128) (lf 93461307228180)) (node (lf 64325255864341) (lf 7449944113) (lf 5100699678) (lf 1098976173398310948))) (node (node (node (lf 401417) (lf 1153018270220517424) (lf 401417) (lf 401417)) (lf 8657575997) (lf 3244331) (lf 105558217064500)) (node (lf 31338833174537) (lf 15034097864) (lf 3375481) (lf 93462515236872)) (node (lf 131403519221903) (lf 7852564549) (lf 7379517368183718068248) (lf 1071950177184858132)) (node (lf 135802102669479) (lf 64329148440629) (lf 123151745237022) (lf 1098982770468175908))) (node (node (node (lf 31337759285257) (lf 1062950674377441336) (lf 31337759285257) (lf 31337759285257)) (lf 11953940565910847266882) (lf 3178813) (lf 1008906378532192310)) (node (lf 127555161366694) (lf 1777815) (lf 3539327) (lf 114354578489352)) (node (lf 4362477613) (lf 8121032807) (lf 900803493458673688) (lf 127550328635412)) (node (lf 66524279119913) (lf 113643491687329514818043960) (lf 123153356161054) (lf 7010591501604692099110))) (node (node (node (lf 532505) (lf 1071971067906097212) (lf 532505) (lf 532505)) (lf 127557309112518) (lf 3359055) (lf 7822347334334842257472)) (node (lf 33538124898341) (lf 15101272217) (lf 1008889885857398808) (lf 78069352398862)) (node (lf 1982643) (lf 7315497005) (lf 3892674590) (lf 93462515236900)) (node (lf 67624193450027) (lf 1056865) (lf 8265096200508301541416) (lf 828755793951522858)))) (node (node (node (node (lf 2885804043) (lf 8781713122063677227050) (lf 2885804043) (lf 2885804043)) (lf 96111964126363120197550110) (lf 3227941) (lf 1008922871206674476)) (node (lf 100617059377319) (lf 663631) (lf 3342691) (lf 127550328438792)) (node (lf 61027123585063) (lf 1925349) (lf 8264925054926368129048) (lf 4026826772)) (node (lf 64324987297813) (lf 8657936433) (lf 8053489694) (lf 1044936275599491108))) (node (node (node (lf 46732801122323) (lf 9445777897618454413360) (lf 46732801122323) (lf 46732801122323)) (lf 141300197744817) (lf 3195187) (lf 105561169854516)) (node (lf 26940786647049) (lf 102762974726248130400632900) (lf 3473785) (lf 1153014971685486600)) (node (lf 105015105904783) (lf 16443580645) (lf 819738703118647320) (lf 855781789896425492)) (node (lf 9076653869361651826838) (lf 134706416615636) (lf 954868679756480542) (lf 1071971067906097188))) (node (node (node (lf 14496768150) (lf 1044939574134423612) (lf 14496768150) (lf 14496768150)) (lf 1646665) (lf 3350935) (lf 927847081589604410)) (node (lf 32438747504683) (lf 1777753) (lf 1008889885857701912) (lf 134148203708424)) (node (lf 532529) (lf 7047028777) (lf 83570937397272) (lf 140746078781460)) (node (lf 94298575369917379513745432) (lf 17248985325) (lf 783718697629237288) (lf 1044926379994873894))) (node (node (node (lf 319523) (lf 1071984262045827132) (lf 319523) (lf 319523)) (lf 7181279307) (lf 3473749) (lf 1008916274136842312)) (node (lf 59926672416805) (lf 1558312547454173258) (lf 7084306412609045069848) (lf 765690006005432334)) (node (lf 64325255864371) (lf 909359) (lf 113254932512798) (lf 1062942977795899428)) (node (lf 35738222026797) (lf 17248813248) (lf 123151745187884) (lf 936842186350624810))))) (node (node (node (node (node (lf 155655) (lf 1153014971685634090) (lf 155655) (lf 155655)) (lf 1564735) (lf 3178761) (lf 8053538860)) (node (node (lf 10773132750418941878306) (lf 1153051255569743932) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12249124504285802504260) (lf 3391835) (lf 936826793187459080)) (node (lf 34637904994347) (lf 12987084341976316444752) (lf 756688308335345688) (lf 78069889466382)) (node (lf 64324987412517) (lf 131407076245678) (lf 95661404307486) (lf 1062946276330831908))) (node (node (node (lf 5301854223) (lf 855780690384879664) (lf 5301854223) (lf 5301854223)) (lf 1581121) (lf 3211559) (lf 1008901980485681198)) (node (lf 126456052433063) (lf 663629) (lf 3441009) (lf 91263491948552)) (node (lf 97318524510351) (lf 133056612319460) (lf 900803493190074392) (lf 140746078584852)) (node (lf 34638307680295) (lf 13577380158383141290032) (lf 954863182198259742) (lf 114354578489380))) (node (node (node (lf 1237015) (lf 936846584397135922) (lf 1237015) (lf 1237015)) (lf 140750441922736) (lf 3408183) (lf 123153356161076)) (node (lf 57727649128457) (lf 1999061) (lf 3416479) (lf 936846584397053960)) (node (lf 131403384938639) (lf 7047274535) (lf 1008889885857628184) (lf 101159096746004)) (node (lf 35737953558553) (lf 16577880247) (lf 1008916274136809502) (lf 1071986461069115428))) (node (node (node (lf 4228112399) (lf 127550328700988) (lf 4228112399) (lf 4228112399)) (lf 44535120437257) (lf 3293509) (lf 8053686330)) (node (lf 1425579) (lf 8120967257) (lf 819738698689265688) (lf 1062963868517138440)) (node (lf 32439284441139) (lf 128108407095464) (lf 92361929850910) (lf 91263491948580)) (node (lf 101717107875993) (lf 1720445434587955262) (lf 864783491727310888) (lf 8781695105466144456742)))) (node (node (node (node (lf 2617319431) (lf 8560226092389193351210) (lf 2617319431) (lf 2617319431)) (lf 4362592287) (lf 3293461) (lf 954868679756480556)) (node (node (lf 10773348927599370608674) (lf 1153049056546455620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 130855844044998) (lf 3440993) (lf 129749619998728)) (node (lf 61026184060943) (lf 843877) (lf 900803493190008856) (lf 1152999578522845198)) (node (lf 64325524332597) (lf 7449976881) (lf 3892740126) (lf 97860561813540))) (node (node (node (lf 3288457225) (lf 1062946276330930224) (lf 3288457225) (lf 3288457225)) (lf 35738356228145) (lf 3326247) (lf 105557411708980)) (node (lf 22542605918217) (lf 123709085573321) (lf 3195253) (lf 1071947978161569800)) (node (lf 131403519221927) (lf 7047258149) (lf 83570937200664) (lf 828755793682972692)) (node (lf 105015777091763) (lf 2007157) (lf 109955995090974) (lf 134148203708452))) (node (node (node (lf 1253401) (lf 9445777898717966041138) (lf 1253401) (lf 1253401)) (lf 46734412161093) (lf 3211577) (lf 7600923349557583544374)) (node (lf 128105521160359) (lf 12618104419557378146326) (lf 3441023) (lf 1044936275599491080)) (node (lf 1450033) (lf 15638257831) (lf 7822284261949826400280) (lf 104457765879828)) (node (lf 66524279136281) (lf 113643749955258445950943320) (lf 8053686302) (lf 792724797909237798))) (node (node (node (lf 6509813785) (lf 140746078847036) (lf 6509813785) (lf 6509813785)) (lf 99135754527527676485861384) (lf 3391821) (lf 8265042170506912530496)) (node (lf 26941055131685) (lf 14564368585) (lf 83567984230424) (lf 1153049056546455560)) (node (lf 1491123) (lf 15906726059) (lf 95660598984734) (lf 792726996127137828)) (node (lf 34638710399019) (lf 1056889) (lf 8265006128515753967656) (lf 8707655929791062081578)))) (node (node (node (node (lf 4899151881) (lf 9445669807928862441514) (lf 4899151881) (lf 4899151881)) (lf 4228341791) (lf 3490079) (lf 1008916274136809516)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3195235) (lf 101158828146696)) (node (lf 34637770743823) (lf 942187) (lf 7379481339386699038744) (lf 96760244764692)) (node (lf 33538661720085) (lf 8657952849) (lf 113254932578334) (lf 1153019369732063268))) (node (node (node (lf 663561) (lf 8560145030894435418160) (lf 663561) (lf 663561)) (lf 96718788228421268288241712) (lf 3260715) (lf 927847081589604404)) (node (lf 57728185999399) (lf 696403) (lf 3408249) (lf 936842186350477320)) (node (lf 105015105904807) (lf 7852564517) (lf 819738700165857304) (lf 801737494051029012)) (node (lf 105015642841255) (lf 66528305913909) (lf 900825483422728222) (lf 114354578554916))) (node (node (node (lf 3825410057) (lf 1098979471933276216) (lf 3825410057) (lf 3825410057)) (lf 1630279) (lf 3244349) (lf 1008906380142968886)) (node (lf 127555698237606) (lf 1630359) (lf 900803493189935128) (lf 127550328635400)) (node (lf 401453) (lf 8121032805) (lf 900803496411463704) (lf 129749620326420)) (node (lf 66524279119897) (lf 113643749955258445145505848) (lf 92362869407784) (lf 8560118003799113007142))) (node (node (node (lf 794649) (lf 1098992666072973372) (lf 794649) (lf 794649)) (lf 127557845983430) (lf 3457359) (lf 8265096213702441074752)) (node (lf 59926403964965) (lf 14564270233) (lf 83570937020440) (lf 936826793187639310)) (node (lf 16241836211) (lf 15906717924) (lf 105557411594270) (lf 855777391849848868)) (node (lf 11585104751533025091634) (lf 1056833) (lf 1008898683561574440) (lf 8707691958588081111082)))) (node (node (node (node (lf 5033517067) (lf 9445795908718429044778) (lf 5033517067) (lf 5033517067)) (lf 106115691372719) (lf 3260709) (lf 123153356161068)) (node (lf 100067236446375) (lf 5436448841) (lf 3342697) (lf 129749620129800)) (node (lf 61026049777679) (lf 1990885) (lf 783709906099617816) (lf 104457765683220)) (node (lf 93091568007182266614972436) (lf 7315529777) (lf 100059450884126) (lf 1062950674377408548))) (node (node (node (lf 46732801155093) (lf 9003074054247129382960) (lf 46732801155093) (lf 46732801155093)) (lf 141300197695665) (lf 3227955) (lf 109959216431156)) (node (lf 57727649128485) (lf 102762974726248130400632852) (lf 3506553) (lf 96761050169352)) (node (lf 131404458746027) (lf 16443613413) (lf 864774695634288664) (lf 97861098684436)) (node (lf 1515577) (lf 8121147507) (lf 1008911876090232862) (lf 1098992666072973348))) (node (node (node (lf 118759605084310) (lf 1062953972912341052) (lf 118759605084310) (lf 118759605084310)) (lf 57729259987013) (lf 3375425) (lf 954868679756480570)) (node (lf 90067113590792198824411146) (lf 6510288981) (lf 756688302966554648) (lf 140746078781448)) (node (lf 106114751783081) (lf 108807751456828358694338600) (lf 8265069170114444247064) (lf 1098982770468175892)) (node (lf 94300641436780481776877608) (lf 2097396) (lf 900812289283096616) (lf 1062940778772791334))) (node (node (node (lf 352291) (lf 1099005860212703292) (lf 352291) (lf 352291)) (lf 5167996939) (lf 3539285) (lf 1008919572671742028)) (node (lf 59927477755949) (lf 6510321749) (lf 7379454317788934766616) (lf 8707628892800135020558)) (node (lf 33538661834789) (lf 131407411798191) (lf 116553870049310) (lf 1153014971685486628)) (node (lf 33539064504365) (lf 3293443) (lf 100059450884140) (lf 1044928579018129450))))) (node (node (node (node (node (lf 548875) (lf 8560145027595900534826) (lf 548875) (lf 548875)) (lf 4362592315) (lf 3293449) (lf 900825483422728236)) (node (node (lf 88255274414894044227608610) (lf 1099009158747635772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 12322920481182758551622) (lf 3318163) (lf 93461307097096)) (node (lf 26941189349391) (lf 15101264080) (lf 783709901133545496) (lf 1044913185855340558)) (node (lf 64324987412501) (lf 7449976937) (lf 864786790262095902) (lf 1071953475719790628))) (node (node (node (lf 1425551) (lf 96761587138608) (lf 1425551) (lf 1425551)) (lf 35738356260921) (lf 3227943) (lf 1008901982096457774)) (node (lf 1384489) (lf 6510223433) (lf 3457393) (lf 936839987327189000)) (node (lf 131403519221931) (lf 1876069) (lf 83567984410648) (lf 91263491948564)) (node (lf 93696104730989123407855638) (lf 1990771) (lf 1008906378532012062) (lf 127550328635428))) (node (node (node (lf 3691192343) (lf 1098976173398392882) (lf 3691192343) (lf 3691192343)) (lf 140750441873584) (lf 3424567) (lf 864791188308705334)) (node (lf 57728185999369) (lf 974937) (lf 3359103) (lf 1044932977064558600)) (node (lf 131404458745999) (lf 7449927719) (lf 7379562404179991855128) (lf 936849882931986452)) (node (lf 66524816023607) (lf 135805928259766) (lf 109959216431134) (lf 1099008059235991588))) (node (node (node (lf 1288063580368977934) (lf 129749620391996) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 57729259970569) (lf 3342661) (lf 1008922871206674490)) (node (lf 15704899755) (lf 8120901705) (lf 83566776270872) (lf 1071971067906097160)) (node (lf 92484965266054652776169490) (lf 7315742763) (lf 900812289282998302) (lf 1044926379994693668)) (node (lf 106115288604825) (lf 1720445434587889726) (lf 1008898681950650408) (lf 792726996932493354)))) (node (node (node (node (lf 2617368583) (lf 8707800044979138199594) (lf 2617368583) (lf 2617368583)) (lf 34638576148511) (lf 3375385) (lf 1008911876090232876)) (node (node (lf 1368103) (lf 9445804950002544263272) (lf 1368103) (lf 1368103)) (lf 114363102445710) (lf 3473761) (lf 91262015537160)) (node (lf 34637770743847) (lf 876645) (lf 83567984345112) (lf 8707800029585975410702)) (node (lf 31339638464533) (lf 8657952873) (lf 105557411659806) (lf 855781789896425508))) (node (node (node (lf 401423) (lf 1071953475719888944) (lf 401423) (lf 401423)) (lf 4362592313) (lf 3162411) (lf 123151745237044)) (node (lf 57727112241189) (lf 14027440328) (lf 3309941) (lf 792726996127137800)) (node (lf 105015240155279) (lf 7315693637) (lf 819738698957897752) (lf 93462515236884)) (node (lf 101717107957927) (lf 66528306159701) (lf 5100748830) (lf 140746078781476))) (node (node (node (lf 1677893641) (lf 101159633649720) (lf 1677893641) (lf 1677893641)) (lf 55531042086981) (lf 3277113) (lf 8265006136212335362102)) (node (lf 128105521225897) (lf 1777863) (lf 3473791) (lf 1062950674377408520)) (node (lf 401455) (lf 16040911015) (lf 8265006119719660945432) (lf 4563894292)) (node (lf 35737953542169) (lf 113643749955258445950943288) (lf 1008922871206674462) (lf 8560090982201348735014))) (node (node (node (lf 532511) (lf 1044949469739221052) (lf 532511) (lf 532511)) (lf 128107132035271) (lf 3457357) (lf 954868679756578880)) (node (lf 33538393350187) (lf 14564368537) (lf 927825091356770328) (lf 78069352267790)) (node (lf 16241836211) (lf 16040943787) (lf 3490021406) (lf 801734195516096548)) (node (lf 33539064487979) (lf 8658034785) (lf 864783495485456424) (lf 9445525692740786323498)))) (node (node (node (node (lf 4899282953) (lf 8707908131370195288106) (lf 4899282953) (lf 4899282953)) (lf 4228309023) (lf 3178789) (lf 109959216431148)) (node (lf 88859811120682653817520134) (lf 5436465229) (lf 3228003) (lf 4026826760)) (node (lf 61027123585067) (lf 106994141370981130044981282) (lf 783709903146827800) (lf 97859890610196)) (node (lf 64325524299813) (lf 7315726417) (lf 116553870114846) (lf 101159096746020))) (node (node (node (lf 663601) (lf 8707718983484380266544) (lf 663601) (lf 663601)) (lf 106115691389105) (lf 3457327) (lf 954868679756480564)) (node (lf 57727112241161) (lf 1744981) (lf 3424633) (lf 1044928579017981960)) (node (lf 96218744414351) (lf 6778560549) (lf 7822239225953552613400) (lf 96761050169364)) (node (lf 7010591510958326464662) (lf 13724918087124272316468) (lf 105558217064478) (lf 1044949469739221028))) (node (node (node (lf 84628054252196339615170568) (lf 1153022668267028536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 5302198343) (lf 3211583) (lf 900825483422728250)) (node (lf 1044936280432255142) (lf 2023575) (lf 900803493190197272) (lf 129749620326408)) (node (lf 4362477609) (lf 8121032777) (lf 954846689524023320) (lf 130849266171924)) (node (lf 66524816023577) (lf 113643749955257345633878072) (lf 864783491727196200) (lf 8707691956389057855526))) (node (node (node (lf 794689) (lf 1153035862406725692) (lf 794689) (lf 794689)) (lf 127557846040777) (lf 3375445) (lf 1008911877701107776)) (node (lf 59927477723179) (lf 1007709) (lf 756688303235072024) (lf 1062927584633061390)) (node (lf 31339638579237) (lf 1957999) (lf 109955994976286) (lf 936842186350477348)) (node (lf 11585104751533025091626) (lf 8658034785) (lf 1008901980485435436) (lf 855777391849996330)))) (node (node (node (node (lf 1171471) (lf 801737494722134064) (lf 1171471) (lf 1171471)) (lf 12886466742) (lf 3309861) (lf 819750793585803310)) (node (lf 1035927981531660455) (lf 5436448841) (lf 3285391) (lf 130849265975304)) (node (lf 91277957943850287122137102) (lf 1925351) (lf 819738698689445912) (lf 114354578292756)) (node (lf 1499191) (lf 8657903697) (lf 864791188308672542) (lf 1098979471933243428))) (node (node (node (lf 1243022086067363858) (lf 7674674294856513683506) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 106115624272048) (lf 3277107) (lf 113254932774964)) (node (lf 31338833158153) (lf 102762974708232082422267924) (lf 3539321) (lf 936845484885409800)) (node (lf 131403384971407) (lf 1892455) (lf 900803493190123544) (lf 936846584397053972)) (node (lf 35737953558581) (lf 991351) (lf 105561169854494) (lf 1153035862406725668))) (node (node (node (lf 118759605084310) (lf 1098982770468175932) (lf 118759605084310) (lf 118759605084310)) (lf 40136939708425) (lf 3522881) (lf 1008911876090232890)) (node (lf 90068884532267570048622626) (lf 5973385289) (lf 83565836746776) (lf 936853181466918920)) (node (lf 11879694504) (lf 128108541542600) (lf 8265096191712208519192) (lf 1153049056546455572)) (node (lf 94300641436780481776779288) (lf 2097388) (lf 1008898681950601256) (lf 1071947978161750054))) (node (node (node (lf 417827) (lf 1153049056546455612) (lf 417827) (lf 417827)) (lf 59928551710789) (lf 3359063) (lf 1008922871206674508)) (node (lf 59927477723173) (lf 6510321741) (lf 756688305382555672) (lf 6789194530728616263694)) (node (lf 33538661834773) (lf 131407344877774) (lf 123151745122334) (lf 96761050169380)) (node (lf 11658630518499585720364) (lf 3318163) (lf 1008906378532012076) (lf 1062942977796046890))))) (node (node (node (node (node (lf 548883) (lf 8707718980185845383210) (lf 548883) (lf 548883)) (lf 4362592311) (lf 3326217) (lf 105558217064492)) (node (node (lf 10773348923201055662114) (lf 1153052355081388092) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12322920481182758551566) (lf 3375457) (lf 4026695688)) (node (lf 61026184060971) (lf 17181712600) (lf 83566776385560) (lf 1062927584633257998)) (node (lf 33538930286629) (lf 8657952877) (lf 1008901980485435422) (lf 1098975073886666788))) (node (node (node (lf 1687695) (lf 936845484885508144) (lf 1687695) (lf 1687695)) (lf 35738356260913) (lf 3260711) (lf 864791188308672564)) (node (lf 26940786663461) (lf 663625) (lf 3482023) (lf 1044926379994693640)) (node (lf 105015240155303) (lf 7852597349) (lf 954846689523826712) (lf 792726996127137812)) (node (lf 93696104703966975552176150) (lf 7852679219) (lf 100063611633694) (lf 129749620326436))) (node (node (node (lf 3691241495) (lf 1153019369732145202) (lf 3691241495) (lf 3691241495)) (lf 565315) (lf 3506487) (lf 1008906378532044854)) (node (lf 101716705222823) (lf 974919) (lf 3383707) (lf 101159096745992)) (node (lf 8781442908838841073806) (lf 16040927463) (lf 864774696439644184) (lf 1062950674377408532)) (node (lf 31339772715033) (lf 66528306077753) (lf 116553870311454) (lf 1153051255569743908))) (node (node (node (lf 253977) (lf 130849266237500) (lf 253977) (lf 253977)) (lf 57729796874249) (lf 3424585) (lf 123153356161082)) (node (lf 1917099) (lf 8120901657) (lf 864774695634059288) (lf 1098992666072973320)) (node (lf 92487031319406406334308386) (lf 7449960491) (lf 1008898681950502942) (lf 1062940778772611108)) (node (lf 105565532897448) (lf 1720445434319454270) (lf 7379562412976084877352) (lf 7010555475006696325162)))) (node (node (node (node (lf 4765048839) (lf 8781587021274110623786) (lf 4765048839) (lf 4765048839)) (lf 4228341815) (lf 3522841) (lf 105561169854508)) (node (lf 88858040197222780681601030) (lf 130855844044942) (lf 3490145) (lf 93461307228168)) (node (lf 25841409253391) (lf 942181) (lf 1008889885857513496) (lf 9445777878926756741134)) (node (lf 64325255864357) (lf 7449944145) (lf 109955995041822) (lf 936846584397053988))) (node (node (node (lf 663567) (lf 1098975073886765104) (lf 663567) (lf 663567)) (lf 4362575929) (lf 3195179) (lf 900825483422728244)) (node (lf 26940786663433) (lf 15034097870) (lf 3252619) (lf 828755793682972680)) (node (lf 131404458762415) (lf 7315693605) (lf 7084369463003828371480) (lf 936842186350477332)) (node (lf 101717107859607) (lf 66528306159669) (lf 116553870163998) (lf 1062953972912341028))) (node (node (node (lf 3825410069) (lf 1044936275599523896) (lf 3825410069) (lf 3825410069)) (lf 11953940561512800755778) (lf 3391803) (lf 864791192066850870)) (node (lf 101166882300070) (lf 2023641) (lf 3506559) (lf 4563894280)) (node (lf 3288703017) (lf 1908841) (lf 864774699392434200) (lf 114354578489364)) (node (lf 66524816023605) (lf 113643749955258445950812216) (lf 116556286296094) (lf 828753594928267302))) (node (node (node (lf 794655) (lf 1062963868517138492) (lf 794655) (lf 794655)) (lf 128107668971721) (lf 3490125) (lf 1008911876090331200)) (node (lf 59926672416811) (lf 15101272265) (lf 954846689523646488) (lf 765690004797423630)) (node (lf 16241836211) (lf 1941613) (lf 100059182366750) (lf 828755793682972708)) (node (lf 34638576115755) (lf 8658034753) (lf 900812292504485928) (lf 7674647268860702900266)))) (node (node (node (node (lf 9740205152083657170950) (lf 9445777894319919530026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4228243487) (lf 3195173) (lf 123151745384492)) (node (lf 88859811120685952352403462) (lf 5436465229) (lf 3309923) (lf 114354578292744)) (node (lf 61026049810447) (lf 1892581) (lf 7822203197156533583896) (lf 101158828146708)) (node (lf 64325524299797) (lf 7315726385) (lf 123151745187870) (lf 936849882931986468))) (node (node (node (lf 3422724115) (lf 8707908134668730171440) (lf 3422724115) (lf 3422724115)) (lf 141300197744825) (lf 3162419) (lf 1008911876090232884)) (node (lf 31339370061861) (lf 64327135043605) (lf 3449251) (lf 1062942977795899400)) (node (lf 131403384971431) (lf 15906709733) (lf 8264961083723387158552) (lf 97860561813524)) (node (lf 9076653869361651925158) (lf 13724904574675183108148) (lf 927847081589604382) (lf 1062963868517138468))) (node (node (node (lf 12349284502) (lf 104458168549436) (lf 12349284502) (lf 12349284502)) (lf 13893181639) (lf 3244351) (lf 105558217064506)) (node (lf 127555698294953) (lf 135254427353238) (lf 1008889885857439768) (lf 130849266171912)) (node (lf 401449) (lf 8121032745) (lf 1008889885857775640) (lf 134148203708436)) (node (lf 66524279021593) (lf 1007675) (lf 1008898681950535720) (lf 91264028999718))) (node (node (node (lf 303139) (lf 1062977062656868412) (lf 303139) (lf 303139)) (lf 5302231115) (lf 3391829) (lf 927851479636213832)) (node (lf 33538393350181) (lf 1007691) (lf 756688303771942936) (lf 747675607495917582)) (node (lf 31339638579221) (lf 909391) (lf 5100634142) (lf 1044928579017981988)) (node (lf 35738222026805) (lf 17248821441) (lf 105557411659820) (lf 93463052255274)))) (node (node (node (node (lf 2080497671) (lf 7674674293757002055728) (lf 2080497671) (lf 2080497671)) (lf 12886466734) (lf 3326245) (lf 864786790262194222)) (node (lf 126455515512999) (lf 6510223437) (lf 3375473) (lf 140746078584840)) (node (lf 97318524510375) (lf 1990887) (lf 83566776451096) (lf 130849265975316)) (node (lf 34638441930803) (lf 13577380159482921353264) (lf 900819985864507422) (lf 104457765879844))) (node (node (node (lf 1243039680132456466) (lf 855781789896507442) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 1153027620231119024) (lf 3391797) (lf 123151745384500)) (node (lf 57728185999397) (lf 1769685) (lf 3187075) (lf 1062946276330831880)) (node (lf 105015105872015) (lf 7449944167) (lf 83567984459800) (lf 1098976173398310932)) (node (lf 31339772813337) (lf 8121147447) (lf 109956263641118) (lf 1062977062656868388))) (node (node (node (lf 118759605084310) (lf 1153025966801928252) (lf 118759605084310) (lf 118759605084310)) (lf 57729259986953) (lf 3547567) (lf 109959216431162)) (node (lf 90068884478223274941366282) (lf 8120901717) (lf 783709901133430808) (lf 114354578554888)) (node (lf 12886352046) (lf 128108541542568) (lf 954846691940007960) (lf 765703198936973348)) (node (lf 106115288719529) (lf 1999084) (lf 92367030222888) (lf 1098969576328626214))) (node (node (node (lf 29140078370853) (lf 1071986461069115452) (lf 29140078370853) (lf 29140078370853)) (lf 59929625468997) (lf 3424599) (lf 114354779979784)) (node (lf 1433647) (lf 6241820749) (lf 7822176175558769311768) (lf 792711603769704462)) (node (lf 64325524299827) (lf 131407344877742) (lf 8053424158) (lf 855780690384781348)) (node (lf 11658630518499585720364) (lf 3350935) (lf 105557411708972) (lf 1071950177185005610))))))
set_option maxRecDepth 524288 in
private def p13390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a5c02586bd016e00140ce88cd020622b400d85d90146035a081c04b11921af200dc04b115a046420a84bf085a040c35981150d06050c00d4115809600b435e410380960452002c04b000a040c3598115826e102c4484103800a012c35e88ad0d2e03ac08c8415097e10b400d81430801006e35e869701d6006a002c04b0d7a22b434b80e90d6603ac08c8415097e10b4002801b8dca04543684005821a1b2434b804b0d7a02dc07486b3020608ac07588ad0232105c260844b03b610742428463082a12fc21680770cfe0dd41a681c70dc60cbc1cb836511520e6437080df03e2001400d83bd06fe0f8418c84c906ba130c12c84830dbe0be413f824e838f0d3445340e980960e04074836b1121028e1a580a282330434364869700961af405b808281cb0dac072404b91a2012c368409d825e22dc34b807701fe04b406f80190d05012e086804b115a020c20c84af08a61b2411782008097012c08686c90d2e02a405f86a5013a1b82089c2230431036e07f811f11aa1aca069c31b06bd012e36e804b0da222b405288cb010610642578453021a1b2411280db01a60464371811307fa1aca08cc8ad014a232c0418419095e114c08c86b303d607f208cc10d01b6034c37088a306da2272089c36b1145036e05280c90d4a1b4408c810d0d920684456869700ee232c0418415097e108445780910d660d1420788988097012c36e810d0d921a5c03b81c9015202fc2e986a50dc21acc04f8683022600643688225119607ac28380db038e10bc26084550431072602588ad021a224c27b404b915a1b7436888cb0096072435988e50ba7043436488e10d2d0726465810d0d92089434b807703d6174c05480bf0d4a1b8404f86830226006406d842f098211540e4819d043107262e985fb0392180a025c8e30da2232c08686c90dba089402588ad014a056c0418415082e12fc2608421085a112c0ec88d9033a068435986a5022a1b941a680a291c71b44465810d0d921b7411288ad0bfe07ac35988e3014a23960418415097e108446c48e3821a1b2411288cb0bfe07ac35986970baa238605488dd0d49232e465869691bf0cdc1a580c906bd237608f80e291b3043436488d901c522b608688ad0d9102760d9834b0192049c04e48bd86ce22f246dc6e50d060c7e1b381170032037a04fc1290696032404f40838d2e01dc0414085801a043c03b88dd01260c2c1888085063e236a46ec0770842108c25f84c1082a10bc042830d11b7006408780de83fb0434364822f0d2e061c0fe48bd82220d1445e48d98d2e047c09086a50dba02a420748d786d60dca457c421085a22ba46ac69701e201dc08a80db0dca0064098868291a70c4404b421980c6086218fc8a1082906b624284628357126420a413d86360c841b9410d821a226c373410d821a1a5c0ca86d0821b05ac0d686a503561b740ce88d1027a1a5c03b817111361b9c199808b06421a5c03b8415097e108418f86e1068602b404880ff021a03a4359431f863e0c6c066835e91a31a5c46186b3119f03c436848c38da21a5c07e88c2919703c407e86b31187102c37148b3801a025a457c10d03d6037406d83110002025a44ac247056e094209ec6bd0d2e04f405386a5014a06b405d86e10696028209ec13d035a2254457831f014522be0d6816c912b225409e81ad063e05b244ac6bd027a06b446680a1019622cc35986d10d2e03ac0d688cb082a12fc21688af00321a0c44a813f0dca1b7408ac367022922ce37086bd116604f2457c69701ee01dc06f88c306ce07ac45786e4919b03fc05180ff063a0d3407486e5020e1aca09ec6bd0d4a04f407f81010212226209ec6bd027a12fc20a86d111971a5c07b88c18d2e01dc33b8082827b1a9435e816b085a108434b8077033a2304047833d06220d14000800d0dca1a0c46480df0d660db409e837e91931a5c463c0f70da1231620c84af08a607f2461c07701d6036a460c69700ee06740d686a5014e024245fc0a506bd22f603d8421085a024c45dc00101bd22e637281450d0522de1b386e4916704dc45948b5868e0dfa256c0ff081e003436e84ad012522ce1c886e4916301e407f80910126068c00686dd02721a0a256c34502761b92207c0ff00f20684048808f068a0034372813d0d051006016868287fb07ac0fe43b78802103a01fc3b7007e0ff425648af82821b72456c6d103121a22455c1ed0da1126625f842087ff0c541ff849891530d9406e48a786d20dfa452c423098210ba451c11f01c9046608686b301fe046444c440b86d6039a1fec3fd0815228625f842c913f108c2608438913b0e14372489b875205c244cc3810dc910462638410912f0ea41dc46778d2e1b440c986888acb0a9c15182990ced11a6005834301250d861b0856506ae17121b1c4a708d1040635286bd02021aca1b0c35906aa15a213ac363062e0d820b9c173064203a2138c275059a09c223bc2f300bd0e0e2618476851b095c155828c87030db4074406187060c741c0405780c20b4402b48958286028a327c33906b918a60b181a4871f0b9c0e583ce839b0e3c1c488768387070c03a806d0ba1070e2de806f0ce906f60de81c30c9e06fc31c41bd8a9e14e40de852a838707340e1862891271a2402786c891231b94371838b0d79045603d811503d60372447c077010d) (q (ReplayFast.packedGroup 6 0xf5c1f1442187960b1c134441984ee0a1210cc3eb04310c4e0cb8312810f0cd40434417816a11a2047c079011d024e03c8092812301e404840df80f6037a127c247049d09461238250857b0acc15e42bb85660aea15cc2b30571022603b8088869b12441a6435d89820d72209c4c10955103e26084608813130420b4405894e11b2165c4b70595100e25b84b485f3130c17c4401898611aa1fec4c3087d0fee22c849a873311642324397890a10121c7c49d08990d9624e8408862b125c18a435d89260c5217cc48305f10b2e23f82ca869b1204165409580f2025219ec3bf071d0c7e1778306863705241e74313832206643ca431185560c12187c15707410c36248846e8097012c119430b896e119a0b2c16507a50b8626384c507c50b561eb820f07820f8a13fc24b111508be1d184b5096e128a004c009090a0fea0f3c05700b201240f341ff83fe12e2115c2f1060d089e374869d015a1aaa112c4c708e108661de837907420f9c100c08b093d07fe1d081fd894e12920f8c4a7086906de0ed83ce836b06d416a81b682d30124176805a826f158c09b806709e904de0b485d705e204dc08185d483b70e0c25941c987660f3a0dfc1f3088606ce261844e8347131c220419f86d20dca0b4c06f0ac5059e1eb83cf02cb0f8c0a4c08b0961050e263847d0595050622f845c826f01b42b14119899a0456253847282270ddc142410d877e0704314410387ee0c1a080c2e506aa0f4a074c2e1054a0c0a070c4b70889012e02584c481bb045c41640db8922123a06bc369003102de1ba83a08147058c423409d86f20f9204dc1bf0349025e22f84488117131c2624085878208541f140838922104a025c4c708b5001e17582be800b108425f840280070c840b840018d2e000435e88c700021af433b808300961b74368822700061a9400380ff0d2e01dc04281ff08a212fc21680dd0009021603b830d0115020e33b804b0dba000435e86d1044e001c46240058d6604d4200400380021af434b80a7000a1b0c02586dd0346001c07f80770106105425f8421086e023c001816481030d2c00dc33706bd006619b8372800f0014361804b01361b72000c04b0dba03fc00286c30d2e01dc00d86e703060ccc00081ef0d66048c08f81250d061a94372800d03460d1404b8421097e1054461808a80030014361801b0dce0e9c34b8333030603fc03b80810d660004352812b0252027437286830032038421884af083210ec24a8169000e022c18a80f3067e1b8c46f86e08003020435980050d86006c37383a70d2e060c02586dd01fe01dc0d18167087a12742138433010a1a0c09886e506ce0d1400040858032003446980e081030014361801b0dce0e9c34b818300961b7407f80770246047c09286830d4a1b940d1800d068a059c44f809680371a5c00d8085064a0cbc37188d70036021402586dd01fe001436186970d6607bc05b868302521a9405181a3086212bc04040a380961b7400286c303de03fc0514081861e0c2c03b8425087602440408166816f012c05b86970036021419586e1065e1b8c00e88df029102de00d80850616012c36e80ff000a1b0c34b8077024a04ac09886b30d4a1a0c0f781a3001a006404b88a501c1006e02586dd01fe0014361869700ee0c4404e86a50346006c372812502621acc34181ef001a025c21184c1085e028e46a86d080370014361804b0dba026c07f869700ee02743528311000a1b0c02586dd03460d9c35981230d06003404b8423098210e4189801b02cd027608f812b116e1aca042c04b0dba00143618085067a028c0d1819f0d4a1b2409580c70dca0cfc04e86e081470cf402586dd01fe0014361869700ee028c3728125025604c435986a50d0607bc1a1800d00321b840708339086212bc21288bf011d028e19e8345067e1a9437080c9013b0ce41af409b83d21b42042c04b0dba03fc00286c30d2e01dc36881e902f6021407886b30246047c34186a5001a068c04b8421084a12fc257841508ae022408980a502c1021600286c30d2e05ec02586dd03d203fc03b808b082a12fc210842d01ba036c35986a50246068c45986828003025c00080e080971a5c02586b3119e0212025c04b0d2e048409986bd014e1a92042c04b0d2e01dc04284af0862027435e80a70d4a050409f88da810b021420c869700ee19dc04540858876012c00286c30d2e01dc18780810d1200dc455816880970014361869700ee021435281270266050409f86bd0d661b9434180eb063e10c4257841900950216368809b0d660014361869702f603c404d86b30d2e020c04284150d0612fc0a288bd0dc9026e00286c30d2e048409d86bd0dca0d144588421097e105446388c08097020c00dc17b0da1001634b8077021a1b2402586bd016e22b40818119082a12fc21080050d4a006c04d86dd01461acc09c84ad0d05028e04d86dd0036001435288ad0206046420a84bf021a1b2434b804b0d7a02dc45e80851171026e00d80ff000a1a9445681030232105425f842d08420434364869700961af405b80770342103c048808f0d660c4445d401b821a1b2434b804b0d7a02dc00280cf01d2040445685d8800b012c08680050dba06cc00d80050dba22b40818119082a12fc216869700ee04cc0a0813f11b61aca00dc0a301ae026a002c10d0d92) (ReplayFast.packedGroup 6 0x2f435342d38d9602ac3e942bd83fa123215dc3550bb50a7e14f87fb0f4a03ac414429f853e03b407b8776853f1e0407887e8850f0a1c06080ad0d410a1e3e680ab0d8907ae3c681eb0ed909363f3877f01e2208a0f7c1ef049a1ebc07d879e849b03dc07c885a83df1dfc41a80fd104507a612681ef03d21fea126c85903da20120d1c46300e6068a0d3c1250701059e174830680d70d241e2403983ca01ac295824d02ce077c28e83f505c6069c01c82fd0a4900e601c830280d709340354285877a109212dc2fd053e0c0a0d3c48701160b5428f407d80f201f40d3424d801208861748102841b0bdc142416783ca11820a3c6ad009a1c9a01cc29f0a4900260f280090072051c295814303be1474294851f09c2083429583bf0a560fd429382fb0a4a0a7c1eb82e0828f00e4004806b83ca01cc230405585a20b4c1394039828e00e403581bb00aa079400481430499051e01c806b05f601541d981e50012050c0ef81bb028e0fa41de83cf0976036c181822104b6059c10984e284430a7c29f4147828e00e4035805507660794004814303be06ec121815b07ea068c12d83b702cd068e03784e4828f08d411b8203007201ac02a83b303ca00240a181df037609341de816707ea0f3c12d84b10822068c04583e706ea0f7411084e50816011c03281a9003a02340a3425b877a0ecc18d4167877a14b41f6816684ab0c841dc424d876600ec1de845c80d7015401c81e503be11541f6806a8337011c086c2d5012e113a02ac1e50012114a01cc00903ca114c004803903ca116a01cc3b3049a00ec0ef800903ca050c12a816b00aa0f7420584650076058c01c872880ab06ec1f4825a807306ec1df803b076601140b180550e6e02940f5810d0072110c0d1873307fa0e0c258819b05760af4220832b08d6097620f824e84ab07940048462849b079400483b30a86077c29b83bf037613c412f81a309620fac19e41bf85120aba0d2c277050d044e14d827704aa044a042c163041a06fc12f4039846a1c6c3a5817b0e71007e1df825c80130794202808505be002423983f706120c7c14983dd07b60dbc1d5843d08e100260f28457080a02141df81bb0766002401d8045003e0b7c1fb831f00aa019c2df401f88ae079420280850012011401d81a507660b7c15d84750346113a004c1a507660b7c15983bf07ee0c2418f829307ba0f6c1b7833b07720e9421684e909a613542a88047041a0bfc0868443088e068c200838301060d34258828305020aec0328441049a09e413d8039003e0d04004442d86120a4c1d982df087a13ac023820d021a068c25883550881069616f81bb07ee0c2418f829307ba0f6c1b783ab034a10b429e843d0a7d10b616f83bf0076011403380550b5506962c580670a3d02160f2808509de115c20280450b5e165422780e109960fac16a408583ca10b40f2808500ce1502042c457041a011c20283bf0376058c0d280e109960f5c1f58084880b10140f28450889b0fdc184440583ca077c22b844d07ee040c184831f05b20a4c1ee83db02d60dbc1d584050aa610f42ac4405807611b433184050cbd11b601d81630e7611bc12580670b89115e0ef845703ca14e403385a688af077c23685a303be079422b446d83ca077c236858900ce1472236c3b305be07940ef83f706120c7c14983dd06de11b401d80670b3e1684202c2ff0496101415d446d8a6214cc21ec2ff049610f2216c0670a4d103607580f901ee1ff21e8c0f101e620aa1dbc3b7042e08442cd43b78b02084c30e406b876e01ac2a043b785aa083c265847f01c213bc12fc047089d096e12d83bd08ee0f3c258808b07ae0f8c16a82130819096e1de84770c8e150c332862d0b620ecc236842c82870b8c23b40558566096c23a847b0706050c1db84b300aa097c1e8440d8b12169423e85a284bb0fac18d425b85660af412e8055081a0edc0a184bd04b5097612e8265028612c41e8447f808a043407084cb05a911f61d9845c80d701ac2d7447785be0b9c2ae42bb85fe0aea136c26f04da0b5a239c59100ce1492238c52300ce163a228c4510abd11be03385ca88b7116c2ae446d85ea06da19ec3cf067a0b7c2ae445d87da1172235c07b01d6021a234c0f101ee1fb2233c2a905c30b8418144658a6e019c2d244638b62019c2a144618b2e117e033852888bb0bec0db445b80ce1732226c44d0a5511661d982ff036d115e033853488ab14d403585a288a7114c279806f0ac1114e03980670ba1114603385ce812f025c268444f841e0432226c0670b310c6e18d82d48897078c224c04908ed0b861708486888b05341bc83a0887f0f5c10883e284b7096c1e8428b859a0a2a04ec211013910d619d83b8847f056c11f441f8732107a218c435087e0fa4115843088830efc0e083d0887f10c421a843f05e20afa21fc60b086a183c21882f1077a0b7c18286070bfe17dc1d9857307ae0bfc159843504260f8c264838305f20ae413b824b0c120aac302443d85721016202828283b70ae40ed83ca8877095c14542ed85da0afa21cc35703a20f5221bc2f7050102de00e802b016e0a4221ac60d00de15ca219c257055d045608a84cd07cd10c628480670ae506de0db82ba885f0bbc18243e1877a0ddc1f0442d810a052419e4405880a11e218ac1db057100260048314884b))) (q (ReplayFast.packedGroup 6 0xc4402f80690382192c1e2814280bf008c0238311001e01b402d83bd05be0bc402c8055069e0234322805f0cb101a6313863300bf08540a1405b8046011c02482f100b606ec02f405b8046012403682df008e0bc4007806900b6078c03e808d06ae0d542f3407d8caa01f43154069801e011c01182f1060a01b416f82930622112c0498377077a0b7c0a182130c56178c1d980688127196408e85e8808f01b4023406986ae055c0494047801e18dc007802300d20bcc086865d008e0352086c3ab07660b0433940d580d2008c00783d7082e132c070825f0c9a100c22585eb03a20352034c00f0c6e19ac14e810d0ce60bfc12583b306aa01a2086c2ed004501a6172810c8047003c01180688233100c0e4402380da019c1de81a50a92008c14b8119042614ea032c21300c9069603381a5062215120d2c0670a420b941aa853b02f30ef410983d7011a105c26484cb0366100c1e5818b02f207ca0a4c09901a1050e15180230231043615c847907060d8c259842081ab0d5c0d240b783a6072c313407f81d61eb2034c07f00d2081a03fc00f00ce1532023c21304161972021c85303261e72007c00f084a01fc021800f07ba102c0b5805703ca011c1ab82f90eba21f4425845f102d01fe00781e100ad010e00780b703ca0784023835705c208dc11d80d504ea0bcc17c805903de01fc02185fd021a17e206ac1571065011e2f285e1008e177408685e0816f015c007408385be06da00fc1b9036a0f0c0b8400f803e003c03383f702060bbc18482ad01060e0413a86eb016e00a43878031051220e444683790a2604b444482130a7902de06a801509fd020e1fb83090526040c1778009004209040a5815b0406020c289850b06f20ef41b8814881070d5404182ff04960a0c10c85048107086428b406584960a6c1aa82df07ae105c26584cd099e0c2c0fe808304d209ac12982c9016e019208ec357011903561aa827e8123092c2a0402187ee0912007c01f0286003c0dd8009004214041ab8543011b0ef41eb821302c9008600f800f0376050c1de80210cca11043164021877a00240dd83d70426105c265840307a60d5c2f884410bb9007618c831d06bd003e0338543003a019c00f855d001e052c0a183d70426105c26484cd070606a40fe80210a32056c280850f06ae0a8c1b883a280430bfc0a5837905460234222401d80ce0ef400f855d001e052c0a182a3003a056c280850f06ae0dc4117401d877a14641bc821707ce132c2018443079d003e00f814300ce157400780210a860ef415182ff05660f5c10984170992132c26684cf070606a40fe808304ee156c1fa8537008e0194165801d005a094c1488375074202361cf83c704fa0ae2010c3bd0546146422c802106f2085c10c83e7069e0d5c266850103e2047404680d4801f019c151801f0aba050c110854301fe0ef426c84d707ae084c20b84c9099606a4201827907a60f3c1ab835106a60eb428083ff0856003c29b8091043602643e8400f84260f5c20b84cb01c2100c26784c9008e003a110c51908b200841bc881f104206fc37e401f803e0eac161401f8442007a0a6c355029905d6440883b01ee1f120a4c2f50629007e0ba81bb003e052410981a2803f06ec01c81df05c20b9c2a1801f0c8d0b9e1de83d7082e132c20180e1079e097c173853680ff18b430085e506e201fc0a7878285c3084c10a86468293068c17083d706ae105c0a481a488ab116c22a445f82fa07b4316401f85ce007c0d14175800e0b0c158889b054605d422f414d829a086215dc357057511760ad823c88b7013c029868a88b3053428c445786760b0a22ac747009a1b32228c213042e1882223c8030fda03dc3bd443986de0b7221bc0d9100510ce03f87ac87ab09cc2198270861b0a3c1488257056101f61d9807c845f08bc1e9415582aa054409b42f5893e1284045840107c60bd421b428385460dc414183a3061a12a21e6c35503b70b9417f824b0766076a1a6c78307a21faa1a0c7070dea03c437d431586e20e7a17cc01b066e0ff2162c825105e0adc39a41c985be0722124c06d00ea165a0ffc4c9036607ca0d4c2b305fe0be20d2c3cd058a0f5208cc37707ce04640d2407d85fe0b7c03e409383fe10e203ec35504960c541ea400f877a0b7c1e783ad00fa06a41de82b305be0bfc1a683d3079e09241a0800f064e0f5c1ab809308460d7413c82f884ab0c6412a4443876614a2188c2ef06211106173803b08b110f61bb8295073d0e061ab835509f5081e036807509e106461038380831306440c443d181d60f421f2c3ef07c9104617d8410810f01dc043442d85d20afa212c2f102050f961eb8205082d08361bb820d07c9105e1de83e2844f105c11380b501821da220bc6e90fc602ac3e0441185b60c0a202c3f107d6189203cc079082d06ae0d5808887fb0c741b943f5843608f21f6c5b9049616ca1e2c2130c890efe0d5800c876b0ccc1d383b4876f082c10382050b350e0610a820f0b510d0e005833c81bf0d9c06f400d801a046c19ec34501250c6e006834301250bde170856700e6136a170c06f00ce14020c4c189031a1eaa0bac1750e8a1e5c0c0883c82eb05d439e818d0f1d05d60ba81770e390b7616e843c813b0f5c04e411386ee044c1e0811485a70b4c3cc876501621a62169c2d30152) (q (ReplayFast.packedGroup 6 0xc1c174886b00ca028c145809081471454007851a811b0c7c18382e910d6113404688550582014c36d409380ce0c7c18382e910d6113416882cf00ca084c42f809310aa0084093815b032e1f8411f80b310f9024e174823503b60714418823f044621f2046c307063e081c0e282b8808b0214051808d09e216c402285a50126159c2cb84330af901160228596814702342d8858704d210dc2be408d8596003c229408584560214051808d0385028e2dd85b10ba208141f284d10282056411981cf0491023600782de810b028c21280d9001e198430b863f077a0f5c1098085011a217c328821b0c45036633380d90c86084c099885f0436194a06cc26901b2200a051c4250b9215f41b8888305c204f411b8225048a07842cb85b10b4a05b405142258ba2056c00d82250acd036633380d90c490b862c385b10afa039421b42df80da19ba165c0670aad0b261588874858f21ac160c4eb09de092c274429d863e0a7443542b986c221f2159c70b037e221a14ec3ed0b690a6e00980110bcd08861d5843882670f5c09941cb86520882099c20f0395020e01d808281b3036430d40cf8266033a129c5ab049616b2089c29906ee044c129426b86b209aa14bc24b0b89037637f80dd0fc90a5618682ae829b0a9c0a6428b81b209a4401428980121172141c5c7050601bc33e42838b8e0a2421282830cd90a260338554850701b42e3423f847e13ea13fc16f02fd09f605687ce84f31b6c3d680c110f909de35d80f10d5909be39a80eb0e59042e3ff810b0df101fe223826f00fe20c2137c46901da1e22077c0ef04de09dc07680fb0ef109de3c180f50ed509be077840d01fa0d32136c40b07b90196032853c84d303941ee4099813211441088586813311442d8401f8092026400f404f84d2013402786ae84d31a14029872a811b0f5c06c8211011a10fa12fc3691169097618f82ac84a7127c1cf425187d60fc42f9423f89fa092c27f41a5834a08fc03980670b7508fe03881a4846f0c5c1fe422f85160c120c7c18f0d4508961ab887c8447030c36d418f831e1f62087c10f022e1f720c7c0c10ec504261c7842681bf041c06f40478212011a0abc26502ad062e029801683130c5c18c837e830f0a8c15486788087010c0c381890e32063c3ab4187808606240c3818b0e410886132825082d30cd40b441fd87d60f8201bc331006d07ce0c183b483b708dc10341b98662225202fc20b00bd06a619a825d010d058e17980588263057c04c816082070c9c132889482030f5c23340af8d7600b6016868081371a540578762812f025c3a180530d0d025e027804d0d8d011610783c1008a0b52048c097012208fc033809181360ba42bd857f01220964110856d077a024410681db0aed026e2bf83bd012e1374048820d020610c40ea809a812f083421284310122025c2b6857f039e0ef404dc1010962022c1f28570812f10941114045812e01140b1809a8227022c11283770532044a070c13102bd02460d48425045e06a4218806d0aee15c42bf843105e20c141498311041a0ef41f282050996133407081fd0af20ddc04881f3059204dc225856f089e15b20d4c1a90a1a0c041068511001e13720d4c1a9037208ba11fc301041a14340078510845f0c0410686150aea003c308420d87d615fc10683f3086210940338510844701b421842218afe0d542ba421980ce15f210ac1190d4508361f583f10c35081e0b38008807f09941b88156806f0adc01b83a7030a00fa101c33504a2107c04341ff9012099435941f584ca1eca0e9c887100604443f040838766074c04141f386ae0c3a0aac15502a610c20f8c06d0b15077e1de81c8828717d40a1850500ce15aa0a1c2f10206050a0e6c1df039a21b41c2886e83bf21c443c839510fd03be077840d07a21f92077c77d0f4e03bc3b84119817a02c43b1404382320c4c02141cb82c607fc16a41af91061eb4079880280c304c41448060832f09b413a40a1835e02820b2c3eb02c906561df808882ff05fc06981cb032a05ec39f417f82fe065c3d581850f15065e0be81970f2105fe38a871902fe1c820e5c0d30e6e060c3ab40d38332064c0c0884480d70d24069806a838b09bc13a41c18666066404441b7865602220dac1b5036d06e61778102836b06e40da85ec837310942f9806f0ad106de28180670ad106d60368568807b00dc01e41b3849216340378636835301c421841a5840e139c037854c82f305e40d2872302fa1e4a0d2c19302f61d020bcc7ad0eb2060442341698812103c0438371049d05961f983f10ce9024614a809082af0ca403c824f081e108a0a1c43100da15aa08ec1e102d1008e1118023037904663a18749032a1c5a08ac0130bdd044e1f382c70419043617983d4816f02dc29081c10a5d0176179805500b9035617982728127086c0ef823e811b0234264409186ee045420c408d836607d203ec32f011101a61de816480cb024429f405b801e155a023c0af0685008e0e281cf03aa1472007c02305da01b402d8047001e18d432d83bd0426019433482e506aa05e2032c311028619c202fc2150789016e036800f00b60ef402f806900fa189c3178215022618ac032863280fb07041e6864880d3003c036805f077a0b7c03e83d7042602341f1835509960464317405f801e011c036805b077a) (ReplayFast.packedGroup 6 0x61e36d838d0da505361c0855306b2140a0a1c68f0ebe02c43b740a981fa050c36680a90d51050e05e80ab0fa9045e1f88116826f04dc3df80f1102904de07e80f50eed02fe09b80bf04f904de3b180b30f29011e09b87a5008e20a209bc13701ee03f441b41378f7e03ec3c0411d81da1a3a088c7ab0f8a03ec3c34101834607ec039c46100de01cc27040ef817a1ada074c29905460aa433d406b860e01ac0a5404b87de07dc0e7804b07c9036e0778014813b1edc3dd83d90f79024611880508117196c32a824b0cad007e00f85830416187a00fc217041216a200ac01f00e6007c03784dd011610c400a8187003e083408e806f0ade15c416a84cf01b615dc00f820d05fa0a8418182e30afd005600a8431011701d400f4015813a022c00a801f0aea02440f08448812301cc26e408b803e02440458111003d022e1e0801f05b60bec106820f0201005600a801f05f608340748487011604dc16a8110826f007c048c06f0add005600f82fb041a03a424382b5012202742b5821b002a0a2409b4015803e0bec10680e909160c2c15282db002a092c2bb409d80de007a048c08b003e083404e8110803f024400f818f0861007e00f82190a1d007e2be820d0c3617e430081910bfa04740c38213050a0ef426584030392074409b844b003e184c0a6814283231804106819a831f01b42be4187830e024430c418780de15ea0b6c1af02da1f1c07a877a82db03c407e881a82d303d4377401f8436007a04bc12302b9013e027845501ea025a0a5c25d089905060d1809d099e036c1548073082213ba09fc06f09d5045e1f5866680b7158402d84f0822b0aec2ef83590c75005600a826a816f09b403f4023804602da00fc1e3003d01461f4805081bb081406e411180de15c2083c0710aa503961f9854e80bf0edc02f40b7816e06f206ec2130422161202fc05f03221672068c06d00e21382046c08d09cd02be038806d09e5004600880150aa5021608a8502800b0014028c051015e02140948024815f02bc01280508197045c0a040af82ca0214028813f04850146057805102ba00b2028c0af010a0f7402880c9038e0a5407280d10809014606580af00a20f72065c0cb015f059401680af02b60944042812b052a0372057c0af07ba020404240af82ca021406480ae81bb037408840d1820e03741c68870819702140e383dc81471ac4075869480a303940288404810b028c1ee80cb0296021412f80d0810b05a40a58165010a032a0b4c02d0297032c051816502b60f7406cc36901b105161f583f10c85050643686d104ca218206cc23706fd032e1ee840b02ca028c06581e507d6114a065c165048a032c01280cb01b2101206ec39d072621e2065c0a302b60592051c25107ba0be4056402b814600ac3e5405180a20372022c0450efa1aec0608828815f032c122402d815e00b401486fe814700ac051877c82671fc442880f30f29049e15381868233046410a87ce8233049c05581190f29049e34a80a90d8d046e3d480f30ffd045e08b886304ce1b3a08bc26104c61b4a06fc0df10ed044643687a301821b42087c6950daa03cc35840bb817621ba085c10b0f4a1a5406287948217042c05e80bf0da5042e42780c10d8d041e43c87fb022e1c12082c7f50f3e03cc42d40ad815a063a053c0a70fb5037e3d280f30ff502b606f80ad016a1a52081c6f101e61be206fc7a50da602ac3ec40d981b21f743e481170ded036606c810f02221c2206cc7ff02361be2061c7a101e61fda05dc7f901e61e8a053c76301e61f22051c0ab0d750286003864f0585026e01986ba8127210c3d181810e9d02160a2824280d70b34148402d806200b2028c10b020e0414384404781f221da022c0450d2a030c3d24045817602e4369402b813602e405386a2801b014401e4005808a003404286db0056052c1b78301052601ac15882af046e096412b840b000a21f4023837506d221ac13982d906fe03fc09587e102ae0e7c15e825a808f1b6c12c825708160014023408786760f6a034c1c1083e040a023c2570522009402a816305ee056c0d24005866e067c4438291013e1d643f081d3009a002c1a18005002d00ae04286db10620c04023887d00560e4415940478f5a20c419b806910d60cd418082b104b20a4c05c836f111e080c0d4841505f6104424c88a1091200ac200870b050206fc13d888701be011c40187e1026a0392042c2a910e9003636d8883008a0034418808500561c2c18081bf0716221a042c39b10e900363d686db110602140798803001a02ac049400d91061eb404280f31006021c4358259034e221c0718123023e1c2c3f0800d02d2108a049c8dd0fc1021e18082c9034e221c1c48882810b1eb418082a910ea0214035c7ad0db6029413c80ab017a1f8442a82af05620d2c0e280a104ae0b5c0d8806a810b21ac43a83010db60ac412c808510fa21d418080290e1606fc1c28886810b021c20e8397010a1f8404f80290e1502160058073002d01a61b9836b00fd01962a2801509f101160428045034a0194036806701190196049830702ce0c7c03282d910d6028c06c81d500d103662e582970b9d028e12985ae80d308141f283d700d2132c1aa84030b82077c2c7409382ce0a72046c547001e153a032c167063e0b1a022c045010a02340498067063e)))) (q (q (ReplayFast.packedGroup 6 0x21dc19581b7003609940e582ff06ba005c1ad83bb010501ae4158877013e1f6a032c42d0561014638380290da9011e0018372801304541264003864205c40018009008e0c840b88301009210b412a83db02fe0fa4068807e808f0ac40d9800704aa05fa001c00300a20da4117842f0ac9000e001805106120fa418282ef06d208bc180806500d6011c1bb887080a300241b4832100a210ec074817103660196032809280a3049c190806b00a221d443083d910e605c43a78037108501ae004836b06d20c8418e836f0132022c404880f02e21cbc03287ef006e20441ec8309102602441c6806b0142202a045c00906420da400a8099063a0dbc07887b901160b0c05083ab0f6a0e3404e4099824e08bc2b2408b81e21ecc0b8871d0f1e07b401b808b0462027204bc0290e09004600883f8811f00bc02480d0808f18f4320800f0b2500e638f873101e21d52017c00900220f7200ec1f50d2d004600880090042023c01780e3003a05fc01c80cf0479007600a80e7063a065c1fb8255057e0bb4175810101420ac40e64011802200241ef802f01ce0bb412a401187ee0bdc0048021002a03ec00880e7005d00460a78011003a011c0608783070a1e12047c89b00120f7a043c175022203f407c882e810b03340b0406580ca1cf40c9878e80cb05f40bd871c80b301941f7808480af05941f583e900ae08ac072405787e60fac03385bc8093015c02f821d05da0054043822b07d20c040b5804900b2060c0a8807e80af021c02b81e302aa0122043c01500ae05840f1808704560f641f48301027a05bc02f817f043a01fc04781f903e1023e3a5883f10ba00dc42b4087810e0bc40f34087802a015c17681e307be0954073805f043a02c203fc58d02ee18c2035c6310c5e0b7431a4063821e042c07e80f10d6d013e08d814a808700840af401b90ee055c432401186da0da406d4009802a010c031823b07b600241038039000a226c0fd811702f100260318015008608ec1ed833b033e102c11b815d0036013c004831f00d608ac09481b50022089c0c38133071a1a6407886b4809f010c031823b07b608dc00d813d02e2010c031823b000a057419d819f081608d403f83d504e20bcc14a81a305ee013c094813880ff010c031823b000a00542058127056201fc40980f10f7901fe11d8005002a045c0fd814480e7031407b808e80c7102c03f802f00c6021c115816700e5021e00a833b005e001408082ed027a0ee203fc02f07b501ce03f831f0612154c2ac855f05260642031c015009b021c0398063009a023e08e8690810f021c047804d04dd023e13b80eb0d61021e38c804d0d2901ce07b80f1028d018e38980ed0e21010e039840b00c6010c122407380e6018c11c83da80e708f4010824080c70f6412283d904820cec00a819f025a015c0358101000900be01783d90087010c031805680870fdc0218063821a00ba027c45306ae0bda017c0db0043013c043807300420054031802f01b20a3a017c02f00b5018e0108024809f0054010808707ee08e411d83e9056200940318057009d018e06c8294809f009405880810132018c003804f0282137a043c02101c501ce1fb8021047600540718057055e03a4039805a80a7002c02981a103b20424047402f805e0202010c021010e08ec1fb807387b2010e0218072804302a4010815b0476005404b80b3003a039a04bc3f70476056c04b40a987ee02a2058c18f020902061a0810301fa0202054c23b002a02fc010815b00ae0bdc08c80a90216050c05880f50ecd008611d80570041016e05d805b01ea03f43ba405b901a03c43db402187ee0084094811f02b608ec1f48015017e0bdc05e837108a6075c09f805a817b02f409080f101dd02f608780bd0f4d0486040802902171a3c07a869a810305a41a040218042056c11d83f70102042c04bc05705ed008601080878476015a010c3f702020052004c3f700fe008400a800904820c1c18f8309025e0b341568121017d00260b3800900fe057418f8309055a025c092837b026e021c1b9409786120c7c156816700120c1c166807f0522025c09b813d086a0f6a09cc1e9050e07aa03fc3f7060e0b341218309063e0054156812107d601fa090c0e3027604e41484021837600841fb81208297206443f80f10f8504860dd8121025f0c1c120814b059a04bc0968290825f067c0978188825b04b40124121837600540d4815b063e090413a812101be0f240b641a981c604de00a83eb02d9037e09b80de822b045407b8772831f063c07a80f10f5d063e3b980fd100d05de0078638822b03b408a404b840a012a006c177001904ce35c80f10d3d031613b869080cb0a6c03240bf826602fc3b780fd0fe502fe07880f50f3502d620f81b881670b4c05f80b3015202d40628760816702a4169869301661a3207dc1a901f6063c34840fb81f203ec34a41a98d7e1a6c07b86d4831f03f435d4185868e063a01dc03b002d060e0c181a90f6206143c641a98332060442441838e721c6c0c1875a83370a8c154866e832f0db4073419187ba08841ed411581d61e7a02cc3d90321012600a82f1022a012402c419181b609540734115843a017c0f7840b049904361ec83f7047608dc00a81910586002400d817f053e04540868072832304f40b84085802202120c7c36d0645) (q (ReplayFast.packedGroup 5 0x702005c035000e005c031804f01e61fdc01d8803008600b407f80a1014a005c079832f0252029c005803f067a037c211802f081202fc044818d0e5900ee1c38016806b1a543d48035005a1dc41b387a1006a005c196803b000e1a5401e805b014203240538345048e01ec052800b003603fc19e842306ba0e942148397084e0e3c06680bf025a02c40d0818b04b2004c116805303ba0ebc3d5833900ca0ee201ec389002d00ee01a8017070a037a01ac7a10d2a00ac04887a504ca012c02a80290de2058c01382ab006500b60148080800f054c4128007005620a43be86bb008a000c1b9833b105e01a439a402b866e011a003c0fb0062036c0168035000e012c05e80fb0f9600ac02580130efa1cd401d8199010e019406c403b8e6a002c3be80db002e01f420a841b09320d94020803d058a207419c83a9030a20b41a28343012a03fc0ce8172800f03ec3e5800b0056005c3be832f104a0964003873506e200ea06cc3390efa060444b881c8077093c14181ad07321074203803b011100b607181350059034607f801a819f025c1c286d70fba00fc43340bd8d7602f441440cb8ff609943fb409b81961d4201ac0350135032e43182b710f503160148708812f025c36940bd84ca209204dc09b104d00d601a80310da102ee36b886704ca21e205cc6a30fae09943ec409184e2032c025408f87b20fa409e827f00ff0c04047807e810b102c073825507bd00160088004810702440338082805f00bc0424059805e0162024c02f0091015e017805680ff00bc03f40b3805e066a055c02f01b9007e017801e80bf00bc02f4023805e008a046c02f011902a60178130814700bc07040a1805e058204fc02f0b69027601785b6813300bc2a54093805e151a048c02f0a9d022e017821e810700bc2de4075805e16a2039c02f043901be06280730145012e0178075010601bc025804900e214f2025c02f00de056403a808300e2022c02580490a45022e03a808b010501d6037830100e9022e017806f0092041a037c02f0116020c03785b2811700bc2d9804900ce151203ac075010700bc335806d0b8501ae13680da80a300bc0b24033805e0692012c6f301fa1c32010c86d101603c43da401780421b5400b887f006600a443780610e0d005e3d38051002e1b5406080b9015601aa00bc017004320ac01886d4802f005c0128050803700bc0af40178f4e1b5402880ff02521f6c1a184230812219419a8089002e21440c68752802f1e9c07f86d500a204a43ed83430846048c017842b07f610a41cb87fd06ce0d1400b8883071a021443b401790ca091c2078409001601dc1f48021010a) (ReplayFast.packedGroup 4 0x184068800d046e0da40cf813d06760df4002828d0602012402580b9002e004c34a86d30d021b6418d842306aa104c0f98022802f015c04680af06aa025a006c00701a2002c0d3801700c6037c053803f0185002e003800b005e0034091801a805f001c46e800a801b001c006800b01a2102c0678016801b002c00380a1014a0334064800d0d9e1a5436b86c70d460cd400d81230d0206540c68686801b001c005801b0246031400d8123001a00a4378400d8142029406680c9003603fc09180290e061bdc38086ed066a0d0c0c681aa8017002c015800d10ce1b5c005803510f202ec0608047067600e40178884801b0034005804706761b6409e86cf0d0e00dc011c1710d810036005800d00560242006c00b006a001c00d802b027a011c07f833b0046218c3a68869014202940e08415083612641b280790fae031c054884d02de00344204023806a002c003802b01420294023833b00760d9c00d80ff027a00f4020804b005e21ec02281b7082a126403c87df018e02a402e802310a501160b880d28083011c22b833b0056096400982650562026c024809900da13ba01ec04706761d5c003802b0ea20cfc1238047064a0284052801b01fe01dc01486ed02521c9403c84230812103c1ae80890762072a01dc7f701962004396802f816a))) (q (ReplayFast.packedGroup 3 0xc00583df04da039c006842d04a9002e20580038026000c00c800b002e00140108271009607fc078801c8027002c00b805a8017004c015800b05620abc12b80d50065002e023833b027a05c40bf800a8027007c1f480230026009c040802900c5004e02483010556012c0028063002600a4040812d031e08a404640238022007e02b816c802f005c153804a802f0a4c00b842f01d1005e15482a3000a0c4405981f90cc1003602182af02460494186400b80ae01fa004c07300be0022003c00701160022003c0ab003d0016003800b000a04ac00d4005800a001c00581a701ae018c051802c800b001c0058091015a) (q (ReplayFast.packedGroup 2 0x212004c00100d60034002800104da02dc037804700920cdc004800702920c7c02c400d8002014400880b680170124180831f06220fa4005800f00da019c049400b801601c427684e5040a044a005c09d013e01d41eb81fd040210f2001c0af01050006001800b000a005c006801b024600040148024801b) (ReplayFast.packedGroup 1 0xa8001000a0034004801106de011c0248337001e01bc14f804d011e00c400180070292002c0a640118002036c007c00d085a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13390 : (runProg 6 (evenMask 217) (s13390,get4 s13390 0) p13390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h63 h66 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have u6 := (R u70 Z247 70)
  have u86 := (R u78 (R u70 (R u66 Z290 66) 70) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s13390 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7603 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1545 u14 14) u62 62),Z3339,(R (R Z5459 u86 86) u93 93)⟩,⟨⟨Z898,(R Z7792 u94 94),Z898,Z898⟩,(R Z1967 u6 6),Z3722,(R (R Z6739 u68 68) u94 94)⟩,⟨Z1149,Z2435,Z4947,(R Z7128 u94 94)⟩,⟨Z1315,(R (R Z2837 u120 120) u127 127),(R Z5223 u79 79),(R Z7429 u82 82)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z7649,(R u8 Z308 8),(R u8 Z308 8)⟩,(R (R (R Z1624 u79 79) u93 93) u127 127),Z3498,(R Z5537 u93 93)⟩,⟨(R (R Z986 u67 67) u81 81),(R u8 Z2064 8),Z3827,(R Z6795 u68 68)⟩,⟨Z1176,(R u113 Z2515 113),(R Z4981 u90 90),(R (R Z7200 u74 74) u82 82)⟩,⟨Z1365,(R u56 Z2865 56),(R (R Z5250 u79 79) u102 102),(R (R (R Z7454 u82 82) u94 94) u98 98)⟩⟩,⟨⟨⟨(R (R Z485 u2 2) u14 14),(R (R Z7698 u94 94) u98 98),(R (R Z485 u2 2) u14 14),(R (R Z485 u2 2) u14 14)⟩,(R (R Z1674 u80 80) u94 94),Z3572,(R (R Z5635 u90 90) u124 124)⟩,⟨Z1005,(R (R (R Z2204 u74 74) u105 105) u110 110),Z3868,(R (R Z6830 u68 68) u94 94)⟩,⟨Z1192,(R u49 Z2578 49),(R Z5006 u93 93),(R Z7247 u74 74)⟩,⟨Z1417,(R u63 (R u43 Z3018 43) 63),(R Z5279 u79 79),(R Z7480 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z617 u68 68) u74 74) u80 80),(R (R Z7776 u94 94) u98 98),(R (R (R Z617 u68 68) u74 74) u80 80),(R (R (R Z617 u68 68) u74 74) u80 80)⟩,Z1849,Z3633,(R (R Z5727 u93 93) u102 102)⟩,⟨Z1068,(R u43 Z2247 43),(R (R Z4924 u79 79) u90 90),(R Z6869 u68 68)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z2679 u120 120) u124 124),(R Z5048 u124 124),(R Z7401 u82 82)⟩,⟨Z1445,(R u63 (R Z3232 u47 47) 63),Z5358,(R Z7538 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7612 u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u63 Z1581 63),Z3417,(R Z5466 u86 86)⟩,⟨⟨(R Z907 u2 2),Z7811,(R Z907 u2 2),(R Z907 u2 2)⟩,Z2032,Z3759,(R (R Z6758 u68 68) u74 74)⟩,⟨Z1155,(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z4956 u86 86),(R Z7142 u94 94)⟩,⟨Z1319,(R u56 Z2843 56),(R (R Z5235 u79 79) u90 90),(R Z7433 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),(R Z7655 u94 94),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,(R u16 Z1628 16),Z3505,(R (R Z5595 u90 90) u124 124)⟩,⟨Z991,(R u56 (R u8 Z2069 8) 56),Z3831,(R Z6802 u68 68)⟩,⟨Z1180,(R u49 Z2525 49),(R Z4986 u90 90),(R Z7216 u74 74)⟩,⟨Z1385,(R u113 Z2928 113),(R (R Z5258 u79 79) u93 93),(R (R Z7458 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u107 Z548 107),Z7710,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u49 (R u1 Z1694 1) 49),Z3579,Z5663⟩,⟨Z1022,(R u43 Z2223 43),Z3882,(R Z6842 u68 68)⟩,⟨Z1200,(R u113 Z2603 113),Z5014,(R Z7255 u74 74)⟩,⟨Z1422,Z3070,(R (R Z5287 u79 79) u102 102),(R Z7492 u94 94)⟩⟩,⟨⟨⟨(R u16 Z783 16),(R (R Z7780 u94 94) u98 98),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1858,Z3656,Z5755⟩,⟨(R (R (R Z1094 u69 69) u81 81) u93 93),(R u107 Z2269 107),(R Z4928 u79 79),(R Z6875 u68 68)⟩,⟨Z1279,(R u113 Z2708 113),(R (R Z5205 u79 79) u124 124),(R Z7408 u82 82)⟩,⟨Z1467,Z3264,Z5375,Z7573⟩⟩⟩,⟨⟨⟨⟨(R u8 Z158 8),Z7621,(R u8 Z158 8),(R u8 Z158 8)⟩,(R u63 Z1587 63),Z3460,(R (R Z5473 u86 86) u102 102)⟩,⟨Z958,(R (R Z2048 u101 101) u111 111),Z3763,(R (R Z6781 u68 68) u82 82)⟩,⟨Z1161,(R u49 Z2495 49),(R (R Z4963 u86 86) u124 124),(R (R Z7189 u74 74) u82 82)⟩,⟨Z1323,(R u56 Z2847 56),(R (R (R Z5239 u79 79) u90 90) u102 102),(R Z7442 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z370 8) 16),(R Z7659 u94 94),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,(R u16 Z1641 16),Z3521,(R (R Z5609 u90 90) u102 102)⟩,⟨Z997,(R (R (R Z2101 u72 72) u102 102) u120 120),Z3858,(R (R Z6809 u68 68) u94 94)⟩,⟨Z1184,(R u49 Z2530 49),Z4993,(R Z7224 u74 74)⟩,⟨Z1395,Z2956,(R (R Z5263 u79 79) u93 93),(R Z7466 u82 82)⟩⟩,⟨⟨⟨Z579,(R Z7737 u94 94),Z579,Z579⟩,(R Z1755 u2 2),Z3598,(R Z5682 u102 102)⟩,⟨(R (R Z1038 u68 68) u82 82),(R u107 Z2230 107),Z3886,(R (R Z6850 u68 68) u94 94)⟩,⟨(R u56 Z1216 56),(R u56 Z2633 56),(R Z5021 u102 102),(R (R Z7260 u74 74) u94 94)⟩,⟨Z1428,Z3076,(R (R Z5304 u79 79) u124 124),Z7523⟩⟩,⟨⟨⟨(R u16 (R u8 Z794 8) 16),(R Z7784 u94 94),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,(R (R Z1886 u68 68) u98 98),Z3680,Z5768⟩,⟨Z1100,(R u107 Z2275 107),(R Z4932 u79 79),(R (R Z7073 u82 82) u94 94)⟩,⟨(R (R (R (R Z1305 u73 73) u81 81) u90 90) u93 93),(R u56 Z2750 56),(R (R (R Z5211 u79 79) u86 86) u93 93),(R (R Z7414 u82 82) u94 94)⟩,⟨Z1481,(R u63 (R u56 Z3272 56) 63),Z5403,(R Z7588 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z7627,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1593,Z3491,(R Z5494 u86 86)⟩,⟨Z967,(R u56 (R u8 Z2059 8) 56),Z3774,(R (R Z6788 u68 68) u82 82)⟩,⟨Z1166,(R u113 Z2507 113),Z4974,(R (R (R Z7193 u74 74) u82 82) u94 94)⟩,⟨Z1327,(R u56 Z2855 56),(R (R (R Z5244 u79 79) u90 90) u124 124),(R Z7448 u82 82)⟩⟩,⟨⟨⟨Z469,Z7681,Z469,Z469⟩,Z1660,Z3555,(R (R Z5614 u90 90) u124 124)⟩,⟨Z1001,Z2176,Z3862,(R Z6817 u68 68)⟩,⟨Z1188,(R u113 Z2550 113),(R Z4999 u124 124),(R Z7240 u74 74)⟩,⟨Z1411,(R (R Z2996 u90 90) u124 124),(R Z5271 u79 79),(R Z7476 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u80 80),(R Z7771 u94 94),(R (R (R Z613 u68 68) u74 74) u80 80),(R (R (R Z613 u68 68) u74 74) u80 80)⟩,Z1837,Z3613,(R Z5710 u93 93)⟩,⟨Z1044,Z2242,Z4103,(R (R Z6854 u68 68) u94 94)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R u56 Z2647 56),(R (R Z5033 u102 102) u124 124),(R (R Z7264 u74 74) u94 94)⟩,⟨Z1434,(R u126 Z3195 126),(R Z5327 u90 90),(R Z7534 u94 94)⟩⟩,⟨⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7788 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z1898 45),Z3712,(R Z5791 u102 102)⟩,⟨Z1108,(R (R u45 (R Z2312 u13 13) 45) u47 47),Z4942,(R Z7098 u94 94)⟩,⟨Z1311,(R u63 (R u56 Z2796 56) 63),(R (R Z5215 u79 79) u86 86),(R Z7419 u82 82)⟩,⟨Z1521,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z5438 u86 86) u90 90),(R Z7599 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7604 u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1572,Z3351,(R (R (R Z5461 u86 86) u93 93) u124 124)⟩,⟨⟨(R Z904 u2 2),(R Z7793 u94 94),(R Z904 u2 2),(R Z904 u2 2)⟩,(R Z1969 u6 6),Z3735,(R Z6742 u68 68)⟩,⟨Z1150,(R Z2456 u47 47),(R Z4949 u124 124),(R (R Z7138 u94 94) u98 98)⟩,⟨Z1316,(R (R Z2838 u120 120) u127 127),(R (R Z5224 u79 79) u93 93),(R Z7430 u82 82)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z7652 u94 94),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1625,Z3500,(R Z5561 u102 102)⟩,⟨(R (R Z988 u67 67) u81 81),(R u56 (R u8 Z2065 8) 56),Z3828,(R (R Z6797 u68 68) u94 94)⟩,⟨Z1177,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z4982 u90 90),(R (R Z7201 u74 74) u82 82)⟩,⟨Z1371,(R u56 Z2866 56),(R Z5252 u79 79),(R (R Z7455 u82 82) u94 94)⟩⟩,⟨⟨⟨Z512,(R Z7699 u94 94),Z512,Z512⟩,(R (R Z1675 u80 80) u94 94),Z3574,(R (R Z5644 u90 90) u124 124)⟩,⟨Z1008,(R (R (R (R Z2206 u74 74) u98 98) u105 105) u110 110),Z3875,(R Z6833 u68 68)⟩,⟨Z1193,(R u49 Z2579 49),(R Z5007 u93 93),(R (R Z7248 u74 74) u94 94)⟩,⟨Z1419,(R u107 Z3041 107),(R Z5280 u79 79),(R Z7483 u82 82)⟩⟩,⟨⟨⟨(R u16 Z732 16),(R (R Z7777 u94 94) u98 98),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1850,Z3639,(R (R (R Z5729 u93 93) u102 102) u124 124)⟩,⟨(R (R (R (R Z1089 u69 69) u81 81) u86 86) u93 93),(R u43 Z2248 43),(R Z4925 u79 79),(R Z6870 u68 68)⟩,⟨Z1255,(R (R Z2680 u120 120) u124 124),(R (R Z5193 u79 79) u86 86),(R (R Z7402 u82 82) u94 94)⟩,⟨Z1447,(R u63 (R Z3234 u47 47) 63),(R Z5363 u93 93),Z7558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z7618,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u63 Z1582 63),Z3418,(R Z5467 u86 86)⟩,⟨⟨(R Z908 u2 2),(R Z7826 u98 98),(R Z908 u2 2),(R Z908 u2 2)⟩,(R (R Z2043 u101 101) u111 111),Z3760,(R (R Z6760 u68 68) u74 74)⟩,⟨Z1158,(R u49 Z2490 49),(R Z4957 u86 86),(R Z7144 u94 94)⟩,⟨Z1320,(R u56 Z2844 56),(R (R (R Z5236 u79 79) u90 90) u93 93),(R (R Z7435 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u8 Z359 8),(R Z7656 u94 94),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1630,Z3506,(R (R Z5598 u90 90) u93 93)⟩,⟨Z992,Z2080,Z3843,(R Z6803 u68 68)⟩,⟨Z1181,(R u49 Z2526 49),(R (R Z4988 u90 90) u124 124),(R Z7217 u74 74)⟩,⟨Z1387,Z2946,(R (R Z5259 u79 79) u93 93),(R (R Z7459 u82 82) u94 94)⟩⟩,⟨⟨⟨Z565,Z7726,Z565,Z565⟩,Z1742,Z3582,Z5665⟩,⟨Z1024,(R (R u43 Z2225 43) u47 47),Z3883,(R Z6843 u68 68)⟩,⟨Z1201,(R u113 Z2605 113),Z5015,(R (R Z7257 u74 74) u94 94)⟩,⟨Z1423,Z3073,(R (R (R Z5289 u79 79) u102 102) u124 124),(R Z7503 u94 94)⟩⟩,⟨⟨⟨(R u16 Z784 16),(R (R Z7781 u94 94) u98 98),(R u16 Z784 16),(R u16 Z784 16)⟩,Z1863,Z3672,Z5756⟩,⟨Z1096,(R u107 Z2270 107),(R (R Z4929 u79 79) u102 102),(R Z6877 u68 68)⟩,⟨(R (R (R (R Z1301 u73 73) u81 81) u90 90) u93 93),(R u113 Z2714 113),(R (R Z5208 u79 79) u86 86),(R Z7411 u82 82)⟩,⟨Z1468,(R u63 (R u56 Z3269 56) 63),Z5377,Z7574⟩⟩⟩,⟨⟨⟨⟨(R u8 Z159 8),Z7622,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u63 Z1588 63),Z3465,(R Z5476 u86 86)⟩,⟨Z959,Z2049,Z3767,(R (R Z6783 u68 68) u82 82)⟩,⟨Z1162,(R u49 Z2499 49),Z4970,(R (R Z7190 u74 74) u82 82)⟩,⟨Z1324,(R u56 Z2848 56),(R (R Z5240 u79 79) u90 90),(R Z7443 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z371 8) 16),Z7662,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,Z1647,Z3522,(R Z5610 u90 90)⟩,⟨Z998,(R u45 (R u43 Z2103 43) 45),Z3859,(R Z6812 u68 68)⟩,⟨Z1185,(R u49 Z2531 49),(R Z4994 u102 102),(R Z7227 u74 74)⟩,⟨Z1397,Z2962,(R Z5268 u79 79),(R (R Z7468 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u16 Z582 16),(R Z7739 u94 94),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1784,Z3601,(R Z5699 u124 124)⟩,⟨(R (R Z1039 u68 68) u82 82),(R u107 Z2239 107),Z4085,(R (R Z6851 u68 68) u94 94)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R u56 Z2639 56),(R Z5026 u124 124),(R (R Z7261 u74 74) u94 94)⟩,⟨Z1429,Z3077,(R (R Z5316 u86 86) u93 93),Z7526⟩⟩,⟨⟨⟨(R u16 (R u8 Z795 8) 16),(R Z7785 u94 94),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R (R Z1887 u68 68) u98 98),Z3684,Z5774⟩,⟨Z1102,(R u107 Z2277 107),(R (R Z4934 u79 79) u124 124),(R Z7076 u82 82)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u93 93),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R Z5212 u79 79) u86 86),(R Z7415 u82 82)⟩,⟨(R Z1489 u13 13),(R u63 (R u56 Z3273 56) 63),(R Z5409 u124 124),Z7593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z7629,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1603,Z3493,(R (R Z5500 u86 86) u124 124)⟩,⟨(R (R Z983 u67 67) u81 81),(R u56 Z2061 56),Z3800,(R (R Z6789 u68 68) u82 82)⟩,⟨Z1167,(R u113 Z2508 113),(R Z4976 u124 124),(R (R Z7194 u74 74) u82 82)⟩,⟨Z1331,(R u56 Z2856 56),(R (R Z5247 u79 79) u93 93),(R Z7449 u82 82)⟩⟩,⟨⟨⟨Z475,Z7683,Z475,Z475⟩,Z1669,Z3557,(R (R Z5622 u90 90) u124 124)⟩,⟨Z1002,Z2178,Z3863,(R (R Z6820 u68 68) u94 94)⟩,⟨Z1189,(R u113 Z2553 113),(R Z5002 u93 93),(R (R Z7241 u74 74) u98 98)⟩,⟨Z1413,(R u43 Z3002 43),(R Z5272 u79 79),(R Z7477 u82 82)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u80 80),(R Z7772 u94 94),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1840,Z3614,(R Z5711 u93 93)⟩,⟨Z1063,(R u43 Z2243 43),(R Z4921 u79 79),(R (R Z6855 u68 68) u94 94)⟩,⟨Z1232,Z2652,Z5037,(R Z7270 u74 74)⟩,⟨Z1435,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z5343 u90 90),(R Z7535 u94 94)⟩⟩,⟨⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7789 u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z1899 45),Z3715,(R Z5818 u102 102)⟩,⟨Z1110,(R u45 Z2330 45),Z4943,Z7103⟩,⟨Z1312,Z2829,(R (R Z5216 u79 79) u86 86),(R Z7422 u82 82)⟩,⟨Z1524,Z3325,(R (R Z5443 u86 86) u93 93),(R Z7600 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7607,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u63 Z1576 63),Z3357,(R Z5464 u86 86)⟩,⟨⟨Z905,(R Z7794 u94 94),Z905,Z905⟩,(R Z2017 u47 47),Z3756,(R (R Z6751 u68 68) u74 74)⟩,⟨Z1151,(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z4952 u86 86),(R Z7140 u94 94)⟩,⟨Z1317,(R u56 Z2841 56),(R Z5225 u79 79),(R Z7431 u82 82)⟩⟩,⟨⟨⟨(R (R (R (R Z347 u67 67) u69 69) u72 72) u79 79),(R (R Z7653 u94 94) u98 98),(R (R (R (R Z347 u67 67) u69 69) u72 72) u79 79),(R (R (R (R Z347 u67 67) u69 69) u72 72) u79 79)⟩,Z1626,Z3501,(R Z5578 u124 124)⟩,⟨Z989,(R u56 Z2066 56),Z3829,(R Z6800 u68 68)⟩,⟨Z1178,Z2522,(R (R Z4983 u90 90) u102 102),(R (R Z7206 u74 74) u94 94)⟩,⟨Z1383,Z2893,(R Z5253 u79 79),(R (R Z7456 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z7703 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z1677 u80 80) u94 94),Z3575,(R Z5653 u93 93)⟩,⟨Z1009,(R u43 Z2213 43),Z3880,(R Z6834 u68 68)⟩,⟨Z1194,(R u49 Z2588 49),Z5012,(R Z7251 u74 74)⟩,⟨Z1420,(R (R Z3047 u124 124) u127 127),(R (R Z5282 u79 79) u124 124),(R Z7484 u82 82)⟩⟩,⟨⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z7778 u94 94) u98 98),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1853,Z3641,(R Z5738 u93 93)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R u43 Z2250 43),(R (R Z4926 u79 79) u93 93),(R Z6871 u68 68)⟩,⟨Z1275,(R u49 Z2688 49),(R Z5199 u79 79),(R Z7406 u82 82)⟩,⟨Z1456,(R u63 (R Z3235 u47 47) 63),(R Z5368 u93 93),(R Z7569 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z7619,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1584,Z3432,(R Z5468 u86 86)⟩,⟨⟨Z936,Z7847,Z936,Z936⟩,(R (R Z2044 u101 101) u111 111),Z3761,(R (R Z6779 u68 68) u82 82)⟩,⟨Z1159,(R u49 Z2491 49),(R (R Z4958 u86 86) u102 102),Z7159⟩,⟨Z1321,(R u56 Z2845 56),(R (R Z5237 u79 79) u90 90),(R Z7436 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),(R Z7657 u94 94),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,(R u16 Z1631 16),Z3517,(R (R Z5603 u90 90) u93 93)⟩,⟨Z993,(R (R (R Z2098 u72 72) u102 102) u120 120),Z3848,(R Z6806 u68 68)⟩,⟨Z1182,(R u49 Z2528 49),(R Z4991 u93 93),(R (R Z7218 u74 74) u94 94)⟩,⟨Z1388,Z2949,(R (R (R Z5260 u79 79) u93 93) u102 102),(R (R Z7460 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u16 Z576 16),(R (R Z7734 u94 94) u98 98),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1748,Z3585,Z5667⟩,⟨Z1033,(R u107 Z2228 107),Z3884,(R Z6844 u68 68)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R u113 Z2614 113),Z5016,(R (R (R Z7258 u74 74) u94 94) u98 98)⟩,⟨Z1425,Z3074,(R Z5298 u79 79),Z7517⟩⟩,⟨⟨⟨(R u16 (R u8 Z785 8) 16),(R Z7782 u94 94),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,Z1869,Z3675,(R Z5762 u102 102)⟩,⟨Z1097,(R u107 Z2272 107),(R Z4930 u79 79),(R (R Z7044 u74 74) u94 94)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R u113 Z2720 113),(R (R (R Z5209 u79 79) u86 86) u90 90),(R Z7412 u82 82)⟩,⟨Z1471,(R u63 Z3270 63),(R Z5379 u124 124),Z7577⟩⟩⟩,⟨⟨⟨⟨(R u8 Z160 8),Z7623,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u63 Z1591 63),Z3488,(R (R Z5478 u86 86) u124 124)⟩,⟨Z960,(R u56 Z2052 56),Z3769,(R (R (R Z6784 u68 68) u82 82) u94 94)⟩,⟨Z1163,(R u49 Z2505 49),(R Z4971 u102 102),(R (R Z7191 u74 74) u82 82)⟩,⟨Z1325,(R u56 Z2852 56),(R (R Z5241 u79 79) u90 90),(R (R Z7444 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u16 (R u8 Z373 8) 16),Z7663,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,Z1656,Z3540,(R Z5611 u90 90)⟩,⟨Z999,Z2155,Z3860,(R Z6813 u68 68)⟩,⟨Z1186,(R u49 Z2532 49),Z4996,(R (R Z7229 u74 74) u94 94)⟩,⟨Z1407,(R Z2968 u62 62),(R (R Z5269 u79 79) u102 102),(R Z7474 u82 82)⟩⟩,⟨⟨⟨Z589,(R Z7740 u94 94),Z589,Z589⟩,(R u43 Z1789 43),Z3608,(R Z5708 u93 93)⟩,⟨(R Z1040 u68 68),(R u107 Z2240 107),Z4087,(R (R Z6852 u68 68) u94 94)⟩,⟨(R u56 Z1219 56),(R u56 Z2645 56),(R Z5030 u102 102),(R (R Z7262 u74 74) u94 94)⟩,⟨Z1432,Z3078,(R Z5317 u86 86),Z7527⟩⟩,⟨⟨⟨(R u16 (R u8 Z797 8) 16),(R Z7786 u94 94),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,(R (R Z1889 u68 68) u98 98),Z3707,(R Z5780 u124 124)⟩,⟨Z1104,(R u45 Z2300 45),(R Z4937 u86 86),(R Z7078 u82 82)⟩,⟨Z1309,Z2787,(R (R Z5213 u79 79) u86 86),(R Z7417 u82 82)⟩,⟨(R Z1490 u13 13),(R u56 Z3281 56),(R Z5426 u86 86),(R Z7597 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z7634 u94 94),Z300,Z300⟩,(R (R (R Z1621 u79 79) u93 93) u127 127),Z3495,(R Z5521 u93 93)⟩,⟨(R Z984 u81 81),(R u8 Z2062 8),Z3823,(R (R Z6790 u68 68) u82 82)⟩,⟨Z1173,(R u113 Z2511 113),(R Z4979 u90 90),(R (R Z7196 u74 74) u82 82)⟩,⟨Z1360,(R u56 Z2857 56),(R Z5248 u79 79),(R Z7451 u82 82)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u14 14),Z7691,(R (R Z480 u2 2) u14 14),(R (R Z480 u2 2) u14 14)⟩,(R (R Z1672 u80 80) u94 94),Z3559,(R (R Z5625 u90 90) u102 102)⟩,⟨Z1003,Z2179,Z3864,(R Z6823 u68 68)⟩,⟨Z1190,Z2575,(R Z5003 u93 93),(R Z7242 u74 74)⟩,⟨Z1414,(R u63 (R u43 Z3005 43) 63),(R (R Z5274 u79 79) u124 124),(R Z7478 u82 82)⟩⟩,⟨⟨⟨(R (R Z615 u68 68) u74 74),(R Z7774 u94 94),(R (R Z615 u68 68) u74 74),(R (R Z615 u68 68) u74 74)⟩,Z1841,Z3619,(R Z5712 u93 93)⟩,⟨Z1064,(R u43 Z2244 43),(R (R Z4922 u79 79) u86 86),(R Z6857 u68 68)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z2675 u120 120) u124 124),Z5042,(R Z7286 u74 74)⟩,⟨Z1438,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z5347 u90 90),(R Z7536 u94 94)⟩⟩,⟨⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7790 u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1949,Z3716,(R Z5823 u102 102)⟩,⟨Z1113,(R u45 Z2331 45),(R Z4944 u102 102),Z7108⟩,⟨Z1313,(R (R Z2834 u120 120) u127 127),(R (R Z5217 u79 79) u86 86),(R (R Z7425 u82 82) u94 94)⟩,⟨(R Z1540 u14 14),Z3326,(R Z5449 u86 86),(R Z7601 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7608,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u63 Z1579 63),Z3359,(R (R Z5465 u86 86) u102 102)⟩,⟨⟨(R Z906 u2 2),(R Z7795 u94 94),(R Z906 u2 2),(R Z906 u2 2)⟩,(R Z2020 u47 47),Z3758,(R (R (R Z6755 u68 68) u74 74) u94 94)⟩,⟨Z1152,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z4955 u86 86) u93 93),(R Z7141 u94 94)⟩,⟨Z1318,(R u56 Z2842 56),(R Z5230 u79 79),(R Z7432 u82 82)⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u79 79),(R Z7654 u94 94),(R (R (R (R Z348 u67 67) u69 69) u72 72) u79 79),(R (R (R (R Z348 u67 67) u69 69) u72 72) u79 79)⟩,Z1627,Z3503,(R Z5588 u90 90)⟩,⟨Z990,(R u56 (R u8 Z2068 8) 56),Z3830,(R Z6801 u68 68)⟩,⟨Z1179,(R u49 Z2524 49),(R Z4985 u90 90),(R Z7215 u74 74)⟩,⟨Z1384,(R u49 Z2902 49),(R (R Z5255 u79 79) u124 124),(R (R Z7457 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R Z7704 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u49 (R u1 Z1688 1) 49),Z3578,(R Z5658 u93 93)⟩,⟨Z1020,(R u43 Z2222 43),Z3881,(R (R Z6839 u68 68) u94 94)⟩,⟨Z1197,(R u113 Z2602 113),(R Z5013 u102 102),(R Z7253 u74 74)⟩,⟨Z1421,Z3067,(R (R Z5286 u79 79) u102 102),(R Z7485 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z7779 u94 94) u98 98),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,Z1856,Z3654,(R (R Z5744 u93 93) u124 124)⟩,⟨(R (R (R (R Z1093 u69 69) u81 81) u86 86) u93 93),(R u43 Z2252 43),(R Z4927 u79 79),(R Z6872 u68 68)⟩,⟨Z1276,(R u49 Z2694 49),(R Z5203 u79 79),(R Z7407 u82 82)⟩,⟨(R (R Z1461 u90 90) u124 124),(R u63 (R Z3236 u47 47) 63),Z5373,Z7570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7620,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u63 Z1585 63),Z3439,(R (R Z5470 u86 86) u124 124)⟩,⟨Z957,(R (R Z2046 u101 101) u111 111),Z3762,(R (R Z6780 u68 68) u82 82)⟩,⟨Z1160,(R u49 Z2492 49),(R Z4961 u86 86),Z7166⟩,⟨Z1322,(R u56 Z2846 56),(R (R Z5238 u79 79) u90 90),(R Z7438 u82 82)⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),(R Z7658 u94 94),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,(R u16 Z1637 16),Z3519,(R Z5608 u90 90)⟩,⟨Z995,(R (R (R Z2099 u72 72) u102 102) u120 120),Z3854,(R Z6808 u68 68)⟩,⟨Z1183,(R u49 Z2529 49),Z4992,(R Z7221 u74 74)⟩,⟨Z1394,Z2950,(R (R Z5262 u79 79) u93 93),(R Z7464 u82 82)⟩⟩,⟨⟨⟨(R u16 Z577 16),(R Z7736 u94 94),(R u16 Z577 16),(R u16 Z577 16)⟩,(R Z1754 u2 2),Z3591,(R Z5669 u124 124)⟩,⟨(R (R Z1036 u68 68) u82 82),(R u107 Z2229 107),Z3885,(R (R (R Z6849 u68 68) u94 94) u98 98)⟩,⟨(R u56 Z1214 56),Z2628,(R Z5018 u124 124),(R (R Z7259 u74 74) u94 94)⟩,⟨Z1426,Z3075,(R (R Z5300 u79 79) u124 124),(R Z7522 u94 94)⟩⟩,⟨⟨⟨(R u16 (R u8 Z786 8) 16),(R Z7783 u94 94),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z1880,Z3677,(R Z5763 u102 102)⟩,⟨Z1099,(R u107 Z2273 107),(R Z4931 u79 79),(R Z7069 u82 82)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u90 90),Z2734,(R (R Z5210 u79 79) u86 86),(R Z7413 u82 82)⟩,⟨Z1477,(R u63 Z3271 63),(R Z5387 u124 124),Z7582⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z7626,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u63 Z1592 63),Z3489,(R (R Z5483 u86 86) u102 102)⟩,⟨Z962,(R u8 Z2053 8),Z3773,(R (R Z6787 u68 68) u82 82)⟩,⟨Z1164,(R u113 Z2506 113),Z4973,(R (R Z7192 u74 74) u82 82)⟩,⟨Z1326,(R u56 Z2853 56),(R (R Z5242 u79 79) u90 90),(R Z7447 u82 82)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z7678,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1658,Z3553,(R Z5612 u90 90)⟩,⟨Z1000,Z2175,Z3861,(R Z6814 u68 68)⟩,⟨Z1187,(R u113 Z2549 113),Z4997,(R (R Z7239 u74 74) u94 94)⟩,⟨Z1408,(R Z2971 u62 62),(R Z5270 u79 79),(R Z7475 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R (R Z7769 u94 94) u98 98),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,(R u107 Z1815 107),Z3609,(R (R Z5709 u93 93) u102 102)⟩,⟨(R (R Z1041 u68 68) u82 82),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z4101,(R (R Z6853 u68 68) u94 94)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R u56 Z2646 56),(R Z5031 u102 102),(R (R Z7263 u74 74) u94 94)⟩,⟨Z1433,(R u63 (R u45 Z3121 45) 63),(R Z5322 u86 86),(R (R Z7532 u94 94) u98 98)⟩⟩,⟨⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7787 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z1892 45),Z3708,(R Z5789 u102 102)⟩,⟨Z1106,(R u45 Z2309 45),(R Z4939 u90 90),(R Z7086 u94 94)⟩,⟨Z1310,(R u63 (R u56 Z2795 56) 63),(R (R (R Z5214 u79 79) u86 86) u102 102),(R Z7418 u82 82)⟩,⟨Z1520,(R u126 Z3306 126),(R (R Z5433 u86 86) u90 90),(R (R Z7598 u94 94) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z305 8),Z7646,(R u8 Z305 8),(R u8 Z305 8)⟩,(R (R (R Z1622 u79 79) u93 93) u127 127),Z3496,(R Z5532 u93 93)⟩,⟨(R (R Z985 u67 67) u81 81),(R u56 Z2063 56),Z3826,(R (R Z6792 u68 68) u82 82)⟩,⟨Z1175,(R u113 Z2512 113),(R (R Z4980 u90 90) u93 93),(R (R Z7199 u74 74) u82 82)⟩,⟨Z1361,(R u56 Z2864 56),(R Z5249 u79 79),(R (R Z7453 u82 82) u94 94)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u14 14),(R Z7697 u94 94),(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,(R Z1673 u94 94),Z3564,(R (R Z5627 u90 90) u102 102)⟩,⟨Z1004,(R (R (R (R Z2203 u74 74) u98 98) u105 105) u110 110),Z3866,(R Z6825 u68 68)⟩,⟨Z1191,(R u49 Z2576 49),(R (R Z5004 u93 93) u102 102),(R Z7246 u74 74)⟩,⟨Z1416,(R u43 Z3009 43),(R (R Z5277 u79 79) u102 102),(R Z7479 u82 82)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u80 80),(R Z7775 u94 94),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,Z1847,Z3620,(R (R Z5722 u93 93) u124 124)⟩,⟨Z1065,(R u43 Z2245 43),(R Z4923 u79 79),(R (R Z6863 u68 68) u98 98)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z2676 u120 120) u124 124),(R Z5044 u124 124),(R Z7398 u82 82)⟩,⟨Z1444,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z5349 u90 90) u124 124),(R Z7537 u94 94)⟩⟩,⟨⟨⟨Z894,(R Z7791 u94 94),Z894,Z894⟩,Z1960,Z3719,(R Z6005 u68 68)⟩,⟨Z1148,(R u45 Z2334 45),Z4946,(R Z7109 u94 94)⟩,⟨Z1314,(R (R Z2835 u120 120) u127 127),(R (R (R Z5219 u79 79) u86 86) u124 124),(R Z7426 u82 82)⟩,⟨(R Z1541 u62 62),Z3328,(R (R Z5454 u86 86) u93 93),(R Z7602 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13390 ok13390)
