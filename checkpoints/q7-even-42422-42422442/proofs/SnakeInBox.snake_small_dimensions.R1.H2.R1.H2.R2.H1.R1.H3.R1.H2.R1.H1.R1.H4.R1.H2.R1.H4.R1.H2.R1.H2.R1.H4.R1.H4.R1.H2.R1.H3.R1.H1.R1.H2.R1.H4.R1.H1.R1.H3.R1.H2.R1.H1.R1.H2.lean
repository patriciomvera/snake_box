import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 107762877497404) (lf 57349)) (node (lf 34637904994347) (lf 109964249628744) (lf 34637904994347) (lf 34637904994347)) (node (lf 7181279307) (lf 7379562422871689527354) (lf 7181279307) (lf 7181279307)) (node (lf 1117024664621465800) (lf 1044951123838697520) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885787659) (lf 3211591) (lf 1153049059096592422) (lf 2885787659)) (node (lf 34638307680295) (lf 900819985864507432) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 7674485120582419595272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 3309941) (lf 140750239547452) (lf 1237015)) (node (lf 173727132655674) (lf 1135007173199233078) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711885001) (lf 1004399483322499084) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 1044923083876270092) (lf 16712114405) (lf 16712114405))) (node (node (lf 30239724216359) (lf 116561319460910) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 1008911876090232878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 17181696160) (lf 1876069) (lf 1876069)) (node (lf 68727732084797) (lf 855780690384781332) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1044949473497514064) (lf 1204363)) (node (lf 61026049777679) (lf 136352529055820) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1116994970222952506) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 950373882933149752) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482449645572) (lf 3391829) (lf 7674647272159237783600) (lf 1207006482449645572)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1135043453861691468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 140748226887688) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165808402568) (lf 3506557) (lf 140753461166140) (lf 101165808402568)) (node (lf 4228341815) (lf 1116998272247857216) (lf 4228341815) (lf 4228341815)) (node (lf 1728667) (lf 1004396184921784334) (lf 1728667) (lf 1728667)) (node (lf 16712130743) (lf 801728704132038670) (lf 16712130743) (lf 16712130743))) (node (node (lf 31339370061863) (lf 954863182198259747) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 1135020364117164078) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 950352991003951142) (lf 15906676933) (lf 15906676933)) (node (lf 210014909153390) (lf 1071946882005975076) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 12886352044) (lf 1135030259721961507) (lf 12886352044) (lf 12886352044)) (node (lf 131405666967751) (lf 8265042170506912530496) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590573) (lf 17180549180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597698182) (lf 3162467) (lf 1153025970023153712) (lf 9597698182)) (node (lf 12953526455) (lf 1008919572671741992) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 1004379691844468744) (lf 581655) (lf 581655)) (node (lf 9445818463007429755056) (lf 7231916385199915925512) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10738679948) (lf 107214866432040) (lf 8781713142954398154832) (lf 10738679948)) (node (lf 1581121) (lf 1008922876307046484) (lf 1581121) (lf 1581121)) (node (lf 193520556802136) (lf 122606955347988) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775456441) (lf 7674638246268285353998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400875) (lf 102265520750650) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 8855274924974350483510) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 950357389318963242) (lf 15638257831) (lf 15638257831)) (node (lf 1157563659344281792) (lf 801734202898137130) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13355786375) (lf 3244349) (lf 1153049058962374692) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 131952938975272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192783) (lf 9298113881832055013440) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 140751650029648) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023080049508360) (lf 3309933) (lf 1062947375842558002) (lf 1225023080049508360)) (node (lf 67624059232299) (lf 11543347246) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 936823494854443016) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 8560145008904202862600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 105564659515427) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 1080963973643681838) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 122607358967856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615731) (lf 1153029266276384782) (lf 8389615731) (lf 8389615731))) (node (node (lf 97318390292621) (lf 1135014320964337722) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 1008906378532192310) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 1071979318270083114) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3416479) (lf 1071953479075741744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 130852622024764) (lf 155659)) (node (lf 26941189316623) (lf 1008916278633300040) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 8265006138411358617658) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 1071979318672736304) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3424585) (lf 1153018273038991402) (lf 9597722763)) (node (lf 105015777091763) (lf 1008906378532012072) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 9298276015816687157320) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 747685508200841224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237139) (lf 3408249) (lf 140750642249788) (lf 1237139)) (node (lf 173731159187514) (lf 927843789363068986) (lf 173731159187514) (lf 173731159187514)) (node (lf 1007709) (lf 950363984375562252) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 1153012773467504652) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120682653817520134) (lf 136347495284771) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 109956263641134) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 950356289404665892) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 129749620326420) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 140751448309840) (lf 7158066364012550996100)) (node (lf 35737416622121) (lf 1008919579315667022) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 9298086856935755857978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 1071979319209607224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3490135) (lf 9002839867066505691184) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1008911876090232872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551708356) (lf 9150593980134220103758) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303419347153) (lf 738665109706276872) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972878685320429704) (lf 3408255) (lf 1153029269497610302) (lf 972878685320429704)) (node (lf 516155) (lf 1080973873275338824) (lf 516155) (lf 516155)) (node (lf 1126021966727823514) (lf 122605076447246) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2039929) (lf 936836692953399310) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 1080987063388209198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1004403883113906214) (lf 15369543845) (lf 15369543845)) (node (lf 1720442135784570942) (lf 801732003874881574) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 792723698397610020) (lf 13221601413)) (node (lf 16107700401) (lf 1117024662070427760) (lf 16107700401) (lf 16107700401)) (node (lf 8781650092566125297862) (lf 1008911876090331200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 1004410481794383934) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13825597574) (lf 3309923) (lf 8560226095687728234544) (lf 13825597574)) (node (lf 136902151184567) (lf 1080980466318344232) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 950349690455752712) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 7674647250169005228040) (lf 7852679219) (lf 7852679219))) (node (node (lf 1310860) (lf 123156241842216) (lf 8781713156148537688168) (lf 1310860)) (node (lf 35738222010417) (lf 1117015864433901664) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345375905) (lf 122608297689108) (lf 141302345375905) (lf 141302345375905)) (node (lf 136905641238713) (lf 1153018271159943182) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10994736881380117200906) (lf 954865381221621818) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135164195684672269221896) (lf 864791189114060854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 122606955495466) (lf 16577781927) (lf 16577781927)) (node (lf 9482761497348356702400) (lf 936842191719497770) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 8560081975002093977638) (lf 11208417415)) (node (lf 16443187365) (lf 102258474074152) (lf 16443187365) (lf 16443187365)) (node (lf 62127843418185) (lf 9150666030031676768320) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 140753059340392) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023082331209736) (lf 3244399) (lf 882806686598266936) (lf 1225023082331209736)) (node (lf 94905178124558541550665754) (lf 131952938975278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 1044957718224109576) (lf 5973385289) (lf 5973385289)) (node (lf 13724918087124272316500) (lf 8707800026287440527368) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1368227) (lf 11544059980) (lf 1368227) (lf 1368227)) (node (lf 869299194036617376) (lf 900822184887795758) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876163) (lf 14161281084) (lf 1876163) (lf 1876163)) (node (lf 1007723) (lf 1153051256509267982) (lf 1007723) (lf 1007723))) (node (node (lf 130303739125901) (lf 107215269232704) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 7822347328837284118582) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205353373736) (lf 140752455024682) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178765) (lf 855781796473192498) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 936853186835775550) (lf 1138821)) (node (lf 61026184060943) (lf 1117002671837872200) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 7822320309438543102010) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 140752455073840) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3457357) (lf 1044928579018129450) (lf 11476787339)) (node (lf 135802505339063) (lf 864793387331960872) (lf 135802505339063) (lf 135802505339063)) (node (lf 679955) (lf 1080980466318344268) (lf 679955) (lf 679955)) (node (lf 141303419363565) (lf 828750301493657608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159239) (lf 3539321) (lf 1098992666072973372) (lf 12282159239)) (node (lf 35738356244527) (lf 1116994973712973882) (lf 35738356244527) (lf 35738356244527)) (node (lf 614427) (lf 1071979316256817164) (lf 614427) (lf 614427)) (node (lf 991351) (lf 140746884087820) (lf 991351) (lf 991351))) (node (node (lf 126456052375714) (lf 837769597188259894) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681115941660810297348) (lf 1135017065582231598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 116009483075620) (lf 7852564549) (lf 7852564549)) (node (lf 141304224768237) (lf 792723705108496420) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 140753058922600) (lf 2483101701)) (node (lf 62126769446959) (lf 1008922877850550356) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197523471) (lf 9298113878533520130106) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144652) (lf 116011630624828) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 385039) (lf 3318163) (lf 936845484885508144) (lf 385039)) (node (lf 66524816023607) (lf 954873077803057192) (lf 66524816023607) (lf 66524816023607)) (node (lf 729171) (lf 9298167936022699835476) (lf 729171) (lf 729171)) (node (lf 141303419314353) (lf 6494001586253917896712) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 221195) (lf 3539327) (lf 1153051259730493502) (lf 221195)) (node (lf 516143) (lf 116559775957068) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 1044957718626762766) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164312) (lf 140748226936846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727649128485) (lf 1135014320695902262) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 1135039055815114798) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 1004410480183771174) (lf 7986815079) (lf 7986815079)) (node (lf 141304224686305) (lf 882796797167697958) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 1153018272636338212) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 100067101294632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 7822347334334842257472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856929871) (lf 1062972120357503038) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435940877) (lf 3228009) (lf 1153035865627951152) (lf 5435940877)) (node (lf 2039993) (lf 1117015860944044072) (lf 2039993) (lf 2039993)) (node (lf 1728711) (lf 1004396184519131144) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 1153022668803866632) (lf 16846332147) (lf 16846332147))) (node (node (lf 157234323701774) (lf 138546786926627) (lf 1153052362329145452) (lf 157234323701774)) (node (lf 1441187619047669808) (lf 1135043457082949752) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564843680) (lf 129757338238996) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445854497302812360920) (lf 1062927584633257998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 129204227498123) (lf 1080971125435793466) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 9150449851752004452406) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 1004410480452206634) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 801737501433020464) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2751537159) (lf 3522881) (lf 936839987327369254) (lf 2751537159)) (node (lf 16376021156) (lf 113254932529192) (lf 16376021156) (lf 16376021156)) (node (lf 7583965261) (lf 954873077803089992) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 140753327874156) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 3457393) (lf 140749836877880) (lf 3422740499)) (node (lf 105015911276699) (lf 864791195556511798) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 140752454746120) (lf 8120901705) (lf 8120901705)) (node (lf 16712114419) (lf 1153049057083326472) (lf 16712114419) (lf 16712114419))) (node (node (lf 1315073083908046852) (lf 107214597963822) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1153027619828400288) (lf 1008908577555300398) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892547) (lf 116012436684880) (lf 1892547) (lf 1892547)) (node (lf 16980599027) (lf 96767761055764) (lf 16980599027) (lf 16980599027))) (node (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 8265096208204882935862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 122607358148656) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 140749435043890) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1098982773421408318) (lf 1138823)) (node (lf 34637770743823) (lf 116561319460940) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 9298059835337991585850) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 1071979318806954034) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 8707718980185845383210) (lf 7453250302387237781643)) (node (lf 105015642841239) (lf 1008908577555300392) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 1117015860944044108) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1044923083607834632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416458889) (lf 3391869) (lf 140753058463804) (lf 12416458889)) (node (lf 4362592311) (lf 927847087897952320) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 122606285078542) (lf 2056415) (lf 2056415)) (node (lf 974951) (lf 1153052355886694412) (lf 974951) (lf 974951))) (node (node (lf 26940786663461) (lf 107214598144054) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404162) (lf 138546787221550) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 1044957720103157796) (lf 16443580645) (lf 16443580645)) (node (lf 140754468946164) (lf 882795697656070180) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 140753461575790) (lf 4630618117)) (node (lf 7583703081) (lf 1080987066810892384) (lf 7583703081) (lf 7583703081)) (node (lf 12322920481182758518798) (lf 9150666026733141884986) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104127639725) (lf 129756532932668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723147) (lf 3473761) (lf 1098975073886765104) (lf 5301723147)) (node (lf 11511308769138242404392) (lf 123151745384488) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680007) (lf 9150666047623862812768) (lf 680007) (lf 680007)) (node (lf 9445818464107210014896) (lf 1153012773199069192) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1532059) (lf 100059182333987) (lf 1153055658179723332) (lf 1532059)) (node (lf 105565935583414) (lf 138550008840268) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827023) (lf 140751649488910) (lf 1827023) (lf 1827023)) (node (lf 141303956300021) (lf 765690006005432334) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31339370061833) (lf 878307492936286266) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 837769591349788726) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 141303956250817) (lf 1071947981517602854) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 936838887815741476) (lf 4765048839)) (node (lf 12282388627) (lf 11543347240) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 9298086860234290741312) (lf 5436465229) (lf 5436465229)) (node (lf 7449960495) (lf 140752455188542) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288440841) (lf 3178861) (lf 8781713125362212110384) (lf 3288440841)) (node (lf 34638710399019) (lf 1135043453861691432) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 1004403881100640264) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 1062924286098374664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075617) (lf 100067102187574) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744825) (lf 100060658843694) (lf 141300197744825) (lf 141300197744825)) (node (lf 827427) (lf 122606687879206) (lf 827427) (lf 827427)) (node (lf 9445854497302006923448) (lf 7674701296663068655630) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1053936882281627786) (lf 1116999922454822970) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 8855337975369133785142) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1044957720505810986) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293443) (lf 882802294725836848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13490004101) (lf 3227973) (lf 140748628918310) (lf 13490004101)) (node (lf 31339772796967) (lf 136347495284776) (lf 31339772796967) (lf 31339772796967)) (node (lf 7584096337) (lf 8265069196502723313736) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 7674476113383164837896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243039678052057092) (lf 3178869) (lf 8560226100085774745656) (lf 1243039678052057092)) (node (lf 1126004372998078618) (lf 954863188104085558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777877) (lf 1004392886252634124) (lf 1777877) (lf 1777877)) (node (lf 139104933028069) (lf 747685508469276684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11611185285) (lf 107215269134382) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 900825483422728238) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 129757338665068) (lf 1925283) (lf 1925283)) (node (lf 16846250171) (lf 127554087092244) (lf 16846250171) (lf 16846250171))) (node (node (lf 1062946280693907596) (lf 1116999922857476160) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443769480) (lf 9150593966940080570422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 1004410480854859824) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522833) (lf 1044936279357980728) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 114359947362364) (lf 90117)) (node (lf 26941189349391) (lf 927851487487967304) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 864793388137316410) (lf 5167996939) (lf 5167996939)) (node (lf 1117024664621449416) (lf 1044957720908464176) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 2885804043) (lf 3293511) (lf 1153052357631524902) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 100060658843688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329751240) (lf 9150593976835685220424) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722499121) (lf 1152999579059339272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 188435) (lf 3342709) (lf 936856480001851452) (lf 188435)) (node (lf 1423205656265465914) (lf 864793394579767354) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777865) (lf 1004400582834143244) (lf 1777865) (lf 1777865)) (node (lf 16712114389) (lf 1098966279404814348) (lf 16712114389) (lf 16712114389))) (node (node (lf 88858040197222780681601030) (lf 123156241842222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 1080969471201902638) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 1004393987374891044) (lf 7315726437) (lf 7315726437)) (node (lf 68727329366077) (lf 936845484885409812) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1062963872007028816) (lf 1335435)) (node (lf 61027123585039) (lf 138549404860492) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947140) (lf 1135009369000869946) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1004417078461595704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 3473749) (lf 828759092486406192) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 105558217064488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 8855392031758801862734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 6125057697579801018376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118757994446984) (lf 3539325) (lf 140753863868476) (lf 118757994446984)) (node (lf 4228341815) (lf 1135012670757371968) (lf 4228341815) (lf 4228341815)) (node (lf 2056395) (lf 1004399483456716814) (lf 2056395) (lf 2056395)) (node (lf 16577880247) (lf 828750301896310798) (lf 16577880247) (lf 16577880247))) (node (node (lf 26940786663433) (lf 954863182198366262) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1008922871206674478) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1004396186532397094) (lf 15906676901) (lf 15906676901)) (node (lf 210014909153342) (lf 140748495519780) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 1153012775078117412) (lf 11074084997)) (node (lf 131954281685164) (lf 1135030262339436640) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858267791) (lf 8855337980866691924032) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416036) (lf 17181597756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113259295359110) (lf 3195235) (lf 7674728336952530599984) (lf 113259295359110)) (node (lf 1515703) (lf 1080977167783411752) (lf 1515703) (lf 1515703)) (node (lf 974871) (lf 1004380791356112904) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 7674638242969750470664) (lf 1990771) (lf 1990771))) (node (node (lf 1310874) (lf 105564055535656) (lf 1153051260938453072) (lf 1310874)) (node (lf 35738356260921) (lf 1080980470345105492) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802128) (lf 116010288283668) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956283625) (lf 8707655914397899292686) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10994520702000933650442) (lf 107214866579514) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 9150422830154240180278) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 950360687853895722) (lf 16577847527) (lf 16577847527)) (node (lf 1157563659344150720) (lf 828755800662409258) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 765703200144965670) (lf 10134610055)) (node (lf 12416606373) (lf 136350985551912) (lf 12416606373) (lf 12416606373)) (node (lf 6510223439) (lf 8855446067257749012544) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 140752455336016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457404407816) (lf 3342701) (lf 140749434224690) (lf 10035389090457404407816)) (node (lf 34638576115755) (lf 113261241024558) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 1153025967338799112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 105564660326464) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 1116992771199516718) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 122607493185586) (lf 1892581) (lf 1892581)) (node (lf 8389615723) (lf 8781587005880947834894) (lf 8389615723) (lf 8389615723))) (node (node (lf 130304007577771) (lf 900827140743299136) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 1080963973643862070) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 1098994318964588586) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3449251) (lf 1098975076840013872) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 3440927) (lf 134151156957244) (lf 548875)) (node (lf 61026184060967) (lf 1008916274136809539) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053955576127045770) (lf 8855301948771138011194) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 1098994319367241776) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3457353) (lf 8707664936990316838954) (lf 10403029131)) (node (lf 101717107957927) (lf 1080963973643681832) (lf 101717107957927) (lf 101717107957927)) (node (lf 131956429430984) (lf 1008919572671742028) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488242360368) (lf 765699906710355976) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237127) (lf 3424633) (lf 1044949469739221052) (lf 1237127)) (node (lf 173731159212093) (lf 954865387127341114) (lf 173731159212093) (lf 173731159212093)) (node (lf 761883) (lf 1004407179904008204) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 7674638245168773726220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120685952352403462) (lf 136352529055790) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 927851479636181038) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 1004399484933111844) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 17180360724) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1062977066146562152) (lf 1089541)) (node (lf 3288719401) (lf 1080977173353726030) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114897932) (lf 8265096210403906191418) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 140751649833016) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 122891) (lf 3359067) (lf 1153022671488221232) (lf 122891)) (node (lf 9076653869361651826838) (lf 1080969471201902632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154915848402) (lf 9298167932724164952142) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419347121) (lf 7674584199774221926408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118759605141640) (lf 3441023) (lf 8560226103384309628990) (lf 118759605141640)) (node (lf 4228309039) (lf 1117002670294368328) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1004407180038225934) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 1062937482520002574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241161) (lf 1080963977066709046) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 1117015860944044078) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 116009617293350) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751857) (lf 828753601639153702) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 131954281685164) (lf 1135039060579942512) (lf 131954281685164) (lf 131954281685164)) (node (lf 8191291231262545068174) (lf 1080969471202000960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 950373883335802942) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 113259295359110) (lf 3342691) (lf 8707800048277673082928) (lf 113259295359110)) (node (lf 16711622839) (lf 1117009263874179112) (lf 16711622839) (lf 16711622839)) (node (lf 1777863) (lf 1004392885984198664) (lf 1777863) (lf 1777863)) (node (lf 7986896947) (lf 828737102253850632) (lf 7986896947) (lf 7986896947))) (node (node (lf 157231907782670) (lf 123151745310760) (lf 1153051262549065832) (lf 157231907782670)) (node (lf 11806208975238779568176) (lf 1135030262943416416) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564909264) (lf 122608700391444) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303956185305) (lf 7010591488410552565774) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 90068884532267569981440010) (lf 954870335869190202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754491495030974873608) (lf 7822284278442500816950) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15503777959) (lf 950363986388828202) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1044928582776586282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 1153018272770555942) (lf 13356032135)) (node (lf 12349489316) (lf 105557411610664) (lf 12349489316) (lf 12349489316)) (node (lf 5436448841) (lf 9298239982621621616704) (lf 5436448841) (lf 5436448841)) (node (lf 131957436268750) (lf 140753059438696) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1204243) (lf 3285391) (lf 936849882932019256) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 136350985551918) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 1062972116733624328) (lf 8120901717) (lf 8120901717)) (node (lf 13724936101522781798484) (lf 8781587002582412951560) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1400995) (lf 13087637580) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 102259682132014) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 14966587452) (lf 1876131) (lf 1876131)) (node (lf 1007675) (lf 9003083042754686468110) (lf 1007675) (lf 1007675))) (node (node (lf 97318390243469) (lf 927848738507571264) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 8265069186607118663734) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803303) (lf 1004400585250062384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 936846589766008882) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1044939577892864062) (lf 1204357)) (node (lf 34637770743847) (lf 1135017070347386952) (lf 34637770743847) (lf 34637770743847)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1004403883919212594) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3490125) (lf 1062942977796046890) (lf 13624270987)) (node (lf 101717107859607) (lf 102259682132008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 1117009263874179148) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 87970057519112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805764233) (lf 3187075) (lf 140751447654460) (lf 10805764233)) (node (lf 4362592315) (lf 1135009372222488634) (lf 4362592315) (lf 4362592315)) (node (lf 1007643) (lf 1099000914021089292) (lf 1007643) (lf 1007643)) (node (lf 8121147495) (lf 1153025967607234572) (lf 8121147495) (lf 8121147495))) (node (node (lf 126455045701766) (lf 878307492667850806) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 116553870311470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 122606552842276) (lf 7852564517) (lf 7852564517)) (node (lf 139105067245805) (lf 828752502127525924) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 1071986464424575084) (lf 4630585349)) (node (lf 7583703087) (lf 1080980471888609364) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551622) (lf 8855446063959214129210) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13429788191944845590604) (lf 116012436029500) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 647183) (lf 3375457) (lf 1044931877553012784) (lf 647183)) (node (lf 66524279136297) (lf 1008916274136809512) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 9150666041026793046100) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 747672308961034248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 483355) (lf 100066497421366) (lf 8560226106682844512324) (lf 483355)) (node (lf 106115691405495) (lf 123156845822028) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369941) (lf 1062972117136277518) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466033208) (lf 1153011674090078222) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833158153) (lf 864793387331960867) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 1135043453861691438) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 1004417077253636134) (lf 7047274567) (lf 7047274567)) (node (lf 141304224686273) (lf 936839992696242214) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617319431) (lf 3227961) (lf 828752495416639524) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 102266124582952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 8265069192104676802624) (lf 1712209) (lf 1712209)) (node (lf 62129856897103) (lf 1071979319612260414) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288457225) (lf 3260777) (lf 8707908134668730171440) (lf 3288457225)) (node (lf 16711688377) (lf 1135030259721961512) (lf 16711688377) (lf 16711688377)) (node (lf 2023635) (lf 950356287525617672) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288063580033433614) (lf 138549404860456) (lf 1153055660864077932) (lf 1288063580033433614)) (node (lf 1441187618913452080) (lf 837769590141796398) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 17181696020) (lf 843877) (lf 843877)) (node (lf 9445854497302812360888) (lf 1071934784022216718) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 129205167022219) (lf 1116994970222805027) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595147973) (lf 9298023804341949300790) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500754985) (lf 950373881993625642) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 828759099197292592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282953) (lf 3547567) (lf 1044926379994873894) (lf 4899282953)) (node (lf 16376070308) (lf 116553870065704) (lf 16376070308) (lf 16376070308)) (node (lf 62128917192777) (lf 1008916274136842312) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 140753462091886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3482023) (lf 7674701319752812838968) (lf 12013723795)) (node (lf 102816351084699) (lf 900819992575541302) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 1004380791624548364) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 1153051256106614792) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1315106069458231330) (lf 102259078152238) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 565315) (lf 1080966172666970158) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 122609506451536) (lf 1892515) (lf 1892515)) (node (lf 16980599019) (lf 10737909780) (lf 16980599019) (lf 16980599019))) (node (node (lf 792728653582860428) (lf 1008913531800387648) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7969930299079227113608) (lf 8855392018564662329398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 950363986791481392) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408145) (lf 101165807665208) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 140750240350270) (lf 1204359)) (node (lf 61027123585067) (lf 123156241842252) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162573) (lf 927843783054819386) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 140752455090226) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3457359) (lf 1153025969620500522) (lf 1155085)) (node (lf 135802505322675) (lf 1080966172666970152) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 1135030259721961548) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1062937482117349384) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942537) (lf 3416479) (lf 1071986461069115452) (lf 14563942537)) (node (lf 4362592303) (lf 954868685662224448) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 1004392886386851854) (lf 1826971) (lf 1826971)) (node (lf 974903) (lf 738678309348737038) (lf 974903) (lf 974903))) (node (node (lf 31338833174565) (lf 927841584031383587) (lf 31338833174565) (lf 31338833174565)) (node (lf 954873085387358340) (lf 1008919572671741998) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 1071979317867429924) (lf 15638241477) (lf 15638241477)) (node (lf 140754468946156) (lf 936838893184614436) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 140753864228980) (lf 2483200005)) (node (lf 7583834161) (lf 1080987068958376032) (lf 7583834161) (lf 7583834161)) (node (lf 12322920480632667160590) (lf 9298276008120105762874) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104396091621) (lf 129757338239036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154239495) (lf 3490145) (lf 140749300006960) (lf 3154239495)) (node (lf 1405189058732695606) (lf 131948912148520) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 974931) (lf 9298240000213807661152) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 7674611221371986198536) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627475) (lf 100060054863912) (lf 8707908152260916215888) (lf 12550627475)) (node (lf 12886466746) (lf 1080977171810222158) (lf 12886466746) (lf 12886466746)) (node (lf 1843297) (lf 140752454795278) (lf 1843297) (lf 1843297)) (node (lf 136905775554793) (lf 6789194530728616263694) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728186064937) (lf 900822184887795747) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 7600896327959819272246) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 140752454991910) (lf 16040927463) (lf 16040927463)) (node (lf 141303956119745) (lf 1098969579281874982) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 1044925280483246116) (lf 9597689991)) (node (lf 16308953267) (lf 113261241024552) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 8265096213702441074752) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 1044957723055947856) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435924489) (lf 3195245) (lf 1153051258790969392) (lf 5435924489)) (node (lf 33539064487979) (lf 100067101294638) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 116007604027400) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 140746615652360) (lf 2007157) (lf 2007157))) (node (node (lf 15101075617) (lf 107214598930486) (lf 15101075617) (lf 15101075617)) (node (lf 106115691323553) (lf 927841584031383598) (lf 106115691323553) (lf 106115691323553)) (node (lf 876647) (lf 116009886548010) (lf 876647) (lf 876647)) (node (lf 9445854496202495295672) (lf 8781505941087655018510) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8633913990596238000266) (lf 1135009369000722467) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 9150485880549023481910) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 1062965521945559082) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 936845490254381104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 3260741) (lf 7674701309857208188966) (lf 109960357789828)) (node (lf 34638441930791) (lf 138546786975784) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 8265096218100487585864) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 1152998479547695112) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678052057092) (lf 3195253) (lf 1153049060304551992) (lf 1243039678052057092)) (node (lf 1126004372998013082) (lf 1008906383632629814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 1004393985764278284) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 792721504743063564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15369347237) (lf 109964249595950) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 105558217064494) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 130856850292846) (lf 1990851) (lf 1990851)) (node (lf 1135045111048913082) (lf 17181179924) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1062944631225090188) (lf 1135012670153392192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 9298167919530025418806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465828) (lf 936845485086998576) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178773) (lf 1062950677867495480) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 127554087092284) (lf 90119)) (node (lf 61026184060971) (lf 954873085252239432) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 7600923351756606799930) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1062946276331118640) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3375433) (lf 792726996932493354) (lf 2885902347)) (node (lf 93696104703966975552176150) (lf 927841584031383592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131955422773448) (lf 9298167929425630068808) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129454063665) (lf 936823494652624904) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 188423) (lf 3252619) (lf 1044942872669356092) (lf 188423)) (node (lf 1423205656265465914) (lf 900822191598796858) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2040025) (lf 1004403881369075724) (lf 2040025) (lf 2040025)) (node (lf 16980549861) (lf 140748226920460) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120685952419553314) (lf 123158389325870) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336097181701) (lf 1116998268757737518) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 950352990869733412) (lf 7852597349) (lf 7852597349)) (node (lf 68727329235005) (lf 140749299908628) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1071971071261786192) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 138551552344140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 7822347331036307374138) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1044957721445335096) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3359063) (lf 7674674293757002055728) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 927847081589604392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 9298113889528636407886) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 6493992579054663139336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118759605141654) (lf 3359103) (lf 7674728344649111994430) (lf 118759605141654)) (node (lf 4228341807) (lf 109962706124872) (lf 4228341807) (lf 4228341807)) (node (lf 1663131) (lf 1004400582968360974) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 87970460172302) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727649128487) (lf 1008906378532012067) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 1080980466318344238) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1004399485067329574) (lf 16443547845) (lf 16443547845)) (node (lf 210014909087806) (lf 765703206855852070) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 765702100633337892) (lf 13221568645)) (node (lf 16107577516) (lf 1135030259721961539) (lf 16107577516) (lf 16107577516)) (node (lf 131405666967695) (lf 927847081589702720) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 17181696060) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113259295359110) (lf 3228003) (lf 8560172052492199690288) (lf 113259295359110)) (node (lf 16711622839) (lf 1135020364117164072) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557378146326) (lf 122604673466376) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 7986913395) (lf 8560081958509419560968) (lf 7986913395) (lf 7986913395))) (node (node (lf 10738679948) (lf 107215269134376) (lf 1153052360450097232) (lf 10738679948)) (node (lf 35738356260913) (lf 1117009267364134996) (lf 35738356260913) (lf 35738356260913)) (node (lf 193520556769360) (lf 122607358050324) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303956283577) (lf 8781442890692871716878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10994736881380318601250) (lf 927848738104918074) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729796874249) (lf 9297996782744185028662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1004403883382341674) (lf 16040911047) (lf 16040911047)) (node (lf 1157563658807279808) (lf 93469226270762) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 792724797909237798) (lf 11208351879)) (node (lf 16443187379) (lf 138550008840232) (lf 16443187379) (lf 16443187379)) (node (lf 7583965263) (lf 9150593972437638709312) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796814) (lf 1062977070374420584) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023082331226124) (lf 3162479) (lf 8707718984583891894322) (lf 1225023082331226124)) (node (lf 34638576050203) (lf 116559775957038) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1004417075240370184) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 7674728314962298044424) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 417827) (lf 105564659540032) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 1135007169977434158) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925349) (lf 116010826072120) (lf 1925349) (lf 1925349)) (node (lf 8389615675) (lf 1153049057485979662) (lf 8389615675) (lf 8389615675))) (node (node (lf 95119232770189) (lf 105558217064483) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1116992771199696950) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 1099000916034355242) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3383707) (lf 140749300826160) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 17181179964) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 1008916280780783688) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921925) (lf 9150449853951027707962) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 1099000916437008432) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3375437) (lf 1153019372550635562) (lf 11476770955)) (node (lf 105015777091751) (lf 1116992771199516712) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 1080977167783411788) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 792721504474628104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1499287) (lf 3449251) (lf 1062963868517138492) (lf 1499287)) (node (lf 1564735) (lf 1008908582655885370) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1004417075508805644) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 1153018271025725452) (lf 2023543) (lf 2023543))) (node (node (lf 127005875298439) (lf 138549404860462) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042021381) (lf 1008916274136809518) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315693637) (lf 1004400584444756004) (lf 7315693637) (lf 7315693637)) (node (lf 14020088509751603462204) (lf 140753058463764) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 872488965) (lf 3244331) (lf 1071984265401319528) (lf 872488965)) (node (lf 62125695688745) (lf 1117005970372755534) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 8855392020763685584954) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 140752455139384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122887) (lf 3391835) (lf 855780690384879664) (lf 122887)) (node (lf 1515577) (lf 1116998268757737512) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 8855446078252865290324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057660081) (lf 8560027915313891016712) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 3473791) (lf 1153035866567475262) (lf 1269787)) (node (lf 4228309039) (lf 1135017068803883080) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1004410478573158414) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 1071944681774759950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061861) (lf 1080971125167358006) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 1135030259721961518) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 122606687060006) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 91270203015206) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 882795696314450053) (lf 3506487) (lf 7674638258362913259556) (lf 882795696314450053)) (node (lf 1466419) (lf 1135043458626453624) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1116998268757835840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1004417078864248894) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 3178857) (lf 8781587024572645507120) (lf 1006739465)) (node (lf 1581241) (lf 1135023662652096552) (lf 1581241) (lf 1581241)) (node (lf 2023641) (lf 1004393985495842824) (lf 2023641) (lf 2023641)) (node (lf 8255332403) (lf 7674674271766769500168) (lf 8255332403) (lf 8255332403))) (node (node (lf 157234323734550) (lf 123158389325864) (lf 1153052362060709992) (lf 157234323734550)) (node (lf 1441187619047702584) (lf 1117024660526923888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976446263456) (lf 122609505796116) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141303956185273) (lf 1153022669206519822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815948431499) (lf 1008908582051905594) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 8265006136212335362102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 1004407181917274154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 1062942981286101034) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 828753594928267302) (lf 7305658333200028598407)) (node (lf 134152768077988) (lf 109955994992680) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192781) (lf 9298276011418640646208) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235982) (lf 1071986468652433516) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1543675923) (lf 3342703) (lf 1044936275599523896) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 138550008840238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 1071979315988381704) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250566740) (lf 9002947931467330224136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1466531) (lf 123156846370912) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119008) (lf 927843783054671918) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 122608298491966) (lf 1925351) (lf 1925351)) (node (lf 8255332411) (lf 1153052356020912142) (lf 8255332411) (lf 8255332411))) (node (node (lf 130304007577765) (lf 954868685058244672) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 8855364996966898057270) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 1004403883784994864) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293453) (lf 1044932980823097394) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1062953976402378814) (lf 1335429)) (node (lf 25841409253391) (lf 113262784528460) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 8855337977568157040698) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1004407182454145074) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3359055) (lf 1071950177185005610) (lf 11476885643)) (node (lf 135802102669479) (lf 927843783054671912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 1135023662652096588) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 855771899257929736) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416458903) (lf 3219847) (lf 1062977062656868412) (lf 12416458903)) (node (lf 4362592315) (lf 900825490133680192) (lf 4362592315) (lf 4362592315)) (node (lf 12765696388744587329562) (lf 140751649472524) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8121147447) (lf 1153049057351761932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035927981061849222) (lf 900819985864507427) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 123151745384494) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1004407181514620964) (lf 6778560549) (lf 6778560549)) (node (lf 141304224719085) (lf 90170691387428) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 140753327358060) (lf 1409392645)) (node (lf 4362477609) (lf 1117009268907638868) (lf 4362477609) (lf 4362477609)) (node (lf 12322785372643846045710) (lf 9150593969139103825978) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104396091627) (lf 122609505796156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3408225) (lf 1062946276330930224) (lf 5301985295)) (node (lf 66524816023593) (lf 113254932774952) (lf 66524816023593) (lf 66524816023593)) (node (lf 974937) (lf 9298239993616737894484) (lf 974937) (lf 974937)) (node (lf 141303419117745) (lf 7674593206973476683784) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269907) (lf 11544059944) (lf 1153035866970128452) (lf 1269907)) (node (lf 105565935583414) (lf 131952938975308) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369933) (lf 1071979316391034894) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543862660726840) (lf 747675607495917582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57728185999397) (lf 864793393975787578) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 7084387493895012302902) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1044957720237375526) (lf 7047274535) (lf 7047274535)) (node (lf 141304224555201) (lf 1044926383753330726) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 105564659515432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412365) (lf 8855365002464456196160) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 1099000917376532542) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435940873) (lf 3309929) (lf 8781695110963702595632) (lf 5435940873)) (node (lf 1531963) (lf 1117024657037197352) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1004399483054063624) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581217) (lf 138546787147816) (lf 1581217) (lf 1581217)) (node (lf 106115691389105) (lf 864791188308672558) (lf 106115691389105) (lf 106115691389105)) (node (lf 876645) (lf 122606553661476) (lf 876645) (lf 876645)) (node (lf 9445854497302812229816) (lf 140747018305550) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 837764100167843978) (lf 1116994973108994106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 7822320307239519846454) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 1004417077522071594) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260675) (lf 96767761154096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 1062940778772791334) (lf 9740205152082650513412)) (node (lf 1499191) (lf 123151745138728) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 1080973869248512072) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 140753864745076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 945853788618670227) (lf 3506545) (lf 1153025970560024632) (lf 945853788618670227)) (node (lf 855786745484361882) (lf 100067101474870) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 122604941901836) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 720654015100207116) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773348921001831055364) (lf 107214866432046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 1116994970222805038) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 127557510103144) (lf 1990891) (lf 1990891)) (node (lf 16980598971) (lf 104464342564884) (lf 16980598971) (lf 16980598971))) (node (node (lf 1062946280693907620) (lf 1080969474624847936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 9298113876334496874550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 1004407182319927344) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457297) (lf 855785095008075832) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 936856485370658884) (lf 1335431)) (node (lf 61026049810447) (lf 123158389325900) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625468997) (lf 954865381221695546) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 122607895019576) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489035) (lf 3539279) (lf 7674728333653995716650) (lf 5167489035)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1117024657037197388) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 1071944681372106760) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14564139169) (lf 3441021) (lf 1099008059235991612) (lf 14564139169)) (node (lf 4362592303) (lf 1008911881190768704) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1004393985898496014) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 765699907113009166) (lf 16712130803) (lf 16712130803))) (node (node (lf 22542605918217) (lf 927841589735833654) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 1080977167783411758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 140751649669156) (lf 15638241445) (lf 15638241445)) (node (lf 139105000128748) (lf 1044925284241702948) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 11216124835161333678120) (lf 1117015863829921888) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405666967755) (lf 900825483691229248) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 130856849883196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723143) (lf 3514795) (lf 7231979457584931782704) (lf 5301723143)) (node (lf 1405189058262908968) (lf 136347495530536) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 679959) (lf 9298276029010826690656) (lf 679959) (lf 679959)) (node (lf 9445818464107209818288) (lf 6789194527430081380360) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627467) (lf 107214597963816) (lf 8781695128555888640080) (lf 12550627467)) (node (lf 12886466742) (lf 1117005968829251662) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401323098192) (lf 122606686879764) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554745) (lf 792711603769704462) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727649128457) (lf 900822184887869498) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 7822257256844736544822) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 950356289807319082) (lf 16577798375) (lf 16577798375)) (node (lf 141303419248833) (lf 140748629737510) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134560903) (lf 3178813) (lf 1062939679261163556) (lf 10134560903)) (node (lf 12550824083) (lf 116559775957032) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 8855392024062220468288) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 1062972121565462608) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219405) (lf 3244397) (lf 1153052358302613552) (lf 5436219405)) (node (lf 67624059232307) (lf 102266124582958) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 122604673794056) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 7231979435594699227144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1335331) (lf 102266124582947) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 954863182198259758) (lf 141300197744817) (lf 141300197744817)) (node (lf 942183) (lf 122606956314666) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 1153025967741452302) (lf 2056315) (lf 2056315))) (node (node (lf 1053944578863022218) (lf 1135009371618508858) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013061) (lf 9298059833138968330294) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 1062972119015325738) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 1044931881311469616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3293509) (lf 1153025969352065062) (lf 1138699)) (node (lf 31339772698647) (lf 837769590141796392) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 9150539933640156676168) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 720654014831771656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243039678052057092) (lf 3228021) (lf 1153051259327840312) (lf 1243039678052057092)) (node (lf 1126002723126591642) (lf 1080963977670688822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711950553) (lf 950352989259120652) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 855771899526365196) (lf 16980582645) (lf 16980582645))) (node (node (lf 1026915284114751620) (lf 13086851118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 927847081589604398) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 134155385176180) (lf 1990819) (lf 1990819)) (node (lf 2072701) (lf 91263491948564) (lf 2072701) (lf 2072701))) (node (node (lf 1062946280693858444) (lf 1135014321366990912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 950373882396278832) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195157) (lf 140749837697080) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 129753110380604) (lf 155655)) (node (lf 34637904994343) (lf 1008916274136809507) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 7822284280641524072506) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1062972119417978928) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3408201) (lf 7674638261661448142890) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 954863182198259752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131956429430990) (lf 9298239987019668127816) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 738678308946083848) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 450583) (lf 3375481) (lf 1062957271447273532) (lf 450583)) (node (lf 1423205656265465914) (lf 102266124730426) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 122604942229516) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 1153011673955860492) (lf 16980549845) (lf 16980549845))) (node (node (lf 88859811084653856798556166) (lf 131954482479150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734143692805) (lf 1135012667535654958) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 1004396186398179364) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 114354578489364) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1098992669026058320) (lf 1597587)) (node (lf 1450033) (lf 954876383787122766) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 8265069188806141919290) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930661) (lf 1062972119954849848) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 94567463469188) (lf 3424599) (lf 8560118009296671146032) (lf 94567463469188)) (node (lf 9076653869361651925142) (lf 954868679756480552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109380) (lf 8855446074954330406990) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057856689) (lf 6789140484234552836104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118759605059720) (lf 3383707) (lf 8560172060188781084734) (lf 118759605059720)) (node (lf 4228341807) (lf 954873083708735560) (lf 4228341807) (lf 4228341807)) (node (lf 2056347) (lf 1004403881503293454) (lf 2056347) (lf 2056347)) (node (lf 1117028513516142774) (lf 855771899660582926) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 31338833174537) (lf 1008906378532118582) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 1135023662652096558) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1004400584578973734) (lf 16443547813) (lf 16443547813)) (node (lf 210014640652350) (lf 792724804620124198) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3326259) (lf 6789194542823244169252) (lf 11074117765)) (node (lf 131954281685164) (lf 1135030264486920288) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405532717199) (lf 954868679756578880) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399415980) (lf 950367286265937982) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13825597578) (lf 3260771) (lf 1153029268558086192) (lf 13825597578)) (node (lf 12953526455) (lf 1008922871206674472) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 122606285029384) (lf 1777875) (lf 1777875)) (node (lf 8255348851) (lf 1153018270757289992) (lf 8255348851) (lf 8255348851))) (node (node (lf 1261708) (lf 123151745089571) (lf 1153055658985029712) (lf 1261708)) (node (lf 35738356228145) (lf 1135023665873649748) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441441) (lf 14160461844) (lf 141302345441441) (lf 141302345441441)) (node (lf 136905641238745) (lf 9002803819577788989454) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10994736874783047434250) (lf 954865381221548067) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877828) (lf 7379562420672666271798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 116009885728810) (lf 16040911015) (lf 16040911015)) (node (lf 1157561459784024256) (lf 855777398426681386) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 7674638259462424887334) (lf 13355835527)) (node (lf 16443138213) (lf 100059182383144) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268774) (lf 1071984269629177960) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023082331226120) (lf 3211631) (lf 1153025970157371442) (lf 1225023082331226120)) (node (lf 67624193450027) (lf 123156845821998) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510288981) (lf 1044951121154342920) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250681444) (lf 8560226073697495678984) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1351843) (lf 107215270019136) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 864793387331960878) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990885) (lf 122607895838776) (lf 1990885) (lf 1990885)) (node (lf 1007731) (lf 8781713106670514438158) (lf 1007731) (lf 1007731))) (node (node (lf 130303739125925) (lf 105564055633984) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1135007169977614390) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 140751649718314) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293449) (lf 97867272781874) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 882809991307231294) (lf 1106053)) (node (lf 61027123601455) (lf 1080973874818842696) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928820162635) (lf 900822185156345914) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 140751649767472) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3391821) (lf 936842186350624810) (lf 13624254603)) (node (lf 105015777091735) (lf 1135007169977434152) (lf 105015777091735) (lf 105015777091735)) (node (lf 942163) (lf 1008922871206674508) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 801728703729385480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 3506553) (lf 1071971067906097212) (lf 12282159251)) (node (lf 35738356244535) (lf 1080966176693944378) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 1044957718492545036) (lf 1007691) (lf 1007691)) (node (lf 8121147507) (lf 1062926485121630220) (lf 8121147507) (lf 8121147507))) (node (node (lf 100066766635142) (lf 138551552344110) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681079912863791333380) (lf 1117002666804314158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1004403882979688484) (lf 7315693605) (lf 7315693605)) (node (lf 141304224768245) (lf 747687708834709540) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 1099005863165591656) (lf 1409359877)) (node (lf 4362477615) (lf 1135020368882270286) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 9150539925943575281722) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314408036) (lf 122608297689148) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239495) (lf 3490139) (lf 882802288551755824) (lf 3154239495)) (node (lf 35737953558569) (lf 1135012667535654952) (lf 35737953558569) (lf 35737953558569)) (node (lf 134154714497220) (lf 9150593983432754987092) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419314385) (lf 1153011673687425032) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 221203) (lf 3506559) (lf 1153049060707205182) (lf 221203)) (node (lf 516151) (lf 113261241024588) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 1004417075643023374) (lf 8389402717) (lf 8389402717)) (node (lf 66528305946681) (lf 1098966279539032078) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 26940786647049) (lf 1135007172595253302) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1117024657037197358) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1004407181648838694) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751809) (lf 855775199403425830) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1105927) (lf 3178809) (lf 8560081973902582349860) (lf 1105927)) (node (lf 11289668611578869858322) (lf 11543101480) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 1135012667535753280) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 1044957721847988286) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288457229) (lf 3211625) (lf 9002947953457562779696) (lf 3288457229)) (node (lf 16711688377) (lf 1080987063388209192) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 950352988990685192) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 157234323734542) (lf 136352529055784) (lf 1153055660595642472) (lf 157234323734542)) (node (lf 1441187619047702576) (lf 1135039059036438640) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564909216) (lf 127558314950676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 136904835801273) (lf 936826793187835918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 129205167038635) (lf 1008913531397734458) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 8855301946572114755638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 950367284923760682) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 140748898172970) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3506497) (lf 882796790993616934) (lf 1122313)) (node (lf 16376070322) (lf 5100650536) (lf 16376070322) (lf 16376070322)) (node (lf 6510223437) (lf 927851479636213832) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877774) (lf 140753327775852) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3422724115) (lf 3375473) (lf 1062950674377441336) (lf 3422724115)) (node (lf 105015911276715) (lf 837769597792239670) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 140751649439752) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 1153035862943596552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351717) (lf 123158389948512) (lf 1351717) (lf 1351717)) (node (lf 1153027620231053472) (lf 954865381221548078) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990887) (lf 114359947386960) (lf 1990887) (lf 1990887)) (node (lf 8255266875) (lf 91270202834964) (lf 8255266875) (lf 8255266875))) (node (node (lf 130304007577741) (lf 954870336271843392) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906121) (lf 9298086854736732602422) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 116010288382000) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 1062947379332612146) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1071961175657136190) (lf 1597573)) (node (lf 61026049810471) (lf 116559171977292) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 9150485882748046737466) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1044957721042681906) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3408207) (lf 140748897353770) (lf 13624500363)) (node (lf 105015642841255) (lf 954865381221548072) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1080987063388209228) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 936836692550746120) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416376969) (lf 3375485) (lf 1071984262045827132) (lf 12416376969)) (node (lf 4362592311) (lf 105564659613760) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 140752454778892) (lf 1827019) (lf 1827019)) (node (lf 974963) (lf 1153051256375050252) (lf 974963) (lf 974963))) (node (node (lf 1035927981061849222) (lf 900819985864613942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 136347495530542) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1044951123033391140) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609606975724) (lf 855774099891798052) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1099009161700474990) (lf 2483134469)) (node (lf 62126769446953) (lf 1135023667417153620) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322920481182758551566) (lf 9298167921729048674362) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057873069) (lf 127558314950716) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154239499) (lf 3440993) (lf 1071953475719888944) (lf 3154239499)) (node (lf 1405158271937331240) (lf 116553870311464) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 729111) (lf 9298276022413756923988) (lf 729111) (lf 729111)) (node (lf 9445818464107210014928) (lf 8560036922513145774088) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269899) (lf 10939121704) (lf 1153049061109858372) (lf 1269899)) (node (lf 105565935583414) (lf 136350985551948) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843423) (lf 1099000914155307022) (lf 1843423) (lf 1843423)) (node (lf 13872496542763149099064) (lf 7010510423617259749390) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112224777) (lf 864793387533336634) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 7379535399074901999670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1071979318001647654) (lf 7449927719) (lf 7449927719)) (node (lf 141303956250849) (lf 1062940782262845478) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 1153022670682914852) (lf 4764852231)) (node (lf 12550856883) (lf 109962706092072) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 9150512907644345892928) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 140751649882174) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219407) (lf 3342697) (lf 1153049059767681072) (lf 5436219407)) (node (lf 34638710399027) (lf 1135039055815114792) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 1004400582565707784) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 1843361) (lf 11543101475) (lf 1843361) (lf 1843361)) (node (lf 106115691389089) (lf 900819985864507438) (lf 106115691389089) (lf 106115691389089)) (node (lf 942181) (lf 116009618112550) (lf 942181) (lf 942181)) (node (lf 9187586568371679461560) (lf 7231979438893234110478) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1053944578930204834) (lf 1116994970222878778) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035271) (lf 8265042165009354391606) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1044951123436044330) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 855780696961564720) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004103) (lf 3195205) (lf 1098969576328626214) (lf 13490004103)) (node (lf 34638441930803) (lf 131948911902760) (lf 34638441930803) (lf 34638441930803)) (node (lf 7583965257) (lf 1117002666804346952) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 720652915320127496) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 151734014066692) (lf 3539313) (lf 7674728341350577111096) (lf 151734014066692)) (node (lf 1126004372998078634) (lf 927841590339813430) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 122606285062156) (lf 16711885013) (lf 16711885013)) (node (lf 16443662549) (lf 1152999579327774732) (lf 16443662549) (lf 16443662549))) (node (node (lf 1315106069256880132) (lf 105564055535662) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 614467) (lf 1135009369000722478) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 127558315409512) (lf 1925315) (lf 1925315)) (node (lf 16846315707) (lf 114359947362324) (lf 16846315707) (lf 16846315707))) (node (node (lf 8707655931444491223180) (lf 1080971125838446656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262138234951729288) (lf 8855446061760190873654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 950367285326413872) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490065) (lf 936849888300892216) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 140750643003460) (lf 1597575)) (node (lf 61027123585063) (lf 131954482479180) (lf 61027123585063) (lf 61027123585063)) (node (lf 51132458639373) (lf 1008908577555447866) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 1004407182856798264) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167489029) (lf 3375445) (lf 1153029268155433002) (lf 5167489029)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1135039055815114828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 1098966279136378888) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14564139145) (lf 3473789) (lf 140753326932028) (lf 14564139145)) (node (lf 532543) (lf 1080969475228827712) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 950352989393338382) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 792721504877281294) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241189) (lf 927848737836482614) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1117005965339246638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 140752454975524) (lf 16443613413) (lf 16443613413)) (node (lf 140754468897004) (lf 1062939682751217700) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 747687702123823140) (lf 4630814725)) (node (lf 132504104607917) (lf 1117015865977405536) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858300559) (lf 7822320312737077985344) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 134154579509308) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3539297) (lf 8707718983484380266544) (lf 5301985295)) (node (lf 1405189058732695592) (lf 138546787221544) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 974919) (lf 9298276037806919712880) (lf 974919) (lf 974919)) (node (lf 9445818464106941382832) (lf 792708305234821128) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805797005) (lf 102265520603176) (lf 1153049061915164752) (lf 10805797005)) (node (lf 12819316918) (lf 1135020367338766414) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401323098192) (lf 116009885581332) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956300009) (lf 7231916388498450808846) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57728185999369) (lf 900827140340645946) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 8264979114614571089974) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1004399485335765034) (lf 15638257863) (lf 15638257863)) (node (lf 1157563659344281824) (lf 792727003643379754) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3195197) (lf 140748494700580) (lf 11208302727)) (node (lf 16308986035) (lf 123156845821992) (lf 16308986035) (lf 16308986035)) (node (lf 5436465225) (lf 9150539929242110165056) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 1071979320820219984) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219401) (lf 3260781) (lf 1153055656837546032) (lf 5436219401)) (node (lf 33539064422427) (lf 105564659515438) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 1004407179635572744) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 7674701293364533772296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 303139) (lf 107214867365946) (lf 303139) (lf 303139)) (node (lf 141300197744801) (lf 1008906378532012078) (lf 141300197744801) (lf 141300197744801)) (node (lf 942187) (lf 116010289201200) (lf 942187) (lf 942187)) (node (lf 1024123) (lf 7674728318260832927758) (lf 1024123) (lf 1024123))) (node (node (lf 97318390292645) (lf 1135009369000796218) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 954863182198439990) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 1071972721200316458) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 1062946279820984368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 8560226090190170095654) (lf 1006739467)) (node (lf 65424767508519) (lf 864791188308672552) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353743) (lf 9298113886230101524552) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 639585917903945736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 151738241949700) (lf 3277173) (lf 1062953972912341052) (lf 151738241949700)) (node (lf 68723839311931) (lf 1116992774689718326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843417) (lf 1004396184787566604) (lf 1843417) (lf 1843417)) (node (lf 136905641205973) (lf 936836692819181580) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1368103) (lf 113262784528430) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 954868679756480558) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 17181597856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68727732084845) (lf 96761050169364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26941189349415) (lf 109956263641123) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 9298239977124063477814) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425608) (lf 1004417077924724784) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227925) (lf 104464342564924) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p35835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e0078011032615b40ec51e3a3a6059c16a864b1d76075c0ea856523c5192e16c8ed4860b474c8e48ee523ce3bb48e58ecd02ce192c023817d0b3a168c7738ee90e5a0c1476a51ed9d921b2413e86e923d720f48f4c91311f10c16742849d0b223b341a187830dda23f43e988610609192e74291d303a6472477291e71dda12742c891cb1d9a3b541a188750b46192c18288610fa623f437687290e5a3b9c2e086a70bf5479e74291d323963b341338ec91daa03bc16b82770686093c8f2c83d231f1f3442e83009007185c0ec41d383a63b5213ec0ef049d074e8e981d310063aec13e8eed231e474c13e8eed0b4e059c8f1c01102f9210e3eb8842a31f059c0ea918f04ce474609c82f89007474c8e58ecd03a63b7c1a18eb504fa3bb42d3816102ce084c16c87e51cf21fa6023817c8fcb020418081c304ff478442e41d39d6a058474291d323963b3413f8ee91daa074c75d87e50056011c0258e791dca02042c6842123a2028476487e901de09e416d87cd107a093a3f2c27d1dda169c8e987e382ce05f20e9c27d1dda09fc2d38eb523a6059c0be8ee902ce0044023804b03b239e4772861d0842074c77547cf907a244c427427f9dde474c13f42f384ce3b2213eceb51d0a474c8e58ecd02ce1b6c179827b1dbe09f4773859d239205f47728047093a21d435391c0878347843f4427da3a6472c766827b1dbe3b5413e87831dd23bbc13fc35d100509f68e991cb1d9a06a42da872d0b0a3a143e785e5077223ec37688f90f9a474c8e58ecd0e5a161474281a90b6a1f3c2f283b911f61bb447f87d710f6178413f827d04f61b1c1e08ee48d8f0de402585a907390f0674283b911f6474c8e58ecd0e5a161436d8ce119c60dcc1bf803d07820eec1c984c5114a229c3f287e3116624ac25791e30d8e3ba420e853d168e3bbc3d68b408d8f230433885b50b0a05842d186450c0a158436387a2a3c7474c5a248fb893612747728379009616a41cf47cfa3a6472c766872d0b0a3a1446787cf11f61bb424d849d1dca477e1bc804b166316a41d048d385de19b2401c6ab048d0bce1798eb4895b13dc25642f3a3a6472c76691c91dca16441798ee70e5a3b340d485b5048a19c42f088d30fae215415c834104811f6e3ed88028c97168c8e9877d1dde1aac32542f39d0a474c8e48ee5093a1b6c0b3859d02fa011c8ef887505e61df432548759cf23b946718ee9084212bc59842f3a3a647247728e85093a167443a8ec902ce05f40238e7923be00442c8816105e63aec04086450ada181430885fb1dd61ca410b86ed038e23e48f0c91310510bce30b81db05e6051a8efced51cf23b9436d86a70d623ba43c184210f3e2ce243ac1611d0a474c8e58ecd01de1b2413c8253107a1f3443a88f923923b941b98591007a127437483910e521cb41dc8ee71dde1ac4300483f9042245441f51dd832600640ec51d9899e0aaa8ead181028d474e8e98ee50b5207b47748ed503d639e40ef8ebb02f2182c74291d51d92099c67191d8a3b7028447087ed91621fb28ecc379073a0e848ebc4f50955475601a83790102058c16d80ef039220a43e687fb01fa126c1d051d383d639e40ef8ebb010207b4774860b02c63b542c684210072474476482db039246f68de8828a3a300e41b982671d0a3bb424e80a10726473e3f591cd920a21e28dec7cd2379472e0b391c91dca472c008802b1d0a098c1348ec91dda3b540b280ef0d92127407e87fb0f9a20f412a82d505b6075475d51cba3923b940b3817d04c609a42b285810b463a147648eed1daa3ba4077849d02ca1b243c186eb11f21f3441e825505aa0b6c0eb8ebaa393059c02585a902f94706123896986b63a5a0e9cae112d2085c1108ebb1d02074c04881d483a71874775862119ca074c57091c10182019c32e8449165d471e46e91c5920a205a8e1c065018147067758ce5089a197459751bf8b1e00ec0bb51bd8fd20282462c7d3118a15828ddc61d03b146e6414891311b146de279854c8c8f191c2b2864aa36b058c02a8215030d46ce3f880c9924e201a063c0c7003203228d8c0530b6a061a8d7c17904e546b609b80970a5146ae048861703b946a62e386110cdd469e3888735234b0d448d1c90b121a21b2445c8f31115468675a8ec303fe3aea301c6af0c03180c2b18600a33f1ad4124519d84662c7a8cdc537092613cc2715199834a066475651978a6e13f43db854ea2e714e48b9519587c60f4c27151938c3a19a26fccdf91bee138a684cd091a16138a8c8c2ef04c215d40ee518f8c3e07628c6c33d1b29462e8c38664a3130bf41fdc7790eee15fa1fac3fb09960fd28c3c61b0c3214a28c2c4050a52186422851838a06049a8c0c135026e00a28bfc8b50bd3246c45045e78bd2154c2f3517d923622d28bdc3ff084945e62038450a2ef130c3d151758a6e11ec8b9c3ab089d45c63ba879c8cdb18740ee466b8cda15b4335516f8a0a04a28b6c1330ed6053c8b5c7a305ef203c45e892e825707540ec81390c3e188429441218256133c09042f585ee149c17a51698c1618ba8b3c5af0c1a197a31cc6390c8215fa8b2c31722b9458e33c867522294586273852b0a81457e296846f0a854576083814ca2b714b42378424a2b33bac77486771d85022e045808f0a51455e0b1821b05b207128aac15f02e9) (ReplayFast.packedGroup 6 0x1f3442e830aa3cf20b441191b4a31f463c4144b318aea199a47cc7831dd11f2e3e5800c90eb0d0419d483d819e39e23ffceef0fcb16ec34b86668faf1b4c776464b920a218230fc5af0cf61782256c61f0a510bce48288dc83a70bcc77681d31d9a192c2568e8505e63bb40258ee5093a3b54015801103a63b340bc82631d92059407780fd0ff61f3441e825505b6480475d4781922620f2256ceef05e63bb40e98ecd095a192e364864a895b074c76684ad0c97098c76444ad9daa3a140e98ecd02ca03bc25687cd107a095412982d505ae09d476f855f86b20cda2acc6eb01fa1f6c48044ad85e63bb476a84ad1dd21e0c2c58e8511f21bac24d849d1dca0de459844ad9d0a074c7668ed505e63bb40b385a302fa079c1318ebb23fa3b240b182db0d9203bc12a864b05bf2104482882c83a73b541798eed03a63b0c1a487ff1cf221d416f85550ab216142c88ee71dca012c8e481e71d7647f404081c710521f343fd885d0b463b54776830b0efa3bbc90486a30c850b7e43a82f31dda074c7618ce31dde0b7c0258ee51d0a12742568ee70d46338c0e98ec305e63bb416f8e8500963b9424e84ad1dce3b541b9802b002e3bbc43a85a30692059c672878103423ad42af85c10bfa17ec1dc8729072221e443d91e70fa61f5c764886111fe0a5c18086e91dbe1b0c16c857f0c2e3aea3c0c04b02f212bc52e44ad809606ec39681790959157e2e081950bf601a4035874b0e7e138a16fc7ff1cf221d48f881e71d7602040b191fd0b463b541798eed0abe3bbc3be81d31d860d243f282d905be1e040e388290f9a1fec41b92090c8619c4351823d03763b9a904ce791d0a00d42bb80ff0fc3126c24e878587423b923c0ced505e63bb42af87850f023384306860f0a2a22b43f089290f49157e43a85a30ffe39e40e98ec31daa0d241798eed241647c40f38ebb23fa3a140b180810616217443087cd0fa620a447e81c70abe4824375520b90ea074c7618ed506920bcc776802b00963b947428373093a0c2c43087d310f223f41c886ed07721ca43968ee71dde1a8c3004875a416012c1bc82f310ea05ec1d086c709ea338c255521b91be1f5c431830aa417074c7618ed506920bcc7768ee90ffe39e4772920b1d0948662dd85fca42f16ec2fd521590f6484647588fea417108401c83730f06162c24e830b0726473443048758ffe0bcc77691c91dca3a1424e88748fff3a1402391f105e63bb40bd87ff2413126c24e8ee523f30de41d047ff83a63b0c76a8349008e47c40f882f31dda3ba43c1817b0b16079475d860b02c647f48fc81bb03423b9c75a92090c5e236446e87cd0fa620a43ff81c70006002600480faa41317041798eed1daa3ba43c1858b0c16058c0b386710bf61ca437688f90f9a20a40e392078106484c74051f985e63bb476a8ee90f06162c30581d31d8647e4338868122b23b9c2dd85fb0e521bb447e87d310c20c2a8fcc62f047a483446d51f183a63b0c76a834905e63bb40b3817d0b3a168c7738ee90d0206ec3c18a6114aa29943d986c0895b29742568a62a3cf03bc43d87d7100203ea179ced505e6479c0f28e79240e0b5490481d30b4e0bcc8f381e723f2079476181672422024433681dd1dd615b49098eb502c216dc13482671d9a3b241a481a1241647c2909c0650325484673c81d31d86033c740520d922a20e2904c2f303a63b0c0b3920905aa484475a920d03260064032866d1d020844775521183a63b0c0b3820b0412483e7758e81012219b2906c1d31d86059c2b685c703ba3bac04882111d01482e13a82791d6a063c0c880190ada0772904c2f323ce079473c920783a63b0c13482671d0a3b347648035069203bc18088610fa61ffc07b52058322480e2e08ee6a3cf0bcc2d381d31d86059c0be826904ce00447428ecd1d920d240b29201060221743e691e7107a3ad413c827ca403059c16a81d485e7169c0e98ec302ce3aec0b191fd05e605f41348267008e3b347648ed51cf20d2416d87e485e747f475d816303a63b0c76a82f30c9620a413487cd1d9a21748ffc34906010bce75d82db05e547f675d81d31d86468410191fd00ca3a028fecebb03a63b0c0b391a1040a064c2e38eea91c71f7c47151f1a3e208f28fdc913103d47e67748ec30ce21a048ac8ee71dde47de2dd91f58e8617ea8f9c6911ddd47c641d818510471f4c41148cb8ac21f7c46551ef8c1607128f6c6710ccd47a632191e38c26185429451d38c22199a8e5cebb1d86468410082971dbd23ee2bf8029031a15fc014872502220aaa325c64b038a39e430581f11dd1192e04081c2860b208448a882a83a7474c0b381d323ba3aec1828edf0c9605f4007818f052e3b2447d82db1da923ee8e981d323ba3aec1828edf02ce192c0be800f0326171c775860d031e0a5c76480471cf2020413a91ef1d0a09f442087d3105a0722182c1d323de478c182464b9d0a169c77691d303a647242ce83f511f6472c7668ee70e5a16042b191dd1d7647bc772803d06e6059c0c88193009e0194740808323da192c76f82971d9203bc364800d0dd247a43e551ed84ea3a142d38eed23a6074c8e4859d07ea23ec8e58ecd1dce1cb42c091ef060a3b7c14b91eca3bb059c8f3817d0ac615948ee51efa3a6059c0b181651d763b248f3817d0ac615940c8825703ad)) (q (ReplayFast.packedGroup 6 0x3b340e98eab1daa218c75a817703a23aec0b6815f036a3b9c2e08e851dbe0d0c16c81c3105a20a44828913102e21741408195060639e401f81ef1dca3ba41bc859b0f061f5c2bf486383a23aec2ab8ecd10c625a2415c055042a057c41581870aa6156c0b9923f233520ae0af881f1042244c48a8813105605cc2aa919a92d3074c755819b02be3b7c13d8ed52482244c40988f991f205c2431c86303a23aec4b48eeb11fe3bba4b4c5571d9a074c755819b02be183410b85b71dda061448988211026245441581c700060652431c969074309d419e42f191d6218a0bbc1d11d76155c76681d31d56057c30283a11cf207bc7748ed50b1e05dc75a819b02e6204c489881f1052084c76f8eed1dd625a46718ce506760bc48c3519b810608540e34eed842e16dc8f848ff8d3e0d74124421384f6084a0bbc5571d9a074c75583a11cf23b540f78ee90b1e18142b681d11d76057c47f817700063a1476f834305b2463c0e44e8582da0a5c0c848ff9daa18140e98eab02be204c489882911fe072416a87e091ff15b40b692068fc318140e98eab02be072416c87e11dbd0e8630281d11d76074c755815f006e02041d08ee90c223b5477581951026244c41481c9038e455c16a82171dbe3ad43f0c297245106562ab8ecd03a63aac0af817702e216240cd8ee7032a3ad23c2c80111d620621d0c1d30136074431281fa83a3155c0b681d31d56057c0f181e11daa3ba473c858f006e05dc40b8819120a23ac46e8801248a3a141d081d104c20084009802701d609cc0ee866d01fa15943028eeb09361e1431986310efa19cc3858eef0e863b9a3c2c4210f090e860e98eab02be163c01b8177103223ac47f816d0ace15d42bd86c30da6077477680110f061f8437541d184ea078473c81d31d56057c0f18ee90b1e00dc2ab8ecd02ee205c48287eb1026244c40f816d19c633948cd8011004a01f40e880a104e6108477285a507420e742bf84a50b5a1c941d683f909c617042dd82991d6a3bac9238edea33709d40f08e791daa155c76681d31d56057c0f18ee90b1e00dc0bb88131226207c40a891510a205b40ee866d0aca15b42bb86051dd6492c3be87831dda3bbc9268edf068648bc75a829d053e466c0da8ee70d6247d28cdc5571d9a05b415c87291d2e1c2c1b387c3233601ac0c9522f8aae3b340b681d31d56066c2db922ea49b09d40e98eab0aae3b340af82971d6a066c2db81850312088402780c11d01492e0e98eab02be163c01b85571d9a3b540bb881911d623fc40b890510c223746718ce5061618cc317922506863bbc21086711dce3b7c7728299053646541cc85f909361ca43a186ed1dd9025604a8528a32305b414b8261232215bc00c8196a4930a7c271524782be066c10f8184a48b074c755815f0b1e00dc2ab8ecd02ee205c482886105aa0bbc76f83430601490e04881d8a483207c4148212a47f4784409523d801e030291dc8b110f948e63be86430ac6199a91bd1fb102548d60af8176a467205c4828861061148be0e98eab02be207c41481850426087c75d866d1dd548ae04681d48427084c16c81c50386156c002818aa44b19cc91245578aae3a1476a82651dda074c755815f0b2600ec0bb8817120a2374777922f0ce21a7c355922aa4631e0c317522f8aae3bbc1b18248a45b0ebc014522b9dd63ba43c19224a4430dcc24e83908aaf3b0c0e98eab0aae066475a828b02da06c4902521f8a0617fa2abcec30aae48ac145816d031e0b540e98eab00ca3a0476a92211026205c48989051052218490f8ebb1d93080c0418ec8a457155c145816d245615bc0c8522b82da0a2c130801b031d48a60b6856d0aea489e0cb801b04c1488e7758edf22af18348ab520d902a483411e48d382da006401081970ade09822abcec302da3ad42ab82092342082c1038e811dd63b7c04888d28aaf155c48988132443074c755855f04ca3bb247cc1d31d5600ec742455f82be164c0b945579d6a3b0c0b681d31d56057c2ab82651d0a3b54776922311f23aec91082d91dbe157c77748f983a63aac0af8ed5007605c440b890511ba164c914861d0c2e23e491352299d8648a473c80cf1d0202440ee5229811a0772913cee91dd64564912c6070c5d488e0e98eab02be3b0c742803b02e2205c48288611d6a0b54910921f1d75155e414881f03a63aac0af82750aae0a240c185ad0aa6156c2db8edf000200147758175038e205475d89150c3a20e476a834523da08f2910c829103e07140e1855b000a061a90fc2d505de3b7c1a28300a417205c482886106013b260af81c28fa719c4321455783a63aac0af827505163ad40cc8184850302040e98eab006e057c4098281038e15540bb42819026074c75580371dbe057c41687d31082482c75a817702e2155c2c9819b1dda3b3476a82d904ca3b241408250a43b13d4271520b9026074c75580371dbe482c773921d1d9206562e0816903a63aac0af8ce319ca05dc2c0858f0b2616547748eed1dca1b4c1bc857f0c6e17ec2fe873b232a0a740348194a43b204c0e98eab006e057c17181770aae09540778e84a417204c0e98eab006e240e0af858902ed1f7e03581948eb71f7c48147538ea613343ad48d1920a2342904c13d027600a2900ce810b8e47f60328196a3e3058c40f8829030e00140e347cd9052) (ReplayFast.packedGroup 6 0xdbc3a28368a2b31c6c19787a28f7705643dd4a5b94b611fc53051578f462494776c92710d20d32775c23b1fad3ba618f852f08123aac48c84b5123622d42a04ee78a6e20a2772c5370a9d3b361d583f89d77246c48c48a1862604cc0a647bb8f76153a443c8a11236221a75ac6fd14c93aae3af84091d031e8c48c891b125139e68bb814c905313f44144ce38f121504670d17d123125a6086812491a7095c153487d8dde1be42bf483d917a203a414c7ad0a9d207e3998817917622f448747ff869a1f7e4038557924e21a2204c75f0f1104f609e84090a510b9e29b91b682eb00fc0ba42e589ea12a2140c5cb0b92138a109c61d0ccd07560b485cb0fbd074e2bc856d00be064a0cac7811025060e2cb85fa82ef165c322400b83a6155c0058eb503aa204c4898829103e3b34755815f05023aec0bb8edf04263b520bbc00b1d6a060c0ea88131226155c76681d31d5605dc76181ad05023aec8f88eeb2342293c40a89151072207c0af8875047a19c40fa8611032a061c2d68666832b065474085571d9a074c75581771d8606b400582812342293c0f98089053b013c0604281832a3a040058eb5030607544098913103e155c76681d31d5605dc76181ad02da057c40b80911dbe19b4775820b0b6e39e40c28341240506560058eb503aa204c489881f0aae3b340e98eab02ee3b0c0d6815f041220ac02a8ebb030e16dc2da8eeb1dce18743ff400b830607544098913105205b40e98eab02be002c76f82972452234c0ca81dd1d023aec0e88eeb0b8e06420cac065031d002e76a88171d76002c13a81d51026244c41481948017205c75d81d51026244c414800b1dd6455c76a400b8aae3b340e98eab02ee3b0c0d688171d7608041a381d5102a245441c823d0ce2214415c8729103622c443e8813122620a40b6815f19c63384672864d0b8e20f4774858f0d02182c8f78ee7038e0b9417380030016021c0418e8105020a7414f87110cce1e842b289290bf2246c1dc9195115a3b9428a841d071d20f62e381771d86205c75d82010aae3b341a381d31d5606b40ea8815122a20e411e867123a5205e2ab8ecd02ee3b0c1a388171cf23a044b4808d107925a60c185571d9a074c75581771d8606b40b6866d03ba185c4b44e798306155c76681d31d5605dc76181ad02da02448d5866d12d3456490681d4902f060c0bb8ec302da083c106920e8307155c76681771d860b540c18edf068e3b5490581d48fc309ec2db9246850317048fe41d58aae3b340e98eab02ee3b0c0d6828083070b542ab8ecd03a63aac0bb8ec3035a057c1778ebb0502204c489882903063bac102860d0389060e2ab8ecd03a63aac76a81771d863aec1a481ad0502205c48288610606204c4898829030618143058ee923e648e20c1c17703a63aac75d816d02be07240e280832342472c900417783a63aac3f08e79006e492c902817702be060c16a82ef1d7605c40408813122620a40e4860b0c1a3ba48e08eea8307492c14088131226207c0c18ebb12d23bba0c1d24b240a05dc0b681d31d56057c0ea81d7004202442ba861d04c246447408eeb04ea3ad41108055030525a6902835d24960a04409891312d21a7c775860d1dda3ad414b833492d348141ae92408fc305b40bb922f24563aec76a923d1dd2492c140881312261f849228eeb0c1a3bb44b48eb4a48b48140bb91c18d2a47023f0d23d1dd2492c91782811026244c414920502ee05b40e98eab02be3a04041882b1d6a0a5c3f081d11dd6171c34a8197003609842b38644a47b492c1408813122620a4902816d03a63aac0af860b247a006403e8089248a071a91ec177247a182c92582811026244c414920502ee05b40e98eab02be020c41581c71d6a087414b8eeb0b8e065c00780a6a45f492c902817703a63aac0af82d505de3aec1408813122620a49178ee90c1649340e4522fa40a0bbc75d81d31d560b5492582811026244c414817702be48bc0e1924d80fa020c91ed23d1d01492e90285571d9a074c755819b036a3ad48fa8ee6a45f48141778ebb02ee05b4917801901124916740821d042a3bac75a85c7052e065a917d23d1d02087491786111dd548f691e80a6a45f087410a8eeb1d6a171c34a86668c97192c40b5205a45e4812903c50109c548160bb8edf240e481452a831714a148162ab8ecd02da074c755819b036a481475a520784ae481a920c177048d489e30b81d6a40f3b7c76a922f240d1b560b686d5053e489a917ce9706ce3bba903c5571d9a0d0c0bb816d16060b6475d81d31d5629540cd81d71d6a15b4903522389c2049a903c1d50032064a901c275066d47d60b682970b8206428f8c60d1dd9218e30881fa832b05b40e98eab02be06540c8801b00ca15bc2e382611d023bac16a80830c1a08740e541d18c1a087404181c682ef074475d88631d6a05dc03281951da925a6032819491f300840604195832a0a044098913105205b40c9818f0b8e0a5c91147d78b82484a0cac5571d9a05b40e98eab036a480c0c9417790c63ad40e88ebb1d0205dc10c821d0fae3b7a0bbc1d11d76020c4318eb503a63aac0af8ed502ee06541408813122620a40e3860d0faf3bac2e38e848503074c755815f11f106560e98eab02be3b7c16c81c3105a20a44828913102e0a040b98e790b1e07bc77441778aae))) (q (q (ReplayFast.packedGroup 6 0xf3a966c4f925794b2e04d842889431234250480786a221a44368927121a201c485814d09861cd2964c2b506a14b1e0598b1894bb13dc52e52c5855e08dc1a852c382ce09b2960c381078d4afe037823901cd1f6600688b10fb14af6383924ca37705ac8dd52bb83323f4a95cc32f22b94ade0df8eaea56b02c456f52b38e1a1c5427192b1821a2bc2957c4df024521ce07487f990e61fe244ac92711294a8e3ba86fd0f31491e3889246900705ac401528f8f624a3a923c6570d161e9c532d1a111dd29762498a5c86a721c41a948f191e623c2531c4cf09c21d5252fc71f0bd61d4252ec6fb0955295e23e9172906b24b4479883494ab08bc0588a53a48e0d3a435cebb10d5203e19492ac82fb05f40ab92a2854b4a54399417d82fa0554951417d82fa298c52f8a5509de1c441528a530ed60c543d18a61124a299449388b322c2151452e84930e0e12ac27a847514ad0a961528a5f14aa0c7c09c817d14c61c44277880f14c229943ba920c854b0c340be8a6314be13bc407871114c229941528a530ed61e8c49289271166458452e84930e0e12bc8e48273051209c2152ca5f02fa298c277830d0e2229841528a6494c314bc3af8a60949f144c3d142a5949e2954120822f01620a9493fc539126b031c69142a5901e04e449a82a51177095c3f4c7e904de169c13542a5901e293c117877502720c3449a82ad05120d440a382fd10de023445e812b1176124c93f42a385461384152527da4fa1cc2956d16b02994aae08692a989f20492953c48d0dc6128a952c4ff25414a8e40782c3028604840a4813714a14a8608682c302494a7e0a687df8fbe0d4294ec7110ed61e8a94dc7110e654a6612b82c304dd4a5e8c08140a52b17a44844ce38a5e338a8ebc49323ad49b6096814290b3246c42c4a59891a0e0424f4a518082029a424c9271091203e52c815502862944197812d02724574529880f0ed649b2932d1a1120d229649388a509893bb618b8eed24952966932815714a2295418b8a5f14b2249c403892522ba144c8c84a5982fa298c27788b314b21502949c51322b14a4624984f909554a3e29b848109f6152a946c13906713bb640382ff1dd9499652a8a5124ca294c945c139028521c64398870a51308bc1a8526f925a226e479889aa4c31c1c3cc524f865e49ba8fec2cd024129863d18a5ba36e15024b4c7b50a9d155e27885d70e6905f68fe8a5f0f76295418f8a5b02fa493c52892610f5a29943af87b714c208ec9448a5305fe25a42ab834ea513095c137524fa3fa297c0ab91fd14be1eec52a92610f5a29943af9191124a249c43483190f6e29840be824b04763f8c1a787830c8e3f7a8fed26123fa1ee453087af14ca1d7c0be852f249e22cc4938925149e4a06198920492d30ca40998968a4b30ccc1b4453d89da11cc29e51fd8a0a29540be831f24b229943af852f249e22cc4938807124a45dc8fe525994aa49840be87ab14c208ec23c925909ce493452e5259a4c21eac5308a5514b605f492c8a510e421d5c18f85cf0a8a22ec45e88f50d1a18943ce87752502294a92cca5506324962943c08b00514a063b58133240629662968a58a4f719ac6bd5261a4c2055493d47978bd61e5c3b88798a4c3498452f853709fa055c2a7526194aa05f452d928114a6497c532926114a24a1639092838a0a1d52940ca5b02fa1dac18a9259026629444b48721124e1d5445984f724ff458452e527d897e0f3293dca5b02fa49e6282875524ef138409252758e421d52939c75f22b11e5e2f887970afd49c61c0901c8f2f18d43b98796a4df1d7c931d26322b949b645e892f22b149ae27684750a7d48be434886f124e22f440388bb245e0532934c8bf029a2046439881094b70b3c52d484b921a212a933c62922a5494e38f871d0afd296e1568a5514b6494c18f925914be1eb43db8a6514c208ec3af835124ae456292cc17d24b24564492892f124e22f4459880f249e142c8ae4a5b94aa0ab4929831f02fa041c9328a5324be29943af926122b2297c492892f0a6e13f449388bd0a9621a4407835102a208ec0598a5aa4cb1dac925926385ee4562930c17d0ebe14bc8c891b7249d1ffe3ff814ca4bf1dd43cc525d90d221bc49388bd100e22ec0a6925b8a16150292cc17d0a2614248ae8409249d495e2ab8924a4ab1b9c43088fd920a23f2929c2c514a1102620488068cd3111433452518b2e17f28e9c80f23a60d3a85bc21d216d493e8b0854114ba1394926c4930955492e08388a0a48f21bc41e814ea48b3fd41a48fd6894f124c2535241917a22ea91ec2c50ea948e61d784e2a45f12dc2a0522b8de21c042bf522984ae0bd2907c76505fe1e22906c25705f13ad6282812482fb05f475a52058cae1e92204c927116505f636d817d14a61c0c52e840914aa1eec52f853309ce1dac194813324071504459892712d3201c4928e78923314144b444098a660c5417f84091d562464261891b101222820bec70314ba0b4428286fd0e02299449a81392402297c8e08a51021a095c093826b008605f2900c157028547f60a880b1149d1fa60a387e904d547ce1a691f19176474e45e886e905314dc0ab8828a39714042fb87588f7714dc27e87baa3831d7c8b09159236f22cc8d0c9271249465612b82c5054d464638d83190f4545f6459916086df) (ReplayFast.packedGroup 6 0xb2c8c183ed0dfa1d5a489cb1f08f2139c295853f1166225445f87f9162e22d4447850326de044c08c817d049608e495f90d11f0642946ff89130166432458c81b5075641348e483f0a6df2c7c23c88d726de4de628180a90166033458c83ab08960fcc1fe837f22b54dde32a9375887210dc26093738a22052a9b7cb1f26de05f4125823921a14dbe46b8b1f0a064dbc1f983f90e9a05f412591c9047242940d9904ca6df0e8c1d58b190caa10e29aecb1d163e11e4273852b0a7e22e447888b51d762c8c58b862926de4d7499b53718756121a9aec6db05a24d729b7c5cf0d1a08e40be532fa65e460a9b6c6110c894dae05988f2a6d30a94251536780920e720a0c09b02814d9604480a6a6c711f499e5361890213ec2a6535f91120f229aec7c50ea54d6e21493598a1e1e1a997c50109be13841fb932f0ead4d5609c877526a94c4e0999312a473226c406406380c648e29abc75f22b14d563cd87990a52167c30a8644a6a72c5c2f4837f093e4d4436d87730f3e168432253518bd2223c24f86db0f3a051c9a7c625013610aa9a6c4c30e654d2e391825b0db11e8628787a0a693022c05352b981924684949d29325714d1e27992bca68b13cc2a553438afe10143308448a683230c467533f8ebe1c443d0516b81620cc48b58150a63315bc3854887879e221c24f410f821e4c628ddc09123754566197932d22b1461e38887a2888f461c223840aa67b0eac225533b89ea4af299cc38126454cde3af8786a6230e8c1d59310a66b1c34530532f8db64cba999c71114c14cc61d28434a6234c4458c4adf808a0e6a46bcadf048e235c761532f86fe127a48dc11112354cb6497932b907a0542994c4fd0f6e152a993d1f90b4216943ce5325819222cc2a053238a561b8c8b0917fa2fe127a28ac515125d4c86388931f8ebe1e8a98ec6290d114c6e2e78756a633096407a53178b4a0e7298ac4fd0a994c4e3b5832125594c461ff8434a61f16248aa530d8a561b8c29f917f09454bee3ec88aaa59f166c1ce51efa59e1cc239bc8c123de1cdc1bf86db095d4b4e3e587faa59f12fc1e347378bae1cda913c0c911661512912c77505f147be44488c10bae0f1c25f873488670ffc21951bf84ae0a8a8d8c30d14c1467632b832d0f4d466e2cd8398a3331c843ab518587560fc28b6c44b163137e602284a8924f0184271491b821e00a248ac50525f5244e39f8df88f2f1eac3cb412b82d604aa486c13325a5242e27492ce920b14e48c248f3865245b20bac59502e923b62c1922491d705ac91348e582c2466a46dc1a32331235e117919c84fb059413e48c9835646c2463c16323dd22f60af91be84a70594129425182ca094212ac16504a9093e0b2824e830f05840c3418b82c2062a0c2c1610309071e0b181c68387058c0e141c982c607220e2c1630389072e0b181ca871f0dcc1c7439186e60e421c9c373072505ce0af817289471234251449f891a127a0b8c15f02e1145645e8514910322f444047f7917a1fda3e8c9050fa1214e4828852915324544544877922a21da42fc91510bd1ff648a87fc902b245440a48c3922a236a448c8f311211fd647987f4898b243426248c1921a242a441c91b1105223e48d888e914f249c4534857924e215a433c86711d922c643388d690ff219c43f43a991620ea23f3c8b10fcd21564758854900323ac40048ad922622b23e5c9130f9522be48988e48ac3231c2b048ad91821582455c8c90ac122a646185608a2b22bc28a48a791561452441c8ad0a29131645384c4910322a426243a991060ea23eec881075100363ee800c8fab1f5400647d18fa20032407c76b0266203a985c5b5031305840c452d78a0a4b5a952c15725492466165891885cb124c17249698a6e25a236ac5c90da907460b181d0a48705ac921521382d2484a8d5c16b235545e629c91788cdb05ac336439986f20e621cfc379073d1b6624b86d881eb126407a419782d2065a2a8c5370aa1153629b854c8a9714dc2a5419382d2064a0c8c1690321063e0b4818e895f124c25744a9892612a2205c37d08150e6e1bc839a873b0de41ce444b8a72112a1dbc37b076d07760b581dc83af05ac0eb41db82d6076a0ecc16b03b1113629c844c889314e4224444f8a72113a228c53908a109860b682608faf05a43eb51dd83be4772984c0290212048a967c46b259d4c1e29785408f2f1bf43cb87529177258c09c88ba895713dc24984aaa60b0eb4271530387020f2297fc511086912ae38184aa94bf1eac37e8a5f0f324bfc9715265a4ca1cca980c5990e1615bc2fd52ff8c761c143cf52fd8a720eac27152fb824a0484270806f0eae173c1e752e587b6138a6fcc5010e860f9c1ed92e51bf1382e24e8e0aa5f308e434548798c620bce1798878a5ef2484449c8bd11254bd62ce85fca5e70f3c978c381162d4bbe0868126a5db0acc38a8732a5d70b0c95547558dfa1d52974d25706a1201e25b8806a5cf21a41a752e5893a382c27152e38ee61dc42bf52e18a4e1e72444c90d111118d631d86350afd153e29b87b10a9d4b7e39a8907124b249c49287a290832414420523d8e421bf491e52dd8ed60c8c38d87a2a5b70ca4901d20325b312dc25a92aca5af1c841658758a5ab1bf41688752a5a713bc3b5832924054b4615987150e694b3e2ee80730702)) (q (ReplayFast.packedGroup 6 0x14242a045bfa36e14fa251c53109450f5e1f483d709c516f62df85bd09c54ede29584a2a73316649cc53b582c605d29d9c1732763192c18553af8c7e029a9d6d3a10a7d39d673887831ce912861c084a0a4cb1d7c93287a2902f1ccc40b853e900707a44015331811a4cc29d5c50b0a124ab29b4c4eb0dc614cc9b44ef59dea39f406c8f1ea75311e42a153a7862e041c92e834ca74b0e5c1725383a7060fc29c8c32f27214e8e3c68b1285930b2439091caa7432494459539f8a0217dc1f85275859249d2006c87f00194e7632b87a6a73708cc32b868aa733165c3cf53978466039a9cac44509114e4e16b8302a7230cc456d538f8d5a152a193c76b064e1e8a9c6c76322c14e2e1be8528a713169c385538780e6039a9c2c0b30871472e3dc91caa6df0cc49b75383808a47e29c0c52b0a7d4dfe2049160a6fb0bdc3d3537b84664de605880e6a6e70c9c902432b86564dbe058815091a7133c266833311a54d76192814ea6b32134425883d26a724ac949533582660ca43b59202a66315940ec53138b3e18442bf52db854609b48ee82f4a56322ac91d838ea52b02cc0704f85a46a2c8e43f881c9643431c24e8f84922b16841ce4387922a0e1c9588b1b89fe12a492685a516362c7e4b0839c963713fc254839702922c0e0538af1826e050a48ac91525620e1c9458b031dce2c8438892a515e22c660839312962f245c3c34b1581664cc248acb2316362c5c298848d25620e1c27f92a524da1534578891509d22c5423d8b1907fe4cd248ad2b1070e13fc2a68453254a2bc42989353163211ec23f8b15163e0e0496d84bf122a2c8437185d7093e4a543984915a56249cc494892b0bd2222448a535387fe14c424692b1070e4a94936933515e14d463b288a6a66b1d7c28a9272a5b74b6c1c3532f80b6031296dc48d254a2bc408392730e36131449552b182ae0e1a46bc8d7029542962d283989cdf042c03d4961895201240a44387870e4b344b04b1d91821cca4b0c9611645259e9b3814692c713741fc4961963a14bc1c384f9092605f4254924d06fe1b6c4b08b1509da11d49358073116622dc8d088c1111249f41e48b2107460e948528b190a72138c93992b092c30e1c27c924d0db612a40be8b1d0a5e258c4b38397162e11bc2a188b3116e22fc44a88c10ff2258496d8b2109de4bb4578810d0586049c037807707c24604737532387561122988c50f08514c26460888923dd4bce314935908454bc649092410a854b6e2558386a56b01241cd516d8b4a0e7a45dc0b3029d1d86032819687774b840a143898bba4b421c3c389162a2c6c9788b1b163a139c2958389162a1d848b088b30192468445a85e9116e222423a838707762c84447849f0db645b41e783c709822c5c45d86250856108c0669372a2db2c6c58e84e707122c543b09161116603248d088b7111211d41c383bb164217740be48bb963a1e743ba890d16050eee1dd92f1256a0f3a1ddc7ab0b9e4b5c9498af0870f2c7458d84e707122c548b088b71182222423a8b2311762c84371927d26460e1c986848d22da0eec38888b7118222cc39988a5020e040c15b80f70ffa214293ec0730bba49f245dcb1d16360b44295875f23822bc445d8b0302664b6a963c06f055a048248ac49f0db60b4448a52bf8e364c7a95ac07302f91d8658e8389162a2c7c2398b1b09ce14ac29f88b7111205f403985db25e50e261c48b1d16361d844b1896700f201dc8c0806f0a56139c58b846f0a7e22cc45f88950ff22584737847d163202cc95a4e6f828e026c05380e1011e022473752b581c24ace04d8146a2f740847d9819f1f3545b645b88c10e221cc2852c721266a0cbc57848d7898210d23b0c8d716362c5c23784e70a5614fc459889512c222d444780c90a061d8423e8b1907fe02cc21a84c1029604b40998b030eea051c04d917b08520dfc31283f70d5e1e6a3b0c46f09ce14ac29f88b3112a258406488b50a06258c4b383f307f20dfc2cd85ed25c64d443b08525015239be059916c92cb1b6c3ce48d796362c8c281852b09ce2c5c237853f116622dc44a88c111ae2c84371932306fe25841f983f708fa173c58c873101660ffc25f843492c30eac963931091af22d42f485f705a24cba1c4cb1f0a062c7458d852b09ce258c4b38479071214fc45980c925162c0c46b812300f201dc489d1810285235e0868af10f1b0c84099915c8ec74ae445945d182164c221c4cb1d163e2c6c23c852b09ce14fc45f88b90ff223c44898b2107122c5c2e884870ec601bc1f083ed02fa092c11c85d9218a03a4210868c8ec70eac58e8b1f08f22c84273852b0a7e22dc46088b50a061f1c388890d160604e492f93530db60fdc2e787308ec34d44096814b0202041c8c182c315e1174658d8b1d163e2c8423c84e70a5614fc45f87f9116e230445a85e9111e22cc44a85d102fa4ad495f45d1962e2c6c58f84790a0614ac27388d726f24c441f983f906fe166c2e7849f23f21b6c024804b028e09cc290851b055a4acc39a4389963a2c6c58f847912262c84273852b0a7e22dc46088b51d76140c4b2896116461f243719323162e191c3148389228639bc73887870f1a121c3b287610ec60eac18092b310c21cc42e888c492272c7458f847909ce14ac29f88b323420324281935d12264a4c578810d0e42) (q (ReplayFast.packedGroup 6 0x37a43be86e70e521f1c1a083592726342a6f4c5370f7e0b3c3e246cb8a6e1e543df87290e86187c68743a199f2230c26b84d909b61324a3886cb28ca204c8fd8de903c234241d08cfb1a2e0d7419e8297051a09aa1d0c1e10a7248c4679805528da3444a29866b1a1e08fc1d0930aa8db0154110945c9bd333e4365946510264784a3885391bd23734a368e5303a2031c695546d8a725166335869f1cb137a667c94651026478429c8d01047e0d6c1ae80c724f637a40e88d3a9a03516419e46cb99f2230c29c8d010d9607d46df946d102647ec8f094751c1207446918089019601940278da5042e5172a3ac5392352369441589348d9751c46808cf903d21b2a366c05f00511b2e703858f02e6204c3c08df50d9a0d0419e833b04ea1b2a366ce070b1e05cc40c82f10d9951ce02f82a88d9b37d4a3982d50d9951ce1808df0a55b0d7c6b046cd867635841af8e108d970b541778deb04a2093c36580f18d9a03c409792aca8e3146c28c830d28ce0be412b946f86620cbc53354678662519aa36c17100763512a35c0c71a5151a611f87bea8cf0ca4534546582e205cc01d858f1aa207bc67a5463818e34eaa30c823030d517e1618128a8bb16dc0c3545b8a721a3c3355459a7420cea67cc8c319f2361c29c94551b26031ca2c8d1b27420cec6ca82d904322db2a2cc51b0a32463419e82fb2779515e1b38d9e96db14e40598b6ca83719c4a0d545582aa33daa28c63f0f8d33e64618cf928a250e468d8d7903c2362c6cd8211289135e629c8d78a8a3078429c94511b06362c10494489af318746bc54538a7218742dd866ea8a3031c68d48c39186513e0f28ab4a89b031c679544b99e6024499754438a7214dc560845915713836231847915852b1613481269187230c55ac51b028d230e0f881eb156a381c6f888c30a721464a25944304ce1e74706878301662b12a21cdf10a36146417e8deb05b6510aa25c1eb156a49fa9d0c51b0a32513a9abc0c71a5d2ad6a2588c30a7214dc26d84c926ae04cc194814f101a20443fa8931156a2b0496e8a8911e61c4456882c5024e2ae40379410956b04cc194814f019222cc29c88f3096a51342a2846f15694e062739380a6af07c428d85190a6e4e8454c82fd04ae099c544879d020e4d5c56953a183e2146c28c93a1061a080417d8a68a74314e428d85192742130c38d8151019222cca268a95150a513e12b82fca89b12d42318544a74314e4a268a9508c6513c54f852f0ebe4e842a1544f8a722a5423185190f3a1bf43838a9d152e13bc29592270a264eb2a26c5390a36146426482fd04ae099c3ce924d289a2b145478acd08c6041c273938108120542a26c75f14c212dc2739159150d512e4618203289314e40598a70a88714e40598a949af3171c33748c3918635e467f543f84ce0a9a6bccdc903e214e429b84db099205540518d791baa120ca1f8dc5024e0d2403b8aa5018602cc690543f9b92377428d851904c609a416182fd1bca1e7419c87831b9a0d1455752318a72031a6bec8b1104d35e629c80d701be34849978cd099ff35e46df81eb19fd35e60ef81e51a0133de28d8142918733dc0f281f103d635746bc8d6b1ac250fc6b38349118635ec6b08d6b1ace0d24a2148c38c16081433b823d106e20e48f088c3038a0b6c6b182671afa162c91854438c1614e4a219447047a20dc8f081c70106031c68c54478a725116338866aa887080c0ff8d191ab251062e39212a87f35ac6bc8d5d0a36146413182691ac60bf46be879d05b61e0c54f543d806e05c2a1dd23f038d50e629c8091286f01940655431a86238946f681b11b1d50d627f8ee4a86714143ac5431a862380c0da8d8aa86306b40dd8d989d7b06c40db8ebca85f00c48aa52438c2e078c921542d8b1e509ca15d1c70c6150a62d7858927b6509a334c6110b8e1a4c3345427806e4552a12c3e10d8d508e0aa8148a8431ebc3aa52278166118c913814ea83f19743d2541d874a116c21a541b8c22190aa0cc4f70df6129aa0bc64d08a150561f3859b008a0e7aa09c15726c1504622c9294a7db13b49f6540f89da15129b9c76b26e549a625984c124d214fa0ebc1d703ba02340fe540d808a166c1f3839ca817185c2d181e70c8940f62ec85d7156540b68198fe10d0240b2758c5a10b4a1e7a751ceb1036206940de8ea29d6340f40db819f1d6140f681e8ea4a813067c0b95407833e069482454058d1e060aa01ca3f0bae2832a00c5a30fc5426e16d909a92d31fe445f415b82b625a281ec1ab20794ffe2778540a7fb10dc9fdc5070a7d4fe6296853ea7ef14b4236853ea7eb034c79853f389064fc636084450d714fbe02584a8a757041c38a84ef065e4eac3b1c7630a810a160b0816505094fb6297853e8a1b203444d880b01660e94262850d08694fae09c8144a7d3101c01453e78c2a102a9f2c4f507f14f8e07a8028a7c3012425447898eca1e229efc08901894f768aa93db8bc64f66458881ca7af1dac9d653d59fa23f5416d8fbea6ff133c26f83f6a2bb4dfc8ae53d38b12455491b8186a7a31c6c53053cf96460e3a40fc81f0a814f362228486a7970ffc21b53c98c7e1e6a9e3c65d1e590a9637182a4a78b18a43b2878aa7870e04152c2a5093d4f060f991ab03f94efe31f81fca77b0cbc198832916a54eee31f81f4a773) (ReplayFast.packedGroup 6 0x37560d281991b3137466c58e03033e36926d9c519279136c605894489b4f360c1058d9a9aa3195c32a8a709a9f29dc32e8ac29a9b086c10c8d3496330d5c1ac8d8091f71c6c58c425989b2136c153825904b623ea6a5c49b01fd35063a1870a9a1748dca364cf59a1637c41a18dec91870bbc19d420f9a82230c1078cf49187230c6fa4d419a6a394c1068e089a4b14bc99a40098012026c55a4d119c5a0d247084d0d8326007c2bf418d831a0aa2681c52b266933ee1948b6699f3014ca2e4cf58446087c69194391b49230e108820b1a5650e46d748398aca07722c0c7570f850e8602f81858b8e064a043c27b030900261d08009010e14e40698581018e34d4335869d1a7520ae02981888d970f142f144898a3214dc3e287c70dfa1e72043c0090742089c67c88c3010e07d40f98489246214e436591a9105634840ff8d1c9057080c1048da28d9737841018d34891312246f08e3d19da48c469a882b1b6e010429c85370d96399c2c48173102620548f088391d920b5416d82d91c32394c14b8339068208f43388685090e397a365c05f00f60fb406b8e5e891314e4a2d84891bb21b2c0638d308d97516c29c882b235236d2244c539091233449188cc3105646a466644898a72122467a80c70b1205cc40a88391a961b2c11e4cf58a7214dc34984868d971a146ea8d2f105636ca244c5392351021e00483a119f2021c0f48d111982516c687858902e6204c8fd84890d9635e467d46cb8a7216d40c3804f00aa33cc336c0910195122629c91a919f60824a25408780120e841138cf9118607f40468d511026206440a91fb0f020bc441c8087091219b46768555016234d2336c08d0a7235e43368ccd0412031c661466d8cda0b5430e85390cde16b46bc85550d9634741068daf05de369c67a827d1a7933d613a833d06820c02365c2d50412081c69582ef1a4a1b2c0c48007049d1b2e13a8279067a0b3469345558a724cba244c5391c7a33746bc8dad04124cbc69440878a7214dc043823d0ce2511c6768e6d0d021a0c7338e5f07da1222043c5390682021c2aa8e3b1c7a38bc2c7861d1af219bc19e81731b5a16b413a881323f606122aac539018e0d046a88349102602148fd833b067a073c13a85551af219bc2d681851a8115561618e28810f0d14685808719b9002629c80c70011021e08c8d6a810b35b466f81191c3d002667c83a10d96155400481e9010a340c686808719ea08f46a783491aa2204c8fd946d1a9935460b881730076163c6a84d4f9c7634a42c7946d246e05ca6a5cd4b1a52035c71a4d4b8692352c06b8d4d9a3204646934d4b9ae604647114cf5874233e4365800903d202146818cf51a193506a248d1c9a1b51246614cf599f20e843658555001207a4681808719ea08f2043c5390a6e19c433b867b010e12241f68e6499eb33e41d086cb001207a4681944919e9342e1a283471c3933d6694834519e9340e28d820b0422083c67a92311a6634a4695858f02e620641788d3b06020b5419d835f0285021629c80850422031c29c85371a761604241848707721abc6968d3099eb0d049188d291a3a34ac1a4833d051a349a2c0c5390b01021629c808501a6160606f9356810f19f433b8e5c810b07a42aa8d03077234b40188171103a238c29c8537090e19c411e80d3010a163c303862f0efa51ac1a085370692021c3e186af05a23892043c53928c5021673286af1ce1002667c83a10d96089c46181f50b02204c40d91fb23c248ec0048085010e343429c8d0301a6037c69780890186013c032945d1b65331630681c6810f01bc29c84d70a6e13241f983f70d4a121a042ccc5007e16543128087077234b4042408799ea0e3c67a8d0d0a7214dc68180871a0f117c23a8c8a9a0714e429b8482810f14e40434cf59a1a14e429b8483010e14e429b846f08b211ac63c40879baa339430681d1038e34bc03e932e810b33141dc8391071e12342988d0d1a0618340e281c7010e021467a8429111a1dac4534d0399a237641f68dd519eb11bca214cc59a0e18346e840098b0201242d091f9073a0ee40048d2d198916060b8858102e5331668685a100920e7467a860d102620648f08801038e000c6818cc480130ee46968cf50c1a00c4004923f02e133d66ec8d0b19e934b62c4867b0b5e4f6c0b940098772343401881711032207440088b10012162468bc67b1a2716bc2f14d0d8a72081410582111b46348403293de801300246ec8d0b87be037c6ea40098936002406f8d4f07be3532683c5391ba208140e881c71a5a01f4002945d286e36c2681c04923f20e7424d8cf5040a002267accd107ce3762004c009038d16062c485950b0200ac018803b1a960e74662ccc507ce353a2aac83b106e47148f0817102e6000c01d85550b1e35440f48d41040a071a365c3a1044e33e446181fd1a0e07cc68986cb0ce24efc681883b238a33d40b84d038a6e08f468b834106921f0c1688d048d97341c26b84d90a6e136c2648d0b02e61b2c40a88391a2e340c1a0834506921f1c6848d05058a0bbc19c4d038a7214dc681867d090e3432689c20b042233eca1c8cf29a1714dc2c485931a1e344c68b87430f2a1efa67ac03b19e9340e29c8d0304791b2e0b98819103a0bc490888b10d96345a681c21128991b2e6818d070a6e1b2c689826d0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x3974661418ba46206540048539031608fc3358935199a077c1068d351a4e083c68e4ccd801214e411f866b126a06546668d351a4e34843068da51a3a066c67981eb1a3536961a08081038e20bc178830305b2368e68c835b1a5534d629c84d90a6e136c26484d70caa2e6c5d09421173e4eac5ad82ab06b60d746c04ccd868234d46db8de1041a07b4736860b11ca20bc17883031af60b641ad8e52926b24d46668d351b6e08546f04ccd999a088410b8d20999b347410e8da2926b077c10689351a3a088c6d7835d1b7524d61108d27041f066c68d420d9b6e38a40cd8d9a831748c40048d231bda36940d48e030316088410a8e0928a636fa0c5cded001236940d48e03032a14e429b818b1c1219ac9ed86991b6637fc5d084631759062e9188d231b4a01546f680091b520d040ca851b0b6e062c0e892ad1b7d062e416882f10460bc40c5830304ea09ec16a833f1be908066ac81a11acd0656100820d032a00246948df11baa24d466682c3041d37566f88e5f1d92387249ac20d1be2065469480090582083c6ea8d530aab01940c7420f8012146c28c8e2f277a0be417d81cd04c650e42aa820e840308340ca80090a36146410089351bca48c468e81a10332349c68d82c104c63754a268d2a9bab098c160851b0a320d6419f8dd505f9389628c84d926961b6412f833e9bcb08340ca927e926b14e449a92311bca34c42e0819103260b0402f8d270372330a6f2c1bb037a349c66182c1265d34de69b935719d1122666f81bd1c9d081e1a28207091134de0de81b91c4934ce6fa8cf7863e0cc42444ccd841a1df400484d90a6e136c19e833b1a02230c0e694390aaa0aa416287c31baa2e761078da519aa06746c5420f841e06640d18cca841f33340d78d82840308340ca8539018e080419e8d011186065429c80c70efa14dc69d87c3058a512a100cd231a560d141008489040e083c6bc8d1c891333ec70c8ddc840334ac28d85191a420bec1008cfa841b06543be80090a72136429b84db041a08fc0638d29091234cc3c18d371a761f0c35887451a62349c0df81b50352330c68d8d1d00be077c133818f1a020a9a244c1ef156908360ca82490a72031c68c83671a7506560ca820d19ee122472c83671ad9135e29c80b31739122626b819519ee38bc106851b0a32122417d853916da0bfc684c0b316f9135e0ca8cf71c5e083400485391bca12246e6821d28b2394a244c4d709b2136c26481df03c607846ca8e511a12163c01b8e59246a122435a869f103a19c47268e5311c6106c6f4c6070c6137963be85390a6e08fc3358e53044208746d78dcd23ba078c6ca8e510f06395472c83630f7e387c3a181b51c9d33de19881950432386467b4ddd863e0cbc5aa4cf78a720cbc0598b5a84330ca45b6420d832a146c28c8cf705f6083410c8df51be236fc9de82d901060b0c0e18cf5231d08660ca8cf7041a146c28c82fb0012136426d8219277a0b0c6d482a70556397c1338b6d05b237943c1814703e2377210cc1950efa002471782191b5e06840cc81a51c3e365472782691caa1e0c72c8e510d4637a210cc19519ee3734717820d0a361df400482191ca6074441688331082219c8d48e550f06396472894631bd236a40f88146a8c719c435186a91c9e3934a1fc42f22cd46a68d48da91b2a09940d881af1a9238549c980ef05b609d412751a989b2136c1348267054e39c210cce2f001214e426c84db1ba246a42e38e5103221e0c72a8269287d083610c820d0406373210ccdf5043236fa67bc0090a3633dc9568da8a89b0be49de5357837606f466c4e719bea387c0d081b90376483267bce710efa14dc16887c306ca33da906d3931b5d39c60048dd51c3736a416193571c21386628d8519241906563be80090a6e386419e8d01289a0b1414687c31baa06546dd8e110332367a6a9cd931be206646d641959c32340419e944d0efa14dc16287c31baa0cec12b82d504ea078c6cf8e1b1ce2354c45e819504f9516e6dd8d9f033e39aaa26ce191a020cec19e82572897146c9dfc26b255b07940a34e199c320d64956835f1acd4ab600492ad037606e40d08e1906be4efc6ac5449852e4e4aa18c5c11a194f6e29c86970cd54efe6638e5d1aed4ab670c835d255936a6a1893bf1b5237b40cd81b328954efea1894491b1538660048e1927b64efc11394311b5251266c781a10372360c72e8cca9b5306640d681af1b52397466c53bfa7b638640049449277d512ea188da51cba3352a24c0091c5a367c0cd8dbb288f0a5c135544380be064a9dfd44306b6359c6aa81b5033606cc9df5443a862362c6f685cf033606cc9c98da4a7b73864004835505820d5e1ab93c99ac235540cc81b1035e4efe6ac93938322063c2e0805f19d14d5e6cf8199035e36ec678932f80be063a70cc51b0a32375470c82c104c60bf419f4ec9834236b270cc0091c3207b473ace111c5a06e40dd81a119e239ac72e8dba9c333754004851b0a32136426d8e1904ce0bf419f82a91c5a39d4708835b1b01375600481e703be37546dd8e1904d238447168e75837206ec678805f032617047354e5f9be238740dc81bb19ba38dc72ec05f1c7b17040c94e199cea39126eace451c22068473a82691c5937466e881f528a635e46da4dd18a72516c8d48db59ba237546c181b11b69) (ReplayFast.packedGroup 6 0x2db668c8d05156a002468d8d6d0232337c6a48b6d1b2a06bc0db8df51c9e0d0412586b11cb12db600485190992011c8e482690fc6129c7248e550b4612743ce8b6d168d347602394009a370d0467b4d19863e38ba682c00902f933d667a8d049a231674687c0470fc534167178df50692387a680c28d0679071630681c499ff17040c84cf38d920952676c33d05f133ae0d8817c8eb71d6c40e4ce98b820a340c845818b3a339226cc51909b214dc264879d0b01339602187e299b3095c19e4cd199a2396266bc56d0c8933566ca83431b1d334671683431c89135e26b8ce9035e366226bc1b109ad33362e08cc0999735540cc81b11ab206546bb4cc39b3e06640d88dbb032a39aa660c6a3030530a66148cc11b1606cc66a4cc1837206b46654c299bda363c0d78cd8973f0fb403d4b6d9caa1e0c72842018402358258ccd8b19aa06dc70149358b82065a3e6c7cd0a6e1f0c70848c39a2239123e6cd811b3e04640d78cf08913028c01443578f3251443ce4303865226e212dc0b31a310966197831f041b0ca45da4207a47e48d20e9c2df04a506562e0809980be065a042c60b038d002600480850456074c106833d00120654042809904b60964103420d80120654042809903a6096c113851b0a3239c49de820d05f20bec13381e70f39096e12c851b0a3213241318269249a096c17c93bd1b5e39546a48e150346069436480ef19be393ca0a8e49007a12742c8855884b306440c785c100be34dc131825904b72c6419e42598a36146417c93bd0911081e100822706be39d20e9d455013205ec0b380850012081c16181d3289e34020e9c4d909b60a9c67b825b1c3e06ec0dc8e4f19be074ca1842078586136426d82ab0552230c6804099810a089c0048da90586002404282270132354c6d48195040e066412c833d1b5e0d141814259810a002404c82070332089c6a98da9032a0d0412c83038a3614646d793bd05aa0be4181826510c236e469e91c50b2600ec91a42078012021404c82271aa637446d481950a3614646d38d83040e09646ca93bd041a0be4132879906ca4f22103c33d040e463212cc22706ae36a204cc0990322063c2e0805f04b2366426bc1bd199509660d881af272502661138da905820a3467b8d95036206bc3e6408581320964680851b255a026412c8d01010a230c135425989ae021404c800909b2136c12c82ab19ee387c6ca81b503661f367278e5d19bd135e042809900120cf412c8cf71c3e36540cd81b50366483212cc25903d62ad212cc0991a65021604c808504b20cf46994259813202140ca80090a3214dc16282590f8e1f0c338863f0f3a381c1348dd11b163514704858f117a181c1acc81d11c618ba12cc0991c2202160ca80090a72146412c866b0d2a1a6c34f879b010a0cf4680828d03be516a042c2c3055a083c13f8e4f1b5e06ac042427f8662083212cc25904fe33dc729427f84b2092413f86b11cce002419e8d01051a077c6db819f1b3509fe739825984b22ad40f08d0119ee396212cc5390492031c33881950d561ac412c81e1156909666808cf71ca237347278d2b0b0645a4111d1b903a1086613f8308831719545d040998a7202640c58219047e0d8493d42198316026416080090a3614647048dd104c638441ac944d1be9083e2e38190841b0cbc5b2418b81320b04167818b1ac20d94708418b8a7208fc1aa8361018e34640c582231ad9062e29c853709ae19545cd8b5b27562e7a04cc0991be239141b38d6a813348c41a081950012062c04c8d231b5237b41068e090432380c0df8cd500be063c1078dbf03ce381c90d88ec843302641068e09001236a49188d2303160d040ca85c10322064c02f8cd5041e033467f420f83a220bc178830305b20b6c6fa82971bd5083604c8ded2462348c0c58195001214e43358d790b8e36fc0c881932742017c66a81bf1c064f6c6d9836b052e37ac16d8c29017e2dda04cc18b02d248c40ca80090a72146c28b823f0cd6083c49a820d1c52366c0bc81eb04b2026473381bf19da017c0c781930ae2043c014420da462062c49a8009032a083c11f87cd0b8206449d082591b0e083410e821916da365416d91f51b1909662e08193003e006400781910a7219ac0b485190a2e05ec0f685fb0c4648ac6868e2504b11f36918818b126a00240ca820f0a7208fc33583410f9a07ac6608d2119e618346d28d4d1b4533060048195068248c40c5823f041e24d43e681ed1982088c10e8dcd06b63572660c5390a32136426484d70caa2e84a10879b173e0d9c2ec8d768f9b361c3e6820c926b00240ca820f0a7208fc335834102de083449a8cc1198606d40d98dd9272608749d0821916da393c16d94491c2d330e6e287cd8f9a0742660c0090a7208fc33589350b8206440c993a100be33040d98dc5043a08645b68e1f05b647d47094cc199a2087410c8b6d19be0b6c8fa8cd6926b24d4714420f8a7208fc33581df03c607841078e291b3624d60da81b31cce3974676420f841e515c6aa420f8a7214dc1078e271a0a181c2c78037246a207447186330836121c711420f8a7214dc0da81b3041e017c0c985c11a1e399401b86070b1e48d440e88e30c66106c2438e5a841f14e429b8cc119d600dc303858f246a207447186330836121c672420d9a4e346c0da81b31a62)) (q (ReplayFast.packedGroup 6 0x486e28192ac90e705543be8729284621cc97592a10a06234c95a87bf0916486c6568c8125d311ac957c38122694ab602082ab252f017c03d4873a8460554166812100821df439487bf06e2089c4398a3b14722fdc93f9273195a24ac27586e311824bb45674873824201bc04d853509de150445f846f10e546e675d85e90a6a13ac371849f2372210a8bfc467070245fc29f527f89f22c7c0a18e152301207e388881ea4f7113422883ab091549de8d09320a37310443c34c87a37232ec93b8155058e4aac65a8cbb2542140c643919d08ce0e04245901ca4ef4eac5ff52718d8e12ba922c46f27f148f6712921d82ce09aa8dcd1b902aa0b1c955928b2542140c8ce848b243632b4640846b24e1486e2969335185a30542339270a37346e45fb8a3914760554966928b02860b346569423024230cc09a813700821e34014880b159e01dc444890b190146e62968155251646e20edd40b0f3a149c3b98147011a07940ed520d86622d828fbc51323eb02c40a751b9921a4eac5e051a986524f5a4b2c62512c9469e7518912a33b4ad40a44a5582660bfc52a519190d60d3a8c7c00f0022030287cc4fb08f63b323efc0b106361f7c0a848e7863e249425b91a6900f04cc189880721f122a645488e6a31b0ffc059814b247210d28c2d0e521b5456611b817ca27b0c7c3ff851322ad44ee86f8fe30a92433a87cc13306264a7a872cfdf0a92432a834d069200d42e62849310924b1c4418f8351253e21a42898924a1330c549748dc4a1173f5483fd0bb0a9242c2834d11f0a924432820c0e50fe23b2606491a1029e144c8c34ebd8842430a75bc16b252e02340144eab914e23ba751c0a5029139d609b80a3028939c6738909921ca0b6c87f4e719ce2424c16b908a9ce30b8c16c90e09cdb1abc35490d29ccf34cc27c8e65a62e49322e8c4cf0ba1397e12e8e5b821203d272cc4c709aa049272ac4cd24ed394e2d186449ca305b40b482a89c9f42bc85c849d1efd393626592ae9c930fe41f98e2f8b3647e2716c05b1c53010403d4b1f9a6613e492685a5163d389e11a8a889c4b04d40b682610af64602711c5031a660f840914843891a14c444145618dca1b7c12a88430ac1387e086945e9c3b19543d3926f2795386e09993509c2f09cc13586d304c1385608580770245384e1dd934f02913826388831f1d55381e27d847b0a99380e279924c9a1b05a46864d2d836234b26ffc4ed267137b6083915894ab0c6c52a4d1b8c2e346a6eec3311bb933ee1988cfa9bd716648fb4de5836a3af26f0c71b23391f762c494088657041c195437586ea1f721d4c375075137663af91909bab16eca0248d38582234a0bac15f02e9374627984a89b9b055ca1a415b89fe056a6e2c76b062a461a6a2c75f063e480a42dc2e910b6216441e89291a89113e227844d07664fa26dfc493243936ee0648765114204cc25e88a69b7314a4223c093088d36de139826b0da61c2a6dac379095136ce1ff941c9b5f0bfc9e24da9a48a0d0c1a28fd29b4f0c846d2c32512e1368e37e879e9b37273c6ccc8fb135136563dc83709b1f0b341b44d8d8dc6453a6c5d0f92192068483f4d8786f234ca6c1c77b0a5135e629c8d349adb44ec86486772279357638893d69aab199c2284d538a4e050a6a6c6550cba261a6a4d403147534ae29593ac91b73a8c69588db208206bc75b4d45826634f61948e789a6f130c0a641d783ae07d269ac37d092a285609c87750a5122ee19488ba9407114c6938a1508aa119c5014a15942a116c5004d3389f212a2698c891117134ae7518ec5209e06748344d2786f20dec9cf4d238a0a48f2690c505092a0dec390810d09c5346e0f186449a33200c17e4d0593d20e044f74407880e112a661c471263930a623e918496331bec92f46198b7618642bf47cd89de4c321b2c0b302a10026004817d19861fa458c863b18520d943e64cc38fd2386a3e6cd550f9a358258cc63b1a0a0b043f48b1906ca330c7084d058fd236a2680c04919ef16848fc4cf5859a0492676c5390a6e121a66ac06f01d12ad634f866a931b26344c7857e8fd31fa455a8cd50fd2396266ac7e90c760d9c6b68ab580120cc49c883291c322b723f4c0090fd20d6c12047e99b021324004835d070d18ee2648009070d13262648cd50c760d0455a8cf519b21fa266ac51b0a3233460b6816b05f9200e04688029997188c2bf48c982c223222acc6c90ab1331e29b874d0f8d18ee31d8ab586820024120463b85a218ea3e6c1af198d18ee31d8ab51a0a13241a08b9d04ca095c3e681191633332c6b047cd8682146426b85c116321e643e64b198a3214dc3e18cc10f39135e26b8b18973b146c28c8d0105f12ad62648ab50012146c28c804704c61f8c99882fc8c772ad4004863b0082011c5ce817c8c7700246828cd10c76341416284c90682146c28c874d1b6a098c676463b801205f42648ab50682146c28c853719aa1f1c3e1863b1b6a1a8c3ce826505fa337e04680a68c77098c134863a99ab00240be8cd19b7638440cc81a3034a367c67885811cd513261a0833b09912db60b581db0aee00a231dc0090a321e74138863b0fc51fa6004851b0fd11366296933489930d046828d1916da33dc67a8cd1156a0d0400484db0992387c12581270d621aac02084d91c9e06d466a85a70fc5) (q (ReplayFast.packedGroup 6 0xffc4214f4d9e9a2ea411b8a749e9b08a41188ace9b6f09cc2cf8db6864b0c949904cd985fa336417d4f478a4a051a384c70924993cee18d831716bd366e11787de914f0cc45c0443387fe225445384b908650c9618983249b17149c0a34d839b060c6c1898b709b073024192c32517010ea639481550752056c27f854d254a0b348fe928b024a4804a118041021601ec71283e104de09ac69981670b4e46042bd870a9aab14742284b038502065a522c563286129062bd857706fa360a2fcc5690ae217e2440c57106f615dc1be8d54875305541a083a9059a47f40a1928b2846220472c80410a36149c3d981db148251446cd9349148a140c70a923d234d291616688810f66508c8fe8041259a0554394919d091640f43008a4516060d74238807b00be362a581c471225529165598ac708d20e048994a41859a22043d981550e524a84281848b08e240f43009020910305541b894230242050c72c80410a36149c9a481ef0f3521662b585730bf5174ea21812888631e540fe43a982aa0d04a3a83a9059a508c1b88431148e290c65885d303b611c442c919d190a122c9574859a84647f40aa82cd1e8e01042818e150052212e05182448ba747f402082cd02aa08fc56980a7175a006404480b100f63d3428182b325422fea218c155059a0ea41b89423068210c40ed93930c52174c87e86db0e5a09cc8a586e583d634422e9c6290a6a055416693368863508c1d48155059a0dc48fe8041047e2c0a1d4c2cd28ea216465884eb091a290452287290f7e1c4479d826f04e609345699481061a0d7485486e50dbe4b6c5fd810705660a0c4268849109620f4440890712561cd48c387a70bba174c28987691156054c02b843107514b6e569942323fa32c40aa92a10a062eb48ce8c851c5a02c411583811e7d42a618682cd02aa50148c3876b186e4b6c5fd8bad056608ac8545481a84647f40208155059a3954a3b9480a663114434e844a9e771ca43df8859284647f416694751962055436d8ad326620c341ae9405230e1dac61b8333175a2fec058822b05663ceca3ec08928f1501629884eb125224ac2f488c1093e4bb41c08bfb255a3212998c2cd02aa51dca3e8368a623143c2124859859a1ca442c87be9e8f010400d8109024a3d0e281807a90b351dc8fe94230082055472a9475280a09bc139824d29020c341ae8f470dc630ac3af9321026624a442c82e90f062d0405181f1158e51e45d180b104563d0a7a3c1551caa508c8fe8041280a09bc139948128ea4cc4051833f061a47f429a81552542139428194791e8e4c442f49473093e0e046094f47958e2e8c11580b11e8d52061b4823f014e1f8c00c80210ac6159c0c9826128ff04341555405a8ea055439486db28fa0da4186933128fe1894a02833ea8e704cc3b291b8a80b508c0aa940123fa010472a810d25423944a028503003e01eaa02d423014647f402081551caa043498494050052099ca39547f8a6a49da998c30d161a4cc45a0547da3fa508c0208155047e4fa40538db704d60064010856700f64ab4130547b83c6191aa3cc05b018151de0aa928aa8eb05549458d8709f251d49d28e1502860b34975923d24fd51d60aa8b1ea8e31764818546b8bb24b7aa32c1590f6a0dc296fc7110ed60ca496f5359a6b20cbc141546387da1802176c13504c105960b1816505d9517e024814692cf12bc8eb939112cd491e2eb9246a8b7158c3935459831e06440348280a8af0f846fc839ca8ab025c0ee545382ce05ac0f9442b86620cbc5af4427884e141c215545186520cbc5df544f86ba3ff2923c233248d2ac62ec8ab0a89b51242d085290ef2190a967c3df259d4a9e27592a6a66f4cdc1b6544b816208cc07254498b4218543215439807e16541c8923b10364552a1ac6170c8550c62b68642a843185c0ee53f59d424fd47f2541d847e0dc296dc33324b2095c96d54098f06452aa02c1dd03e9500e0598434a80315942ba870aa7d3169c0f58d0ea7b707d40be53d783da191a9e4c1e119bd4f162d293bf809247e29b8d371269d4e86545939f91f62a6a97bc53508564bdc3c3429985360a64271527184d249c299bc30d24ed2c5e3b28e1b162d49de93b8917266d4e4e0f78646a723167c2d084aea6e3159c2ba8642a6af13ac2788c7a8a2b1dac28a92dc88ab11549fc5353839a0bea998c1330eca4cc29a8c32906622dc2938d1d724e14d3e2cf870a90bf202c9a947fd8db6093413745b98a720eac6df4375911e109202cc48d0946127c45280ef071601642dc80f70ffa0dd2428c85f10a14cc68dc931192524c82986c6370afd476626691d8a61304d4087529d86524a7287bc13904ae4efc17a509d8272095c17a826b028e023402380a6990f26ac4d6802890e70c3499041db90e6318c99893090db64c444398c63190e31ac986933126121b6c277852d1886119c29f88b711120e04161827304de1b1c12b848b1816076c88190f70266427439682d924d20f1a984c4ef0a5a310c233853f116e45fc62e93091a654cc64398c6326624c3299cc3f726e20fd2998c503021a27dc4fa82c3024e01e403b918123aa043c98ec489070d4c469488c5ca61b2f3c277852d0ec5321e4398c8718c54c261bf93090bba2aaa643c71109de29841988b8290e721cc64352ad8a064a828fec15523f9) (ReplayFast.packedGroup 6 0x41044074865a1322dc242fc651171912ee11a88652132304a248c13909120c941d487290e220c7c24884bb056226944d38bd708d613c44558bf10a620e041bb8bfb0eea4a9c04d92b50e5e127c36d872d0f3245c43e386a30d5244ca397c89f1146468444893110f4512ee2488325063e1c4409c848907521ca425d885f0db64a4439787750f3245c43e3863f02f9217e192831f0e2222ac9ab8733120e242446091a10bd2217c3d18bf117ae142452c48ab9a66517c73344bb846a2194492810717ad12461928491056a122425d486d9e1a3b1c0668f48897704e41928ab3115629d2248c4910975219611a85dd11cd12ee0868325063e1c4416a848910da12ec11d82c325964d5c399890712124684764888f26421e8c06780d70612142428787692172219421288e30b1a18ba244c3250912251ca028325129208d454c88fb1c4d252684c8925020e2efa4a3c10d064a252408689470db60ea42448d83064a4c24161918300f201dc137816d158e25344a54ac7846a42644738351139e176443491d5005230cc7648089011e02cc9b18c26928f0ea42448d83064a251ca028653097608d454c4947821a1224192894712930ab415a9309230625344a4807900ee252e8ea8029014605f24a3c6510ca62dc225dc711124a12dc25d44898a060c9458e84890e223cec4a386db249a1cbe4a582b10e5e2fec4d289a706ee2fc24a5c94b0a6a1d7c93b86e322ae24a44988bf10f06223c438924f1bda0d4428880cf01ae10a24a5cbfb020e249411a8ad2928f0c942449405064a1224328931d26bd122624484918db64a62244c325080e0ad4156810d163a04e42818491274a36d48c1894900ee05f472f8489254d12461928ac7128e252c2488ad2880f0c94388831f0ca2101c98ec4b7291d101e20384ba963b0ea4394931d0db62c72a45c72526094c76192948d096e13ac98e948b1b364b345d1548f880e2492a46c325263a4d7aa45c2b1259a2fc29afd35f280b0ad41588a88a6bf3cec38887330976230442f8e26a63b1dd409c92a7021a0b0c12b918305fa09ac03c880b83ca337a382c22f080f08d453a4325864a202c20383a9259a316c27592a70eea04e43948b1d0db61c1498e8bcd021a0b0c12b918304d60bf403c81e50fc54c7642f88c125da2aa258ed2a70c764b343ba850324be45c43e386a30c7e340435483f507e201e426893489017101c1d48c0911f6202c5e64059850e0a0c0598058901727cc4f8810d26120b0c8c1807900ee4c748ea4407864a0ea4394880b080e1b6c92f91710f8e18fc1c34407864a0ea462092cd18b6202c953809b070214c423584f1093e227c45191a11122101c212480b875230246208325259a316c6c1876b230e24ac444890b1551175605883311d91101e28788a7230d0c961d48c67064a2f34939892f107a2c72192c5d507520434161918300f24c244f989f100ee00a48c08c670e521c442038c5b064a302412b826b04de169c3f1870b039a1ddc17e4325864a51cc4944407821a0b0c8c18079261227cc4f880770052140c699870928ae0f5420388f31812095c953826b01464722203c0a90166101c62945d58752319c29a8c4109e217545e6880b18b60e04371849f113e032458ec32b1701202e5e68715188213c469984f9249a399c36386db0dee004c9f092a718121e349af880b055a2c729afc2d504c209aa2eac3a9188211ac6338535021a0b0c55485dd2596316c1c086e30ba94b2e27c8e67258337e4093513d8b420e622eac4f10ba921b618f8711227a0d3425b8b1d10d94a9e09c8146a3df04341618126a3731b6c3129170a34b08ec2eb88e6a08324ac26080d326bd201e11d85d7100d2266388936a898b1ec423f9344894314c4275848d08b20ffc1d28381162a225c44c888f0bd2131421284a10206041404f809d0fa9387638891a11d9250143d34e0988d24b0258bc471123b02cc70e48ab863e08bc058846b25664102449c1f503e61894965486b85ee461a329c7111b8a203c49584b71639194618f822f01620d4476488688bab127c45185e9111624248f744bba34a1cca248c4eb06ed123e17f8313241e21ac1a644338c42102a05ec22f01c902e622b862907fe14d40998765241e2c5c48b8921123a12c425c84bb091e124444a84331126230439884350ca6194421184290baa02e405e88ab00721f621bbc6e30a6a1c4418f875f06ee382493b8929125617a48dc88c1254e127c09781310e6600f407b8421082e0d243fd90410f9702b43e547df845e0ac408387dea913468493bc31f2641463606683c8878f22241e344bd81660ffc29a813306261d940a7918d101212f44414377863e49da0b2ca550eca0bfc189813308d614d43c589171242248c06488571b76224c438814d029e059417583770802100c1a78103020a033c0e38427105a0e143e84b1588d60ffc58a548789f60eac23d83f28fe7142c1bac3750fe548b61bd922ca6b7223c75d935aa90b1fc407354839eda3cb67b185491e59520631284269a331dd409c82571a314e0e23d83ab09f64e0c87c54518b42165c1f854318146246aa02c0a90c9a45d299bd1b301c946361ff80b308b246340a584b925b7220c40452af8c7e45c202bc057025e04c43eac7d5100203da91ec71505621cca87ec23b253d42a608387fea07b)))) (q (q (ReplayFast.packedGroup 6 0x1f7491b930a902f0c5c083929e8fab0cf480d4653808e202a304c33b2035123e0598ba085074cdc0a7405786821ca402b87c325160c7c43a901a841b08342779307117e21c445b88c111662124064871505620c5c08382830ca64594143873506a2054436e812f00aa16d40d2820904aa20fc0c3420d902e08321d4c22f01cd08362779307117e21c445a8ebb1166215c064852f02660c4c17f83a8817323ec60e4057a51613fc29d820d00ae4a9405c86e30a66483c2478917055a03243ea88a0841b13fc2a692a50a761824099831305fe205c106805917bd083627f8dd1249a1694a2b8123024204041064609a51614ec304853b2516361c6e88b1f072e01644e0927e817302e45dc4609817230721d4c765241e36ec45082eb029e0d3c174878b0dba1824081808304060ea412942a590e20d3a142c2810325015e371853309d6123438a82b1062e041c91e82a526d2241c1b9803d01922124452916502a20a1402b4891826622ea445c59524692196045840a90bf474c0a6484d8a66483a40bc2b11dd9201e11d80b314a51ffe11793788fab0404092472f89fe1532328c475281d0a0e38a810705062134920883d0ca1194e91e8907121e03249208651a4b6459228ac867103912ee277881689470c6c18b8b6486a70d4c48844a1896e4d321d4c2df038d0dde478891e864b3f9475081af1f45092e18d928882cb0ad411a835082bb13bc15893a680b30164966832500b2055c05c83a9163e13fc0ab8d330a9a49342d294570246042c36d837f06f2114c9b093a52516050c8c08149136a27d44fd809b0eca18a497b40598172016419284ff02ae0ea4952928b1796301c38a832102ca153c62e92dd02ba24ac5538377187e230427892d082cb0ea402c80b9064a055c9458c0702664a945e58321020e1c5427f854d1b9a1ca40b28c3f09e21f04229847f18a202cc286815282cb055c9458c0718c21d9429a89ed13de13fc2a6845326c2381c70a8c5d154e31448d386290bb208e41ff864704963814755868c82bb381c58b8c5081730c9427f81570a9a4a9494581651a664d1c9268b1f1b0e4e94711870907c21b6c9b08e071c2a040408481211d6e0ab49388143025a04dc8c08149014e15e432181f5044e02e418b929e817305744d78991133a24cc05c89aa82cb0c940ab928b254a016427f854d08a605940a1854f025a128423d84a3056a0ac454344a3894612ec5f944a18e2212841588711094612862508bf282cb0c940ab928b254a016427f854d1b9a0ea428a86510ca60ac45fa8bd5177a18a40b2465387520c940ab8dcd09fe153402c92a525161454328865317aa201c5de46518e5e0ac45f9847f0ca11cbe3978cb517e63bb4616472f88fe1ad419c8651062e3f5c11a88fb152d1456192815725164a9402c8e070ca20ac402c8325254a055c9458e070ca24d8428a8653820e0c5c192815724da43f2328cbf517d212f45de4515996a30b425e8ca2897746945ea44a197d20c7c48e4491862e2f021bbc5d71561083615687fe80b30c9427f815706ee052402c82ad024a04840858e2880b30ea402c8325254a055c94583771b9a13fc2a684a109361ca43e0919d0c060834388833909761dac3d1892b118224a4447853109d6114c96f87330db6384c1c08491188512ee6058c010702175c89344a18e2211fc3d8820d097626dc6008c051366128225dc1330ed61e8c494947310860ffc62c43778752016419292a50e22055c945853109d6123427f93611c0e38540a1812d097608341bb82ad024201e4712826b02ce46044c982b312890dde58b8376841b0cbc10644bb979e315460583ff0a2912462ec8aa086ef3014a358aa480b31244192815709fe01641568121024a042c714814880b3124419292a50752055c9458339093613fc2a68dcd00b2050c8ce812d06ee128e083831f21fa12ea1bbc31f1eea403c1c0849d0ca62eda02cc7b10d5e1ad434e86a906ee041c18f871100b223ec7ba9013202e40549ac86e313be276c2d7860701de15821bbc31f09d63f5c11a893912760ddc5474491864a055c94592a526c2381c0a1812d0e220c7c24882b505622a1458b8a8a89230c7c2518491063e1c4458b823b21322eea251c7110946041c25dc925046a4e82251cbed26d62f02248c10721f912261c083c6880f055c9454059862e0ac438a84eb0a624f0c02c43c789d614c424f4059820e1c5427585310e66241c48480c9109217a402c8150864b124424483250e5e101c36d929126ae128c23584bb05621cb45df8bf107020f1a251cc1311f62f5a203c72f0e220ea42488d8309120c942518407055a0ac49658bbf0202203a251d3570faa23ec251865117e11f569ab8c130ca230aa397c7110922122408684bb055a4b2c397885f08d612ec244810d055a4b2c3ea872d26ae0c9415a849107022a641e3c7111b8a203c49584c1078d217e24484bb064a0ad455947d5864a1c441d484911b0612249ab84a30ca21cbe61588f301622e8a328c46b0e2214c41c0849f113e228c39780c923423b2444580cd0f460f2428984c10299128e9ab8711140e304c5058c7b1b8a23cc4078531125202b405581030bd2127c251838b0fa912ee24483250ca2101c36d929110be2e8c192846b0912124425d86db25224d5c328838110ca2a643888dc511e6) (ReplayFast.packedGroup 6 0x57498492cd021a0b0c4248383230601dc03c83850a5a13bc2a088bf10e222cc8d08711063e4cd476491870f4e02a4289864d09de489c0b28a9512820eac8bc8028870b0c7c46583850a564cd40b28a92870b059455b4383a59a170c277852d0a8222dc44488c1116a17a444788b3234203243be8711063e4cd476491870f4e144c28787670ed20534260810502060e0c237831f2342461c3ae850f078e0e042ea8b68870714b42778c111392271c23780ab0e6a0e141c187d925f624042d786eb0e611cd61e480cd0849170e2e1852b22c24cd445985d516d5170e2778c1d18e227046e243c7878e2594211415d850e0be4251877d09de0c7c96687350a5a150445991a11346055417c82870946265c281877d259a1cd4277852d0a8211bc45980c906720c7c394853b02ba1f1c3cd8799225a395c31286f5090e0eac46b8147025a14940a6814f020202a497e84510b861c9a46bc09b1341057618f84ef0efa4b3439a852d0a82057445991a1132a032446b8147025a14940a7922701524d8c6e28bba91af026c46b4997863e13bc3be92cd0e6a14b42a0815d116646844ca83390e5214ec2378997070245fc36d899b13471d748c3499b8f321e743e3913d0d5244924cbcdc5176d26566e28bbc8e6b2c74295916102ba4cd45dc428785f2055414384a2817b02c405e4287a54e1dd409c8735140e1dd4953809b0efa13bc394853b050e14b42a088bf02ba21c44ca899713361f1c3cd8625063e2686277852d0a8222d444788b3234211bc85c918693371dd418f88d788de13bc2968541116e230445a888f116646840648711230e1e9c76485130a1e235c3b387692172193405480ad015605348ad86250b1a295c081837307161e744cd8bca932f0c7c0b28a86932b13bc2968541116a223c3ba846f134226541c0917f2372109a4cac46f09de14b42a088b7118222d444788b3234203244cb89950e220c7c8c387a71d92144c28787670ed242e405680ab029a456c312858d02060e2c5ee49a188de13bc2968541116e230445a888f116646840648711134626845ea831f230e1e9c76485130a1e1d9c3b490b9015a02ac0a6915b0c4a1634081838517bb1e745e5d2fb0db616bc39842878efa2c748b088bf10e2057418f81651505057645f887109de041c158831702ba366c1434b1da7562f7a566c49d2185281e09c870712ce45c217cc2f902aa128c9668acd0a5a13bc2a08a0711652c5e0249326959b300c6818c468be717cc5e542f989464a9c3ba813902aa0be439ac25705863364329826a85f3128c95392cd017604e43ba8cd102aa18ec69a84ef0e222c5c58e9161116a22dc2f488c119b20cf4401808d05f21e7413286db278a12243988acd0b9e2afc03c8734957f140c9bf812690e7033477144a382aa21cc5ee84ef09462fa4117831b11964b2455f44a3973214b4251933516ed128e2778b990a5a150445f887109460b0c4db830d02ca29ea3efc52d264a2532251c4ef09461f7c5f38be98a5a15042ea88b28947128c2778b9916ca14b408382b102ba150492e828782ca0a1a5eec9ed10e52b1e198932090e713bc56388b310e617545c3487389de2b1c45991a110e6281e8d0929d140d21ce5ee82c310e626da5eec4ef0e2237745304bcb8bda15fa5e3d18d22b52e86158831706a12c769d58bca962f4eac5e44acda7562f1a563d3070a8214b46274ab18216049a552c49527152a1623c944a94a74e241354a0b81363352503c5d516cd21260b6921c8f1b01dc8c1473580ee00a2143c715020e22cc45b80c9109223043c68151050e1cd418480550b6a518443049fb88f2151243dc80110f527d624c849704c127b62779307291222ca4efc34901d1276e0378126938324bc23a92410a8926de87b909c91af118c05988950192144c28788d6936702cc9bb406d89ba01b24d7c0b326e92536099894c934f05440588b52886b2034064889b11664fec21a499d88c614b429f88b3019222544ce49a58a1614fa4cec3ff12ab02cc46b4951901a032444d88b327f92536058935c92971c1c930879f0a4e259a4a4c4d502164a1a1d8c3b109c5251e2de85fa928b0b0c090493b8272334249ccfa303323ef243ac8751ff924ce2c78172921f21bc920940e920f48bc1a7487590ea3f9209dc9070276243a46fc30905e2237a492c867104d247e73284a8923b016455c49118d5e3f92484cea11f4606747de48cb89de232a473c107062e0542465c86910de04ee8d09241027508de11b85d911cd228e0d18cf8913b0d0c1a38fd4908f36a47ff483f82da05ac17a47d580de0482253c5a10b3e129a0a5c89d1022052a32dc33116f1158649588c10e610e3602d8028871314d497940f189e20e2205bc4eb0dc64bb202bc057016e20fc05b805701e22a3c47d928b153d03c607880b7063e1c4402b823506a224944738869020e17748d08bdd0f4e38745f7865d16c904ee9dc918681e302dc1a0831f0e521f0c3ea40bb8276397a05bd2a500ae228c15a92eb159a13ac4aa895104ea0c7c38883410e521f0c56991610a5622cc45a890d0192468476485e9153e461c3d382570a261da43b38ff114f6053407880b70176196c0818845108e1f642b088cb071a127a451c3410e520b0c7fe92a50f8521d61a4900c81e3093c0788250907f0ad41588a8e8fbb)) (q (ReplayFast.packedGroup 6 0x90e12184ff0a9e3814772424395d236bc6dd824315d536ee8cb8daf070e3b9c6dd8aec930717f42fd8721240d0b3e1679163221619cc88642cfa21e445c33f911a84db043416692a123fa508c266921a848b0d741368bab048a2dc44c28983059d09161228b5f04da2eac1ad8918848b09d416a826d175609141ad83550de2177452d87e982120982136c26d25b91776a1193e904d50ace9d2891284db09b41ad835514ea0acc2ee8b5f171a04342b0c503024909b612286db06b629d41598b5f25d60ccc5d18b7109d61c442b0929c848b0d6c1ae835504da09143a98bab15ce08fc0f68a7517521e7c2ec8bad1ff24bcc14cd409229d0916136835b06ba0a640f686a704890a6681d900d0f3e40d43c18bac84db1fa41ad835d06aa09b496e8ae7047e29d45d492f7053249e45d5429994ea1ca4159860116be140c70f83db1afe0a6297bc75328e22eaa979d1230e5a4462976c1b3034e40fa96fcf85071d4b761aa835b289d4b66014920926a5221e2358381110d1f3e330932284a70af43e78252a5a7047408a84e2a5a348dc8aa52cb8b1e509a8e5c20b0cbd39be0e68028909711b42a142cf817614141678155284647f452d83711caa010402e8e6f0052472c42549419282248242dc76b02660ca442d52058ebe4812958c63f0f56368a94fc4ef26654a26162810d0a0a09ac09382a902f24a5a8cac15700ad08de15a82369fe71c848ca4eb580d6064a118c23106220d3a52dc2d11d691e5e1628796949f13bc52d8dc4938f21a44e3922f234212d45274d458f564a8a69bcd451a6d247e6fc891e9b531c042cb8752913b0dcc9584847908e36a444e8ff2a3cf479c4725287a72212bc92684f526cd332e24a84970a3a147c66552158b22485293fc59b073d49f620b83bf071d485624e9221242a1bb2374c49d24424854374526f85160642267c4cf052648e2936d2611ffe0b5c1718fc4a4d30434281948aa4c30b5c16d8fc6a4b7182c0e4523983aa065c03484e2a44f471c91a515987ce4562685cd0b22a9487600c801100f547de7f28f31019e3c128e9c6751bd146e614a819487270e4c07e51a58e9e0fa430042538d92094a8c6c59300764552212c279084945e60cd9154904f209c4198005830e00140e351598b3617fa8abc4df099633d20a0c88f028144ce05281469cdf04947378120872721ec1c950fd81de03da79dcf3b21ef4ce424550b99db60f0c884509d804a005c05340158046005405350418b4a4d9a79dc50109fa122a776c40508a13b8e11a823917053b2633d868122a138a6210942c830729140c14e27a2be25a64b480e49057389c7144425a3f61e04415855d04a50c8619090d70cf24342190c67d0cf644fa0a0c381028210920a9c133020e0c840a94eb78b0616d41e2867f0bc53aae40a915495c702440ee4243870e19c4394817d048645642ec8ae31fba381c30042c7858e39b68db8dc4858f13bc2a2422582aa0b1c9554181830208922e1c71f0e3a15fc43e85c29ccb185c30982fa9cbf06c4a134e5780aa08240c34e299f223e4c0dd8f9c9c4f389c0d881ad1ff1389e7ee81b51fa52f763ba879a81f34b4c07c47a19b161e6a261c31d273910de21c8437097e1e820a5c463135e22cc5ee814a898305440a784c109861444289843b24de1ea24a8ca0712a222cc4d24e2582b23b92711c28d031d38760168583084238561e1838e95c72b8c5744e058f7a015c1c34dbb86821df45708ae90c8e091c314823b1fbd2b8e571866b0caa3f82572c15d1b762b949d58ada9b7705746dd83870626381445f8e1390e205940be4e0589de15042968ae09bd70b5419f4a5394a609ba572c2c725562b946d78ae70a564cd46ddd28b15b936be6d787bb15d536be29d805915c1360e0998313029d2f2e18f8bca9a7b04343908d3c9a8b2fb44594d3d8596394269bc1330ed64b642a24a5f8a0a297a5e5d1a101922f2a4d2c151029e12dc4d249af912a03244d74cfb846a4e1a4a8c80d12a2226c25984388297150c2a2850702953356297854299a30c7c58ec4630947128c4598b1c996b1ad47364ca382723892223c525088d31ee27393b698c313bc9ab4c598a06385262ac31f19f5314634b8dea8c431884a2a473789e21cda621c4f124f930fe2978d448a1b117c286488789d2221a600c5351b5d22ee0588b74886b0ca409980b308c622ec934843497df12fc3d446fb89ee1bea4e0c33113811f2e05587ca8df71ebc37d9274901f12dc25a880e97db04cc8d080c90ed634f24e0c0c923ee270258ec0b308c62c742a2850b0a0e12cc0a7923928052fa604891c2829712dc0a54bdd8a16150a0a5c0b3029610da152c2a5117d268695c89a09797053c0a8851322ed2c762318543094622ca58cc75f138222ca54ad1611166281e23184a2939303248d087a50f4e144c69b49c7863e21a4437925d234249049dc917693834684064833122ee4dba4d1c0730bb63bc24d0c8b30a85266e3d78b18932f17bc3ac4965866225924cac2af06a125963af941f120224bc25b8941a4824c1a480d41f125e02fc99548d78a5e14ac65b48cb8662507a39ac01f004a0dec060844a8b8717c43a944a3912a032405983c782a2053c26092fe870b1ee4167836a870711e48f88544827713bc09d42f981365202143c4df0555057614382f90946) (q (ReplayFast.packedGroup 6 0x28b41bc8d330ba9230e94589c4864f230c517832713d625fc4cf8a27899234824bfc3791a66289c273917c91870de46998a2723464e0445980c923420c9c4f592931652267c69088c31456195c4bf48c385961eac96b88c30d66398a70cc5371a6917565139161116617544bf432782aa4a2c193899f11f62712193d2a5145227148db8a2f259a289c70c8a2d0e22458419388b2a36f4a945148d2513890c9e8d0832712fd468e5018479145538662558a270f7628a470c938d133d386670c8a2f0f5e1bf43cc85191a4138662558a270f7628a48d189c52382267c1998e191a41468e3dd8d25145145f64bf832d27a145ae3ca86429c4b147c28c84e29c0f181c2c7862f238e50ba5f1c63d26192e86433883296a31c843e34b4f8b0a0f0c9104b4d83be33925a5c0cf1ea92d1e0678e768ea309a43a84b3f9d163a3c16d8e9296731b3ca2d870a966b1dac8c391b727fd2cbe186929e896b4c1c25a931e965b0b344244b139d52068c81f455782ae155a38acd9b0485155e27e92a51dce14ec2ab8aff00b22bd22abc4ff0a9e056c1c38ee7086e155c47d928b1621155e29d93790e2a0ac411d855723462e8237ac6f517c52c061c090c695db4be481c44fd960213f45768b4a960313f45a58b3922be22cc59a8b1316022cfc5039477063e0e1a580cb35162613f45a58b3922be22cc5a38b2f165a13e424992b91602043497e872116a22cee0ae928a966b13f45a584d916712cbe27e8b4b0ca222cc0648b2f044a51dc9d18b00965f4a4436d88bf10e222dc44488c109fa2d2c2768387165e2cd42558b50966b4a4436d84fd169648f40ae92ab16012cbe5978b51059605f4580831713292cbe27e8b4b08ea310c0be4b29a3ea45f227ecb3909fa2d4429d8058961313fc3de8e248ba7095c8df82a70e4a174a576d16115da22ca27ec15709f92bb64e08aec95cf11949ba44fd8f760e1c27e9197169d13f61a084fd0ce208ec2a68ee5169e114c5768ae70162195c97f4b0796962bec3af81070e3645aa21bcb29086e0e1c9458e07282645dc2298b07166a4dd45974b07a2ee114c29d8059160e2c3c59d8b4d097a3b9c5a74b0784764dd45848b3d18b23b9c59f4437a51645dc2298e070a761eec9c39377086e2244583805916214dde9bb8b2ea70f14ec3dd941326f32d3402c8b34a6ef1eec29d805916792caea0989ac96532ca459550e58caa43929bac655063e439621b80b309812ca63dd83871b9a1edc594823b22ee114c7738b2d164a191c314824721c94dae1178242a2d745ac1214b2b965614ec02c8b24a6d32b7c090450d8e2a239c083850ca6c30fb4245535fa646024ca3c535d8e3e17ac3ac4e15806638529acd2ed1d6508568328f3d042a42129abcf8f03623ed29a9c1af1f1d4d36146820ea66f11f499148878a62221a999c6110d2a1912995c59b26cd4c9e2718295160535f62da8d7ca63b16bc2f188cd23f6085c4644d7d8bc635f48da5311915e197a97fcf1f1fc24be47ed5221807a4882212c0ef084933ce0778cf2a5cf14dc3e3528180920e748eb91f882ef1a9c0bb5265808a245243dd0310e5a3ff23b9c87b01fd022e32386450ee6022a2acc49d007a03bc2ac4995846a2652906c63f17b947d618f89c8a367399c1cd517782ae1cba21bc8111262203444d80b30caa10da6d1cafd05ee4a0267ac92910121dac8bb88a0878f225c40483c6881f103c20a80e498b30c7c5f682ff25cd2ffe4e087f126f52ff627c812688bf0e9422f843897ef08bc1a7490f921e0d425f9c4eb0dc61c4493244c38e22130a5f1c77126952f663c1842684a7040c1294bcf8c72368a5e0c50505a2049a5b0c3b9070211ac77f92b520392bf60588a8b8662053a4d5c5bd0bf925a64b485428ba312448d980bc8943040425082ad0249124618d91f4866f12445f98337259a2ffa248cafd13562fdc2488bfd0a560cdc5ff92a3266a2f02248c5d1179e05748b0928b117e1244438816515152bf64d58bf70ba20cdc5ff87c714ba2fcc295933517821dd409c86fd05a245c4139940b19b126ae19b8bff0a7620a44d54337866e2a2a30dc59f0c85102e30d840a866f17445e78235066e2f042038bf715fa2f8c45988bf08de032443887f9241a05941a88bfd055a14145b080b102a20ea408089da95fb457c5f143378ba22f3c57e8133066e17445e782ff02ae2fdc297922f069e08d454543378ba22f3c18a82ff05aa0cdc7ff4afd86222d824d6c7c11b9926ae5fe805917c5247e28092fc8ba32f8c97f85d117e62f8c48f8bd9070214ec245846f02aa467480e491f8a06055462c814915fa028c0528c87021233d22e8cbe302aa26ac4d684f915164bfc29d846f0ba20ace62c82b28ba32f64245891f00e63a5a094c5d102514bfe5fb87bb00b22ff297cc4450cd5251e2ce8946a5ef05b40b482a29c2b161c70a455d8aba0622002c5b70c1a085c00248e5a3f647848da855b11c94bce0ae8058a5bb448484b821720f149e60848a5aa437176497c426d82aa09b2903c2ff1621473e00e802301892c7e0ab8b1ea2c7312c02c8c68a22f08e4625510f9df603347464491862612423c2c78521f9387e189831714f938168e780a0924f042c4934dbb87c22c7c1cd4daf821a0cd24a4c10912912b9e35a824684872b9c0ab82431b762baa574c7b71b99) (ReplayFast.packedGroup 6 0x7c1b284c90f6e27dc3328655018602cc2328f2c89930d942ee8327019602cc00f802501860b240a58379099228a44f18d051ec1177625882c889930c9c2bb857113ee199432a8f6c86cb052c3dd82c88197052c16480cb0a6e3482065c14b05920c9c00b8027004a007c0658ae915ce321a181c46521c9032e18b8107059214dc0048327019625d469a898f1bb224bc41e836481970c9c05f8341003e15c401280cb064e15dc337833d029d0b262ee82c9060627cc00489cf09921d7c1938807061a0ccc4c289a9017e041c38d932d0f51201e16485dd064e15dc0128571003e030c05989850cde0cc47ad45dd85920c9c32e898489930b2418189f302960b2452387af00124a8c4e74303859200244e7814b064e289c4d48107063e1324523875f060517567398d34897306ec0da8ea488bb12e44ba42c982960c9c2ea845d08c615dc2bd85710ad20b2425c898c859302cc231875f094633546f684b9063e22cc44a85dd162a25e44b882c912f5177623184b912f911762ea801f004a030c29d8009064e0de41bd85dd090614042fb83f700de02cc22e45f9917e1fe4070445d8f560de4a0c845d0f5634ec69a445d88c6272c9c088b3117e26bc3fc864d01ce089c22e895e8bbb0de4a0c84631a4e02cc7af8d2f1a6a270c4e58381137d175629d8487003e009406183270aee15c433280b308c635347b144bd8a020fda25cc0bf0cba0cc44a84435817e2a2a191c8b323423762118c63b1a69052e0a5823102b20c9c2bb80250ae2007c4c580c50cde02d49e34231829614dc00489d91a6a15ec2b484b10e1629341938577004a15c400f89f91316031433780b50cba08bc7a98f6d1ed63d143e087830d563d9a0a7c65d065a3d6a0a5c327147e052c32e898a8013177400483270462053c1bc815b147e34cc51a852b09ce10d20a7c5dd0012053c51f8231064e0de46998463146a4e0445f942323fa1fe404d806f2529053e2ee823100120b5419384950a6e2c245248a41025a02cc1918329029d12be3718a3088bb18fc35c4455818602cc79842318462201c22e8326874b08ec1a842318012201c1d28a3f064e08c425c8a3522c222cc8d0876b062a507c4c543a580120c9c403823128262b9c5244231846211541d2445b80b2287222ac3790e0e12ba1d2c80708aa0e9425e80090bf20c9c2bb857108b6281451985d70ba9116e4038455074a12f4193845b141a283c2308e6d2701116e1d2880708aa12f46308327113214ac22d8e6d0a7d22661d2800908aa17e46a485770ae228ec19385d58cca1f1c32a914c897b00241938a3f149228d42309381116646845154231874a002422a85f9100e0c9c3e48d87097a08c45088a4d0baa176c4a745d585fe4462118c57b0ad20e9400484550f92361c38585f9046235245238d8d146108c62bd8569074a0c9c004880708aa1f246c384bd0e1617e41bc8231142628dc2eb9137229e12747c64231864e00244038455074a361c25e846118c20bfc297853f116a22fc75d8871241e1b8c11844bd941e292451d8a4b1466116c9c086e30baa22d21d2c455100e002419383a5149211766e2892f107a22421d2c80700120c9c25e8a11074a11745158655125a226c9c244bd900e0c9c6e2892d125e226c41e917708a626ca22ac80708aa0c9c0048dcd0f62465451084bd149911564038009064e22645088a0d09de3714497924108aa280244cc89912020c9c403800909da115445988951b6624f405a898a927b13b4736845492030c9c44c845b100e00241638a20913328740048059147d201e00489f90bbb226419344b989ea36d2258c4f31b6910e6273917e86df3ffc9308fe8864702cc3b58438860724044c24153a01a3f3c16d8ff08013054c004830302aa0b4c16a80270af609d4130942304d609bc9f4874306e10c0e0a9815505a60b54013857b001209d41308505060613843ab85dd067e0dba181c15302aa296a0a9c00902a6201c193837913e6118c3b5871b064634cc4f784e71a5500260a9880705aa0c9c00489f306061dac25889e880130b4c2828017003e00244c984b90ae2007c49e819702a626a41938025003e030c6d380b308c63d2c79b8a07034e0684a4249938012264c0a989a9061a0c9c3b58999096314b41ff8463026602cc1e3899d0962220a4c9c2d30a0a005c00f84b9821a0b2403d81268013054c1938009147626a423284b9061a4392004c327001212e419b84651b4a128a25cc2d30aee15ec2b88569021a1c8468682aa80130b4c28283270ae2007c186899306be12e40868d210e4249d40c982a904ce00224c9c30d064e246425cc33708ca128a0a9c807064e1eec0a9882913f9054e29b8d21132602cc0a9880d11362024099876513d20ffc22c8535097110e623288111262203444d865506522fbc21c480791f6201c50185371a4220a44d8480794060c9c51682ff02660c4c29b8d211b9a1edc4038336945b04cc9274a039406289c6cc4a2b862a27aa501c313064e28b469b933508c2280c2958a2a945b1d9429783130266480a515c379146650645254a298902349a25cc8830972500a4f5c76b0caa1e92118c2311301271629b81391549267e497897f907a4dba461c9c1116513262648d34864f0c9c514815712fe267c47d88c292ff0c9c9528a288bab3aec4264327864e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19664c98dd70b5e197432c8657036a162456186b50d56374c6ed8173103a238c458845d0bc5264e0038da10b821ac4a218ccf036635446a744c5898a11424c7c6b50891262e4c58d5a854f372c1a182ad09a613546e082a705ae09dc5da498d87720f0c95a8dce91ff001c6d08d2d01a6377ca208d1e84a31aa4245424f89262b7a0bfc51d09a2152424193310915001e003849302fe16542c785891b9e376c6eb8d01282a094467e417f800e093c0bf84c58046356a0bfc17f098a09e46e0849704ea12641308dc705aa206417888fe849f05fc26282791b82125c13a849904c2371c16a881905e2093c47fd1ff1b79093e0cd817f049e373c01f8d1f1a16377c00388ff1bcd13162628dc68fcb333c2aec0df1ba513166ad817f103221540cd84c5056d154e34d8248898b05fc1278dcf007e204c8fd80070336147c28e84d106820d246de8de70046347c02a8d0b2616377c6eb869b0fca19ac308844b0a92131213dc521028d093e40e88b1000e066c1278cfd04f6094424b8493282a375c2da85531ba615741dc85e30bca19fc394872d1bce376c6f18795269d1576249839a8aa7124c1f0839a84f7001c0228251999e033406c8d1f1ab6008c6de424f903a22c440d87e70336124c02482511ba6093c6eb941524fe333c1dc803100a601d2128c04909264b3c6eb93c5073616d46f183b90e5a1792127c4931a02376c02485b50cfe178c2f083b90e5a45b46f1417f82fe066c2498250800f066c24980071042205412782518b2a163c6e78ddb1a0250f467e424f800e208440a817fa2f200ec69f40079b9609ec0cd8493000e1e04409817f261606246eb855322f200fc0188dcf282a333a0bfc19b092600040299179261e333c2ca8dd7282a373a003cdc71b9609ec26982ad09aa05fc155819b0a42147c24b849905f609846e082d7049e0944003855c93170d9c6f3438d8082125424c80890719261e2db946d130b249432f49818b5e00c40db83c527b925f68af865118e125ee2b185650ccd25e604491c292eb11d423c8c7492e3124c29448c389d22962147c15d25e63122144c8c322c1019e238847918e5008e1ad833d0676095c1ad833d00ce0a24086918f024e008ca3c4289821a463c26682a90046470a033c35b067a0cec144828f0522047409c918f254e008c9e480c105fa019c712496b86a2495c3d2491588d633ea47cc01b11f124362a4848a90c7199c1098862804700640118025011247522dfc3b912290c163068217060913ae390833c860b33e418281c6898b1f1c3e287430f39123e058848e891308bc4e080b129090e161c2898b0912261400487350cde25f4296847d12f614e41be85770af60dec01285710ad2007c060845124d6193445991a1121a4cfc4ba8d3513190e16244898500121cd4337897d0a5a11f44bd84ed08a60df41bd8025003e4fe445984c512f2030495c933508a225c44ba86a106660e12262c489130a1cd4004866f08fa25ec276845312fa4fe4459800906fa0dec012801f23ea0304a0b44b18a5e13bc2df933e89131cd4244800908fe4ca2244c0090e6a11fc1bc8489098a1ec4947897d13024ba44bd448980121cd44c5871106f60df423f84490c9a15a44c7933f125224ac2f488c10962260437184eb0e6225f42e78489270625ea244c6e309111cd639a8965804a007c060495f9af200224a8c95113ee08cc4bc4951847608bc4c3493da76248d2483c089088a50da476c5830b5e23b49a085e292031a849e64899863e271a440c03d2429133e27084ce90bf2b941214817862634da230c03f08c1201e04894788ab316442ac47cf8b1a49f221cc52d08711ef620287ce8f531644910473782aa455a337c37d0cdd015e3be80568e6b220400444478a3a111a374c1f11a3910ce04b843288e711cc39b466f8e6a0022332cfe51ffa06847de45dd88de389a2eac7f10fea032445c89a4870708ec42f834f096e0e0a264c1330a5e0bfc48344af8476205c1a8850b10de128e92093a888c316549e7817488bb11ac23b863088ab012468093e512290ede101808301090d9659090de864f164437442c98b1e50ba12dd02d04b619dc33d902a84b73f7c3398fdc84630ee41db4159a07240a433a903482970c7490240cb895e291a061d13f228619cc8a24009818651dc00440c38196030c0a5805913d1052e06180cb08b6052c8ca80ca8187032c394814b0a760c9c012801f02ba030c05987c31e61052e00480cb064e009400f814b0462056416489f31a6a0574061825a85931ecc164896b25e6360469a42c98f664832118c341046200220a5c5770ae219940a58009064e34d46a68d7a82b33864004414b829600243ba8159138a28ea0acc5770ae219940aa800901960c9c32a85d50e524b9c69a414b82ba032a004c009064e052c164845d0196052c16483650e5211540ac87be88ab00244f0814b05921154193436580120b240a5832706ca11763da87b3139e2744230845c86cb0024193814b059227841b284558f7a273c4b2897486cb15dc004814b01961ca4193857113a21efc332865509622784394857b0ad2272c38586e3206d0b2600489b901960c9c16489cf08c6128c18d8974859314ec164414b8012052c06582c980b2270a0a5c0cb02ba0c9c012801f08a9032e06582c902960c9c2bb80250ae2) (ReplayFast.packedGroup 6 0x26fc1798632938f19d433e8fde938b04cc189922f06991d5628282d10ea919b602d84450cd9270e3398de8937f163401c838e936726cc06b80df1cf926ce74680d51e3d26c67ed8e9701b23bfa4d7c589036e45524d4c60d042e071a4d2c56319ad0c16040819d06091bbe37786d889ef13dc271499d8ebe37b24ccc59d0bf5264e2da91e691ff49b47f342e3a202438c171909691db33843c34841824a3d0c09047e5802601ea396c23514f51b2e2c792270c6119662c7942b1179164e13987951b6d156624b84931a81152e16a91aa89a70f8456f44c58ada484a24ac3ed0c050e3633b8607084218c21a2c345036206bc6734345999206f46cb41f7834a07da16fc49309a2131c67b913d008a0fe215cc59324690a9e67982df038509f6416884119e509de0d3830484830814662400784f6371c1538dbd000e3614290851f092634fc120827706920bfc6e1826304d20bf46f187831bb607c46808b0b093a373a13bc2410efa09dc0038d8504f6011c6e382a71b7a059c28e8497092a124c24c84d10dd2376c3c183871bc6379c0bd826904ce1c2c6e184c50e86375c0dd868115561edc051802900be01943f283452662120a120c27704f6371c1538dbd000e36140b3851f04fa376c2698dc306920e1c0bd82b90f3a1e6c13384c5071a375c0dd86811556152c1a28ccf04822a822a5c2a71b7a375c34080071b0a011c24984d1098e017c03d83b9278a0fc4476869d1bbd0e3662885c119950ae61538dbd000e36140b38aaf037606840dc8dd71b42333c1c682b91a3d134e69f80071b0a098c6e082691bc6001c2a58d8484fb09ec00386e91b0909de0038d8504f61ba469f80071b0a09dc1338de30ab209f42698dcf093a09ec0b3851f09261354263879d024e0e3468f80b1174d134e0038d850926477a13ecde304f6001c6c28dc70f061ba46ed42779b8e34fc1a085591b863704269827705ae479413e4559800e361413182691b82378c6e3827b000e36143748ddb0f06152e249855923be373a269cd5b0cb2372a262cdc31b820a9c6de84d309aa368415481a104f229fa1a2c49309a2131c8ef83f6854f001c6c28345000e361429082a727d2051a153cde3000e361429082a71bae34440a342a79a7e001c6c291c91b9e12741538ccf0926134426385cf07860fdc59342a7800e361429082a71a7e13146e180071b0a124c26984c719ca16048e485630b4e375c6e78de30eae12743968acb0352510c6d044c5800e36141348de31a7e131467291c90b46098c6e78ddb1b8e37043c18558898b001c6c283458a420a9e0f5814683ef16d472b417f808a33da0b7c589033e16d42f1400782de001c6e185210232050a0b7cccf02fe374c0b780d51a3d05be667816f03ee36f43eb8da1033a0a9c0188171103648ec0bf8dd30a3e147424b84950926134412486a70d36376c22486230f9e473c2f9919b1b9d0a9e0fb84c51b7905fe0fb8dbd000e370c153816f03ee36f4359824882df333c0bf816f1bae0d1412086cb03f50d166eb8ccf006206dc0b8881d116216240fb8dbd068a001c6e188ff1ba6152c6ef85af0bc6179433887291bce0d8c3e348ff999e00c40db8171103a22c42c481f71b7a05fc06d80d519fa347c0f78ddb0cfe3adc2f18da10b5a484a2a5cdd7199e00c40db817110361f9c2a58d1f0abb014403a454b83ee36f43508345279907de667855d199e07dc0698d1e83ef333c11388ff03ee375c2a5869907720d149ca454b999e089c47f81f701a6152c68f48ff999e23fc06c8cfc91ff333c0698d1f068a23fc6eb854b131b1a649e6454b9bae333c01881af02e2204c8fd8ddf1146152a47fc1af006205c40698d1f103a22c440991fb0b12345c6ef89071b4216d446482330bc507de0bf816f04821b2c0fb4345868a333c6de88ff0ab9228e10588a28a971f5c6d04345999e001c6e183450a96092247fc8ff1bcd1b2e24983b9078644f46e7454b898e0d841b18ee4868b00c433883451bb6163c2a58dd7036e05c440e88b11bce1a7c35a8ddf1ba616bc365454b898e1ac4359854a91ff15246ad4241892626320bfc8ff048205fa4c5c28d265d23fe0bf84c5800e0a9c6e14345898e1aac9c742a786c2356a0bfcdbd02fe33ac6eb417f82fe36840cc817c82ff371c0038dc302fa06bc6678195051a372c1a282c1070d001e0038da1054e13140bf465986be379a262cdbd05721f5c68f42b9819e034c06b8cfd199e374c127c04100be2e7a0bfc2a71b7a06b40b793db1ab60ae466782a71b7a124c0bf824f07c234046e980dd19f905fe15c8ccf054e36f46eb816f1b9e05fc0f98cea82ff001c6d08169071a34fc26283b9077a374c0bf8de6898b0a9c6de81ad0b1205cc40d923b000e36840b48497092a34b43d48ddf1bc6171c98942b99bae0a9c6de81ad02de124c0be88ff03e60f0c6808dce854f262c1538ddf1bce1a7c12442a78c9a371c290851f092e12644c584c51b960bec1a182a704c2379c13a82b9132619646eb81b514d50ae60038da10a3a134422884490fae1ad46eb8589036a05cc40c885505721ca46ad85490f8d1316326851d09a213146f380071b420ab40b789931bae16bc32c89990caa2674a23932e933b06d42c48493199e00c4987881d116217842f1872d07720f0c6f190a51b9d26666eb81b514e1)) (q (ReplayFast.packedGroup 6 0x2eac275c4eb0596141412b8a2e998b0cf44534ca3888a464a64acf4d18c608cc5c048a7a2020c7c4534c938e0247e2648d0b92231195632b8654991f02c4684491d923a2b42643cbe100b22fe263acc4900b23192310cc1f00b230d204ac6170c4202540ee422d908237341164c718b124b42630c0d91db5314688b8aa2912f0ffc44b4955863e0ca460544ad8c4212b21e0c3c1048108b619d822c8eb71dac81e89290eb5225e4418809112e255232ac6551735311e19692be983b0cc421a865d26f92fde5a4929d125e20f44a6824297df29d41198ace97bf51a41b6432f865e498a47cc65511f108b69a89100830308b40c0466188fa19842dc436b847e1ee41b54ba7847e36525c9c19920bd2d8618e831914cd1cce1178a7686a70d4c399422984523b8a264c31309912c5602491b2938716dc8e54327807a0c9a227c449089d26fe2c189c289ab19e458a44cf89aa133a4d7c031135d1dde21089be84bf1ddc12f46ef8e3a1bba2acc5990ab11f3e01987ce968f01947114b318b12397a3dec049259d145e23e87bc888f145c22341418a620502045c0a301152c9e24d8b60964306ac98e4949808a36ea26dc4db129110960d38424962b0874a1f4b09865233d2576cef5221e034c5a34ae5a45a0fe2330c4dd0e464d0a311c0cf1d05094e12982e8816b197405a41cf8cc2073c31143b18a721c941d844438886138a3c6c37b06fa1e3256fc3d500f512be18b84ae95af2fec47d8c368e5b08bc3964ad5a3e6457a565c721058a1d5a253c493094e47a255dc44b0011117e314845e86af149c1ab418d839e07342bf80290e4a063255bc6db08712a960bc826a9543285c1554a9b863a2fda545c5f71851296608192fa94830d046ee4a2f942e0aa250cd0890a92421a50bc4e305023ad2507d31b0d192806a0f903d125127ae904810d04ae02ec1548029288607342e58e2505f927267b99001093a402a4cfcf3d216e42124bfcfa71fba06ac746497d8232403249cc2812425117e2368688816b02d422f48f988ae4f2a311c4050c450d9e291879881e70b3419980f286bf23e47ff435b86be42ec1ad910086bf0d7c1b348f9a01a0d747ea48d388ee491a1d2c4ef0749203e5f688b3101e27ea461c2cb25090a9615293a886cf0d9c8564409865610244fd487d8b3a169c3ab478d88a2002225bc7d1105a496a05cc78d02aa02e45ef84b7183a2464649871111e602c45c940b9896e02e2427c3310cae272225bd28b096e0554623484182aa40321d2c9fb23e20e923cbd42323fa0104053813724011e3625b8c46854b08ec15244b7896e32544208bdf0f1a323c3cb8c1d0f4e4a2c0ae8c928f2f1e5c648878d191e11e440b479790822f7c3c68c8f1432285c25b8c950f2e324c0ae928b254230742818bed116625f2420c31f257221a44ca8ab69023041c4cf47a78596095c3cfc6fd04dd1e369528bdf11f6101c60e44b7972608bc18e84b7069e270443444b7863a0bfc60e8407191e12d64e088b3096a4c1c49784b712fd1d6e19489ea8317195c0c547279db6417c0db91188e371b3c3934211a12a084479c45d38eea0bf2224c37b06fa112400445c38a62230a1b1c13b25350826104906285f724e47f242ef8a0a4d7443e85c325050b06277853e857f1d6c37642b78b7a17fa13cc563263109b6057817c831304e417d4153824a042470b40af858202bc1b6823f03120ccc1368279056e054c099876b1b4629d46928a7a856f29a454c80b10cae11e41b18f3082a709b413c813302a611e45008a7482a71df416080af06da062411f8341201a40a415b90350f3e0afc7d181df04ce054a15fc58f27650ade0f681ef03c63e8c7828fcf02a600dc0b8829710263ef48fd91e111ca00145768f3084f34a940c4426d847e0b04057836d03120ccc54d823f14ee25344088931019222cc55d826d22be2b3a136ca7702b61eec56b8ac715a9062616080af1ffa06241b6823f04f209b419b4279815e09e40c4823f0cae40e42a892f9056d09e60c480af047e09e43c682b781623cc213cc2c1015e3ff40c4836d04db1c6c18680b106560cfc79888110aaa24c47de87a704f2085c7f882ef1f9d062653392b91166283c53a915f14dd02be1ae82c1068202bc0f681ef03123fd47cb8efd287a00dc40c880110aa0afc39485931a963dd20c4c35d058251bca3380f391a60622057c0af01e651ba0c4c10d0ba503ce1ae826c815f03cc1ae82c1047e0d047fa82b7109e09b48fd833714ce195c80b820f1f5e210480892f91e4e02bc47281891f8e16b4109484188e22a0a079c35d04ea51bc80a928b05820d7413a946f1fea08fc47c9017041e15bc7d782791fd2098400d801301e6210247cc2c104ea28bc7d78f751482385c7cb88f90b1e00ec6858f26948307aca114a2fa65e04824cfc99f1bc128b623c868c94570a04a214a2988e22ae2513c26b1c2e050c00d8ca2941f0b04945942303d6480409a8e168adf15bc5984a0582721dd40a28a0383c20bea47fc47908de2aea1b7c36f24da23fc16c8fc094031dac6d1478d866e2a2423c865706c72bb48144355a7d607bc5ee42c186aa0d8c160946f20351b66085878c84bf097c36c49e193c206cc0dc904e93c3429c0d7905493b314bc600846d25e12746459915e8bf317e49c049cfa342490425a46338b1a) (q (ReplayFast.packedGroup 6 0x1c9c0ce81b30d6641e48788487091617048d284cf0756109427143d38ce6344a1c6d109222614ec76d858f02ea2074458838d09160ee4a1c881b0fce00c48899381117e1fe429d848b0772089c04d855d01c90e3633886b30d42446489083c31a2504ae82f8edb1c863914229812b221201241c68727033a06cc99583e307a641e48788e490b82133c6df8425852a51621c6c0490b1e3b6c164881d11c611bc23c93c90d8e18c2095d05f0b1e3b6c0188f850f9d01fe788838d00fe442409585a1084a0f8488984450c5a2352275c20303fe3d54a209078888b417c03f9109084a503488c8f11071a0f84889812b008a0de411688d50b123c4401b84eb088a1fac8e29155036a067c878907902d2017c8c081190289111623780a0884b3b6c788842500fe4424222804b025616840f687e2888b3c4476d812b084a417c78884451db504ae03f9109071a0ee4788911f02560f941f0940d19aa444c88c867f0b06177c46a85a9169a425c040860b1f1618c401a91da8bbf446488f91130cfe3c4482f820720f2390c72280d11eaa484c2aa821f821a0a02103c19f02de4f64965412ba23e3c4476d842500fe4424788838d040e012c0b38edb06f20ee4116853b1c86391410f911307be44642c188411eaa240489086730256425c590907900ca4752095c1df012204aa10fcce71e21081e76d842520be3b6c1dc822d0a76339c88983df22321c9c0668f5512024484339942880ff0e3410f83b9040e01fc78890bb0c2a447c3bb83ed2232161c229803906e608b429d88e1212e058c040866d0a5a033c7aa82a1224219ec30685af048220b446891cd118a345c2ef83910e2e06ec36f84ba91c3168c02181e70fc51dde51790ba8c2b0ee466a858d0eee48ec06e866d019e238488980811eaa185484b407f840e087c03f911f137f168c316c1ed19c901fe103821f071a0ee47888cd50c5a444c1f691190eee48ec470858d045a14ec33689bf00fe44844808f548c5b1ddc91d88e10b1a19b48e9808100fe448484b8f5503be46ea103c21f1e220e341dc822d0a76417c2ca862d223e081c85d80dd22260fb488c8b310362207445880cf0fdf345c7aa912105431a4c9e642079e220e3410f862d223e13ac82f8595077208b429d8e431c8a19b420c91130d5a0fb41f591190fde425c4759121040e390c722805b054206d40cf90f120f2484c0c7829305010a863068e431c8a05d440991fb23c200140e390790436484c2aa910105420a02103d1210b2a3c4401c8f55040e0742475c90107423d5483c819f0ff7239440981748fdf078c475947a8cdb00e4563462da0be165401c83b91f0a1dda30ac3ed0cda44644df9120843f3c4476d821f084b036485d421f9db63c4401c822d0a76390c722862d043e07b42d1933314ee1ab49eb86450c2618548f18799090e04dc134826724f63e2c8e190f121c641e421287fb21f9087e3168edb1e2200e41c683b9223e10843bb887f0fde087a53bca771db5087e116853b019a02847aa80db0102444c80690971202008c8ee81df2242440483c821f15c118b676d8f11071a0ee482f862d223e111606d8445222523ae9aa88ea888b13ac116853b088a44644d7881323c203347aa890124864034890909700461834880821b038d1116356822d0a76165c68d9097019a121c7aa84450fae333a316d05f1db610842308727033a41e4066841b8fae3d521c6c62d19c218b420d90bb1e222c94675838d1e2218b420d90bb1696204c40d91e10fda037488986932242033c7aa8cf5013a09045c44cf58072033c7aa80a101022e2640390969697417c2ca803924690e36788862d08360e3485d8b2596960f3602183a780b601ea1c6cceb17123c4420d862d00de08b482f81fd223e108485d8b2509da19c4889858d0a76120c0678651085a3d5445b844527e2222489085cf0c0e0e341e6942d11b20e9c115931099d72e24889822d0a76122a630c5bb25e92e26788841b11ab037485d46c78c16425a316c41b21763184788441b8c5a235493291090c5a3c4436388d50d5a444c20d86a7223213ac01c83bd0b0e2b1e702838e91ab1b1c338862d1e2208b429d911f11aa444c35986a10906446489086071712417c5638ce1a21201148d94b89808601ec030805b1e8e1142563cf111c5206d487889ff8232052246ac41b045a034423a8f55201a008c5c4833122011b1e3168f11045a14ec2459113083625d2316cf111db63384316911f0d5a29da316c6711db608b429d80db22261acc35091210c5a10b4241462d8c0e44642d785831db608b431691090d8e417c39382c91c0e50a4409881d27da22bc45888b30cbe178436ed1a1158d18b630385af0b0600b421083c31c3a27fc91d889d11c2235431685e30bbe1c4429781bf0dba12ea275c08100fe13ac84b4ce781b63b6a670cedb1e2208b429d848b14ed335e2d093668837106c20c911f24ca442266ac41b0842444c1f09108999f44841829078845b37341164cc981a63d5253bc0db222508a6114822f047629da114c341045131d606f9112945f3c4406e9112930f41e43038986914f0ee42414841819a3c42275d2431ea908b61168a2f2176390c7228841114e0cf408684eb18ea08bc662cb9500b22eaa517c841114e40340118f55016221044538cc5021a390c7228b9500b2) (ReplayFast.packedGroup 6 0x3914a069109005e448434781f707b60fbc0f881ad1baa43c43a081e483e307dc1dc940d02ee4422017ce431c8a00bc1dc83db07de05dc0d6819921e241e48dc81e5822e138a0bbc46f08c100be0208177033200ba0bbd3b5102647840e88e2d1ea901f682f90bb0082189404d853b08a6014c88c81b103e2337c053909700fa02240bb8f552242080c349936d0916191c75883b903c907c629d8053223206c42298625013607a484b817722421a4c9e6848b1eaa0ee41f082030106079688493b528721184409852b2702478445a81c7111e183c214417780a644642c481b102ee0ee41f08d172212233c40a93b482ef081402991190cf606c42419265085a44248b385152769014e3529360802b1ba400a403383de1ab404580a6802b417c0bb91190b121c9c02991131db600cc0f78e431c8a427400a81e507ea01242d0845526920eb430992e30c9107961e2853b03ee335c0338695221244842d785e3119e21dc2378e1482ef05dc0194053a0be00cc29d86ad07c63b6c9c981772232014c2cf8eb1224644247c5918d16462d3a029c1ef1c863914029864482ef07bc7218e4502ee014e8f1813f201900ce019804703e242ec76d80a701123322019cedb217631d476d90bb20be14ec019911900a60ee44d78589035e207445880d30fdd014e82f85891db642ec0d7848b0d26448466b91092172345c467881502e900ce82f90bb0f7a44242ca853b0d4a122c1dc8453035e189404d942f28721184409852b2702478445a80d3111e3d5421482a1080644841208803212d003603f822d001a0104019805303d64fa405391c92246487488483b91f1612743d4803d0ee5014e88f8e431c8a417c02981e5223206d40cf90f120f2045c02f811f05862c0a0f2c53b20be05cc889858f281a442401f841703ca0ee496f41e5a81a442420b80412792425c30581f71c5a19c434d8f550c62088c89041738082390c7228051223206d40cf841a82570a542714053a23e163c29d81e5222604ac88c867f00a60ee447f86b7074241e40b788cf102a05ca029d1192226447c02093c9212e182c0fb86b71c5a0e840298f5483cb01049e490970b1e182c028911903ca0ee41f0910911d605d4890881d11620f4a0f2c051223201049e4909709161a8489085af1c5a01ec7aa805f23ce41e2028c6b326c100ce03f800d223e08b429d90bb00660144164911303ca44640dd842592fa43c20f2c683281a160488481e50b1a105c84b860b0c62236446e91e1239a0edc7aa8e2d07720e3c01e8f8a859301047218e451016425c1649119034a06ec20dd07921e2017c1e6c11700f60f641f593268593182c1f680ed0916120c716805f0ce21a642168f5520f244841db8ba11385014629d805122260104405909705921b0447f42c9a22642ec88f940d221223fc20b86bd09d629ba028d0bb0082447ca1291090b1a202c84b805107720fb420d91191eaa1a041db8d7d105a41e446885e30b5a510a028c0411016425c85d911f0916120c21683cd1eaa0b241db91190d7220b4331882300a10b26338858101da1a640f2805f22424b744c34033a176003482f8033035a06c40cc90f1223241e4161819481db01045cf4033a23e42ec82f800d00fe08b401980ed2176444ca3e80f781ae3d52076c3b90b1e390422983e107da442488c803f02ea50e43408819103a139c9c0880111c622c445985e30bce156c2d885b30c5e22943e680ed01ed00ce88f905f0066444c09586c103ef11bc4ba412ba81a442420b847508c101d61c08ae0806714ec2458483223e010485d905f085a00cc35c866300ea04ac8d9910882573d5488c90bb20be05d440991fb00a307dca219078806719c4a068699221244840ba8607102622bc4e1802fa52e41e2006c07f1db604ac023802f03d61b9488c82c9035606fc9f491c90fc641e487891232212158c8ee826306e600cc909909721c63e2c7aa8163010603bc5a7805100190b260f5817c80a7264c83c402f80fe04ac76d822d2176014c0de81b9223243c42ce826304d23e2c8719123250200bc0779109093a03f4039880510fe1ea2029d0bb1db614ec0298c7521763b6c16483b91992106e88f91190b0642ec34080470112029c0f290970c160e3483c890722421ae468b85af040a121c466842d26210e360ff85b50bc622c441342c9a176109476d4075a7e6122a029d0bb1db6447c63a90bb1db6332429d8edb05920ee43de910900662634890838d00a6228c41287e700e90b26664848b09062634338842d2242181c164838d8fae41e2164c8a3124a270a095cedb223e01fc116905f0b1e04ac85d81af05922074458838d0772034c7aa841b22321a0468b816f224241e44838c74883731d40698f55011214ec4c69121035e0b240698f55102647ec45191c320f10e3676d822d00fe04ac29d838d083642ec212c48b09064fc4664441b845a417c85d81af223e0b241c6881323f614ec24586992242228c83c80d308350e3663a90ba8257447c82f858f1db614ec721812b22260f8c164838d102620743de8049115e238c45891192792425c21283b907a20f4c89086a11202121c7aa88e520f2171c806813f120a199a212d1130a764c5c2458483224619c4350842d22d24484297877f0b5e0f4c8b385e109da086c39593ac87c7417c76d8e431c8a)))) (q (q (ReplayFast.packedGroup 6 0x25f60ed8c9692eb1ca45978368928f19c439488f909161efc05785d90c02185489f48f9a55a1e2a470c0b311f1117e119865708bd21b6166815511c2508c52d8b2d24f22e9c051810b0e6a00a2057c2cd015e0dc2311c86d0c46034c06c8ef686d30b341b4478ba84623840aa82cd128e07ac3c5494782aa363ca3b833e928320ec5b248ed8c5223b49fb492597ca12b641d8b6283bb12b40ee491b88f24e5a3b8c5010ee1241e38f8501132d0aae1558df51be6285a196d06121f606cc7784181865a195c0c047b38f6626aa1b4cbdf06d124167de8fa303363ff2475c1a91f4d12ee29684ba91d314b429580b891c30294a1148dd83b6327a46ac0591935234680186852009232684d90e690cb203c19b473b8e76219474381bd1f3923161158239175122967b781a51ef122769d583369133016405c487f86622fca43bcc9b00b232f241dc9c113a1008601280190022008441d48658e7606c40d78e9890833a4c74f87831d3520ee41f92d8906f27045bb48358a8222cc5f692b917851fbe4e08b748fcb1d8c19b47138ec62bfa387c7130e1e2272137c01b0fc9098669186fd0eaa1c74139871f14c61fbc1378bc104c216040138bce904f0484412c04304e5201611c880490171c04139418183023782402c23314d51fbe0b692c28f671cfc97245678f665072009d2a90242004c00d8e1719ca159c1308a528fd71804281894680270494281807b0026010c70b47e78ce643323b8c71f260900060cf800089d313a470444d3a8ae134a1e9c58307a5073e3bc81ce8ddf1dc4377418d82d606323c5d28b144d054e950815285df1eac1774633884218ca3b9c2390bb21cc434686db0c4a4b823a8c42914dd060641a81808dc3140c3a8434f863e0d3a188c31f06210bae0ae8c3a85d3468462341d38626132409987650a5e139c8b0915d0ee622cc45a86e10192215c75d88a11b060bac174878b0206074c1db47a988c631123bfc917139e24821a7c34f062321a444c80c92342142c2848e78861f0c3c1888b5e84a708d41294777893a3f623b9c52f0ee51bc6378934a8ee725043c44533891a14cc441475b81920cac5bb4759837606847da47479e1a1d1c86d47518586043403c81268c47188c73d47478842431a395c19f1d711436390810d05960aa2278c4f101661432366c5330e55120e72886cd09051d06099875a8e773a347ee81b71f211cce16592ee8cc308ec62c4395872a1982395c53501711bce4e08869153517fe1dc85fe8c27184c3794727814646049f1412b852604aa363c45908de314a0f4c1e90d8d1bce8858ed50786440a372c37b06fa2aea36fc43f08651b1e0468a508d8307fc46445df8342069487642a18bbe0a84832423d88de2a8a0f2c205047a20ec41b91c523c20792316c59d0c5a33fa108c211133d0b2616490491d7e06dc85945b182e616c475f402f87da00ba316c5c11c7a01ac31646bd8086017c934807a8cc71a64331406d89c201b22d8c5b121610f061e08fd48d670ee4245466da1fe008c80346638b76328a324c11f042b045c2de420384060852318c73b0e8e18c2323c7410e9e045c318d2e50849177e15085df209118b603489828c330ebc9ef461588ee019a307c60f26b241b2307c60f033a4bb4829460f9d52066c76545e78bce183c876819b20b5184e3099105078a3b4a309c3bd077e3b5a307c5e70352067c829436186c20522031c06327bd13de24984f68bcf41cc81f81b520d917863b893990c31177e0ce8ebe8b6703bc3e845b181aa3cf22aec11b0226138a2adc55b04563b8a2adc733155514563a8875889d7167490b44cf8956477a242c865011d08268e687a88407080c79c81ff1e69080e101820882e705cc76a80d71cfd0f061e08f248907246c15444618216249c5e04445a0ee41bc24e8f7c884b01ec28289268837037c80143e39c7e38c424e8d46879b478400243c181a63a4a1ceca7514e22a545394211842208141018f5285e7017c02083cc85930b2475481bd20b50b260d881af1dad0a8658981af03323aca136c42d045b0ee42424223841651720f8c119200d061e1dc839c82ef4f6468b417381be034c7a740f78b6e261467c408f827e14a203ec11f00f9022e124836104d901fe5618479158101f607694630e82249a028d1d3007e0bcc1c7403381020f04050402f80864a5a00ac3ed0d323182006c22d00fe003400a86e920bd00567228e43005e07bc00a8041014e014488c808f011204dc9e490970066444c03e869503ee269499e918a80fb16248898f55224219e4217821d22ce23a4468807d036a109203ec5af0bc60ee490e40518d4e165c0454033805e07bc00a8041014e02247aa808f2792425c29d8e431c8a1ab4028817300664e4c24391191d6249ec88483a1007e41e42da8c71236900be374801500fa444c85d8041005e029c04480f6805f005403e911320be42ec02081e9212e00bc88c8685036207c43088223077205dc88483791a02168414a907902d2171c0c391d70afe1bcc3214295836207fc00041879c86391402f829501ed00062c485b502de233446791fb102a061c0009154852b05a42e3918117c6475c3688db8844706c49329109077a05da0f8d1190b1242ec0d8911322421afc0fb83b91a2e233446791e1102a0796120800322a900be0f490971c86) (ReplayFast.packedGroup 6 0x1d9c2c385af015602b452c814c82ab004c273852b00ea0e1c2a088b323421d8c99a831f016603cc5778b11230e1d740a4863b25420b0c2638827269103ce94580b3802614ac05981550026139c295854101e622cc37e89c106e103ce00980b30a5603cc0aac15d266a043494c82c3162214141668bc081e713f436d801309ce14ac2a088b50bd2127c3af8ebb0f0e16341b98c7b007a01d41c388b3063e2ca45e589c1187e298430380ab015a04bc38c871712ae4bea059c01309ce14ac2a088b3234201d41c3853b063e055405984fd0ebe4afc530929f0f4a25644ad8af30e1a1c4c3268bcb140e0b440548af714ae0eac3e28eed120e48ac94140b382aa03cc0598075070e0c7c00984e70a561504459817d15e605745948bcb140e1c4c32680a915ee0b4437e8d45075645c41398eed1ca50556009847501e602cc03a8387063e139c2958541116e222445a888f11661d8c5e58af5070210e436d814109fa30fc5308511097e2f1a0a0d2a705f245c2079cd03002502ce00984e70a561d8c577407582aa004c29580750282091c05980f31609091e95681408487139c29588ec828305040bed38d0025050600991611166270456d4075a51601d4009852b0a7a22cc427933515b901d60a080130a5649ac45989c106e20ee424d87b905a64da403a901e8283004c295928b161e02ce99a8013802602cc3cb8386816710541238243063e004c2ab875f02fa45dc0ab851908a611fc02b8b370d9a2cf424683ff0166225c1e3812d028110560098157086d091e12183410026155c3be89ac8487004c0ab801315d20c7c1a0936b0486091c0588fd71e3e0cec8c7936527d505f620a801382fa2c3400988fb15f5004e0be8b0d17ee004c1c3817d161a2c2475d82cb0a0a04342558bc100ae0b3436d86fd109a13f2166c2730b022b2a009c155059a395400984fd0ace1ebc3aa40138efa0b34a11801315f624642b340138ac205f44b6896f04ea1514489810b0025151672a850502a621f4687417da8ee4a9c2a2817d15f5159e5a48059166515860238041166601645a482d10a0a09cc8f786fd160d05f6083838702fa0abc38a454584ae0b0c94c826b0b4e343a299c7fd0f11147e29782ff1389130636d8783141d0bde46582f7098114660ab8b1a882b155c93b831f1c2624c202bc4151682055c20a8b410a32155c02b8143168a04e48cb8b0b0cc22d0a28cc387082a2d043dd88991689105620a8af908634ae4459915f0171105620a8431168a14141658257253247bc135870119c9105620a8b0a886310540ae928b161510564749334867f089c19f835286e3217c575436d87aa0f94271406b80d604aa1afcef1033a42020c6c18d0ba50d766cf8e6b036e33c2190c32121ba4534342914486ab0d5486490d30cea43521aac3550cfe19e486c43558fce432a1a9cd6d0cfa1a0c8a4433f8cf61a148a0433382ba3132197c4ef06a50c1e27c92c085773f4c0de8e90848b1d7c671423f8a5e1d7c3bf87868303147c28c85bd25c5056e05291af02f210c2071c8c517dd02d6284832e815f055416680b501c61ca477387af06e202bc1b6815b1cea4a2c19f8275030209140588ffd1e62470ca3c8fbd034e3a820c0c2cd06da0c341b882270efa0d04474823f1ffa4cd4183886110a60aea0adc99b0df60cfa071c2cd016a159c0c0833306ba0d7c1aa80e302b632e2071c0b5059a159c0c0833306ba0d7c32b823301620ccc166815b044a30d4657813326e61dac64c8929125a11c442187f511e21a2420a87d501c50d7e1af8369975e20ec64e435f901e2dd441d8c2086bb02d40c0835d00b20ccc16685670682056c086935112fa2e540ad8059059a234c2b08c7286bb02d40c0871106660b342b3822506ba0d7c5b98d0317490d7e05889c111e622cc8b08c2c86bb1c44277833308f2203c4fd88b3116e22e44e088c111e229a43b9814286670b349f58333027249643ba8a0286ab056c5d54181816a0b340c094650f6a0db41aa833e83030d7c1ae80b517f20b342b38cb9175602c40c0891c86bf0d74492835d016a4ae447d87f11166457c61082cd0ace4fac04d8b97150a32721aec0b502b60d7464382cd016a159c1ae833708f213bc2a288b3101e213c9458b5286bb02d4166856706820d749d5897c86bb4eac02c8811172907de0fb835c816b02d4952878a86bb1854640846b192d0d6e0529430847f0d6c1af40b590da08fc05a878b02aa08946578bab01620da464c942323fa4a84a3e850315a2320c8ce822b07023cfc1ae8f60852f20ec5d9423f816a08fc3c58533052e1cdc99a85d48e6f089447445d5984620ec5bb453382aa08941b488d706664cd461d423f90da08fa241c4e70fbd0a5e3c582cd06664bdc14b436b816211e42ea891a852f1e2c98482cd066604e41b58ff324521cd408891331cdd08fe29780b50f160a5c11f853302aa4a84272930711664cd43f742978f164c2416687bf0e6a05541b48ea306e202bc086942323fa028c0f58e5509060a5c48245338f160b340aa9258816b05543c582cd0682251c05a88d509de237411f9259044a23a42a088b3266a20da05ac9750e521e2c1668341128e25f411f92590c424d449908929044a24b444d875f06e223e46628059026631cc05c8533016a508c8fe873707fa322c05194792661)) (q (ReplayFast.packedGroup 6 0x312c60587a70a5a10da169d3350a5a312a0fac1810a7620a48b141818302480420392a5025a255419b9165019221a44ca939e830307d43e3818102da0b4a0c0c60903ea1f1c282863b05a61bf416882730bfa05ec32289f50cc21d5c0c0879d0dd2118425841818dae1fa40c046618e3a1c7c32dc4fd08921e72322c6fd05a209cc282810d23de2b2c0c087b30f3a148437481468c1307d43e382d10272051c37e917104c31ba413941f59b9a056c0c681db04c2497c5ee8609254e346419b82b10db607d2304c60904c110de23784368c132f744a592a71a3232cc9c6833684c3098461c84d9193909864aa826083b7312c0ed8c6884c30574304415ba5464b5416882608027056c0094641940a004a1adc35b002518fe9e080128043008400945718ae2004a0e7c1cf00250d5e1ab80128c7b4abc0094639954a004a2b3c567002518de89980128c6b218c00945578aae004a0ebc1d7002518c644980128c3b4a2400946159d46004a28cc519002517f68d780128893112400941ed83da004a0bcc179002507ae0f5801283df07bc00940a5814a004a0f3c1e70025077e0ef801283c7078c00941e183c2004a051c0a3002517ce31b801283fb07f400945e18c82004a2eac63d002505ee0bd801283e707cc00941cd839a004a2c0c86b15f914560b6816705a209aa267c59f082906360fd8c63031a0cdc18f92b910d22654567418d947206346198515259a32b42c08c95099d160665c8059192d133e161810d0e421bf43aa850517822b2c13984cf029a16022e9c2b5213114566318cbb192a31620c6c2c300264c2431d810d18c604e412b929904d62a947a68c97049205ec0c687c500b2383c65c87210a0a2f043188514831b095c37a818c81e72e9441d80b880134a44699800901e5133e165810d0a0a18ec8f786fd029a466413984cf06f61eca2c0c181137e1e722bfc5c113310f368fd83cc8af7127488e45778c3a1052159c75f0ed630da004c00905650d6e004835a830300240c0418d801206321cac009072915c600487268ad300242f04567801227aa177c00905dd158600492528aaf00245f14545801218d2094c0090251136e00484da8a7f002452f453d801217ca28cc009234d13f600492e28987002491544b180124752231c00923010fee00483fa88b700248c44449801218e220ac0090afd00a60048028865b0cb420a81b5036e3b4220ad2b720ad0e1e02c8cae829f2e145e8814f18ad0e161dc85fc86fb14143ab437b9bee382c6a14379863e196a1b8c03b01fd0be61b182f908b2118c64b436388ca11c423c8c8a85f3329c2378c8c848f18fc00941f589de0c7c1b141d9a776004a065c9ed13a902be3568154814f1d143e14027a8a6004a012c1f50025007e3ba893a802f07ec3e140099b0e1cd4004801f002e091c004837d03f6009401389fd13f227bc4f486e30872278c05380af266d029e00b81fb004e27f412389f913de1b8c4f4857b0ad21c2c2bb86430f92499c4fb4027870a005c004837906fa0dec01380a7146e2894117896508a21b9499893630d422c0450940a7814e009427793071166468418e9320815f193401284b108de0092013c5770ae2199c01280a709de009c00b844908a614fc45991a1015e130c52540af848e005c0fd8025004e029c277844908a614fc45991a10f9215a42bb86430af61c2c4a880af029628ca057c4ef0892114c29f88b323420de4371913922a602bc0a58a1e815f1e34054844908a610844b440a7804a091c00b8a35149a288427380a714924fdc1c388b2814f00941238a3509ce288400b8a4d00120df42379307116622fc8d087f9014e1e3499b80a9142233ec4a740a78c9a1d7c18e87a4804f005c295852f146d0096123801703f628c451f80cb13e615ec2b4870b143a00941c2822f014e009c3e1800906f244e420b8381228e11f450640a7848e005c0fd857b0ad21c2c053837121bd029e12387c2804f091c00b81fb0af615a438587c322a5009650e8247147e005c0658a4703f615ec2b4870b0aee28ec32187c924cd005e00480170e6a007e23f866e802f007c00b845a803f114c337401791d2005c4af93351372272c1668b291166193420a8bca802f257c00b8027004a007c0578b6d015e005c2bb80250ad2029c0ec82f90c89076605781d888b7091c22d8a3e85f300241be837b05f110de4d08336882b02a43c643ffa562004a1e3c3bd1dc10e1e8d0814a85f319bc4b282f908a10dc6356869508910be634986a103f1076617c8577004a07640aa42f98ad2005c3f141f983f2004a169c2d10f3d0b364748542848f14140048379002e0df41bd8025003e0b4439a80c10cde2a2c99884510d3250cc03d922283f702bc009417d867209647eb415583f6004a0a6c70110fa09ca079d041029101d68ef93c504e5015e188831f0699004e03a8057002612ac0a6838701e605746999291259a0dfc36d84fd1dd230fc9038511254e2cdc04d915f1a62456a079c14d070e01d402b80130292050c0968c3f09fa1c1c079414d80ea51d402b40f3a50e0eea059c4ef1ab901d603a80130a564cd4273876301e62bbc059891880eb02cc945801309ce14ac03a83870a8222d42f481550db6127c1b98c7b007a22dc46088b317964684064933516520c7c4ae8b110e22461c39885130ed2) (q (ReplayFast.packedGroup 6 0x1ed207dc45320d1022e3df800581163b640f8800481d71ee4124400580aa41748778005036a066c3da4005800a022c76c880700a9001682e8f890076212402a808b1db24434326815500821da40758005222a0b3c2c485af261e206440e8273100222c42f183b9077a441c2d2839f093603ea002c00510261352002d1e123f6015484987d7000a41d226ac17120b9022e02a905d00de00c410e90b509aa1f5c045907521de183c0b8905d00aa204c8fd87e10cd91356886864d222a0b3c2c489808117087485a805520ba1f5c83a819d0f72022a10ec0df221901567a8821d216a0154217c0d31db1093e4d78175222a1ef4883422385e643ba02ac21d216a3d4402a80d7221901563dd821d216a3d4482e824f20ea01540cc8223104220540ba910707c22c52127c7bb0082087485a905d049e4a5c88a83b907c216240d88d17220e233c01f8eaa843b1eec7a8905d1c7238ec3ee8ed90082078484981d1105a4714411821d221a10bc26a9075049e4a5c179911507c243bc2c49107036a00fc8aa44d59c7238eca36819b033e43bc03e9114885f1ad488f421d9ea21eec0f0909303a220cc433821d0c1a1f7476c842f09aa44543ea86710cbe39742db90748fbb01bc7a887bb20ba3b6406a910d03c2424c0e8882d238a26bc88a87bd0e26441a3ddc7c30f751f560fd82488f8707f43dfc1fb233e447a3ddcf511e1e034488647b98d62447a3dbc1a3037a1ed683a87d722291eae3db87ab15ae1eac3dc84ab0f691ee6273852b266a1d8c5e247b597ea23ec61847b18216249c093444f85a20df21b4c369089d1da602080890ed11ebe3418fe48f4f1e348a6914b0cee435a3c6cec921b619cc34090dc8de31bc420a47078ad615e4321825883132f740f18188899b13344b146c79ec6008c812425f84be105233ad07d225e06a487a43c7878e3b7c89283c322550f1e1e38edd078a449a1e3c3bf078d119685a91150cf6446a03fc07f1c1a11940c6460982ba319a221c5390885159e20b80b88a9f067c4c944ff8d8e312223fc46f0169113e7678de51d4d10f6165843c880f07ec535433189de041c18b925d132902d64d0850b016905f619d91d882af182486d90dd0cea434204ac1f3012a07f20a7c14f02ae050c952928c829f05f40a784070662055c0a482691aa61ba43ce4331889e13fc0ab814f0a9e06043be83310a76052495e8d53162e159c383823908fd1c1e856904b1f0242f42ca803b1279159e27f814f02ae113c2a78eeb030111fe556805918a1113e6e6919f22ed101e4248406829f0cc46e69177135a1e343548259029e101e0ab84ff0a6e05240a18e591caa04842c0856684b3059c0b58024829f053c1988b2b02ae13fc29b81430e0e05220bec407254a09620a7c2ad02ae0cc44d68b2b163e45dc23f8dcd0d3a13fc29d8149080e4a943d381231c5a05f42278c8f00b2053a0becdcd22ee1aa43c6817c8f4f055c3cfc10b0a310cc60ab82d10286052452d88490a4e160426d42f786620bda3cbc14902864f842314485a3c612123c6d1770d6a37323c5cf3101a23c12199c33318911e2623780e90fea22e48af477fa0c2410c0d58eae847b08f4554443b913610ea3b9d0f926be45ca3b4c05b00511d9e2908567924e118a286c5050e4204345e08d3d04ae199c286804300be159a1cac10d072a399a3aec1eb04f51d5605180288e6f1cdc11a823918b91cde553823b15910a1e39282870b9912e60df84b88e6b23fc514818c8e4f43bc0d490748dff011c0a4462b87da518c39f84248b73445476c81bf21dd02be05781f28b030104090453d866214f22bac1b71b3914f64e088b327fe142c284858089e31bfc94842ef8a0a1eac177935d0aca15d42784517863e4ae44348994886710cc9f3802487170e2c8ad43b18c52181c31588a90cbd0e5628b849309ea16e41d88723072a14f461447158a5a212a0fad34703e90cf60fd833c8e2700fc445466f82d219ba2bbc16b0aed073e2f981ce8da705b436984148acf0b0c2b3461d88b2225a1c6c1a507191856052857086af07ec1ab45458e42187217bc0bf0cba0bda278c54509fa1e6a1a0cdcd0673101c3d887b722ee504c23f86a90d6a055c58f919d06824a9412c8339108e185480c8fff201e40542788f748c2b500413481d689e31e0c24e8bf5194a31fc2788cb682fb0d040ab83392402149c290814904b213fc29b817d1ffe405430a851909b6048c4938b3920321e0c39646ab8d5607ca383c521251a04340918125008201ec14889268e0327045c746ab8d56055237dc19f0fb91bd6781902701ba3f8a372c46b07022f642e1469993663f6c79480d31d2d113e6278c4d017221fc5bd426fa2e609bc227469582f607f2226cf4708991a167ed8fdf082e3f6233cce891d1a0664743466f8112019401445778b7615da333c257058609aa322cc0d02ba302221ec72106f9102e21e840a8c13182433e868322a118268a186772289118689e817f230510de0d68ec486d327841b481b7208d0e1e1e6881286d306f44f0435588de11c40c64353870e02e2122c4ef048906263ba8188867f0d5419f868106a50b4e37e9170844b0894952818c844b0604079822509564bac16182d3086e4a7c1b44437861a26dc4aa42d382ba32fa0fac94b09561f1a0c0c1fb030207d40c682d303b6) (ReplayFast.packedGroup 6 0xc7c09d93ab02ba13bc31d81490286148409a813706c221242c081211caa4ebc01492e10db64a6c15a892700be05f407b4361855a0b0c0d58341846a03da176c2ed00cd0b1e16380668673143403384ab066a458445980c923424a4c4e08b56866b10c45ea43119676019a176c53d17210936033824d0e0222ca126d15f18ed019e0fd806718260bb4620406783f60c4464185051882282416888fb17ae1c842a28067029a093442d82ff190a14fc37e921908790c460fd8c411b8a24bc41e894d1719019e0fd8c4100ce24bc41e8891051e360c05482c3021a28242a28bc1049a216c17f8c850a7e1bf42fe848b04dd019e0fd82c3021a31043b583150c7628246e287a319061c342a28bc1049a216c17f8c850a7e1bf40c685fd04e63d34212806709161d746fe42ed85da320c02c8c7285db14345eb851715650b3e0528754858f4a7c0fd8378848b1b8c94f84ef0a5e09141a1881e856f0ce43e0428f83f60a3c0a78c78851f31bc41d8b8a849f3f8c3bb8f7084131a8c35282088493010402181fc848300bc83281b1207d088e36b86d104e1087609c82ec8437442c82c800120e1082e369845a8007162430f88cd119e478440a824100064c3a104d1091db60efc88941f18272116a0e9c1fb09fe11bc3d441cb85fe074a0d5c31f03e103de07b8a8f03560ffc0e58a7d02da219454441cb839606ac07b8a8f1a8a0cdc16a81fb14fe08ec0b68a89069e06ac39480f70612214415e41cb83f629fc0d580f7151e351419b816d1512072c53341f186220d420e5c23b063a195c1a8896b10de142425141ab83f605b45448a7f01ee2a3c54684ef03560cdc0e581f114fa18f436d8a6725360c7409d41f183f603dc5478a8d02da2a2453f8a4f058e14ac23a8a8726762a020e5c1fb151a05b454480f7151e29fc15692cd150e05740e5852b25162cd453e41ab83f605b45448a7f151a13bc4fd88bf0ff208ec23c81ab055a05740a48a0b0241072e186815d1c3e190442341ab83f605b45448a8d14fe2d841d2416d83f6053a07bc0f7066e2a0c0b6865714cd05b60fd8a7f01ee0cdc11d8cc323ea23ba07bc1fb01ee2a241a08a7e81f716a494040f7950620ec53340eb8212049a068c2d1286502860fd83348133008c225408b9e2e3da40668ef2810f05745e1408382da09c2038c3b509c601a42e64047972642ea017d4072166066482d402d89521c2a00ac037261d00160388f51005a42d40678f0f0106194c849802f01a63b64002911b002a44548038047223e1a740fd8e391c76121c245942508820ee48838587010e41d408c87270b6a23946be88cd04760a3c2f240878b8e02645a8855c8107001488d802d216a01c47a880cf1e1e00bc012808d0816417480380d31db2011c88f869d03f638e471d848b07720fb41f0808f222a441c7c481b10f8a50e43c7857a80e3001488d802f008e447c34e93cc808f03ec017c02d216a443406e8f0f01ae3d4406f8070805b07ec002911b04921a7c88f4005805e443401680051c7238ec0238f0f0106037406d90b51db2401c0ef82cf0086016c08c8023212601ec87790ff0c1a020428181130436071c49c882d20ea208c0434083808e3c3c017910d01a23d42023c02f221a00140f590b5008e035c7a84047808e01c6a3e8ed8808f00140f590b5043a00be3df90b5005e3b6402390750416034c7a880d91e1e07ec016800514d6194c11d90930c1a03dc21680c6808f00140178ed90f7e42d406c8f0f008e034c7a8866f2612155202ac1810f8900be0389075005e016c3df90b500aa424c30681f9000a010c32683a701da0ee41f0911508ca441c2c3838c80e300140b387bf00aa07e40178769008638e471d92970a0601c2017c7bf00aa424c0028043216a00b47a88083011641d494b802f07720f8488a91070b0e345c46691e10481022e7a890930c1a00b42db91e680e304245154055800a194c78787bf216a201c0678f50805b00b47a88055000a07ac78780d10f7e443202ac02d1ea242d4217800500aa194c03890ef023e045c85a8e391c76424c0459115034a28ac83a408b80e243bc7c4811f000a0154023811704d244740168f511c7238ec2ce86490c8e07448ac82b7105a441c1dc820880e342d40dd81b90342445476c8e5d20e901560168f51216a033c787402d80aa3b6401687b7216900b600280551db2022c01687d720ea069c877836101d500b602a8ed9000a022c787802d222a16e40d5907523ba2d1c131909321fe438417a8e7102c61834040821b039625cc7c480710b6620b2045c08b03d642d2045c047037a068c88a907500ca24d4984866e80ab51f40028e391c76022c787800500aa088c0ef909301024434021805b00f641d44d488310fda07c4393911507ce441c01c84190141088e8868f0f01ba42d202acf0f000a010c02d807b0a0638e471d83ed07b2445402a90b50376069487790750256155202ac0051c7238ec0ef909301020154045d2130d7a155202ac00503be424c02d804300f60f8488383ed222a0ee483a8727135209a4416911d04123e22002d05d00aa0014045824f1db2016c3e18e391c7603b488a819f036a088c83a424f836e06743da408b89aa41d404581fd00aa51f41278ed889ab0154045897903f9093e04581fd216a001482e88a3246e093a167c5b70b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2263548ced0111043e07a8205041207bc3748019005e151c27a8d010c26114c35482510f921c9c0ff8795088903d6102820903de37c46f7810f041202242d884cd1d9a018a044c13f0d52152499c826d1a010066102813f03de02246f88def2166478c07a8209043a006426f937f07f234042d086a922d6259a10ec209021f151c28084f51a02184c354843480330814104813f23c605a4142800f0032006c1d78ae507ee138c35485490b42158421a40f58dd207bc82482051efe00ec6f78df10232017c85181b50236044c9878b03103209d4400885506e20af424d87290b2502260b482050112010402f92970236044c07a86a907b233b416786150932492458140f58112017c1028113023605a409f80f51c6a38cc167810f160503d610280890226046c08c80d7043a010494b80f507e213742688a1681eb0b7c07a421da46234a207ac05f02d22c0c1b68723043902260b48205027e082407a845301be05cc3098cdb19ba022207ac205041207bc150813f01ea1aa412882330ab503d60b481730c2638d471980898112019405284551a0216848f1802909be0eb407a896684a304fc354854919da038c1288d0107ba09b6253879512cd0946354854919da189404d82e50f9243dc16688e90f22131c45a808f111e0ff43a8420980ce335c104890d0c2508160f786e91faa3e5412883c105423a4c20d80310d52200c7e28603200a16249878813103a47ec45788b10d823eb433490090cf6081468b826d22cd180e0f78fd504a23a4c20d88031f8a029415086e91f2a4b3c80081751026180c1dc94390c5637546669009079a3eb2315c7431391180e35492510f8e180a128c1ef1faa35ac6b4804104a21a8c30d8f2501ae18ac801461b8d461f72128c61b0f9e019c3e0816d04a1186e3e790010dd23e54802858903de3f543e183b9287205d440e88b11a2e4024308869113921e5430d47cfa00a1ba47ca81ef1faa335c0bf81e907720f847e288d1052a3eb40b480088bbf1a5c27542c98b1a105c43c87ce85431ba415082c9199a1d342ef87e11d7e06cc82447e1837206b475445df9d96414c0d790a2848309342ef87bf20e606ec0d49064805f00bc12090728fbb38b42819231008205b42cb87dd0afa330442c87910f6e16f23eece2d0a0648c43d9851502121da23e4cf3b0af91f1e24587ad14891f1610482ee8f873e540d890048f83400c80083bd20091efe87490eb077a43b2126d0b121660ef4857420984120932309c3f50c26019a3ddc6710fa91ee691987128867009421987910a51119e1e180668283458445a888f08ce10e41c086db02811ede085846309b6051a3dad33b00cd1ea608580288f4707f4a1a81f2832b01040a4400d887600320b8c3ab00cd011e85d905f1f16438c01d90fd100220640b88903008e06bc88c9079032a3b6a3c7c91f00cd13ee27d8066843b0874163463d86aa187c23c863c8eef162c3c188df0c5d141e2888507264a45923b1c63b1455154e98482ce84bb0b3c12e861483f707ec2a9405583f60152304c1fb0c111d560fd8ddc8e6f07ec402472783f61cda38cc1fb18a908f60fd823c866707ec19940a783f6029a322c1fb0c8907d60fd81f483b707ec0ed455b83f6156a38bc1fb1b5d18ee0fd863a8e0307ec66346d983f62e7236bc1fb15511b460fd89768d7b07ec4a1469d83f627c2336c1fb17a5197e0fd8aa28c9307ec622464783f63132320c1fb179118f60fd8c4a8c7307ec4f2461f83f63122307c1fb13cd17360fd8b7c8b7307ec60245b783f6314a2d9c1fb180d161e0fd8c5a8b0307ec62f457d83f61f222bdc1fb18d515160fd8c668a7f07ec636451383f6313a287c1fb154d14260fd8aac89ff07ec55744d583f63032260c1fb152112fe0fd8bb4894707ec601446583f63022226c1fb136911060fd87c0887707ec3e2443583f61f1a19dc1fb067510be0fd8b86884b07ec5b3440b83f62dea1dac1fb16fd0ec60fd8b80874f07ec5c1437983f62d521b0c1fb18d10d3e0fd8c64867307ec62e433583f6302a188c1fb17990bde0fd8cd881eb1b4c07a426f80f6016c13742ef87ea019a176c5150ad6059c2be870b0105087642486d908c61b8410e8638858f4c240a382cf05861b6205fc2f70a2602fc17b8435183a143c40684bf08750ade0fd82b6851f4c8c033424d99221aa4309417d83f62e120a7c5a30c8504ee314800480cf019c0be822f046a29b2090c2ef0301019e09d8121095607ec0be814f00ce06ac156834f063e0484282824d058e0bfc2978c3f137626f4608851119a24e34273916116520a3c5db8a61116622d445c864d181e1c8438c871713822f2c44788f108de0ec4054823f08521b6c260809b118610f460a844d0b9e32d2163cc191a0631fa126c1fb055a053c03381210a2a0bbc0c0824d101e3042126c1fb0242145415682ef030205f40a780671a062ca432b8b68824304ec0be816d00ce048460b81331a0630fc63e92cd191104ee0fd814f027605f20a2c14503de3f9204cc4d10a3a35c472580991bf905f60fd816d00ce30f441d8b7882770484033817d0a56139c126833902750936090850d049905f609c88ab00ce0cd4090850d18f904ee3b18bda824307ec39481210ce21f1c033815d063e406c945833a8243048416382ec82430604188806703f6) (ReplayFast.packedGroup 6 0x2a6411a8621057a30dc1598c1f06ee27341ca8c2b0c420b2c0868505024e01bc2328a99046a0af461b82b3183e0ddc39089cd093605348fc83ed077e17ac1bd807b06e21b6c02d80612662230a1f6c5390a0a1c8496b83eb00f6249c02d80610a3a4cc21f5c3d502e20f621bdc5cf110e0efa1bbc53505961c84079843b06aa18a496b92830b9e1b6c34683770f0d0af63108465153208d41ff80f30a2e2b9c5df8c270e4214e4165810d0a0a297461586fd1a4605345e0843d0bfa09cc8fc87b30eba0dea073c53901e60d5407380a9071a138c1d182bd02e10fa643892c887cf11ac2448b7087cb06040b8806687af019c71783d687c705c422543e18a6a4d6a1efc13f09090f7628d876681071a0404143b9826a396a090c515024104f63bc813c856f0adc00b407b877201ea1ccc3b907310e7e1dc839e87370ee41cd43db87721802033c3f900cd0f661f8806687af0fcc0334397872e019a1eac47d00cd0f461ef8066878f0f8403343c587a2019a1dfc5f700cd0ef62f68066875f17bc03343ad87b6019a1d5c3ef00cd0e9e2fa8066873b0fa4033439387ce019a1b0c3ed00cd0cde1ee8066866b0fac03342c787ca019a03bc07700cd01e603c8066855313d40334225875e019a0c6c3ad00cd060628080668253212409440f382da0b1c0798181055206344f68225066e0e4c05a42a9830203cc0c68361044a22720c0c18d058e14bc079818106c24cd40ae928b0669060616380f303020634273849b0a5e27b418f8a6127a24cd438683371872043494c82c304ae1b6c13c8667055232748ef857f0872510c55f8066858f03cc0c0818d197e14f45d840f3831a12ac079818d0a56139c3f2850d058d0ce67158e0f0692390a163c721067218ec0c082c6867312ac0c681810af60ce42739307116627041d3439386aa3272172c2e51ddd0d7e3bf835f036e1caa192c3250d5e1cea1c6c4d11aa90dc629184050de10db62408066817f197405f42c78a0a47bc03784ab0a2a06341b680670dc21d9c163436d8ab611d432888bf0ff2039c0588bb1174a072c5b943699e2621cc7ae4347868e27fc08c81430a4e4b3458b4347808a46cc03b884909624b3403a42f9807a0e4a17bce8d1362036c77d41c187ea019c17b82f903823b0a17cc3bd078a3b0217bc3f500ce432476283bf21890b9689f83c322690b7e1fa8466857b176c27442a188f6019a019c039083200ca14ac91d02ba2af2142cf911d0e034c78d426f8a06019a136c6090a7d097e35e893f05fe254a128c33b28fd09360bd85d500490906261856104bd000e7ed902520423f240018f9a843b1c84220421b86d212e44f084371d590846168916e8413408c81286771fb5081681487af2069080e09c82fc83ef0f1c17741e987f60bda0edc4bd00cd070686183c3219105ce7ea8e93037a4012087c4ab0af903d61fb806681c73a4c06f8fd4811308ec39b40838b060e3203fc07f1d25018e30582db00c501fe7458b3f1d323a7c74d860b00c71a043bb405583fa167c3d140538e5a13fa017c01710e900662da819f27a5001e102813f000e1a8c00c802f00a6165c35181ef0dd2028c40191e90f2a1eb421992811baa1804a43861b22e9014e35181ef092637bc680872707c61e543a19300805f081400386a30032165c09f81ef0dd200bc24587bd00a60ee417282a100aa1c9c052806307c61e542ac40638d46122c2cb91e902e61e543c883d70106136a02acdef209242bc8f494390f2a393a017c205000e1a8c00c81ef005e37bc858873503ee0a841ed8210805f081400386a30032165c09f86e901c600bc47f8e331f0e47a43ca928725024444393849d220500be11c82350c7a076c82c874d035a43aa00cc1ef0a6e37c46768055047201fa003c019000e200c6e4400780320814017816d00c6001c0f786e903d2423c8429091208a06c439a400789160f640f480070421018e0b6802f003208140f782a10412018c04485010869018e39a8803211d00be031816d005d018e354820503de08243e285b1099a115416f84cb0756018a017c6a9040a07bc02080f5005e019c08c8cd7252e38b41208d3303d2080a07ac119109100be354811b01ea1ba408c811304d600bc13940f589a2124c68083f0805f167c3ca813f23c61b4c3b880168033081407a811b01ea01040f786e9003200bc0e08205021e046466b8e2d109234cc0b68203091601fc10d42038406019c35486910f7e0934137839d068e101a10dc0f50082043c03d806102da335c03381ef0dd2006401782050916093407188ff1c660842087c0f500de07bc3748019005e081404d810f08a61aa42a483e107b233b417282111bde36ac7188d9101c61c9c3fd85f884231ba42ae817388761e5404185e10cc210d2087c1ef0dd200640178205027e043c03f8173075651441f882df25021e548f44173821e05b40f786e9003200bc03f81c1040a04fc17c80a31c6610cc21d407f8a6e14e403f8e34821f0ee400c81ef0dd219c40878d931be238dc14a8dac821f03d4102813f0dd2043c17283f1185213441d6848523c61e44111811905da133c139410f8d2203d40f786e900320704102813f05be05fc1ea89670f2a028c2ae8739002e19c41dc802f0ee651e41088a6f0436116453840f5840a082407a810f011205cc1fc8ecd0c31)) (q (ReplayFast.packedGroup 6 0x20ac7fc81b903423a647da805f0326010c2e380f100be35d46bb807b066a044e140810d265d03c619f80f082030cf407540f18d7603ca075c36f01d30bd400d40e781ce131457140e782d2039c02f8149008202341dc802881cf3c847e880d31d1d029e8098f9703623f5a043c6d91ad6358c16b801a80e724c443892c4800f001c8064061877e03ca02bc3d9068e019a00dc01b02da0532023c6b10fa9006e29d80f1008e01cc03780570a0a145400d84ab05a2029c5de83ff0dfa04848b093bd0142046c07b827304760c0c45988b7117e054c8fa817b177622243fc81130c9a1984073401b80e6015c39082cb0a2a141407880870a7601dc32888bf0ff211d4030805b003601bc31d89270a3a09ec04d80e9044e08ec19c80f3266203aa043c07300ae14542a980570a2a083402b853b059603c403d88250dfa029a02bc057010e04041289161117e1fe4175806f01e20c8c23782450495021e043806f01e24a840a4826f0136194423a88bf0ff203a411a822f14d1040604392eb0c76046427c8df91a66124c02b8087021a03c4080826b05461b5414d42a3924e2b7c271429b8a761c9414d801722b2057418f86751539040602b82eb023213e43848df92522021c11882b304ce051c25883dd00be01dc38682a309da46c202bc0570202021c11880f105864b3412892a10a3239541378a9700be51fc23a8235056a0c344874101a59a30ba02bc06f01e2458445f87f90202015c191846f04971ffc5ba4057810e08c402b4101810e0404118c2c3109104060ae80578a76458445f87f900de03c40a4814301360104231807708ea03a411a8a9300ae10e2043c53b01e2011c5e18101259a2ef48b088b7010e222457889910292050c020813500522ee403b890b01ed040629d80f1008e092c5e140738a7603c4023810100e62f0c118824b93da2f12118c53b01e2011c0398bc3259a2ef48b088bf01ee21c49de816480e725140ae832f0db608c415e8945064611bc29d9161117e1fe4078824b04de2a7411a807301d2026c1ab814684970af48b088bf10e204340788127055a092a197c2bd128a0c8c8b088bf10e20434078843904de049c156815d04950c8e0ae8c20857b251411892cd04a1092e1258b74854b1ad43ea425182ba30ba118c0f104a208c461889ed185d094612880f1128a0bac4f68c2084a3458445f87f901e211bc8f7894504de0bac6ff8a9d117633ea080c53b020203c208dc53b01e2011c5dc40f18a7603c4322811b095604b42d984bf22c222cc064832b084903c608d844d0946457c45b88c1029203c4108c10902160b3a078c9450422048c25f84d5098203c4137411b8946113408d800904a216ca08dc4a30a76191425585b300de0a9403c811a854b11bc8b088b71112139c21c83810db60f3c2e7843d016a12fa08dc1190a76191425582b108de16cc8b088bf0ff2046c037844d00ee118c26092b305490ac68ef880b23f10a960749411047216e4143c0f3077e0faa128c149013601bc23785f901621092118c4f923dd04b628287328197089427140a78202029c48c81490136032a080c14d0a0a011c8f78bc1177204048af88b301924ef44d340a7829a011c08980a7025a33445dd412d814e053416884ab0c7614542828721261203ac13d87b1025a083603c84b0825b1c8428284e3029a194411888b50b7a17142e585e9087a0a1c36d830d163a306c2e18c2481d701bc04d82cf00ee249c3288475114e22fc7198e210ff2277a053c2d10a2a029c04d80410146032c39093090052017c12840cb80de011c0a68bb908de457c45f87f9068203a2053c06f029a029c255863b0a0a011c13d80cb17722ef4237915f09ce22dc44480eb09c61c349de8a6081d70e8c981817081971414390806f029a12ac31d84e3074605c4276865108ea22dc45f88890ff20f243ff8b6f07022daa053cc23029a14140238bc523de12ac6189161117e1fe4037846f0ffe2dda023c0a7008e053406583ff01e611e405a40cb829a011c2558c3122c21d6c4594047829a011c27c92bd0195011e0a68047062e0c2442e80eb13ae274c61784e722c2457428388b3116a04b409780c9111e051c473809b18420e2c3e540eb862e05340ae8331028604b48ae8a96819730ec1988a9e814f053405380cb041a3082065c0a7029a12ac05c84e7062e041c92e89951525029e0a6832322bd015e36d8356808f0a9402b814d259a03ac15680a7008e051c09683172151029e06589dc808f015c69984f927c21c240c392cd252203ac13482650c76124c13a8009022a185411292d30e1a0ac405380468563053407582ad00ae4a4436d82a5044e0cbc18b8ad5184103ae02b84f9054a09d40a6884905624f8415e8bfd01d6028c3d442bd89f24f8442492cd0c761c2469984930566385c00d810900f60e4c58185e7153a27b454f42b389f24a4413382b30f2e044c30a42b389f24f84699818700ed0ac60a6884909f209d40a3812d026a385c9f784b102162ff403b8651116603248b242a58956015e02b82a5055e2a5a0a9c505108e05240f58152854b053415884e704ea4ef49e8814d0a56139c13a93bd0142440415280f30f5620d202bc057029b119454c814d0a2e2efa0a6c14d184e02fc5b8414d88ca1884282810d0596307c0a6812700de0f9c03c414d88ca) (q (ReplayFast.packedGroup 6 0x7e413482630f7a3eec7d48fb10b161e0c24e82db0d921bac8f58cf28067009c0358033034606e47d54033804e01ac7d381a71fa5009e06c8035006603cc0738043004e00940fc859d00fa0204a3180ed021208e402e8d5f0f663f92040c0a700fa00d406c8027004a167401980f300d6020490b8087011a1d0c7f240a780fa009c0358fb71fbe06847fd408d806a039c01980d9004e00942ce80f3010216ec1c28393242e1ca403e806b010e3f547f18fd90f0622047b840878d063ecc0d08ff680fb0364013802501ce00cc079803500fa1d342ef9463010308244e38fe10d0640ca03ec0d9004e0094073803301e600d403e84eb28c6056203ec02701ce00d43a7807d06c2023203ec03501b2009c01280e71afe021a013c03301e608e4013404380d600d40538200804f009c374814d01ce00d42cb80331ac2357c7e9807d1fb6010c1d58fe50e9a08542fd4043806611dc0794027806a165c073803301b207cc021863b01ba357c01383db070a01ec282805d0b79009e06c8fbf1df602040358fa7006a009c2cb839306c23f647ed8419020226a47f08dd50b76184439484c3082a1bd436183271ee1040601c80d91f7e02048de40e79d1a0376073803381b201ac338810100663a2c0b98e931d1a3a2406e81a10dd23a4474d826904c63a7c1078e8e80670404019803501b21a8c31d80250b3a092412c8697024a0efc3a5873f0bd6332c493807a824b1cbc06c80350d46009400b83bb2516099c19d80ea8067040403582fb006a0494374868f281a03647f28fcf1e0a40a481c8033203d049633880d9201a3f3c81a812504d2098c81d820f1fe1040606c80350d4a1abc012812504c60b0c08040d980d600d40a981730ca62bb406c8e8d03ce3a6c06e86631d3a19dc07986af1d41037673b8e8d01ba3a5a06cc15300d605cc329817f1f4e036477c417f834e068c7e98153006a01ac0b9865315da0bdc3318fe108a63bec7ea81e71fbe181c7f2874d0d5e0f6c1e88fd90c661df43c1857d04d244ea0b9c67902d305a40ce81a31f2105a603593531f4d054e03581b1029a054c0b4811f1f5505a60a981b1023e05ca0a9c1b1006a054c0b481730e9a12540bf8f911fb606141ed83931fb200fc2ca8713103648ec1c786850832200c77d4185806a1d347c884950ce21a8c34b8fdf1fc2181c0c2940d0d09061632c8f7082ff00d40b481b102a605cc3a6849503323e6c0bf80f30d461a5c7cf8fa10c0e1534a068f990b1a105c8e988d9115e270c216823503a505fe33e86831f4237547cf4173829a4aec7c94169836201ac17d4153836201ac17d81b1029a01ac7d580350e9a054c24a8fb282a700d40d8814d00d63eac3a68fa702a61a8c6ea80f30cfa3ee20a9c035036205340358fab0e9a3e3c7d38fb70d0603cc34b8fb90c0e35646ab81171ede16f401d91590d96105c7d8414d80d605347d381ad1f1d05360d0819b1f2104960358664821301ac01a874b0cc903f60848124811b0efc3a6820501e5021e08b863b0b3a16f416885fe80d700d472e80350b82484c01a869900d6039c35793f480d700d4035808701fa1a646af8d61122218b2035c0350b8202347c8806b1fa606cca218e8c80d702346af8d61006a17043eb8cff2886064c34c806b064a4692046c0350b82023407e8113a8861a6207ec7d70069023601a808d004a1a94073c23901e5029e3808d80811b023401a87d70b82510c14281af035a3a42046c0350b8249bc043803519d21f5c2e08169011a04e48e8922507f616642cb8285046a08ac21781af10810236043803519d21f5c14283c1035e039c74a40879cba00d6089803501fa1cec0a9935702e6262c053814d0492017c0b4802503fa02340148499010e06140dd4173837e03f439d803502a64d5c089898b01fa00d40a99357029a03aa0a9c1a503323e72073c01b05ae039a07ec11302fe03f40a981e701d60a34080415381fa05fc089815304b6171c9a6944101d6194ca218aec82a703f40bf811302a60524329898b01d5054e07e817f006a044c0b9815303f22fa457641538ca609a403f81bd205640bc7f6820f1f9503f6089803502fe0834134815301fa22940ff81a51f523edc340820f03623e92107c2db0c161dda0ffd02b1f6a3fb40a486531f9607fc16d827d118d0836134815301fa1ba445281e7041a06947808fcb1fda02040ff82db054d08367d48fa50d9203bc16d82550f02217411a830082ff098c08941539f76069481740fd9f5a0694802403582263f740a9897f1f4e067c7c882691fc606c410686e91df6098c7b88fd127aa03bc01a8cf3108a1f6c07e849b02fe093a106c19f1f2206c47df82691fc616147ea8fdf0c161e0c1318fd127aa1b243bb83090bb249520a9cd5f1ac2044c0a68153051a03ac0d8873b00be06140dd81bf900605220ddc1fd05e603c20d8c6530291054e0a68fd502264cbc10785550e762bb47f086e90ca609a47ef825b27aa3f8c3038776829b044c1458263265e1cea08dd23f0389044e0a681131fba3f4c0df811b1d19044e089882a829b05343ac8ff9034a3eaa0a6cfdd11d63f4a08dc82b0236044e08981218dd2052208dc82b0086017c03d826f1abe4cbc0868762822720ac08d81bb0576010c0d28fab00be35946b3807b04de044c08d81bb034a3eaca2182ba8237) (ReplayFast.packedGroup 6 0x11403dc0c100f5044e2d28186821701240c341098096380c07e81550202380c09c8637073504061cd8399002220e207ec049073503ee19080f281e32ac4258408787aa03ca025d1df0b52012c0c380f123be16a402581870552059c93880870962084409340f182ce01dc23182b3028d03be09c833a81db0f2c25983ce810f012c2d4808702162b1494840e98faa188a073c6b501e5038e50a801a81c307c400d40df845e08d453c92f305290376161810d024e2f0490f40db8d3e263a053c01b014e0b8a046c08d01e9036645386af01e9035e0e6801a814f029c07440d5877e0f541f240cb8dde10d2029c05305dd029e46482d905ae4232052c0f306aa11e450d408d914e0b942358d06810f09bc27c839e80f301e403b802881071b6c13485c304de049a040c10b019501fe286801a80f71c6419d836880c70634033405388ee0b92028c0f301ea11dc35982e480670b5431f40078f4e1ae40794005800e00147f2403188d611d430f4007808e000c0198551206a0144806800303d602940f08fa31f9e182c0038ea10062035416480531e62407c81d93c51ef6050c32c81350e0611bc33789091239001e003947d1e61001e81a81e11f9e182c0f58fa30b1e0144079800300c640e435b81d1281a20cc80f88e308ba001a031c69b074240c42a78fbc80a3000c0238159206a19fc0fd9030808f07bc0a440339e0a1e2c57880db28f23a82003c58f082e0142001d029000e3f6c00187d4800f000c0038047262a00cc21d4047800e000c220803380fe3e6c023901d0b2a00fc801877d1279001e114800380fe3e6c023901d0b2a00cc7e4867100c6009c7ed802503b2001c8148691204a000c0f28729056d001e03f803300c6001c0124063810240a402380631ae235cc0a4869f00824094041805f031e064c03d826f043d020e810807f1f36011c80e803f00663f247d9917b079a204c9874047810600cc03f8087004a011c81440878106021c003c6a7000d021e041940d1d2e00cc03f8f9b1f92001c0f78eff019a3ca43eb8fb3060a40942dd86348107001c0a4808303de408c07990210ce64094814897b0092021c8fc82e705522ad421d817100ad021e03f8f9b0b12400c2ed85d7010e01240f79023030e0e6c2d2849b204e1e0c15f855e810f00cc03f8f9b02aa3bfc2d094271032200403f8f9b006e0e6424d80ff1eed020e019807f01061aac8144083806601fc33890211f9201240f790230c16020c043807b00b6017c7948fb322f6264a043c67100fe07bc811808320423e6c6b88d73058e021c046917b036a063c51582931fed023603f8f9b20521a7c81283d3119e2054499408780fe3e6c810858900663f2402d805f1e523ecc8bd8d7c810700cc7e4860b009201fc7cd90210b12400c74b8031036e26bc029881d204e238c9e285a522d212949458143030e1df412f8463044a019a040c6b1205101fe00381eb029101ae9f5801a80c7408474b82df203901763dd81fc80a7163c3c18359057100ce0a481e1000f3f6c002c005004e052404d8007045e1af4031400794de24dc593800914e50016002802700fa001c0448033045e4a2c0298a6f08de29d2029c01b004e400c7cd902305fe163c499881d11c618bc30281d6806700140038027029201f404d86d70cbe08f48af8f9b204622fc2c787f900660b54203805301620382029c02700fa08f4801920b285d00ce013807d0dae197c8af88b30192006c4a68406800f009c0a4800500fa026c3128803000e03cc11d82330dae197c11e87150a5a3e6c7e488b5111e18c42138401080650ec0ba4007804e05240038803000a07640198d012516097c004403380663e6c814901d0d461a440ba8595204205dc812403380fa08f4117870508de29ba002c02702921ba40198053000a408c7fd834900ba01f411e405d8dd2408c235865e80a700cc0b380270292014c04d805d20063fdc1a480638cbe2c9c004850e80bb11ac23a816d1571014e019802700a601ac03e805d1ff240841a4823c80bb009c03e8053029201ac019805d02ce01fc6b78ff70692197c36b852d22be22cc03186991e5250341db901d105e104417883011c360c2a031c1490066059c05186ff00c609bc094407f81be035c11e83491d22018c791407d89f61532031c3ab00c501ae01981670292401480180e301ae0eac792806381fa1da2029c053004e0524019805d8ca63f147e1806b1f91014e01381490dd2173c078803300a601740318fab1f6601ae1a4816d0479018ea2085c7022501768018fad01ae5104792403384c600ca029c60b010500ce0a486e90066354c3298fef000a3f3401ac20305b6006a019c03304d2052401a865300a640847e4902700c63faa029c6530dd2059c34180df01ae01fc0298f211e3a083c7974035806605248028fe72006160c1348f7301de03ec7b990011392105c17c403384d20524374859d24e24a040198005200227242b39002806705243298d530406006c13486e902ce00cc06f80d7167e014c79780351e55014e1dc8768806b009c0a482690dd20eec3c1805280673f2416d8fea804f01ac01380350066068c06f8fb2806b00d4019c03300874a2c00d403381b200cc013816904c64f5201ac02702d201ac0d1803502423eda01ac06b006a009c0b480331ede03647d28fad0c4a)))) (q (q (ReplayFast.packedGroup 6 0x102c296846f266a02d403f83788223021c05881111076191c320816b133a144a088c08704620434088883b0c8e0b2c18380bf03361922088c83b051202e2043c0870a7a102a043c4ef010e23a42a088b302ba20ec99a811125720de2088c3b502761b6c21c826f2541021e0ae84ef0012050c368860f0fbe03c2030c505010e04340b8853900c206fc1f287210596466402284f71925042e0858110839b0574650410f821e1a520dec1bd0c3d06fe0c08286837b01641a741b1869e13641994111822206c2031c26f017601e4031410185aa0402079c6712799036e06d80f2819719c406541bb8ce21aca0dcc6710459036606c80f281ab035407941b78ce2121a00dc1e90035029633880a480a319c402841b387d603ca0d8c241003504f609e801a80ab19c402a41418282006a0d7c2d5284106b633887a2801b19c400641a5849a03ca0d1c20b0035053e338814e83430b540ee41898312006a0cec6710e0d025616a809483370e5407941998cce006a0c9c67103e9063e169801a831b03cc0e7801a830b091c079401f803e006a0c1c6710fd50086010801a82ff19c431641798ce2129a0bbc6710add05ce16a93bc82df19c48f4416b87fe03ca0b4ce650035059e5ee801a82b319c40c14153a66203ca0a6c671148904ee94c801a82730b549a841358ce25122095c67126e1049e3389392817702ec00d41258ce24c02091c6710425048622d801a822b1de400d41138eea006a088c5eb01e5043e2ea80f2821717c407940fb85fa006a078c139003503ae12b801a81a719c422040cf8ce210d2066d12922120b6484f404d82f20132062c3a70ac102be68a8d39019e383a053d0c71d8e0f0c86b40a1a452006a045d2a7003501ee1de80f280e31afc07d406985ea029a023c0710002011c2a4807b05420db41e8806880e3028403d80010542011c063854906da14dc1e3833700e2022c953833a814301ec00082a1008e031c2a4836d0a6e0f441e3833700d201c404583690c461c640c481392899022e680813f07be49343c984a680e3124c680812080d319ac3ea8006808f01a403d833700023b94578836d054214dc1e283c700964f9c0389421008e04a4249924d0f2a1c1c3cb80a10e32022a050c111043a138a045c0c70142034a038c13927d634042498a15094d01a603d800106da03cc15083d100d219ac12d406980f600041b687d480570bfc09d4001821601ec1e283c7066e114c000839700d221240154069a3de03dc92686db095618ec249826500d20024091928b02d61c5c0754069855a247414a92d322be1c3445984bb01920cac53c402b97fa08440784001805600049df856b0422026c085807b078e0cdc229891d059a22fc3fc812302ba29e405e8508805700049df856b042201ec1e38bc0803b19c421d40018056012c00e81fd0226042c03d83d1078a0f1c19b8563021e19c41ea80cd0d421ad406280c7024a01c404581210002064c74280af032201a414f8aa0821f012c00e810e8057012c00e802a8227012c00e85a5277e00ae015810f8faa07f2074c2d506750336025802b0b4a09c2062c6710d421ad483091190532452c7788e07229900060628f091e323bdc1108000818b081ca149082805701ec1ea8671003a042c1e883c700964efc8fc81fd001e004401586a10d6a03140898071261e2074458816f019a16242f185af22a103362c185e307a616b40c9908280e33ccc75780cd1e0d0076074801d00e216849df807b07aa4a043ca810e81d301c403d801d07aa03a40a3843b026e1e5494880c1001e33da074c0710b4201ec00e83d5078a0454321879104f614e402592a70faa0252038c07b003a0f541e380711a0233dc0078011018203a208ac6111dd901c6038807b003a0f543ea407180f60e5c249801d07aa03cc29c85a102160f441e38337009601c44018115087e049c095866f026a47a44b88793249904ae044908921ae3b1c828906b21ba0e1c4d74115892614e49fa813f257a47a2038c07b078e012c31192a70c7d007603d83c7090e1ab4354812b19ee124c03d83c7090e1ab4354812b19ee1a4c1e883c5066e012c063862327ea045431d801d07be088c2ab80710b9201b208ac62327ea04fc4b3863b27ea188c1ef8223029a138c1088115109105362f9824709c212ac3bd825d0ae620fc42482910e3504ae00780110092031431140d39fae3a540698f268253009468081f2824f4f3448086930049042e03d83d1078e012c093807b07a20f141e383370096042c025807b066e0f1c1e283d10256012c03d83c707a2135c10d83c5066e03cc11c8129015d04ae08486b50436135c0578345025338046c481b719a5049e46d82a506bd042e3ea86b502130cb41ae80af1cd215d467740af8256516203dc10900f6042c0578127254d042e02580fd073217540fe40af80f6042402580af021615942ea81d6815f01ec084804b03fa02bc2d085f30d52061c0228ae30c4501ee08486ad0d6a04a408092910b4a1294085818709a6003c008807a8203012c07e810102a904a695380fd024f042c2d29290824b0d746d88d3a8213042435941219a2a33bc0668d38821304242d0810b030e0e640078011008a13cc4b092a70a9201ea089cf151eca033477841098212169408592a70212169408581490a92051c09b8113001e) (ReplayFast.packedGroup 6 0xb345e088bf00de1fe40938b988003017400041cd93460002061c0c3000100ae015800081e703cc000415782ae0002065c0cb000106ee0dd8000837306e400041b7836e0002029c05300010146028800080ab015400041ad835a0002006c00d0001053e0a7800083971e3400041bf881200020cec19d0001022604480008367204400041a5848600020d1c36b0001066e47080008327117c0004183830600020c8ca2d000105fe0bf8000831b1eec000418b8caa00020c2c741000105e60bc800083030e940004177831600020b7c80f000105ae0bb800082cb2764000415982de00020a5c14b0001054e2578000829b0e0c000414795ce000209ecbff000104e690d8000826b368c000412b82b20002093d37b000104960a68000824704d400041218256000208ac1270001044e0928000821f330c000410b98020002083d41b000104069cd800081db4ea400040eb87120002073c47300010386091800081bf511400040db8c9e000206cc67b0001035e2ec800081ab08e400040d384760002067c657000103363138000817f18a400040bb8fa60002052c457000102362348000810f11b4000408388e20002040c479000101f6343800080f71a24000407588ee0002039c68b000101b6119800080c7034c000401d803a0002030c0cf0001016e34680008093000423c8471009205b430f8c9b0476016c64c8061264224c41f48ab880c3187c18e8b9480b7000423884790c3e2ae402d8be11bb20c64039405b800211c423c861f0476316403f404982da0122026d1ed00010126000847108f202941b1804908ee114c026800100b6326430f82371571016e0b886fd03020d9c3cc80570ad20a3a026c001032611dc1b181710a72029422980cf0dfa060402b874d0e7e0ebc1d385fd0cb60f5c24b855c8093000423b8453000a01f40528111019d011615484a880630c4417483b0805f20ec0be402d907610ba014c9c108150086187834c802712641674001805e00c40098001005201fc05d82d1095605b4016804517e22d7c19e80b10de6270405f87f1111a227c5f580491b160084026891501ed013628a807901a90126255809b00ea1b940df40458a2e2674058816d14e900b60b68be1133a02c45ca402985a200c425586cd05fe2fb442d89170a650006009803102da000464c831f0ebe01148c340018efa00c40b68059147a0124000835300520e0448e802d0202066400b804b01be407a014c16d00b228f40248001006200a48ef8199021500a60b68059147a0124000877d006224740148087009a040409d819901d609e40bd81df01c1013608382af1b3500a63be802902760404016c107055e366c043402984de02ec0b68279280200a40d2810f0b32035c16781b300f2089404680d900cd00a613780bb01e218ec01681a3092e1b3c06b808100f20b3c0268028809300c452a8086800313e438492910dee34cc078808b0092061c02d841500f605b400080a300c5016e02480bb09f2124c31d856d022a04f4294802900f2101404091ef0322031c0364045926221c40b2891c802700c40b680450266004c64d8877095623ec5f68b090ed632c45fd8885113e40f4390812d195601bc030838108d6170c07686db0b9e113a009c031062604cc0b6818502d64b341a988fb17da2c243b5848d02021fc444f8231021a0b0c984891d046a174c64c8531108618741fe8ca900260ecc02d809b00ea021c07480830ba2078406d840d0199020e04380e90162103c85f405b876606143d08d8b02a6036c3ce805b010600ca009c185059e1e846c5814709621e7409b80130db6039c2e180c107c50116018816d008a05ac07d810b8202145c48e4045806205b443b807f17f6145c569402f806205b409c81130efa14bc4f68045063e005c0c6915f005e22cc45a80c910ae3aec09080df0266042a090c9ed0959037e078803102da08c409d819901d6169c02580df1a6609e4090865303ce077c3a3418d863e27b425a8b96808b044c09c80310956011405c91611166072c03f89c116b10116018811313da14bc09c915f116622d406488571d76011409983130217147c26488a105fe1d94129920e808b044c018813900fe290458e804510762d6a022c07f05a212ac28a818d0216066c06a81bf008a0ac20cdc2d1095614142768a6110761c345ae8ab70ead044e09c819b022605ac26c807f1281044e018819b22be22dc46088b3019211bc09c816d039a0614089815d00860eec6a98143000622846c186db0f36149425080a9099609bc0a988a6822712b4296933501f703c40458113033203ac32980fa839b00c418f819b027200bc0ae8296805f05b40a4809b039a089c11a802f058603da0e6d15f117e21c41a892c70f11066e0cd84ab259a288c0e68008833704e405c91611166340c4e0819b008605745cb419b82d601fc5f34139833611fc09c84ab259a4eac650419b806211fc4f68139095626740588b9682734e34218410182da321a043c16d198900c60b68087037a00c42158101062104463cf8a5a820305b40b58545257e24bc41e810702da4dbc1d8403182da021c0de84ab02da021c1d8816d010e06f403f81390266161c39082cb021a05ac2a2875f0a0a187c0588a0101d216dc0308031070204048928f571c8e110a080c4610201021e043811102fa)) (q (ReplayFast.packedGroup 6 0x442031c16d004205bc2c3403180121d7c29a80bf0f0e08fc018891680a700243af8535017e014c08c875328661b6c3868e810f0d01762a280b50cd901562f086f90f3900be0dd878f036d00860108042805b00bc01b40218012008400f816d010600b41d8915f016a4bcc459837902fa225408692cd0e42066c1da85cd02821e3c24c812d04f6028c03c402d8012020c0b6802b037a04f40d9806f025a0c42015c83b001100a600e81bb00a90086004802102da001401485450a7a10ba010c16d00ba114c03f802100561512010c009005a002429680bf0ebe00841bc9273125224bc75d92410f0e4e0436d929107690086010800880bb00240b6801d010601560c6808921a10146004800504d9010602583990ac6166c2d085a51b1605543ce80e1003a030a01cc009010606dc06f90cc806f019c02380f48057002418883b100da311c067814a80530024002853e801300ac01b85130c1e05b401480b914ba0022014c16d006e187c0409381005222ca01bc05d005705b401b802b0efa034c18f801d000e0cf40c690c0800f18ec086807f027606640c6804b02f6383c699870b030604840b58006806f00ac17f816d024e29545ca402f8b9e0402015c16d0c3e00bc255802b017100be307802f00130ccc004402f8172187c0409381117223c445b8889118222d42f484e70a5e18e432f80d50056191c3e686e301ae04e424f8c4303221cc4303803d019a1c3a015c081270222cc06484e7005619040df840a805701fc4a6840a802f36a405d40058056005c0028123175500ae0028058802f06f4002c02b02ca00ac002915f116603244a6817c800b00ac3b28087000a1df400b8535017e0b0445a8ebb0f0e4bcc05f877d206a04ac43d402b805603c49798142805700bc41d89ed063e457c45c88f1116a223c45991a1010e14d405f80d300f6016c2d78c3f17964c7c06d823f0a2204c409780ad0d8a1614211842906e600e44c492fa8043457c45c88f103250016002877d005500163be8021002e02fc0de8087000a00dc0be8041076900de0de80870a6a00dc16086dd1165010629a8087058222d405f86e307c2026c0ae8148806f02fc3be8017004206f404380050b022c649c040058efa03c4002803680431df400280210082014402a92910b0101563be8021008206f427787de80a306f43b280510dc60692028c483069d01063be8021000a010402886e302f901463be8005004205f41da8535055a4934154808d037a0b0407388b680831d9429a80bf0f0e248492083b1010e49149c082c109ca49342c04021855a0082015c123005500de0208967228500ae156803700431d9417f802b0216059448b8923234221c4010801d055a0b140959119062a1e9406c834a806f001409d8037000a2d7c52092bf25220b444958a7517462eac46080b6806f007429a80bf055a034c07688bf117221c44788351021e0644186864d031a29040e580150141004e0db803702e201dc08b89ff0026138a022c21109c500ee5668f82800b0634002859900ca18ec134826500aa014400b80630dee01a44018045007501a601280410aee055a031c00500ca044a028c00500ca044c1348055000a01946e887bd00c64d12022c0ef00d101060dd8047008900ee2cf812109260562002c16d00ca001400b826504d20104726803b06be0734137810880773dec8188fa31fe200ec3c2930e80830b0c032801704d2001436d82ad023a0124028835f01ee247414a852d0a8622d402080bf07c2026c03840518092005c0ea805106fe042407b891d052a14b42a188b5111e3aec075804189fe2b6418b8180800b01941328063023e01042708119000a05b40a481950376252403b84a905da15c2020c63b031a067408b8119012201041328097124e15c204bc521028502461348071831a0152032c7450e921cf4068405380a600de0dd814c802b078c2e78071008e431c0f390510b1243742d788031e1a00dc85d8e0f1c22025c032906b033e00544098819103620748fd82f1247622c4a368f490dbe02442a580e300aa437c18480af28f2029a057c3910dc6179204bc1e32176079c82885cf00e2200c0b38091012e3d248fb80af08a205c40b681ba82cf200c7a381e321ba06bc13a81e720a2200c78680371c1e3844071805521be0ae440991fb02ce41ac0cf946d0df60a747a4416783c6200c0d78e0f1c22038c0928be92886188a032c5cf03c601c47078e1102ce1b7c032854b032e038c09240af837202bc0db416783c6200c9978622815f14dc05480471006079c0f18049015e188c7868037031201543c9877d235a059c08c90aa82cf16240da81670c9645520c4d0c70b1244ec15c881b24760d941c84167835e0c22091c0d3019e048a0a5ca65021d048e0878a650295041e2d08123020e0a3a0a9c2af02a505360db804702e2076a0a2c171036d04d602e915f1166032429d827501a6018409a924b067a051209ac2751481017609a805d009202d20a2c189218104d60b6805d0a2e2ae202ec05d028a053407d816d0ed604cc09a8b94829b05b45f0414580ba0534024881701e214ec06981ab055a063c0308be502ce05740a2418f81161bf4130818e829b017407d805d259a340c05c405d97ce05b402e8ca1193614f45cc412782660c4c0a6405d82da326c08680490956) (q (ReplayFast.packedGroup 6 0x4b447b876104fe21c4835827706a10046005800900020f4400180d30256003e0c68746801b002c00180d3001a0004150801c801b06347864003831a026c2e780030012002c002800101a60a84229864d00e623d492087f722be02f45d64003800600041ce8361054205c429c838d1dda00340058009000a034c04d85dd016229ec0a9802716ca4bcc0968bb2801b00140ce8877018a0112001c00b0012001404d8001073a034c1508453015203942ee87f110ee290c06488e717f60d6c3908443003a0634707400180060034000818d00160024002808301a642c46fd90cb1f06012c01090c31e160dcc208841d007a194c843800f0432231a007c00b02c604cc1708011110602b40558809010a228441681030fa1000e0058009001a0004041800301a607b437481e7009642c46fd90c31e16421c1b9809d013e107c20981631f06362c7a3800f002a04cc1708011110602a4056880907c622841c0810301f1005600480050096430c0e18267105a4bcc86788fd0b2200ec3764011801604cc6c182e125b5003e00580090106034c84390b1006a4282006c18d00120014005800f0106000c0698539216237f4826800d0016002404180d31bfa14e400888031b1602540454011801600242d0808301a614e409481f309f204fc94081790f2a4342007c00500160024000808301a6063485890c3209a0dcc0af803f001e004484381f301363e0c38988131032478440082f106120c4c09982e1050602ac3e581c7020610044508809108603fa008c00b0012001404180d3209a42c43dc800b00120014069808310063c2c209841f0c2e413401f815f0b2a0dcc6fd90b1026600cc3898f41102620643e592110206228440480c9110622cc16e876d0ede03b485088ad00b216b437390cf0b3e1b4a007c009000a002c04180d3031a41346fe90b1000614e4006c1fd21960094051813f1f0622f440c82f103420c22003c31f00150006004800b0106034c29c831b01320004003800d001e0634004800b000a020c06990b121861ee4826400f831a0024005800d0106034c8618373001e3c2c2e880a30dd225e43298131025e03047c190cb20ce421c027803d02c212da007c0090016020c06990c306e60034058831b013a027c01081e7210e058c007880d0922054409781050fb220c40e486050c1a053c866844701c5003e004800b0106034c01081e7210e430c21087f511e20ea403781c10b9e05fc03e821720cd0036005800901620c6c041800301a604cc4a685d1101a026c3fa88f1075201bc00681c10066430c01085cf02fe079c210807d20ce085c843400d8012002c04180d3004607dc89285cf0842016a003c0b1000d0006058800706fe003404d8d8b0001003600580090106174405e850b0a220dd2000c00b00120dfc0698083063602640018539001a000404d808f0ba202f41fe87f2801b14e4007800d0181003e0088137012625c467b400d801e33dc2df87b5020d001e004800b01a6020c0c68f40800b002c00481230012020c0058009000a02fc00380d3031a4612000c04b0001001e3be8125008206340058009000a001c069800d0b2e16842d1856b20fe0bfc07886370036204c8f0804d038a005c40180150a923c2c864904d0382027c258804f00be00648334015802a435a026c00521ba1524866401b800a006c2a490c30e26413200dd0c70e26414200bca190009001e0058005001a16842d1877d01a6001c08a88032116009c7ec8fbf1fc23e4417f811b02e9001e003806a801b001c3be80bb01e204942bc86170035001e004800b01a60bfc085832923210016002877d001900163be801d0012002c17f800501e20b440038009001602fc3be833d148244c40b48016800f002c06982ff0efa001a020c611009900c68af8008805f0074868402180123af4865401383760512005c02100ca05b4024804100aa37ac0b9800b003a0174028912d05a200c402386db00a6298c03d400b80120194010805502e637ac0b68049001644b40238d3300c614c400981b1016606f2009c15b001705b403085150016011c009873f0e721c7c38e8661089205ec2d54013801605b4030804100260e9c0174013801605b4030851500ce14e4020826f00261bf41be402f8a2a05b43a1874d075e196c27e8497005e17f43db400b801201940b6806114ba018c29885150082019c0b88539004201540b98deb04de012472580570e861d3439f83af074e196c06590f30aba48e4034800b034e41ea033c009004201540b98deb02da01240db912d003a018452e80630a6201e403b4055808209bc0b68049021a019c390807100aa007496b83a700fe00bc73184e3075a037203fce6100f70d845e04055801201040338a5d00c614c403c807702e2015203cc009030a008203bc16d00424cd42db40558082019c0388721021a08c41378e2500aa01dc31d84e280ef125c37e865a80e305b41d7843d25ae1bf400e4067801201940b6804900ce0082020c00900ca05b402480210082019e0d881bd0e2213bc29691a88083019c08682cb008234cc18384f1030d0106004816d009206ec010806300820e040388329224901c6074802080d305b401093350dad019e004816d009206ec0108deb02e644b400e8a5d00c60e04892804181fa0102032c02102de05b40de816d0d3a) (ReplayFast.packedGroup 4 0x2001c0408019000603ec00287550006141400f8089006222fc438800d055a00240454005800600145b1815d00850026044809b0422276c0044007805600060b680070002037c0c5800b00da012405881b70072031c3638f588017000400d8b9a8003000c000800b14ea008407d8b5e8017005c0008bab0a0a001c074808911f6002c5af818d055a043439082aa8003000422980130376270409e826f11de01bc016400b802a2fb4434800c8007000c03a816d0051000e00580490006007406f80c70046520a005c18d0006002c04481b7005d002e0408011001d00160028135001500263c480088047001424740218a2e002a00ec00502ed006e0a3800a8033205c005401780b2002200ac313001500460528008801f0014655400d86a2002a001c00d000600041508171003a003c092818d0016001406990d7217609bc01b806f13fe510c855906b068606a456981a314f5003e004800b00020a84006801d008e034c007400d8006000415081710136063400e8009001600140698fe504de00dc03781190f1242ac43b8ad3055e4b5c5fd400380020a8400e800b00020d840698003031a3b1a001c009000a002c00082a100220e9c1d7845306c20f44001800d013a173c069818d0c461d1c0d680f30c4a079c86e805b2112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35835 : (runProg 6 (evenMask 217) (s35835,get4 s35835 0) p35835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h63 h64 h76 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R Z7363 u16 16) u94 94),(R u1 Z3 1)⟩,⟨Z1150,(R Z4592 u102 102),Z1150,Z1150⟩,⟨(R u45 Z1898 45),Z5708,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2679 u84 84),Z6474,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z7560 u64 64),(R u1 Z200 1)⟩,⟨Z1371,(R Z5354 u84 84),Z1371,Z1371⟩,⟨Z2092,Z5807,Z2092,Z2092⟩,⟨Z2853,Z6742,Z2853,Z2853⟩⟩,⟨⟨Z512,Z3848,(R (R Z7775 u64 64) u94 94),Z512⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5452 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2276 107),Z6056,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),(R Z6927 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z941,(R Z4400 u87 87),Z941,Z941⟩,⟨Z1742,(R Z5546 u87 87),Z1742,Z1742⟩,⟨Z2522,(R (R Z6292 u16 16) u64 64),Z2522,Z2522⟩,⟨Z3165,(R Z7230 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7383 u16 16),(R u65 Z28 65)⟩,⟨Z1167,(R Z4640 u102 102),Z1167,Z1167⟩,⟨Z1962,(R Z5729 u102 102),Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z6546,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3708,Z7637,(R (R Z272 u14 14) u22 22)⟩,⟨Z1403,(R Z5373 u84 84),Z1403,Z1403⟩,⟨Z2177,(R Z5835 u102 102),Z2177,Z2177⟩,⟨Z2876,(R (R Z6778 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3878,(R (R Z7795 u64 64) u94 94),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u15 Z1584 15),(R Z5470 u22 22),(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u109 Z2324 109),Z6120,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3035 107),(R Z7057 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z994,Z4489,Z994,Z994⟩,⟨(R Z1782 u102 102),(R Z5570 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7304 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,Z7406,(R u65 Z62 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z4701,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2028,Z5756,Z2028,Z2028⟩,⟨Z2778,(R (R Z6597 u64 64) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3765,(R Z7666 u64 64),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1440 90),(R Z5398 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2223 43),Z5956,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2892,Z6822,Z2892,Z2892⟩⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),(R Z4272 u84 84),Z7837,(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨Z1625,(R Z5494 u22 22),Z1625,Z1625⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6184 u74 74),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3087,Z7112,Z3087,Z3087⟩⟩,⟨⟨Z1042,(R Z4522 u102 102),Z1042,Z1042⟩,⟨Z1851,Z5659,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3312 u127 127),(R Z7321 u16 16),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,(R Z7482 u64 64),(R u65 Z118 65)⟩,⟨Z1306,(R (R Z5323 u22 22) u84 84),Z1306,Z1306⟩,⟨Z2057,Z5777,Z2057,Z2057⟩,⟨Z2816,(R Z6670 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3816,(R Z7701 u94 94),(R (R u8 Z375 8) u16 16)⟩,⟨Z1475,(R (R (R Z5423 u22 22) u87 87) u102 102),Z1475,Z1475⟩,⟨(R u107 Z2240 107),Z6005,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,Z6858,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4329 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,(R Z5528 u87 87),Z1668,Z1668⟩,⟨(R u49 Z2505 49),(R Z6248 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3111 45),(R Z7157 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1124,Z4548,Z1124,Z1124⟩,⟨Z1876,(R Z5682 u102 102),Z1876,Z1876⟩,⟨Z2650,Z6440,Z2650,Z2650⟩,⟨Z3331,(R Z7340 u16 16),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R (R Z7367 u16 16) u94 94),(R u1 Z12 1)⟩,⟨Z1154,Z4602,Z1154,Z1154⟩,⟨(R u109 Z1936 109),Z5712,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2687 49),Z6484,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R Z7577 u64 64),(R u65 Z221 65)⟩,⟨Z1387,(R Z5358 u84 84),Z1387,Z1387⟩,⟨(R Z2100 u72 72),Z5814,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2864 u64 64),(R Z6765 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3859,(R (R Z7781 u64 64) u94 94),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5457 u22 22),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z6070,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2992 90),(R Z6958 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z960,(R Z4409 u87 87),Z960,Z960⟩,⟨Z1748,(R (R Z5551 u87 87) u102 102),Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6302,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R (R Z7261 u74 74) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R (R Z7387 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z1206,Z4656,Z1206,Z1206⟩,⟨Z1967,Z5736,Z1967,Z1967⟩,⟨Z2748,Z6560,Z2748,Z2748⟩⟩,⟨⟨Z300,Z3722,Z7650,Z300⟩,⟨Z1410,(R Z5377 u84 84),Z1410,Z1410⟩,⟨(R (R Z2203 u74 74) u110 110),Z5844,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2880,(R Z6784 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z616 76),Z3882,(R Z7802 u64 64),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1588 15) 63),(R Z5477 u22 22),(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6136 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3052,(R Z7062 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z998,Z4496,Z998,Z998⟩,⟨Z1807,(R Z5577 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7309 u16 16),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7425 u94 94),(R u65 Z68 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z4712,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2043,(R Z5763 u102 102),Z2043,Z2043⟩,⟨(R Z2785 u102 102),Z6604,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3773,Z7673,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1446,(R Z5404 u84 84),Z1446,Z1446⟩,⟨(R u107 Z2227 107),Z5970,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z6833,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R Z4294 u84 84),Z7843,(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110)⟩,⟨Z1636,(R Z5500 u22 22),Z1636,Z1636⟩,⟨Z2481,(R Z6204 u74 74),Z2481,Z2481⟩,⟨Z3093,(R Z7117 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z1067 u22 22),Z4531,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1859,(R Z5664 u102 102),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z6416 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3316,(R Z7326 u16 16),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7507,(R u65 Z128 65)⟩,⟨(R u90 Z1348 90),(R (R Z5329 u84 84) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2061,Z5783,Z2061,Z2061⟩,⟨(R Z2836 u87 87),(R Z6686 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3821,(R Z7734 u94 94),(R (R u8 Z379 8) u16 16)⟩,⟨Z1489,(R (R Z5427 u22 22) u87 87),Z1489,Z1489⟩,⟨(R u43 Z2244 43),Z6012,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2970 u26 26),Z6870,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4338 u22 22) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1672 u94 94),(R Z5533 u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z6258 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7169 u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z1131,(R Z4560 u102 102),Z1131,Z1131⟩,⟨Z1880,Z5687,Z1880,Z1880⟩,⟨Z2654,(R Z6448 u64 64),Z2654,Z2654⟩,⟨Z3372,(R Z7345 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7371 u16 16),(R u65 Z20 65)⟩,⟨Z1158,Z4612,Z1158,Z1158⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6492 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R Z7600 u94 94),(R u65 Z232 65)⟩,⟨Z1393,(R Z5363 u84 84),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5824 u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2868,(R Z6769 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z558 107),Z3864,(R Z7785 u94 94),(R u107 Z558 107)⟩,⟨Z1574,(R Z5461 u22 22),Z1574,Z1574⟩,⟨(R u45 Z2310 45),Z6092,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7008 u64 64) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4470,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,(R Z5557 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6314 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3186,(R Z7295 u16 16),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R (R Z7391 u16 16) u64 64),(R u1 Z38 1)⟩,⟨Z1210,Z4676,Z1210,Z1210⟩,⟨Z2015,Z5741,Z2015,Z2015⟩,⟨(R Z2757 u22 22),(R Z6574 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3756,(R Z7654 u94 94),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1420,(R Z5384 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2210 43),Z5855,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2884,Z6794,Z2884,Z2884⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z3886,(R Z7814 u64 64),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u63 (R u15 Z1592 15) 63),(R (R Z5482 u22 22) u102 102),(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨(R u45 Z2334 45),Z6152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3073 u64 64),(R (R Z7067 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1002,Z4508,Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R Z5582 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),Z6376,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3304,(R Z7313 u16 16),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R Z7433 u64 64),(R u1 Z89 1)⟩,⟨(R Z1276 u26 26),(R (R Z5315 u22 22) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,Z5768,Z2048,Z2048⟩,⟨Z2790,Z6616,Z2790,Z2790⟩⟩,⟨⟨(R u8 Z357 8),Z3795,(R Z7677 u64 64),(R u8 Z357 8)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z5409 u84 84),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u107 Z2232 107),Z5980,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z6847 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R Z4305 u84 84),(R Z7850 u64 64),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5506 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2485 u110 110),(R Z6220 u74 74),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3099,(R Z7141 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1078,Z4540,Z1078,Z1078⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨Z2633,Z6424,Z2633,Z2633⟩,⟨Z3321,(R Z7332 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3619,(R Z7533 u94 94),(R u8 Z147 8)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R Z5333 u84 84) u87 87),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u8 Z2065 8),(R Z5790 u102 102),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,(R Z6700 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),Z3829,(R (R Z7740 u64 64) u94 94),(R u1 Z420 1)⟩,⟨Z1504,(R Z5444 u22 22),Z1504,Z1504⟩,⟨(R u43 Z2250 43),(R Z6028 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2976 90),(R Z6877 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4376 u87 87),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1677 u94 94),(R Z5537 u87 87),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2513 113),(R Z6270 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3137 109),(R (R Z7176 u16 16) u74 74),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1140,Z4570,Z1140,Z1140⟩,⟨Z1884,Z5693,Z1884,Z1884⟩,⟨Z2665,(R Z6460 u94 94),Z2665,Z2665⟩,⟨Z3392,(R (R Z7352 u16 16) u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7375 u16 16),(R u65 Z24 65)⟩,⟨Z1162,(R Z4628 u102 102),Z1162,Z1162⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z6524,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z3683,Z7608,Z244⟩,⟨Z1398,(R Z5368 u84 84),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5829 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z6774 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z608 76),Z3874,(R (R Z7790 u64 64) u94 94),(R u76 Z608 76)⟩,⟨(R u63 Z1579 63),(R Z5466 u22 22),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2320 109),(R Z6108 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7035 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z990,(R Z4484 u102 102),Z990,Z990⟩,⟨(R Z1778 u102 102),(R (R Z5564 u87 87) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),Z6332,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7300 u16 16),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R Z7396 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R u8 Z1220 8),Z4694,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2021 u47 47),Z5747,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2769,(R Z6586 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R Z7658 u94 94),(R u15 Z315 15)⟩,⟨(R Z1435 u26 26),(R (R Z5392 u84 84) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2216 43),Z5863,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2888,(R Z6805 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4265 u84 84),(R Z7832 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R Z5486 u22 22) u102 102),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6166 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3079,(R Z7098 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z1006,Z4516,Z1006,Z1006⟩,⟨Z1837,(R Z5655 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6396,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3308,(R Z7317 u16 16),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7455 u94 94),(R u1 Z104 1)⟩,⟨(R u90 Z1283 90),(R (R (R Z5319 u22 22) u84 84) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2053 8),Z5772,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u63 Z2802 63),(R Z6628 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u8 Z365 8),Z3810,Z7682,(R u8 Z365 8)⟩,⟨Z1468,(R Z5415 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2236 107),Z5992,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R Z6852 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z819 78),(R Z4322 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1658,(R (R Z5524 u87 87) u102 102),Z1658,Z1658⟩,⟨(R u49 Z2494 49),(R Z6240 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3103,Z7146,Z3103,Z3103⟩⟩,⟨⟨(R Z1091 u87 87),Z4544,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,Z5676,Z1870,Z1870⟩,⟨Z2646,Z6432,Z2646,Z2646⟩,⟨Z3325,(R Z7336 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3635,(R (R Z7538 u64 64) u94 94),(R u76 Z182 76)⟩,⟨Z1362,(R (R Z5337 u84 84) u87 87),Z1362,Z1362⟩,⟨(R u8 Z2069 8),Z5797,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2846,Z6725,Z2846,Z2846⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3842,Z7754,(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1515 u94 94),(R Z5448 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6044,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2983,(R Z6918 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u90 Z926 90),(R Z4384 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5542 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6280 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3151 109),(R (R Z7183 u16 16) u74 74),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z1145 u94 94),Z4580,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1888,Z5699,Z1888,Z1888⟩,⟨Z2675,Z6468,Z2675,Z2675⟩,⟨Z3399,(R Z7357 u16 16),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R (R Z7364 u16 16) u94 94),(R u1 Z4 1)⟩,⟨Z1151,Z4596,Z1151,Z1151⟩,⟨(R u45 Z1899 45),(R Z5709 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2680 u84 84),Z6476,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R Z7565 u64 64),(R u1 Z206 1)⟩,⟨Z1383,(R (R Z5355 u84 84) u102 102),Z1383,Z1383⟩,⟨(R (R Z2097 u72 72) u102 102),Z5808,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2856,(R Z6747 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z3849,(R Z7776 u94 94),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5454 u22 22),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6060,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u90 Z2988 90),(R Z6930 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z957,(R Z4402 u87 87),Z957,Z957⟩,⟨Z1743,(R Z5547 u87 87),Z1743,Z1743⟩,⟨(R u49 Z2523 49),Z6296,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3176,(R Z7232 u74 74),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7384 u16 16),(R u65 Z29 65)⟩,⟨Z1168,(R Z4642 u102 102),Z1168,Z1168⟩,⟨Z1964,(R Z5730 u102 102),Z1964,Z1964⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z281 78),Z3712,(R Z7643 u94 94),(R u78 Z281 78)⟩,⟨Z1407,(R (R Z5374 u84 84) u102 102),Z1407,Z1407⟩,⟨Z2178,Z5839,Z2178,Z2178⟩,⟨Z2877,Z6779,Z2877,Z2877⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z3879,(R (R Z7796 u64 64) u94 94),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u63 Z1585 63),(R Z5471 u22 22),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2325 109),Z6124,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3041 107),(R Z7058 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z995,Z4491,Z995,Z995⟩,⟨Z1784,(R Z5572 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6352,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7306 u16 16) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R Z7410 u64 64),(R u65 Z64 65)⟩,⟨(R (R Z1249 u84 84) u87 87),Z4702,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2029,Z5757,Z2029,Z2029⟩,⟨(R Z2781 u102 102),(R (R Z6598 u64 64) u94 94),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3767,Z7667,(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5399 u84 84),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2224 43),Z5960,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,Z6823,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),(R Z4274 u84 84),(R Z7839 u64 64),(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110)⟩,⟨Z1626,(R Z5495 u22 22),Z1626,Z1626⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6186 u74 74),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3089,Z7114,Z3089,Z3089⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4524 u102 102),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1853,Z5660,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6410,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3313 u127 127),(R Z7322 u16 16),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R Z7492 u94 94),(R u65 Z125 65)⟩,⟨(R u90 Z1335 90),(R (R Z5324 u22 22) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2058 8),Z5779,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,(R Z6672 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z376 8),Z3817,(R (R Z7704 u64 64) u94 94),(R u8 Z376 8)⟩,⟨Z1477,(R (R Z5424 u22 22) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R Z6862 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4330 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,(R Z5529 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2506 113),(R Z6252 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3113 45),Z7160,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1125,Z4556,Z1125,Z1125⟩,⟨Z1877,(R Z5683 u102 102),Z1877,Z1877⟩,⟨Z2651,Z6442,Z2651,Z2651⟩,⟨Z3333,(R Z7341 u16 16),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3463,(R (R Z7368 u16 16) u94 94),(R u1 Z14 1)⟩,⟨Z1155,Z4603,Z1155,Z1155⟩,⟨(R Z1939 u102 102),Z5713,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2688 49),Z6486,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,Z7584,(R u65 Z225 65)⟩,⟨Z1388,(R Z5359 u84 84),Z1388,Z1388⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5818 u102 102),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2865 u64 64),(R Z6766 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3860,(R Z7782 u94 94),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5458 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z6072,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,Z6976,Z2993,Z2993⟩⟩,⟨⟨Z962,(R Z4412 u87 87),Z962,Z962⟩,⟨Z1749,(R Z5552 u87 87),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6304,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7264 u64 64) u74 74) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7388 u16 16),Z35⟩,⟨(R u8 Z1207 8),Z4660,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨Z2751,(R Z6566 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3733,(R Z7651 u64 64),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1411,(R Z5378 u84 84),Z1411,Z1411⟩,⟨(R (R Z2204 u74 74) u110 110),Z5845,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2881,Z6787,Z2881,Z2881⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z3883,Z7803,(R u76 (R Z617 u74 74) 76)⟩,⟨(R u15 Z1589 15),(R Z5478 u22 22),(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,(R Z7064 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z999,Z4498,Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5578 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z6366 u94 94),Z2574,Z2574⟩,⟨Z3301,(R Z7310 u16 16),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7426,(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4716,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2044,(R Z5764 u102 102),Z2044,Z2044⟩,⟨(R Z2786 u102 102),Z6606,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3774,Z7674,(R (R Z352 u79 79) u87 87)⟩,⟨(R u76 Z1449 76),(R Z5405 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u107 Z2228 107),Z5972,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2908 49),(R Z6839 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z4295 u84 84),(R Z7845 u64 64),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R Z1647 u64 64),(R Z5501 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2482 u110 110),(R Z6208 u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3095,Z7129,Z3095,Z3095⟩⟩,⟨⟨Z1068,Z4532,Z1068,Z1068⟩,⟨Z1860,Z5666,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3317,(R Z7327 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z7511 u64 64),(R u65 Z130 65)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R Z5330 u84 84) u87 87),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u8 Z2062 8),Z5784,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6688 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z406,Z3823,(R Z7735 u94 94),Z406⟩,⟨Z1490,(R (R Z5428 u22 22) u87 87),Z1490,Z1490⟩,⟨(R u43 Z2245 43),Z6016,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2971 u26 26),Z6871,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4340 u22 22) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1673 u94 94),(R (R Z5534 u87 87) u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6260 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7170,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1133,Z4564,Z1133,Z1133⟩,⟨Z1881,Z5688,Z1881,Z1881⟩,⟨Z2659,Z6452,Z2659,Z2659⟩,⟨Z3375,(R Z7347 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7372 u16 16),(R u65 Z21 65)⟩,⟨Z1159,Z4616,Z1159,Z1159⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z6496,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R Z7601 u94 94),(R u65 Z233 65)⟩,⟨Z1394,(R (R Z5365 u84 84) u102 102),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5825 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R (R Z6770 u16 16) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z596 76),Z3866,(R (R Z7786 u64 64) u94 94),(R u76 Z596 76)⟩,⟨(R u15 Z1575 15),(R Z5462 u22 22),(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u45 Z2311 45),Z6096,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3007 43),(R Z7015 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4476,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(R (R Z5560 u87 87) u102 102),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6316 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3189,(R Z7297 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R Z7392 u16 16),(R u1 Z39 1)⟩,⟨(R u8 Z1211 8),Z4680,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2017 u47 47),Z5743,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2759 u22 22),(R Z6578 u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3758,(R Z7655 u94 94),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1422,(R Z5385 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2212 43),Z5857,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,(R Z6797 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z3927,Z7818,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1599,(R (R Z5483 u22 22) u102 102),Z1599,Z1599⟩,⟨(R u45 Z2335 45),Z6156,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3075 u64 64),(R Z7081 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1003,Z4513,Z1003,Z1003⟩,⟨(R u107 Z1828 107),(R Z5584 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z6380,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3305,(R Z7314 u16 16),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,(R Z7444 u94 94),(R u1 Z91 1)⟩,⟨(R Z1278 u26 26),(R (R Z5316 u22 22) u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z5769,Z2049,Z2049⟩,⟨Z2793,Z6620,Z2793,Z2793⟩⟩,⟨⟨(R u8 Z359 8),Z3797,Z7678,(R u8 Z359 8)⟩,⟨(R u76 Z1458 76),(R Z5410 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u107 Z2233 107),Z5982,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z6849 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u15 Z750 15) u47 47),(R Z4306 u84 84),(R Z7851 u64 64),(R (R u15 Z750 15) u47 47)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5521 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3100,(R Z7142 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z1088,Z4541,Z1088,Z1088⟩,⟨Z1866,Z5670,Z1866,Z1866⟩,⟨Z2637,Z6426,Z2637,Z2637⟩,⟨Z3322,(R Z7333 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3620,(R Z7534 u94 94),(R u8 Z160 8)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R Z5334 u84 84) u87 87),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2066,(R Z5791 u102 102),Z2066,Z2066⟩,⟨Z2841,(R Z6708 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7742,(R u65 Z446 65)⟩,⟨Z1509,(R Z5445 u22 22),Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z6032,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R Z6880 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4379 u87 87),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5538 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6272 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3139 109),(R (R (R Z7179 u16 16) u74 74) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z1142 u94 94),Z4572,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1885,Z5694,Z1885,Z1885⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3393,(R (R Z7353 u16 16) u94 94),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7376 u16 16) u64 64),(R u65 Z25 65)⟩,⟨Z1163,(R Z4630 u102 102),Z1163,Z1163⟩,⟨Z1959,(R Z5725 u102 102),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z6532 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3684,(R Z7611 u64 64),Z247⟩,⟨Z1399,(R Z5369 u84 84),Z1399,Z1399⟩,⟨Z2155,(R Z5830 u102 102),Z2155,Z2155⟩,⟨Z2873,(R Z6775 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z609 76),Z3875,(R Z7791 u94 94),(R u76 Z609 76)⟩,⟨(R u15 Z1580 15),(R Z5467 u22 22),(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u109 Z2321 109),Z6112,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7053 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z991,Z4485,Z991,Z991⟩,⟨(R Z1779 u102 102),(R Z5567 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),Z6340,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7301 u16 16),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R (R Z7397 u16 16) u64 64),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),Z4696,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2022 u47 47),Z5750,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2771,(R Z6588 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u15 Z317 15),Z3762,(R (R Z7659 u64 64) u94 94),(R u15 Z317 15)⟩,⟨(R (R Z1436 u12 12) u26 26),(R (R Z5393 u84 84) u102 102),(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨(R u43 Z2217 43),Z5864,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,Z6812,Z2889,Z2889⟩⟩,⟨⟨(R u109 Z663 109),(R Z4267 u84 84),Z7833,(R u109 Z663 109)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5490 u22 22),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨Z2435,(R Z6168 u64 64),Z2435,Z2435⟩,⟨Z3080,Z7108,Z3080,Z3080⟩⟩,⟨⟨Z1007,Z4517,Z1007,Z1007⟩,⟨Z1840,Z5656,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z6400 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3309,(R Z7318 u16 16),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R Z7456 u94 94),(R u65 Z115 65)⟩,⟨(R u90 Z1284 90),(R (R Z5320 u22 22) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,Z5774,Z2054,Z2054⟩,⟨(R u63 Z2805 63),Z6656,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u8 Z366 8),Z3811,(R Z7684 u64 64),(R u8 Z366 8)⟩,⟨Z1471,(R (R Z5419 u22 22) u87 87),Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R Z5994 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R (R Z6855 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z822 76),(R Z4324 u22 22),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1659,(R Z5525 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2495 49),(R Z6242 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3104,Z7149,Z3104,Z3104⟩⟩,⟨⟨Z1093,Z4545,Z1093,Z1093⟩,⟨Z1873,Z5677,Z1873,Z1873⟩,⟨Z2647,Z6434,Z2647,Z2647⟩,⟨Z3326,(R Z7337 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3637,Z7540,(R (R Z190 u72 72) u84 84)⟩,⟨Z1365,(R (R Z5338 u84 84) u87 87),Z1365,Z1365⟩,⟨Z2080,Z5802,Z2080,Z2080⟩,⟨Z2847,(R Z6730 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3843,(R Z7762 u64 64),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1516 u94 94),(R Z5449 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),Z6048,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,(R Z6920 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u90 Z927 90),(R Z4388 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5543 u87 87) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6284 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3153 u127 127),(R (R (R Z7187 u16 16) u64 64) u74 74),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z1146 u94 94),Z4582,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1889,Z5700,Z1889,Z1889⟩,⟨(R Z2676 u84 84),Z6469,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3412,(R Z7358 u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R (R Z7365 u16 16) u94 94),(R u1 Z8 1)⟩,⟨Z1152,Z4600,Z1152,Z1152⟩,⟨(R u109 Z1930 109),Z5710,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6477,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z211 1),Z3652,(R Z7569 u94 94),(R u1 Z211 1)⟩,⟨Z1384,(R Z5356 u84 84),Z1384,Z1384⟩,⟨(R (R Z2098 u72 72) u102 102),Z5809,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2859,(R Z6758 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z3854,(R Z7777 u94 94),(R u43 (R u15 Z530 15) 43)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5455 u22 22),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6064,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u90 Z2990 90),(R (R Z6931 u16 16) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z958,(R Z4404 u87 87),Z958,Z958⟩,⟨Z1744,(R Z5548 u87 87),Z1744,Z1744⟩,⟨(R u49 Z2524 49),Z6298,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3177,(R (R Z7237 u64 64) u74 74),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7385 u16 16),(R u65 Z30 65)⟩,⟨Z1173,(R Z4644 u102 102),Z1173,Z1173⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z290 78),Z3716,Z7646,(R u78 Z290 78)⟩,⟨Z1408,(R Z5375 u84 84),Z1408,Z1408⟩,⟨Z2195,Z5841,Z2195,Z2195⟩,⟨Z2878,Z6781,Z2878,Z2878⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z3880,Z7797,(R u76 (R Z614 u74 74) 76)⟩,⟨(R u15 Z1586 15),(R (R Z5473 u22 22) u102 102),(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u109 Z2326 109),Z6128,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),(R (R Z7059 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z996,Z4493,Z996,Z996⟩,⟨(R u43 Z1789 43),(R Z5573 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6356,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7307 u16 16),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R Z7414 u94 94),(R u65 Z65 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z4703,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2032,(R Z5761 u102 102),Z2032,Z2032⟩,⟨(R Z2783 u102 102),(R (R Z6600 u64 64) u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3769,Z7668,(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1443 90),(R Z5401 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5964 u74 74),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u49 Z2895 49),Z6824,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4276 u84 84),(R Z7841 u64 64),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1627,(R Z5496 u22 22),Z1627,Z1627⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6188 u74 74),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3091,Z7115,Z3091,Z3091⟩⟩,⟨⟨(R Z1064 u22 22),Z4528,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1856,Z5661,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3314 u127 127),(R (R Z7323 u16 16) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R Z7503 u94 94),(R u65 Z126 65)⟩,⟨(R u90 Z1337 90),(R (R Z5325 u22 22) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2059 8),Z5780,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2834 u127 127),Z6676,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3818,Z7708,(R (R u8 Z377 8) u16 16)⟩,⟨Z1480,(R (R Z5425 u22 22) u87 87),Z1480,Z1480⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z2960,Z6863,Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4331 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,(R Z5530 u87 87),Z1670,Z1670⟩,⟨(R u113 Z2507 113),(R Z6254 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3115 45),(R Z7166 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1127,(R Z4557 u102 102),Z1127,Z1127⟩,⟨Z1878,(R Z5684 u102 102),Z1878,Z1878⟩,⟨Z2652,Z6444,Z2652,Z2652⟩,⟨Z3341,(R (R Z7342 u16 16) u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z18 1)⟩,⟨Z1156,Z4604,Z1156,Z1156⟩,⟨Z1944,Z5714,Z1944,Z1944⟩,⟨(R u49 Z2694 49),Z6488,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R Z7587 u64 64),(R u65 Z226 65)⟩,⟨Z1391,(R Z5360 u84 84),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5819 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z6767 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3861,(R Z7783 u94 94),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1572,(R Z5459 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z982,(R Z4414 u87 87),Z982,Z982⟩,⟨Z1751,(R Z5554 u87 87),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6308,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3184 u64 64),(R (R Z7286 u64 64) u74 74),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R Z7389 u16 16),(R u1 Z36 1)⟩,⟨Z1208,Z4664,Z1208,Z1208⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨Z2755,(R Z6568 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3735,(R Z7652 u94 94),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1413,(R Z5379 u84 84),Z1413,Z1413⟩,⟨(R Z2205 u74 74),Z5853,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2882,Z6788,Z2882,Z2882⟩⟩,⟨⟨Z618,Z3884,(R Z7807 u64 64),Z618⟩,⟨(R u63 Z1590 63),(R Z5479 u22 22),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u45 Z2331 45),Z6144,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,(R Z7065 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z1000,Z4500,Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R Z5579 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z6368 u94 94),Z2575,Z2575⟩,⟨Z3302,(R (R Z7311 u16 16) u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3578,Z7428,(R Z87 u74 74)⟩,⟨Z1254,Z4724,Z1254,Z1254⟩,⟨Z2046,(R Z5765 u102 102),Z2046,Z2046⟩,⟨Z2787,Z6608,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),Z3793,Z7675,(R u8 Z354 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5406 u84 84),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u107 Z2229 107),Z5976,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2911 49),Z6842,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R Z4296 u84 84),(R Z7847 u64 64),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5503 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2483 u110 110),(R Z6212 u74 74),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3096,(R Z7136 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z1076,Z4534,Z1076,Z1076⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨Z2626,Z6420,Z2626,Z2626⟩,⟨Z3318,(R Z7328 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3616,(R Z7522 u94 94),Z139⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5331 u84 84) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2063,Z5786,Z2063,Z2063⟩,⟨(R (R Z2838 u87 87) u127 127),Z6692,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R Z7736 u94 94),(R u1 Z408 1)⟩,⟨Z1492,(R (R Z5429 u22 22) u87 87),Z1492,Z1492⟩,⟨(R u43 Z2247 43),Z6020,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2972 u26 26),Z6872,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4350 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1674 u94 94),(R Z5535 u87 87),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2511 113),(R Z6264 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3124 45),(R Z7171 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z1134,Z4566,Z1134,Z1134⟩,⟨Z1882,Z5689,Z1882,Z1882⟩,⟨Z2660,Z6456,Z2660,Z2660⟩,⟨Z3378,(R Z7348 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7373 u16 16),(R u65 Z22 65)⟩,⟨Z1160,(R Z4624 u102 102),Z1160,Z1160⟩,⟨Z1953,Z5721,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z6504,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R Z7602 u94 94),(R u65 Z237 65)⟩,⟨Z1395,(R Z5366 u84 84),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5826 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,(R Z6771 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z597 76),Z3868,(R Z7787 u94 94),(R u76 Z597 76)⟩,⟨(R u63 Z1576 63),(R Z5464 u22 22),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6098 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u43 Z3009 43),(R Z7030 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z986 u84 84),Z4477,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,(R (R Z5561 u87 87) u102 102),Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6320,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3195,(R (R Z7298 u16 16) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R (R Z7394 u16 16) u64 64),(R u1 Z40 1)⟩,⟨(R u8 Z1218 8),Z4684,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2018 u47 47),Z5744,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2762,(R Z6580 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z310 8),Z3759,(R Z7656 u94 94),(R u8 Z310 8)⟩,⟨Z1431,(R (R Z5390 u84 84) u102 102),Z1431,Z1431⟩,⟨(R u43 Z2213 43),Z5858,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2886,Z6800,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4254 u22 22) u84 84),(R Z7822 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5484 u22 22) u102 102),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 Z2337 45),Z6160,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3077 u64 64),(R Z7086 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1004,Z4514,Z1004,Z1004⟩,⟨(R u107 Z1830 107),Z5653,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3306,(R Z7315 u16 16),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,Z7448,(R u1 Z100 1)⟩,⟨(R Z1279 u26 26),(R (R Z5317 u22 22) u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2051,Z5770,Z2051,Z2051⟩,⟨(R u63 Z2795 63),Z6624,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u8 Z360 8),Z3799,Z7679,(R u8 Z360 8)⟩,⟨Z1466,(R Z5412 u84 84),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z5984,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z6850 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R Z4307 u84 84),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1656,(R Z5522 u87 87),Z1656,Z1656⟩,⟨(R u49 Z2491 49),(R Z6236 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3101,(R (R Z7144 u64 64) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z1089 u87 87),Z4542,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,Z5674,Z1867,Z1867⟩,⟨Z2639,Z6428,Z2639,Z2639⟩,⟨Z3323,(R (R Z7334 u16 16) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3632,(R Z7535 u94 94),(R Z165 u12 12)⟩,⟨Z1360,(R (R Z5335 u84 84) u87 87),Z1360,Z1360⟩,⟨(R u8 Z2067 8),(R Z5792 u102 102),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2843,(R Z6712 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z455 u74 74),Z3831,(R Z7747 u64 64),(R Z455 u74 74)⟩,⟨(R Z1513 u94 94),(R (R Z5446 u22 22) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6036 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),(R Z6885 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4380 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5539 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6274 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3141 109),(R (R Z7180 u16 16) u74 74),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z1143 u94 94),Z4574,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,Z5696,Z1886,Z1886⟩,⟨Z2668,Z6464,Z2668,Z2668⟩,⟨Z3395,(R Z7354 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7377 u16 16),(R u65 Z26 65)⟩,⟨Z1164,(R Z4632 u102 102),Z1164,Z1164⟩,⟨Z1960,(R Z5726 u102 102),Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z6536 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3688,Z7612,(R u8 Z251 8)⟩,⟨Z1400,(R Z5370 u84 84),Z1400,Z1400⟩,⟨Z2175,(R Z5832 u102 102),Z2175,Z2175⟩,⟨Z2874,(R Z6776 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z610 76),Z3876,(R Z7792 u94 94),(R u76 Z610 76)⟩,⟨(R u63 Z1581 63),(R Z5468 u22 22),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2322 109),Z6116,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),(R Z7055 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z992,Z4486,Z992,Z992⟩,⟨(R Z1780 u102 102),(R Z5568 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),(R Z6346 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7302 u16 16),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z7399,(R u1 Z44 1)⟩,⟨(R Z1223 u22 22),Z4698,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2025,(R Z5753 u102 102),Z2025,Z2025⟩,⟨Z2773,(R Z6592 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u15 Z318 15),Z3763,Z7660,(R u15 Z318 15)⟩,⟨(R (R Z1437 u12 12) u26 26),(R (R Z5394 u84 84) u102 102),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2218 43),Z5866,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2890,Z6819,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z664 109),(R Z4268 u84 84),Z7834,(R u109 Z664 109)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5491 u22 22),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6180 u74 74),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3082,(R Z7109 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z1008,Z4519,Z1008,Z1008⟩,⟨Z1849,Z5657,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6402,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3310,(R (R Z7319 u16 16) u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R Z7457 u94 94),(R u65 Z116 65)⟩,⟨(R u90 Z1286 90),(R (R Z5321 u22 22) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2055,Z5775,Z2055,Z2055⟩,⟨(R u63 Z2807 63),Z6660,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u8 Z369 8),Z3813,(R Z7686 u64 64),(R u8 Z369 8)⟩,⟨Z1473,(R (R Z5420 u22 22) u87 87),Z1473,Z1473⟩,⟨(R u107 Z2238 107),(R Z5996 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,Z6856,Z2947,Z2947⟩⟩,⟨⟨Z830,(R Z4325 u22 22),Z830,Z830⟩,⟨Z1660,(R Z5526 u87 87),Z1660,Z1660⟩,⟨(R u49 Z2496 49),(R Z6244 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,(R Z7151 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z1094 u87 87),Z4546,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1874,Z5678,Z1874,Z1874⟩,⟨Z2648,Z6436,Z2648,Z2648⟩,⟨Z3327,(R Z7338 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z194,Z3639,(R Z7545 u64 64),Z194⟩,⟨Z1368,(R Z5352 u84 84),Z1368,Z1368⟩,⟨Z2081,Z5804,Z2081,Z2081⟩,⟨Z2850,(R Z6732 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3845,(R Z7765 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1517 u94 94),(R Z5450 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2274 107),Z6050,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),(R Z6924 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4392 u87 87) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6288 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3158,(R (R Z7206 u74 74) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z1147 u94 94),Z4584,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1890,Z5702,Z1890,Z1890⟩,⟨(R Z2677 u84 84),Z6470,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3413,(R (R Z7361 u16 16) u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R Z7366 u16 16) u94 94),(R u1 Z9 1)⟩,⟨Z1153,Z4601,Z1153,Z1153⟩,⟨(R u109 Z1931 109),Z5711,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6480,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3653,Z7572,(R u1 Z213 1)⟩,⟨Z1385,(R Z5357 u84 84),Z1385,Z1385⟩,⟨(R (R Z2099 u72 72) u102 102),Z5812,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2863,(R Z6764 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z3858,(R Z7778 u94 94),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R Z5456 u22 22) u102 102),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u45 Z2299 45),(R Z6068 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2991 90),(R Z6945 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z959,(R Z4408 u87 87),Z959,Z959⟩,⟨Z1746,(R Z5549 u87 87),Z1746,Z1746⟩,⟨(R u49 Z2525 49),Z6300,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),(R (R Z7259 u74 74) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7386 u16 16),(R u65 Z32 65)⟩,⟨Z1201,Z4652,Z1201,Z1201⟩,⟨Z1966,Z5733,Z1966,Z1966⟩,⟨Z2745,Z6556,Z2745,Z2745⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3719,Z7647,(R (R Z296 u72 72) u102 102)⟩,⟨Z1409,(R Z5376 u84 84),Z1409,Z1409⟩,⟨(R Z2202 u110 110),Z5843,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2879,Z6783,Z2879,Z2879⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z3881,Z7798,(R u76 (R Z615 u74 74) 76)⟩,⟨(R u63 Z1587 63),(R Z5475 u22 22),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2327 109),Z6132,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3047 u127 127),(R Z7060 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z997,Z4495,Z997,Z997⟩,⟨(R u43 Z1792 43),(R Z5575 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z6360,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7308 u16 16),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3561,Z7424,(R u65 Z67 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4704,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2038,(R Z5762 u102 102),Z2038,Z2038⟩,⟨(R Z2784 u102 102),Z6602,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3771,(R Z7672 u64 64),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u76 Z1445 76),(R Z5403 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2226 107),(R Z5968 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2898 49),(R Z6828 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R Z4293 u84 84),(R Z7842 u64 64),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110)⟩,⟨Z1630,(R Z5497 u22 22),Z1630,Z1630⟩,⟨Z2480,(R (R Z6198 u74 74) u94 94),Z2480,Z2480⟩,⟨Z3092,Z7116,Z3092,Z3092⟩⟩,⟨⟨(R Z1065 u22 22),Z4529,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1858,Z5663,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z6414 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3315 u127 127),(R Z7324 u16 16),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7506,(R u65 Z127 65)⟩,⟨(R u90 Z1342 90),(R (R Z5328 u84 84) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2060,Z5781,Z2060,Z2060⟩,⟨(R (R Z2835 u87 87) u127 127),Z6680,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3820,(R Z7711 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1481,(R (R Z5426 u22 22) u87 87),Z1481,Z1481⟩,⟨(R u43 Z2243 43),Z6010,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2968 u26 26),Z6869,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4332 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1671,(R Z5532 u87 87),Z1671,Z1671⟩,⟨(R u113 Z2508 113),(R Z6256 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7167,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1128,(R Z4558 u102 102),Z1128,Z1128⟩,⟨Z1879,(R Z5685 u102 102),Z1879,Z1879⟩,⟨Z2653,(R Z6446 u64 64),Z2653,Z2653⟩,⟨Z3357,(R (R Z7344 u16 16) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7370 u16 16),(R u65 Z19 65)⟩,⟨Z1157,Z4608,Z1157,Z1157⟩,⟨Z1946,(R Z5717 u102 102),Z1946,Z1946⟩,⟨(R u49 Z2700 49),(R Z6490 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R Z7599 u94 94),(R u65 Z227 65)⟩,⟨Z1392,(R Z5361 u84 84),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5823 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z6768 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),Z3863,(R Z7784 u94 94),(R u107 Z554 107)⟩,⟨Z1573,(R Z5460 u22 22),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z6084,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3002 43),(R Z7005 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4416 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,(R Z5556 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6312,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3185,(R Z7293 u16 16),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,(R Z7390 u16 16),(R u1 Z37 1)⟩,⟨(R u8 Z1209 8),Z4668,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2006,Z5740,Z2006,Z2006⟩,⟨(R Z2756 u22 22),(R Z6572 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z306 8),Z3739,(R Z7653 u94 94),(R u8 Z306 8)⟩,⟨Z1418,(R Z5380 u84 84),Z1418,Z1418⟩,⟨(R (R Z2206 u74 74) u110 110),Z5854,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2883,(R Z6792 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z3885,(R Z7811 u64 64),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u63 (R u15 Z1591 15) 63),(R (R Z5481 u22 22) u102 102),(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R u45 Z2332 45),Z6148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3068,(R Z7066 u16 16),Z3068,Z3068⟩⟩,⟨⟨Z1001,Z4506,Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R Z5581 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6372,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3303,(R Z7312 u16 16),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7429,Z88⟩,⟨(R Z1275 u26 26),(R (R (R Z5313 u22 22) u84 84) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,(R Z5766 u102 102),Z2047,Z2047⟩,⟨(R u63 Z2789 63),Z6612,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u8 Z356 8),Z3794,Z7676,(R u8 Z356 8)⟩,⟨(R u90 Z1452 90),(R Z5408 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),Z5978,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R Z4304 u84 84),(R Z7848 u64 64),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5504 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2484 u110 110),(R Z6216 u74 74),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3098,(R Z7139 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z1077,Z4536,Z1077,Z1077⟩,⟨Z1863,Z5668,Z1863,Z1863⟩,⟨Z2628,Z6422,Z2628,Z2628⟩,⟨Z3320,(R (R Z7331 u16 16) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R Z7532 u94 94),Z141⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R (R Z5332 u84 84) u87 87) u102 102),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u8 Z2064 8),(R Z5789 u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6698 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R Z7737 u94 94),(R u1 Z414 1)⟩,⟨Z1503,(R Z5443 u22 22),Z1503,Z1503⟩,⟨(R u43 Z2248 43),(R Z6026 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,(R Z6873 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z883,(R Z4352 u22 22),Z883,Z883⟩,⟨(R Z1675 u94 94),(R Z5536 u87 87),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2512 113),(R Z6269 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3125 45),(R (R Z7174 u16 16) u74 74),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1137,Z4568,Z1137,Z1137⟩,⟨Z1883,Z5691,Z1883,Z1883⟩,⟨Z2662,(R Z6458 u94 94),Z2662,Z2662⟩,⟨Z3380,(R Z7349 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7374 u16 16),(R u65 Z23 65)⟩,⟨Z1161,(R Z4626 u102 102),Z1161,Z1161⟩,⟨Z1955,Z5722,Z1955,Z1955⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R (R Z7604 u64 64) u94 94),(R u65 Z239 65)⟩,⟨Z1397,(R Z5367 u84 84),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5828 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z6773 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z599 76),Z3873,(R Z7788 u94 94),(R u76 Z599 76)⟩,⟨(R u15 Z1578 15),(R (R Z5465 u22 22) u102 102),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u109 Z2319 109),(R Z6100 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7033 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z988 u87 87),Z4479,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R (R Z5563 u87 87) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z6330,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3205 u110 110),(R Z7299 u16 16),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7395 u16 16),(R u1 Z41 1)⟩,⟨Z1219,Z4688,Z1219,Z1219⟩,⟨(R Z2020 u47 47),Z5745,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2764,(R Z6584 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R Z7657 u94 94),(R u15 Z314 15)⟩,⟨(R (R Z1434 u12 12) u26 26),(R (R Z5391 u84 84) u102 102),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2214 43),Z5860,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2887,Z6801,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4258 u84 84) u87 87),(R Z7826 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5485 u22 22) u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6164,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3078 u64 64),Z7087,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1005,Z4515,Z1005,Z1005⟩,⟨Z1833,Z5654,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6392,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3307,(R Z7316 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z7452 u64 64),(R u1 Z101 1)⟩,⟨(R u90 Z1281 90),(R (R Z5318 u22 22) u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2052,Z5771,Z2052,Z2052⟩,⟨(R u63 Z2796 63),(R Z6626 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z363 8),Z3800,(R Z7681 u64 64),(R u8 Z363 8)⟩,⟨Z1467,(R Z5413 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2235 107),Z5988,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R Z6851 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R (R Z4313 u22 22) u87 87),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1657,(R Z5523 u87 87),Z1657,Z1657⟩,⟨(R u49 Z2492 49),(R Z6238 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3102,Z7145,Z3102,Z3102⟩⟩,⟨⟨(R Z1090 u87 87),Z4543,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1869,Z5675,Z1869,Z1869⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3324,(R Z7335 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3633,(R Z7537 u94 94),(R u76 Z176 76)⟩,⟨Z1361,(R (R Z5336 u84 84) u87 87),Z1361,Z1361⟩,⟨(R u8 Z2068 8),(R Z5793 u102 102),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2844,(R Z6715 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3832,Z7748,(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R Z1514 u94 94),(R Z5447 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),(R Z6040 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2982 90),(R Z6900 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4382 u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5540 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6276 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3150 109),(R (R Z7182 u16 16) u74 74),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1144,Z4576,Z1144,Z1144⟩,⟨Z1887,Z5698,Z1887,Z1887⟩,⟨Z2671,Z6466,Z2671,Z2671⟩,⟨Z3397,(R Z7356 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7382 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z1166,(R Z4636 u102 102),Z1166,Z1166⟩,⟨Z1961,(R Z5727 u102 102),Z1961,Z1961⟩,⟨(R u113 Z2725 113),Z6540,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3707,(R Z7617 u64 64),(R u8 Z260 8)⟩,⟨Z1401,(R Z5371 u84 84),Z1401,Z1401⟩,⟨Z2176,(R Z5833 u102 102),Z2176,Z2176⟩,⟨Z2875,(R Z6777 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z611 76),Z3877,(R (R Z7793 u64 64) u94 94),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1582 15) 63),(R Z5469 u22 22),(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),(R Z7056 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z993,Z4488,Z993,Z993⟩,⟨Z1781,(R Z5569 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6348 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7303 u16 16),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R Z7402 u94 94),(R u1 Z45 1)⟩,⟨Z1242,Z4700,Z1242,Z1242⟩,⟨Z2026,Z5755,Z2026,Z2026⟩,⟨Z2775,(R Z6594 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),Z3764,Z7663,(R u15 Z320 15)⟩,⟨(R (R Z1439 u12 12) u26 26),(R (R Z5395 u84 84) u102 102),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨(R u43 Z2222 43),Z5869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2891,(R Z6820 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z699 78),(R Z4270 u84 84),(R Z7836 u64 64),(R u78 Z699 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5492 u22 22),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6182 u74 74),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3083,Z7111,Z3083,Z3083⟩⟩,⟨⟨Z1009,Z4520,Z1009,Z1009⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6404,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3311 u127 127),(R Z7320 u16 16),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R (R Z7460 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u90 Z1287 90),(R (R Z5322 u22 22) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2056 8),Z5776,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2810,Z6664,Z2810,Z2810⟩⟩,⟨⟨(R u8 Z372 8),Z3814,(R Z7687 u64 64),(R u8 Z372 8)⟩,⟨Z1474,(R (R Z5421 u22 22) u87 87),Z1474,Z1474⟩,⟨(R u107 Z2239 107),Z6000,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,Z6857,Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4328 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1661,(R Z5527 u87 87),Z1661,Z1661⟩,⟨(R u49 Z2499 49),(R Z6246 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7152,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1122,Z4547,Z1122,Z1122⟩,⟨Z1875,(R Z5681 u102 102),Z1875,Z1875⟩,⟨Z2649,Z6438,Z2649,Z2649⟩,⟨Z3328,(R Z7339 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,Z7552,(R u1 Z195 1)⟩,⟨Z1369,(R Z5353 u84 84),Z1369,Z1369⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨Z2852,(R Z6739 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3847,(R Z7772 u94 94),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1523,(R Z5451 u22 22),Z1523,Z1523⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6052,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2986,(R Z6926 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z936,(R Z4396 u87 87),Z936,Z936⟩,⟨Z1731,(R Z5545 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3163,(R (R Z7229 u74 74) u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1149,(R Z4589 u102 102),Z1149,Z1149⟩,⟨(R u45 Z1892 45),Z5703,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u84 84),Z6472,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3415,(R (R Z7362 u16 16) u94 94),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35835 ok35835)
