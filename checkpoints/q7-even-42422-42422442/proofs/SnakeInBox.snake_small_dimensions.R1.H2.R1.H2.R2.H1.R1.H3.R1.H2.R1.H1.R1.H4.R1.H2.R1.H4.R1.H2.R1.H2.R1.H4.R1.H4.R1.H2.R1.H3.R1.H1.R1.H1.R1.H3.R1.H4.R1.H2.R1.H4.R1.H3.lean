import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s33818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 134156391448686) (lf 57349)) (node (lf 130304007577741) (lf 8264952087519248678956) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717255) (lf 855761998686830600) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 936845490254381104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946263563) (lf 774708756708950046) (lf 1946263563) (lf 1946263563)) (node (lf 31339638464533) (lf 1008916280579457096) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 9002677717688710758412) (lf 1777863) (lf 1777863)) (node (lf 68727597867061) (lf 8707664933691781955620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805764245) (lf 1135020368882270286) (lf 10805764245) (lf 10805764245)) (node (lf 1126004373065187482) (lf 9372081028500401651824) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 761885) (lf 107761535320076) (lf 761885) (lf 761885)) (node (lf 2072827) (lf 104465013653546) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1008922871206674460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1004407181648838694) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 6789167512429386874900) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 8560226096787239862322) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 3288653839) (lf 9371846803936382615596) (lf 3288653839) (lf 3288653839)) (node (lf 7583965257) (lf 747687700647411720) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 1062950677867495480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892837519) (lf 105564659351587) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447573) (lf 1080987068757049440) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901717) (lf 6567779557548658819084) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205941) (lf 8707800041680603316260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671579283) (lf 774706000279355420) (lf 10671579283) (lf 10671579283)) (node (lf 16980091061) (lf 1004406080392364044) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 10738581518) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067180221) (lf 7674647272159237783600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416589989) (lf 7379472335485979164702) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 1071972721602969648) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 8707691946493453205524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211569) (lf 9002947957855609290808) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 900825490670551092) (lf 7583703085) (lf 7583703085)) (node (lf 679955) (lf 1062946276330831880) (lf 679955) (lf 679955)) (node (lf 62129722499121) (lf 13959954512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114361021612172) (lf 109964250579016) (lf 114361021612172) (lf 114361021612172)) (node (lf 4228276263) (lf 8855446071655795523656) (lf 4228276263) (lf 4228276263)) (node (lf 761883) (lf 7231889365801174908940) (lf 761883) (lf 761883)) (node (lf 1040503) (lf 103365233573926) (lf 1040503) (lf 1040503))) (node (node (lf 10551960982613777399830) (lf 1135001672419213340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650863194270) (lf 1071979316391034894) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 7674701296663068655630) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 8781496952580097933360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33538393350187) (lf 9371756724247253647390) (lf 33538393350187) (lf 33538393350187)) (node (lf 1044949476249747652) (lf 1071972722408276028) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712016073) (lf 828752502127525924) (lf 16712016073) (lf 16712016073)) (node (lf 3342661) (lf 8781695117560772362300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989884648439812) (lf 107212987154460) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308920467) (lf 8855392017465150701620) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 15972810760) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 7674611236765148987428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840616371454885892) (lf 138551351337084) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2039993) (lf 9150593983432754987092) (lf 2039993) (lf 2039993)) (node (lf 1728715) (lf 9002812825677532119052) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 9002803834970951778346) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843361) (lf 136352327729180) (lf 1843361) (lf 1843361)) (node (lf 1614019) (lf 1004396186398179364) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 828750302298963988) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 127555160834096) (lf 3178761) (lf 3178761))) (node (node (lf 59927477723173) (lf 8855392005370522796062) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802479684) (lf 15839518828) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584194667) (lf 1098969579281874982) (lf 7584194667) (lf 7584194667)) (node (lf 3490127) (lf 8707908152260916215888) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 900825490133680172) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 90170691190792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 1098975076840013872) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11610988677) (lf 105564056305694) (lf 11610988677) (lf 11610988677)) (node (lf 64325524299813) (lf 1144024269400817736) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023635) (lf 765699906978791436) (lf 2023635) (lf 2023635)) (node (lf 112434676557187077582389300) (lf 8707691955289546227748) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14564139157) (lf 1117009268907638868) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 129757338238984) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 8560226092389193351210) (lf 2056435) (lf 2056435))) (node (node (lf 12148056197) (lf 1144030862041055260) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1004407181917274154) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 6789194534027151147028) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 127555295051826) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 7449485327) (lf 8855392013067104190508) (lf 7449485327) (lf 7449485327)) (node (lf 132505178595529) (lf 11140382728) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374734) (lf 936852087324147772) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10805698701) (lf 927848737165393964) (lf 10805698701) (lf 10805698701)) (node (lf 134702591025301) (lf 1117024661869101168) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 7674584201973245181964) (lf 15101272277) (lf 15101272277)) (node (lf 139104664330421) (lf 8781713118765142343716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 954849988058529820) (lf 1269899) (lf 1269899)) (node (lf 139101174472877) (lf 950373879980359692) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890896033) (lf 6936723447322287325198) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104127525053) (lf 97868346441776) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101166882275492) (lf 8855211861385427648542) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874249) (lf 950373882530496562) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 103364025614356) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227955) (lf 9003074058645175894072) (lf 3227955) (lf 3227955)))) (node (node (node (lf 882795696851353733) (lf 3391869) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16174686381) (lf 1080969475765698612) (lf 16174686381) (lf 16174686381)) (node (lf 1728659) (lf 882808885621522440) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 15570567272) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 116561320345684) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544167936022) (lf 9298239987019668127816) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007691) (lf 6567833600744187363340) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 9003056034351061729318) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014166282383) (lf 927840484519739420) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 1062972117538930708) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 7674728336952530599984) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 24741897609229) (lf 1008911880251244574) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 14966816828) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1044925284241702948) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 130854501072956) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006739467) (lf 12886237212) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 8855446060660679245876) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 6493893502061884063756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 93469494558756) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 139650862964862) (lf 12147925125) (lf 12147925125)) (node (lf 16845889725) (lf 9298239993616737894484) (lf 16845889725) (lf 16845889725)) (node (lf 1663131) (lf 8560117989505461846028) (lf 1663131) (lf 1663131)) (node (lf 1121531563521802424) (lf 8707664936990316838954) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 319523) (lf 954873077803057180) (lf 319523) (lf 319523)) (node (lf 5704851525) (lf 1004406082002976804) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 10738630676) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 9003083061446384140336) (lf 3326217) (lf 3326217))) (node (node (lf 97318390292621) (lf 8855446048566051340318) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285399777292) (lf 16376389748) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 68727060930605) (lf 828755800662409258) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424597) (lf 8781713142954398154832) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 1080969475228827692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 97867272699912) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 936846589766008882) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789794827) (lf 954870333990141982) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740181) (lf 1117005970171428942) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826967) (lf 846764700271607820) (lf 1826967) (lf 1826967)) (node (lf 136905641320629) (lf 7674692301558441803812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972878685320429716) (lf 1117015865977405536) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570745373) (lf 122606285062156) (lf 68723570745373) (lf 68723570745373)) (node (lf 1040479) (lf 129751768203276) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 9003056036550084984874) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503515783) (lf 1117024657037197340) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 14161362986) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 96766955749396) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 130853829984306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1409392645) (lf 1409392645)) (node (lf 4228210703) (lf 9150593961442522431532) (lf 4228210703) (lf 4228210703)) (node (lf 16174948559) (lf 936842186350477320) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 1098981673909780540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071631) (lf 900827139937992756) (lf 14027071631) (lf 14027071631)) (node (lf 134702322458773) (lf 1144050657679884408) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 90169349013516) (lf 15101272265) (lf 15101272265)) (node (lf 9150688575524852891828) (lf 134151425392676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478020865789331144716) (lf 1134993975837704220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516127) (lf 1071979316256817164) (lf 516127) (lf 516127)) (node (lf 1013431976714698912) (lf 7231916388498450808846) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548160517701820) (lf 8560118009296671146032) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127555698294950) (lf 864790095105261598) (lf 127555698294950) (lf 127555698294950)) (node (lf 114912455614661) (lf 14966734898) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 9002947938064399990804) (lf 15638257865) (lf 15638257865)) (node (lf 3244349) (lf 7674728343549600366652) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 1581233) (lf 8265042163909842763828) (lf 1581233) (lf 1581233)) (node (lf 102762089264516544363790356) (lf 936856480001851400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 15973220462) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 123158390112352) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8855392031758801862734) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 7674638245168773726220) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 9003083055948826001446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 1116991671687872540) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557105825) (lf 122606956314666) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925283) (lf 8781713106670514438158) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8560226095687728234544) (lf 3162371) (lf 3162371))) (node (node (lf 59926403964941) (lf 1144019869072605214) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 1062965523690389572) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 765703206855852070) (lf 15906726091) (lf 15906726091)) (node (lf 3440973) (lf 129755123646526) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11476770955) (lf 116559171977244) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 9150666023434607001652) (lf 33538661834773) (lf 33538661834773)) (node (lf 729111) (lf 78074720927756) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845873323) (lf 9372081013107238862932) (lf 16845873323) (lf 16845873323)) (node (lf 6510321749) (lf 7231970430594467725324) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 101166478721066) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1135017065582231580) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1062972118612672548) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 6936714443421567451156) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 8707691962986127622194) (lf 3293453) (lf 3293453))) (node (node (lf 130303739125925) (lf 9150666011339979096094) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 882782497342062600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 1044928582776586282) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359063) (lf 134154378182736) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 4228259883) (lf 7822320301741961707564) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412361) (lf 127554087092232) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 11946688562) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 1116999920575774750) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 1080980471687282772) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 10738565132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028069) (lf 103365099356196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 1004393985764278284) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 747685508603494414) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 130853293113386) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637733541) (lf 1144050653250650140) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1004406082808283184) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8707664924895688933396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 104465953177656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 7449600039) (lf 9372026947921477763116) (lf 7449600039) (lf 7449600039)) (node (lf 16175079633) (lf 855780690384781320) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 1062957274937262148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202701) (lf 1116999922052169780) (lf 14027202701) (lf 14027202701)) (node (lf 9002857885867424645268) (lf 8265096218100487585864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777865) (lf 6494019602851450667020) (lf 1777865) (lf 1777865)) (node (lf 8121147507) (lf 8560090982201348735014) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663780156267462668) (lf 927836086473162780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 1004396184921784334) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 101164599672846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 7231970450385677025328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1044951124644003900) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 130851816718356) (lf 15638241481) (lf 15638241481)) (node (lf 3178821) (lf 8707800054874742849596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 9371846808334429126708) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 13959299080) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 6494019616045590200356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190509587) (lf 136352328081528) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622837) (lf 9371954909019137376334) (lf 16711622837) (lf 16711622837)) (node (lf 1810587) (lf 96766418878476) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 6936768498711723900970) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813471) (lf 113262583201820) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 122608298491966) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8929278100447367282850) (lf 747685509006147604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163))) (node (node (lf 33538393350157) (lf 7822347315643144585246) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315529797) (lf 1062972121565462608) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 846768000148668454) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 127556503011396) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624270987) (lf 131954482479132) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 9372062981116543303732) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 6567707499954620760076) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 9002803831672416895012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302679) (lf 1144024269602144328) (lf 1302679) (lf 1302679)) (node (lf 12013887643) (lf 9298276029010826690656) (lf 12013887643) (lf 12013887643)) (node (lf 761941) (lf 103363488743436) (lf 761941) (lf 761941)) (node (lf 8523833459) (lf 8707709972986590625834) (lf 8523833459) (lf 8523833459))) (node (node (lf 10773132750418740527108) (lf 1080977167783411740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954873085387358340) (lf 1004396186532397094) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 103366038880306) (lf 3375389) (lf 3375389))) (node (node (lf 103915728511141) (lf 9372062969021915398174) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 87970459795464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 801737501433020464) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359067) (lf 134155988795496) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 9150395803058917769260) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 1071934784021839880) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152620) (lf 1044931881311469616) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3020136461) (lf 878296495940796446) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 1080973874617516104) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 81373255860236) (lf 2023641) (lf 2023641)) (node (lf 66528306045013) (lf 9002812838871671652388) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416376981) (lf 1144027568137027662) (lf 12416376981) (lf 12416376981)) (node (lf 1126004373065121946) (lf 9372081032898448162936) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 8560226075896518934540) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 7674728333653995716650) (lf 17114816755) (lf 17114816755))) (node (node (lf 12148121765) (lf 1080980466318344220) (lf 12148121765) (lf 12148121765)) (node (lf 5302198343) (lf 1071979318001647654) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 8707628896098669903892) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 9002947954557074407474) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 7449485351) (lf 8855364991469339918380) (lf 7449485351) (lf 7449485351)) (node (lf 7584096337) (lf 882795691481792520) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 1098979474886524984) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955787) (lf 105564660326444) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859493557) (lf 1117015865776078944) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 6789140486433576091660) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 8781587017975575740452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671579275) (lf 810734797835190300) (lf 10671579275) (lf 10671579275)) (node (lf 16980091053) (lf 950363984375562252) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 6936714440123032567822) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527069) (lf 8560090987698906873904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15637815461) (lf 7600833264370896437278) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 1071979318672736304) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 9002839851673342902292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244337) (lf 114361557975096) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 167133284016172) (lf 927847088434823220) (lf 167133284016172) (lf 167133284016172)) (node (lf 1745107) (lf 1071953475719790600) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 1062977066146562152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936845490254889100) (lf 113262583898190) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 11437512784544570687510) (lf 9150593976835685220424) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 680011) (lf 7674611223571009454092) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 104464745218086) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777399822) (lf 1144008871808172060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421881) (lf 14966439950) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876131) (lf 8560145012202737745934) (lf 1876131) (lf 1876131)) (node (lf 140204578824383) (lf 103365904662576) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26941055131661) (lf 900825489194156062) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296258756) (lf 1071979319478042684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 846766900637040676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293511) (lf 127555966140476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989884648439812) (lf 94568939094044) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1089970077883973778) (lf 9150539922645040398388) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 16375513096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 8560054952304818077732) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12147925139) (lf 138551351017539) (lf 12147925139) (lf 12147925139)) (node (lf 12819341491) (lf 9298167936022699835476) (lf 12819341491) (lf 12819341491)) (node (lf 2056403) (lf 97865930522636) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 96768432144426) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15101075617) (lf 138551351017500) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 950356289404665892) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 846764700808478740) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 8781713125362212110384) (lf 3211529) (lf 3211529))) (node (node (lf 59926403915789) (lf 9150539910550412492830) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052440094292082700) (lf 15973638254) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68727060930661) (lf 11141382182) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 8781695128555888640080) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 927847087897952300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 91270202834952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 11812470832) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 107215269904414) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524299797) (lf 954876383585796174) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728663) (lf 792721504743063564) (lf 1728663) (lf 1728663)) (node (lf 112434676543674628493180980) (lf 9002839860469435924516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14564139169) (lf 1135023667417153620) (lf 14564139169) (lf 14564139169)) (node (lf 33538661785629) (lf 1728520) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295956) (lf 8707908114877520871436) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056427) (lf 8707800044979138199594) (lf 2056427) (lf 2056427))) (node (node (lf 15369412773) (lf 1080987063388209180) (lf 15369412773) (lf 15369412773)) (node (lf 13893181639) (lf 1004410480452206634) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 6936768486617095995412) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 8781713126461723738162) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 4228210727) (lf 9150539918246993887276) (lf 4228210727) (lf 4228210727)) (node (lf 14027448521) (lf 792726996127137800) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788341966) (lf 1044938478381236284) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11879440525) (lf 1008913530458210348) (lf 11879440525) (lf 11879440525)) (node (lf 103915996881045) (lf 1135039060378615920) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 8707601870102859120652) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 9003074047650059616292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537051025429) (lf 1008893184392282140) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971885) (lf 1004417075508805644) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714764496) (lf 6936741461720796839950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703836) (lf 6936804530807277813808) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936280432230564) (lf 9150359766565317345310) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99135754527527676485877828) (lf 1062965522482430002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 104463537258516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 129754720993336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1116998272784728116) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 936852081955274760) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 1071986464424575084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 82814444134824463330082835) (lf 123158187999267) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 9298276015816687157320) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 6789194529629104635916) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 127554489745446) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191075032088930599054) (lf 954862082686615580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 14161182740) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 8560172052492199690288) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 59926403964965) (lf 1080969474289303582) (lf 59926403964965) (lf 59926403964965)) (node (lf 647243) (lf 1071979319612260414) (lf 647243) (lf 647243)) (node (lf 7449960491) (lf 1062939682751217700) (lf 7449960491) (lf 7449960491)) (node (lf 3457353) (lf 134153036005436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2885787659) (lf 13087801372) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 9150593965840568942644) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 6936615359831718608908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 6567833613938326896676) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 139650862661699) (lf 14295408773) (lf 14295408773)) (node (lf 12685041835) (lf 9372026969911710318676) (lf 12685041835) (lf 12685041835)) (node (lf 2056347) (lf 8707691942095406694412) (lf 2056347) (lf 2056347)) (node (lf 9187586568371679461560) (lf 97867943788586) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 1008916274136809500) (lf 352291) (lf 352291)) (node (lf 6778593349) (lf 950373881590972452) (lf 6778593349) (lf 6778593349)) (node (lf 7852564517) (lf 6272631656766815633428) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 130853695766576) (lf 3178765) (lf 3178765))) (node (node (lf 130304007577771) (lf 9150593953745941037086) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802430476) (lf 87970325561352) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194605) (lf 846770199171924010) (lf 7584194605) (lf 7584194605)) (node (lf 3473749) (lf 9003074071839315427408) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 1116998272247857196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 101165807632392) (lf 5436465225) (lf 5436465225)) (node (lf 8523751535) (lf 1044932980823097394) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080497671) (lf 1008913529518686238) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025331) (lf 1135020368680943694) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023623) (lf 882793497290637324) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 8560136017098110894116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118759605059732) (lf 1135030264486920288) (lf 118759605059732) (lf 118759605059732)) (node (lf 1423171020843745308) (lf 950349690724188172) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 778271) (lf 130851279847436) (lf 778271) (lf 778271)) (node (lf 14020088513050675347516) (lf 127554758180906) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 126455045701766) (lf 1135039055815114780) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893165191) (lf 14966669354) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 7449600043) (lf 9298167914032467279916) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353737) (lf 1044928579017981960) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 12617777212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202703) (lf 927848737702264884) (lf 14027202703) (lf 14027202703)) (node (lf 6936804533563976614036) (lf 1144052856703139964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950553) (lf 6936723446222775697420) (lf 16711950553) (lf 16711950553)) (node (lf 9298262528114529304756) (lf 9002776811174164250662) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 810742494416699420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1040447) (lf 14161117196) (lf 1040447) (lf 1040447)) (node (lf 1013431976446263456) (lf 8560081961807954444302) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9335178535360133824700) (lf 8707691961886615994416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127555698294948) (lf 7379508364282998194206) (lf 127555698294948) (lf 127555698294948)) (node (lf 128106595147973) (lf 950373882933149752) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 114359142055956) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277117) (lf 8560172059089269456956) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 16174817457) (lf 8855337974269622157364) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632852) (lf 1062957271447273480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 16375873652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 131954281570416) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 9298113889528636407886) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 8560081960708442816524) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 134151559610406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 1135006070465789980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7121298999747529801888) (lf 116010289201200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990851) (lf 130851414065166) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 8707800048277673082928) (lf 3227907) (lf 3227907))) (node (node (lf 33538393350181) (lf 7822320294045380313118) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 14161576004) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 792724804620124198) (lf 15906726059) (lf 15906726059)) (node (lf 3457357) (lf 134153170223166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 116561319460892) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 9298239976024551850036) (lf 64325524299827) (lf 64325524299827)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 9150666047623862812768) (lf 12819259563) (lf 12819259563)) (node (lf 794717) (lf 7674692288364302270476) (lf 794717) (lf 794717)) (node (lf 8523849851) (lf 7231970447087142141994) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 1144024264971190300) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1071979317867429924) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 7231862348601457147924) (lf 15638241477) (lf 15638241477)) (node (lf 3358995) (lf 9002839868166017318962) (lf 3358995) (lf 3358995))) (node (node (lf 103915460059277) (lf 9298239963929923944478) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 936825693675814920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1062942981286101034) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408215) (lf 8781713156148537688168) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 3288686607) (lf 8855337969871575646252) (lf 3288686607) (lf 3288686607)) (node (lf 62127843434569) (lf 129753110380552) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 846777895753318456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892706443) (lf 1134996726899245086) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 1117009268706312276) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 6125057699778824273932) (lf 1777753) (lf 1777753)) (node (lf 139104933028053) (lf 104464611000356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080612379) (lf 1135043458626453624) (lf 2080612379) (lf 2080612379)) (node (lf 12953559213) (lf 950356287794053132) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 846764700405825550) (lf 1826975) (lf 1826975)) (node (lf 14020088509751603462204) (lf 134151828045866) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416589991) (lf 1144052852273938460) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 1004407182319927344) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 9002812830075578630164) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 7449403407) (lf 9298276000423524368428) (lf 7449403407) (lf 7449403407)) (node (lf 1080987069898670280) (lf 882802288551657480) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 13154648132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202721) (lf 1135014320561684532) (lf 14027202721) (lf 14027202721)) (node (lf 4228325427) (lf 8855392028460266979400) (lf 4228325427) (lf 4228325427)) (node (lf 2040025) (lf 6567806579146423091212) (lf 2040025) (lf 2040025)) (node (lf 8523817079) (lf 97867675353126) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020038557708) (lf 1008900880973791260) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 950356287928270862) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 7231970431693979353102) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 7674692308155511570480) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1053936882281627786) (lf 8855247890182446678046) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 1062965523153518652) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803273) (lf 134150351650836) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 8781587031169715273788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 11289920812058490978322) (lf 8265069185507607035956) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007206597) (lf 1071984262045827080) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 6567806592340562624548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190509573) (lf 136352327729219) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581241) (lf 9298239990318203011150) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 6789203536828359393292) (lf 1827019) (lf 1827019)) (node (lf 13872496542763149099064) (lf 7674638261661448142890) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813471) (lf 116561118134300) (lf 15100813471) (lf 15100813471)) (node (lf 869298094524989600) (lf 134151156957267) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876069) (lf 765699907515662356) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8707908134668730171440) (lf 3326211) (lf 3326211))) (node (node (lf 59927477755949) (lf 9150512888952648220702) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436383245) (lf 14161674320) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 936839992696242214) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 8781713136357328388164) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11476885643) (lf 136352529055772) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 9372080995515052818484) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038938879508502) (lf 6789068428839538032652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 96768029491236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237127) (lf 954876383787122766) (lf 1237127) (lf 1237127)) (node (lf 16845791403) (lf 9372063005305799114848) (lf 16845791403) (lf 16845791403)) (node (lf 8389369941) (lf 104463000387596) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 8781496949281563050026) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927599370608674) (lf 1117005965339246620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 950356289538883622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 91269397528596) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 104465550524466) (lf 3391773) (lf 3391773))) (node (node (lf 130304007577765) (lf 9372080983420424912926) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 738668406630367240) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 828759099197292592) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391835) (lf 9003083094431732973676) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 9297969755648862617644) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 9529573384) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399415980) (lf 1062946279820984368) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9887652997285959254020) (lf 810737553727979550) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 1117002671636545608) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 738678309214519308) (lf 1777815) (lf 1777815)) (node (lf 66528305913909) (lf 97867541135396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416458903) (lf 1008922875703066708) (lf 12416458903) (lf 12416458903)) (node (lf 1126003272882405530) (lf 122607358050312) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 8707800028486463782924) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 8560172049193664806954) (lf 17114816747) (lf 17114816747))) (node (node (lf 11611185285) (lf 1117009263874179100) (lf 11611185285) (lf 11611185285)) (node (lf 6912811079) (lf 1004399485335765034) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 93468420816916) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 114361155321906) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259855) (lf 9298086849239174463532) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192777) (lf 1071946878649925640) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 12349341752) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113810124955783) (lf 105564659540012) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973625493) (lf 1135030264285593696) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 6936714439023520940044) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 114360215797796) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302683) (lf 105563719712796) (lf 1302683) (lf 1302683)) (node (lf 106115557138605) (lf 1004407179904008204) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457348688) (lf 8781388847497343172622) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527037) (lf 8707664940288851722288) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15637880997) (lf 7822194193255813709854) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 14161412144) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 101165002326036) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309873) (lf 8781695115361749106744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 954868686199095348) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 11811553288) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 1071984265401319528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114361021759630) (lf 113262785462350) (lf 114361021759630) (lf 114361021759630)) (node (lf 11437512781245633052694) (lf 9371954905720602493000) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1007699) (lf 8707628891700623392780) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 8560172046994641551398) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777367054) (lf 105565196288028) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691421873) (lf 1004396185324437524) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925351) (lf 104463134605326) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 7674701315354766327856) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 59926672416811) (lf 927847086958428190) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874766045382) (lf 12617146428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925227) (lf 882795697656070180) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 8781713131959281877052) (lf 3375433) (lf 3375433)))) (node (node (node (lf 145140366778374) (lf 107213926793244) (lf 145140366778374) (lf 145140366778374)) (node (lf 1482805) (lf 9298113875234985246772) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 6051171644292049518604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 8707628904894762926116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14295408787) (lf 138551552901244) (lf 14295408787) (lf 14295408787)) (node (lf 12819341483) (lf 9371954912317672259668) (lf 12819341483) (lf 12819341483)) (node (lf 1728667) (lf 7231952416195958210572) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933528) (lf 6789203553321033809962) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15101075617) (lf 139650862661660) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 1004399484933111844) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1062937482922655764) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 9003074054247129382960) (lf 3227913) (lf 3227913))) (node (node (lf 59927477723149) (lf 9298113863140357341214) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124497688330010636) (lf 15973736558) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584194661) (lf 792727003643379754) (lf 7584194661) (lf 7584194661)) (node (lf 3375445) (lf 9003056057440805912656) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 954868685662224428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 93469226123272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929871) (lf 828760198708920370) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1008919579114340430) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 801728703997820940) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 101166076067876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101165808402580) (lf 1144030866671910996) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570810925) (lf 1004380791624548364) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 127552744914956) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1135030259721961500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1071979318270083114) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 8707655917696434176020) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9003074055346641010738) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 2886000655) (lf 9298113870836938735660) (lf 2886000655) (lf 2886000655)) (node (lf 132506252353743) (lf 855777391849848840) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144045712696983758) (lf 1062952876890751036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026924173) (lf 105565197197364) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460773) (lf 1144046259633373296) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 8781388846397831544844) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040563618513076) (lf 129753378816036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33537051025421) (lf 1080950779503951900) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135012671898681516) (lf 1062965519932293132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8302034753247350751392) (lf 8560054940210190172174) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054703804) (lf 7010591507102250238000) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127555161342116) (lf 9297933719155262193694) (lf 127555161342116) (lf 127555161342116)) (node (lf 99135754527527676485877768) (lf 1062972119552196658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145191) (lf 107762072190996) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 134152767569976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607917) (lf 1135012671294242868) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 1044938474622779400) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1099008062188847212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 123158188548192) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 9372081006510169096264) (lf 8120639541) (lf 8120639541)) (node (lf 1007643) (lf 6936768482219049484300) (lf 1007643) (lf 1007643)) (node (lf 1144050661371822310) (lf 8781713119864653971494) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 8191210140627843104918) (lf 1008905279020367900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 14966489108) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 8781695092272004923406) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 8707746005082144538672) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 33538124898317) (lf 1116998271308333086) (lf 33538124898317) (lf 33538124898317)) (node (lf 876619) (lf 14966833214) (lf 876619) (lf 876619)) (node (lf 16040960235) (lf 1071946882005975076) (lf 16040960235) (lf 16040960235)) (node (lf 3375437) (lf 114361960628286) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597722763) (lf 109964249595932) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 9298167918430513791028) (lf 64325255864371) (lf 64325255864371)) (node (lf 729159) (lf 7231763265011608305676) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 6789194542823244169252) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 139651064529022) (lf 14295670933) (lf 14295670933)) (node (lf 12685041819) (lf 9298276022413756923988) (lf 12685041819) (lf 12685041819)) (node (lf 9224371956932425629850) (lf 9002839847275296391180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531562716496056) (lf 8560118005998136262698) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 417827) (lf 1080973869248479260) (lf 417827) (lf 417827)) (node (lf 4899512325) (lf 1004417077119418404) (lf 4899512325) (lf 4899512325)) (node (lf 6778560549) (lf 6567779561946705330196) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 134152230699056) (lf 3195149) (lf 3195149))) (node (node (lf 103915460059301) (lf 9298167906335885885470) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 792710503452475400) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 882798996190953514) (lf 8389500973) (lf 8389500973)) (node (lf 3490133) (lf 129756331606096) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 1135012670757371948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 103364830920712) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 1062947379332612146) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789794823) (lf 1080971123556745246) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915996995749) (lf 1144027567935701070) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 1044923083876270092) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 8707709969688055742500) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118759605141654) (lf 1144037463741677664) (lf 118759605141654) (lf 118759605141654)) (node (lf 1423205656064065580) (lf 1004392886252634124) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 129753781469226) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11879637157) (lf 1144046255204073500) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 1004403883784994864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 6936777493816350752788) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 9002857885863061717048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 7449436175) (lf 9371954890327439704108) (lf 7449436175) (lf 7449436175)) (node (lf 15101206729) (lf 11408850952) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 12751994942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879587981) (lf 954870335466537012) (lf 11879587981) (lf 11879587981)) (node (lf 9002857885867424759972) (lf 8265069196502723313736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843417) (lf 8560036924712169029644) (lf 1843417) (lf 1843417)) (node (lf 9298276040562678857908) (lf 93469628776486) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020038606868) (lf 105564659351580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 14966423564) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 96766553096206) (lf 843877) (lf 843877)) (node (lf 1139544861982818492) (lf 9002839867066505691184) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10994736873683535806474) (lf 7600869293167915466782) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035271) (lf 14966784056) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 9003074038853966594068) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1974449) (lf 9150485879449511854132) (lf 1974449) (lf 1974449)) (node (lf 134704738771141) (lf 1098986069003108360) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 6936723459416915230756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 131954483134576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 9371900865823608832078) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 8707655913298387664908) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 6567833617236861780010) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319071) (lf 1144013269854748700) (lf 1319071) (lf 1319071)) (node (lf 869299194305118384) (lf 122607358967856) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 134149948997646) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8781587024572645507120) (lf 3285391) (lf 3285391))) (node (node (lf 26941055082509) (lf 9150485867354883948574) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 14966882372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 801732003874881574) (lf 16846282987) (lf 16846282987)) (node (lf 3490125) (lf 8707800059272789360708) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403045515) (lf 123156241842204) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 6272559594774731063308) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 8707655926492527198244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253975) (lf 1117002671837872200) (lf 253975) (lf 253975)) (node (lf 12819194011) (lf 9298240000213807661152) (lf 12819194011) (lf 12819194011)) (node (lf 8389402717) (lf 8707709956493916209164) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 7674692304856976687146) (lf 8389615731) (lf 8389615731))) (node (node (lf 1466531) (lf 954876376337989660) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 14161313828) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 8707601874500905631764) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 101167015591986) (lf 3277077) (lf 3277077))) (node (node (lf 130304812884139) (lf 9372026940224896368670) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 1062926485121237000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1098971778305130538) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424599) (lf 129757942218856) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 7449485355) (lf 9150485875051465343020) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192783) (lf 134151156957192) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 936849888300892216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 1135014319085289502) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 1135023667215827028) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 6272631652368769122316) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028021) (lf 8781532974780047196196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080595987) (lf 1144050657881211000) (lf 2080595987) (lf 2080595987)) (node (lf 16980123837) (lf 1004399483322499084) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 936836692953399310) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 6789203556619568693296) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15637815463) (lf 6641602572536254922782) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 1062965522348212272) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 97866467393556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 107764488110136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 7449600015) (lf 9372062976718496792620) (lf 7449600015) (lf 7449600015)) (node (lf 696403) (lf 936845484885409800) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 1062963872007028816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96767761825932) (lf 1144021519816441908) (lf 96767761825932) (lf 96767761825932)) (node (lf 3825623079) (lf 9298113886230101524552) (lf 3825623079) (lf 3825623079)) (node (lf 761931) (lf 6789167508031340363788) (lf 761931) (lf 761931)) (node (lf 8121147495) (lf 7231970444888118886438) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 1080958476085461020) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 1004399483456716814) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 8781496933888400261134) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 8560136023695180660784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1417261) (lf 9150395795362336374814) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1062972120223285308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712081641) (lf 765702107344224292) (lf 16712081641) (lf 16712081641)) (node (lf 3260741) (lf 9002947960054632546364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 891803995751956615) (lf 3506559) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12148170899) (lf 9298086853637220974644) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1071986461069115400) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 6789167521225479897124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 136352529645688) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 9372081009808703979598) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 8560090967907697573900) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 8560081977201117233194) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123708011454623) (lf 123158187999260) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 1310803) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 792721505279934484) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416781) (lf 9298086841542593069086) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315529741) (lf 15838576723) (lf 7315529741) (lf 7315529741)) (node (lf 9224444023324234301610) (lf 1044926383753330726) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440975) (lf 129755526299716) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624500363) (lf 138551552344092) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 927851487286640712) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777875) (lf 7231790286609372577804) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 6789203550022498926628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546515) (lf 1008919579315667022) (lf 10671546515) (lf 10671546515)) (node (lf 855787295240175770) (lf 9372081019704308629600) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 7674728317161321299980) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 103365502009386) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348923200854310916) (lf 1135020364117164060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 1004399485067329574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 6494019607249497178132) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8560172053591711318066) (lf 3440925) (lf 3440925))) (node (node (lf 103915728511117) (lf 864790096044785708) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 765690004797243400) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590573) (lf 846773497706807344) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440987) (lf 130857722298476) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 9932275720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 1071953479075741744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988683) (lf 878300893987373086) (lf 11610988683) (lf 11610988683)) (node (lf 33538661720085) (lf 1135017070146060360) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728711) (lf 747685508469276684) (lf 1728711) (lf 1728711)) (node (lf 68727329169461) (lf 6936804524210208047140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416458901) (lf 1008922877850550356) (lf 12416458901) (lf 12416458901)) (node (lf 1126004372394033306) (lf 116011093688328) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 8781587004781436207116) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 107763548586026) (lf 2089211) (lf 2089211))) (node (node (lf 15369347237) (lf 1135023662652096540) (lf 15369347237) (lf 15369347237)) (node (lf 4899528711) (lf 1004406082405629994) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 6567833605142233874452) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 8781695112063214223410) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 7449600049) (lf 8265096202707324796972) (lf 7449600049) (lf 7449600049)) (node (lf 123709085573321) (lf 11006148616) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080995317913796814) (lf 882808891795603516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 107215270019116) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025317) (lf 1144037463540351072) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 7231862344203410636812) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461493) (lf 127554355527716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 900806791724777500) (lf 1269907) (lf 1269907)) (node (lf 139101174472885) (lf 950367282910494732) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457315920) (lf 90169483231246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664395965) (lf 9002812845468741419056) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15637881009) (lf 8264916051025648255006) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852041) (lf 14966718512) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196226605860044872) (lf 9002857866071852417044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162419) (lf 8781713129760258621496) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 1450157) (lf 1008911881727639604) (lf 1450157) (lf 1450157)) (node (lf 1990867) (lf 12348489736) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 1099005863165591656) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114361021759628) (lf 116561118781524) (lf 114361021759628) (lf 114361021759628)) (node (lf 11437512784544570589206) (lf 9150666034429723279432) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 679963) (lf 93467883945996) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 114360350015526) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 900818886352863260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691389105) (lf 1062965520469164052) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 8781532962685419290638) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 104465416306736) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 33538124898341) (lf 954868684722700318) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874766045380) (lf 14161510460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7449976939) (lf 936838893184614436) (lf 7449976939) (lf 7449976939)) (node (lf 3408201) (lf 129754989428796) (lf 3408201) (lf 3408201)))) (node (node (node (lf 145140366778372) (lf 107214463729692) (lf 145140366778372) (lf 145140366778372)) (node (lf 33538930286643) (lf 9371900851529957670964) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406036) (lf 6124958620587021942796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 9002776810074652622884) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136283283) (lf 139650862661667) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341467) (lf 9150666041026793046100) (lf 12819341467) (lf 12819341467)) (node (lf 2056395) (lf 7674674273965792755724) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933496) (lf 8560090984400371990570) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 927851479636181020) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 950362886474530852) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1098966279941685268) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 129754184122416) (lf 3293449) (lf 3293449))) (node (node (lf 103915728511147) (lf 9371900839435329765406) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802479628) (lf 16376291444) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8389533805) (lf 801734202898137130) (lf 8389533805) (lf 8389533805)) (node (lf 3391829) (lf 127557308317776) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 1008911881190768684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 96767761055752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856897103) (lf 846774597218435122) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080497675) (lf 927848736225869854) (lf 2080497675) (lf 2080497675)) (node (lf 101716973740197) (lf 1080977173152399438) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023647) (lf 828750301762093068) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 7231970443788607258660) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118757994446996) (lf 1080987068958376032) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723570810909) (lf 116009215295500) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 8781713105571002810380) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 8781695107665167712298) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 1144037459110920220) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1099000916034355242) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 9002803822876323872788) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 129754318340146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 7449436199) (lf 8855446056262632734764) (lf 7449436199) (lf 7449436199)) (node (lf 15101206735) (lf 882798990016725000) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 1071960076145508412) (lf 1974385) (lf 1974385))) (node (node (lf 11879587983) (lf 107215270084660) (lf 11879587983) (lf 11879587983)) (node (lf 134702859460757) (lf 1135043458425127032) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777877) (lf 9002749775282748817420) (lf 1777877) (lf 1777877)) (node (lf 9298276040563618382004) (lf 130852890460196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 33537050976269) (lf 1116979577059786780) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1062972117002059788) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 93468018163726) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054572732) (lf 7674674293757002055728) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127555698213028) (lf 9371720695450234617886) (lf 127555698213028) (lf 127555698213028)) (node (lf 99135754527527676485861384) (lf 14161428530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016103) (lf 8781587009179482718228) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 104466221613116) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 1144019870549000244) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 12616957960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 15839002732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 123158187999299) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 8265096221399022469198) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 7231916387398939181068) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 129753513033766) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 1080962874132037660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 122606687879206) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 107763951239216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59927477723179) (lf 1135012669817847838) (lf 59927477723179) (lf 59927477723179)) (node (lf 614411) (lf 950373883738456132) (lf 614411) (lf 614411)) (node (lf 16846266603) (lf 11007164452) (lf 16846266603) (lf 16846266603)) (node (lf 3391821) (lf 8781713133058793504830) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10403029131) (lf 113262784528412) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 9371954894725486215220) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 8781289767206029213708) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 6936768495413189017636) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684976283) (lf 9372062998708729348180) (lf 12684976283) (lf 12684976283)) (node (lf 1810525) (lf 101164465455116) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 8707691958588081111082) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351843) (lf 1117002666804314140) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1062965521542905892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 6789140490831622602772) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 6936804531906789441586) (lf 3244301) (lf 3244301))) (node (node (lf 95119232770189) (lf 9371954882630858309662) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 828739301008310280) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 936842191719497770) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539285) (lf 130855843250256) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 3288686631) (lf 1144019870012129324) (lf 3288686631) (lf 3288686631)) (node (lf 7583965263) (lf 114359947362312) (lf 7583965263) (lf 7583965263)) (node (lf 8523735119) (lf 1098976176351641650) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301854223) (lf 1116982328389730334) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460787) (lf 1008922877649223764) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 1062937482385784844) (lf 2023575) (lf 2023575)) (node (lf 134706483601589) (lf 9002857874867945439268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118759605141652) (lf 1117024662070427760) (lf 118759605141652) (lf 118759605141652)) (node (lf 11658900734476825231388) (lf 950350790235832332) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827023) (lf 81373390077966) (lf 1827023) (lf 1827023)) (node (lf 14020088513050138345532) (lf 9003083058147849257002) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416508069) (lf 1135043453861691420) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 950362887279837232) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7674647256766074994708) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 103366441533496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 4228177935) (lf 9298239971626505338924) (lf 4228177935) (lf 4228177935)) (node (lf 16174948553) (lf 846773490995822600) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 936856485370658884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071629) (lf 1008913530995081268) (lf 14027071629) (lf 14027071629)) (node (lf 9002839869819446395028) (lf 8855365006862502707272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885001) (lf 91268860657676) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 9002803832771928522790) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 900814488306286620) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 1004393985898496014) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 97866064740366) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 101166881374256) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 950367286131720252) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 129752305074196) (lf 16712016101) (lf 16712016101)) (node (lf 3547567) (lf 8560226102284798001212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 16174817457) (lf 9298059832039456702516) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 1071971067906097160) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 91270471270436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 136352327729187) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8855446074954330406990) (lf 16711622837) (lf 16711622837)) (node (lf 2056413) (lf 8781442889593360089100) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 6789194546121779052586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12953329823) (lf 109964048269340) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118368) (lf 116011094507580) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1597603) (lf 738678309751390228) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 9002947953457562779696) (lf 3293443) (lf 3293443))) (node (node (lf 59926672416805) (lf 9298059819944828796958) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315480645) (lf 1062965524495695952) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 828753601639153702) (lf 16040943819) (lf 16040943819)) (node (lf 3539277) (lf 114362363281476) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 9298276004821570879540) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 6493920523659648335884) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 8781442902787499622436) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 1135017070347386952) (lf 1237139) (lf 1237139)) (node (lf 16845889707) (lf 9372026976508780085344) (lf 16845889707) (lf 16845889707)) (node (lf 6510321693) (lf 8781496932788888633356) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 8560136020396645777450) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 14966620196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 9002749779680795328532) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 9002857882564526833714) (lf 3293461) (lf 3293461))) (node (node (lf 130303739125901) (lf 9298275992726942973982) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 9395339272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 11409817642) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473751) (lf 130857453863016) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 4228259879) (lf 9298059827641410191404) (lf 4228259879) (lf 4228259879)) (node (lf 6510223433) (lf 1310728) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 1044936279357980728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892706439) (lf 1144021518340046878) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447589) (lf 1144030866470584404) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 6493992581253686394892) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 107763145932836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080595979) (lf 1144052856904466556) (lf 2080595979) (lf 2080595979)) (node (lf 12685058221) (lf 950362884863918092) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1071944681774759950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245757) (lf 6936777509209513541680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637880999) (lf 864785697058684958) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1062972119417978928) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 6936804515414115024916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 8560226100085774745656) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 942163) (lf 1044931877552914440) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 1071971071261786192) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114359947870348) (lf 109964049014856) (lf 114359947870348) (lf 114359947870348)) (node (lf 4228325415) (lf 9371900862525073948744) (lf 4228325415) (lf 4228325415)) (node (lf 1007709) (lf 6936741460621285212172) (lf 1007709) (lf 1007709)) (node (lf 991351) (lf 8781496947082539794470) (lf 991351) (lf 991351))) (node (node (lf 10551960965571011592206) (lf 1116987273641295900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1004407180038225934) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 103363622961166) (lf 1990885) (lf 1990885)) (node (lf 14093884494345342271550) (lf 8707709976285125509168) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26941055131685) (lf 9297969747952281223198) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819716) (lf 1071960072789844028) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175145161) (lf 792723705108496420) (lf 16175145161) (lf 16175145161)) (node (lf 3293509) (lf 114361826410556) (lf 3293509) (lf 3293509)))) (node (node (node (lf 145136138895364) (lf 3539327) (lf 145136138895364) (lf 145136138895364)) (node (lf 16308936883) (lf 8265096207105371308084) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206549) (lf 15838576648) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587504) (lf 6936741473815424745508) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981059645083369476) (lf 138551351017507) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 8855446078252865290324) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 8707664920497642422284) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 8707655929791062081578) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1581217) (lf 131954281152540) (lf 1581217) (lf 1581217)) (node (lf 581699) (lf 1826976) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 801728704534691860) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 9003056039848619868208) (lf 3514795) (lf 3514795))) (node (node (lf 33538124849165) (lf 8265096195010743402526) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315431437) (lf 15839420524) (lf 7315431437) (lf 7315431437)) (node (lf 1941613) (lf 1062940782262845478) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 134153572876356) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155085) (lf 139651063988252) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 954873085050912840) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827033) (lf 8707529812508821061644) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 6936777502612443775012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 1117005970372755534) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065187498) (lf 9298276037806919712880) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1024093) (lf 8707745985290935238668) (lf 1024093) (lf 1024093)) (node (lf 16980599019) (lf 8560145027595900534826) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927598900822020) (lf 1144027563506122780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 950362886608748582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 6567806583544469602324) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 107764085456946) (lf 3473693) (lf 3473693))) (node (node (lf 130304812916909) (lf 7822230229749414133804) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 792711602964119560) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416036) (lf 882802294725836848) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3318163) (lf 134156257230956) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e07780e7004942be1878681215d459e0728024a2cb1a4c2ac50a5894a403434290a4a267143427a86f32265458e06e84fd0d0a42ca8b0c84b106d457e3c0880b109d406680c8140a28314648a0515d81ba114a8adc43d0cfe114a8acc51522af12d429751318a2a44c28aac5a7106d454e12b835aa2a31a1436b50af8a1a129427a90aea29f10f41b4844e8f5721543d5514da1b620d28a5c3830fe321543f8847aa2931b243658558a28f133486a4467895e119a8a2c515086612c4295514390b61f7e41587dea2831bec3a4513f8d521424397513d8236144c89e510d8a260cd4886513d89ee148c40088550f0a44ee198900aa2730b440865137894a13dc29151358bce167c7fa51338e7643742915131887214c2897c0f9225b146c19f9010a25703b42335129894e449e2cf86d8a1a3144419b90d08a3f128c212851ea24b4024012512388621032890c6f321a9447e2d9911b0ab1442e18e910aa23b14443609116a23717c437f872a8673146c19c510d8de6443480543398672404288cc50908cd4236221908c8f1f1edc3c7511786661cea88ac4eb0e5d444e1448e848f5b20ec3d651118bce3ffa887c6c70d861562886c2ff21a9442e380872ea213187420351078a320cf40a684eb0e9143968728784a20b0ffc31347038e0a1c0c2ac5103888e1c0c33a477788861dda880c5190e0e0cfc3a750ff8142102287ec44308cd43ee046813700fe02f287cc5e70e3543de22184629013202c40450f58b9a193483850cd8a32055486650f3850e3642878c38f093143be283872ea15b16cc85650ed8d221a842ac50b3887a42ca875c6190c361562874c50d201a200442a87852015439e25d8110a17b144485e50e590aa2002871c6b70dd942f6291880110aa1e1442990bca1a7145486950e1824602640a550df896e16ec37650bfa17e1f9a86ec80121b7215442950d98de64034400885510a6435286bc1250a36404418080fd04c5435628886c1066a1cea869c4ad0a0a14ba868c6130e79433e36090c0a16b145485a50cd867e426a865c38b078943264258848a18f21343f48452a18b1fb4405884f0e29430e3f387c790961f1a3f4c83b0fd1430628886f3213e1cec42490bf9096215a85ec14108f21cea85dc7070d8a42e628c833b0e9142de3f3884b0f0d42d625990a8a167114c3f4883b0efa04d2858c5870e8d42be38a8523204f409c42450ad8d8a14642d585590e0a18643a350ab8cee1c52346c68d0d3215623c6c80b0f191dee425877aa153141c29750a7892e1ba2852c6d721472024405883ea14314643628748a13f1bcc38a509d8f0a21543bc509b81f24042304c5150c1105f601d817c8b2f01c482745958b2e165424c50998bb2189284bc03d011541c62b786029063082441847a18f421e4a835c58d20e11e568358794a0af164c2ec90570325425624b8112a12712ec36286eaa12315f435647b390421eca847c5870c4942362828466a11701dc0dd4831807a022c418832ca1134024045508782ea0a4c33882628f7f1ffc3df5085871a0f12841c725065942062c285a48bdf18c42f7507f871e009283ec35d089a0dba83dc069010941e631785fea0ef12ac24c5075808a118407845d7808a175a373c6e709061bba40cc833103141ce0948127004941c602a81928edb21143b647518ea2001a837c055037615140c9506d8af61802835c8330f6141a62c186390b4120c639487212011207e4178845102d1e9e0b78043055606323acc8430f4d1cd63ac88308bdf171c2c185ef0a72207c421880c8e5b1cb426b873486ff0d841bf47bd80b612623aac0c90f7a1d543ba80de8f4321143d04813802a03c23aec5390eba204a833c5ff20cb173c2e884eca0c705bc2bf8671031a003413150618ce21ab23cec5d303751dae3ce876aa0bf0d84023858106f541763978600a0b70d84023858106f91dde25684688eb31d643bb479d90861e7282cc5d30c05415e00981baa0ab0e3c829c4b907891dc63ff8770a0a320cc3ca504f8bb206ea304c505095214b2302c6050a7a1822826c8550f09412e2b985c2a09315e43954c3988f61e2441d87f4985b10842cf8fe0985706c40d485750b85300603e84ec97fb30ac5fe8c2d043630025fec22504322ff2615cc3917fe08c4615504780f213b2822c5930b9a18b2821c83d0f9720ac3e550418a2a12c421a852ca07f1454259852ea03f145c80f503d87720ecc24c503b8bb2189a81cc305206f1c2c3848558a06b405c0a99033824600921e3c38d071e064a1e0c3c709020f022ebc36108c215f41bf45d58bae175427650318972044a817c4b9022916a640185a790961f9a29ac5a90a6a169a816c7e910761df2815c4f702661484814c77b204f212c401502587960f8a811cdc5034237fa3f0cc850342322a3afc75f0fc140762588515084e407426a852aa0430b540768112a03f0e2c206501d871614542138408a0371c1c3a5462b8e021cca314c62b0a8a18a280cc73b05ff1e34405885c822f176c276410d822e121408642fd85fe13ac17e501781fa04840a950158ae2170a809c5f50bfa1562808c1250299403e249848307854036286849d09e2148a805c0f502814026037807309d9401e2a8853d00860632802c0d104c5400e0b3817c9847308c019802d17e1308e65380291845) (ReplayFast.packedGroup 6 0x48762be837aa437455422746b58a0e14c2357c6b50a7e1aba90cc4b30a651e8680187a10485485e278867f242b14842d48452a42703f406a52118b26064a907c6fb0e951d5e3ab87f6a3b312ac21b846914220ec48ec520d8c261cfa905c57306f548262cd859f07822822903c071011547ee8fd86d2a40b1414254852aa3631aec37991b0a407179c322520187960fca8ffc0470b0206328fed0a30a4d47ee23a83aaa3f3167c36d51f78f921fe42cf83ab08ea1b628fac6fb0e8d47ce8e68746a3e30f2c1f851ef89261baa805d00b23121bec50b40efa1ee43f4077837aa26f170437350f989ee19dc351869b13fa285418790f8a247132438b5109808a0dea870c61306661cfa868c331028142ce30883f0a0df17041e050578de6434281ac57306ed40ae282852e908b200486d8844a04315e41bd48558d4643da425c0d708d1211636087389087105c2f3883b87c20fc441cc7d90f9920ce2578114905f13f4859475584da1d52415c51b20692086286902a903b0a2c870481188524422407c517224505f62b6817c901b143489b480b82e641ba3ffc17320ad1ff625790208287144c0a145278a1a149a12dc16d04b506d60b581b486df0d741b7417b82ce05ea0c0c16703010fce28783f288a710f4229444f887a113a292c50d0a491cee288873a828f144c0a3413f8a2604fa0a2c51302891cf6288873c8e73144439c47418a221d021fcc50f07f10fde28783f687e3143c1f843f58a1e0fd20bfc16702fd05e60b381788f03202c3c0475390661d4a3b2c8330ec91fd642287f48ff7211441747bb908a1eea3c9c8450f251f4e41587d28ee720ec3b947f9907620e23e1c84b0f851f3e42587ce8fe721543f940cb90aa032a3dac7b510391f063da87c087131ffc1c447678ffe1d9a3bac8210ee914e642185388ea3210c3a84539901a14e23fbc8110a711fd64078538899f1ff426747f38ff2133a3e1c7fb099d11ee3fb847a8ee71fd423d475b8fe611ea1c4c7c30711032e3b980ca800f1d6c00347538ea6001a28fc50d0a3d47b607a81418a260502290c50d0a4147ae14991e98ce2479e06982628e7f144439f44638a12118a858c5192161479625c91a2a3c7059489850a98a3242a2835c17120d5422e0b9908a8b2f05cc2cb50638536418a1e3c171078d47862c9903aa037146480d418d82de06321bbc36106ed0df61b0837c8ceb111c33a40d5889203520c9c171032514c628a85308a5f1454297452d8a2a14b2295c5150a5511ae221846a88cb110c2324469888611a21eac36507a90de61b0837886f70d841bd44098a2e1022299c5150a650e561b18394837705cc0dd440b8a2e102a203c517080d103628b840c881f145c207474f8a321d3a3a3c5190e8d1d2e28c874a84c705d4131500582ea40120a8c51b02a1052e28d814aa023146c808414d8a3605320a7c51b029d1d2628c87488e9b14643a651df8df64282881c6c92205405e28d9016a3bb03dc087511f8dd21b9c8b886c3223d054e28d8152a3b7108c2f38feca3b3475c50583c306ce474a8ebc38b08560f128eac6050bce393a8e9c5e723a30f2c1f051cf896e16ec372514da29a1b5a231c4430d4a118a858c6cb21614736352869321d5472e2f89148a1c30a141468e86a18f27f4187832d1c651f9e28d90e08ddf1a1c86345238b761274281850d096e148c401884b0fce10f422986770d0e27f416c86eea3771a1c8dd51c9909e1f5640587d4a18f10f4281830f218d470e3f6884e8f8f1f1c3e75117942a283c2868a170de6445c8e151c7893e471288bc6b7222d471628685231006212c3f3914ea18f1c5406e90c6a15b1ba437686912159470e33b86870dd20b644fe51c1a1860eaa8dfc099013a00928ded12d133d46ee281830f216546e62868522a36f267c8dac11b227546ce35f86d6a3630cdc80c51af82b204428d6c11b2219426e28a8159213546ae1999132a3531a7437451a781ae04428d2c6ff0dfa15623e4c83b0f911ede2fb91a48f071edc3c151a58be215628d1c0f902aa043a8a2c5072289468615182af0221467e36c883510a7215428888530e75467628a90a88f5320cc3d450bda17a11c42379018a3371a7416c86e6a1ff146c1c5842b21fd44ae257912a8f8b1f643e24451887a11428ccc5cd22913f661b48fd8a32f05848205119895a44628cac6ed0b161262859c0dd2165464e36286e8a3230da41d5518f81ba04d2805c5132312402c50b832f2141463613c827302691d5e00387ff0ead44ae354912aa09f05cc827446788861424233518b886e03128c4c513066a402a8c2c4f70236144c8c2918790021e1642a87852277144c89d5185894a148a884c38b2211460e25c80c7018a01b40458041007a0efc24a810ea30336440838f368fdb202c3f647d990aa1f628bfc70106421a74397517b8a221aec8bd479d82e61e728bec50722af14540ac9156a2f7184c324873f22f3436c41151778dca440c8565175899a12fc09a5119888644628b9c43d0942037434284fd08a520a64158828a14f121485351718d8e16ac372515d89ee143434d8a0d087a12748ae85a90a41457633b869b22ba2832231c37108c5446634d9118a257110c284912aa2df03e40aa8114a2db110c89551618dae21268b08848a033144480c516ba2aa1b5a8b4c6770e5d)) (q (ReplayFast.packedGroup 6 0x24d45078a11142a13d487c8a13094a46e440190c90f9e023c30284230bce36dc7f691d90cee1c6c388812f258b13241f351d9895e11a41db91d8a1f324d45078a11142a13d404784af258a0b84504851f1006432430285e721f23ffc6db8fab0dd20a1424b87fd13f94b263fc87c923f54b1e08d8134a58b0b845078a11142a13d40479137084643e442792c390121492960c0fb24a1472e2fb91caa57f0f2c3f952bd8906125c08752bb80820de295cc4970221466e2de919aa23f12ec170911ea47301042be837ca45f0e0c8f85133897616f4291c2e10dd9023e2918a09141e283404780d721a1436612a81b2a1a313c424e841f06d248ba856c09f004938862de82e10dcd178691c8452811f148c5048a0f141a13c424e808f083e0da429088030b4e113c2f08a130d0a27f4341c2d5021917860479116875f01540c943858da23882047ca0f0a46023c1c24387822603cc35f877281b70b2c8d940d98d8a1bb2047ca0d201a20048268a0902aa24d44cf8683142a1784509841f141a403440185a722e627f408d88050f9220048268a0909e2127445288a1215a0da422883af0756036c06c8477070e04fc02f8761011e1d42856c2d504aa200c2d38a09141a166c0d9818903160df41b4844f0da23e72341c11b093a46ec4fe868324aa284a341c2d5093a228c45384bb226642b486c8a16870b148c5048a0f141a13c424e8a110a3e200c2d38683141e28342918a091422434450992b9070a043295cc4f10a3e20143fc849d25594ace8728520a22f0b8408650d1a22e0e1450785231412284425d92b321a14ade37d92b58d8a1d1a959ca0d09e2147c400904d0bc224d288bc385141e148c5048a11084a2834278849d142a147c40287f9222e284c2cf867f242e1b6c06b82cb0219445e5088a0f141a13c42918a090a3e200c2d3880121b60e1424e84bb2566267c07c82e10222035c229912f222d4ace50785231412284450684f10a3e200482691b5126943464cf80f920170b8408a4385941e148c5048a11084a2834278849d0a42200c2d383850d07035c33dc36908a1178608d900a870b434449a8a0f0a4628245088a0d084a12742788521100a1f2440185a70f9e200482688a5114205544cf811b20160e1450943cf8902125408943858b3e0da41d78451089e0eac01580d90d0619ec1c3838500be1d843a8853901020f3c2f083e6a5631b0491250d1a1a2283c5088a150a4628242128a0d093a13c429088050ff2284c2cf867f0d7e1b4a868c935141a283c24e8155133e046c5088523141210942788521100241348689250a55f16dc2ac52ad85961afc893525189760b840894523a4a2148c927c4372499148e92885bf141e28348ae8523020e16fc21b8255078206cc02292418b020dfa291c9350a4640c28aec4b9092a10dc1e245238a4628548ae8a1305960b544fe86bf214945762df84b905c2466c37390df13fa124c8ae84110789148e2df84b909e212742918a130cfe4904806836710060f0c2d3849508a645cc06b89fd05aa40c2291c5bf09e21274170852301ae40342d4924ea2671b148998335142d4aae24b8114a5531f7c40352a781f20452952c47707e54a8e20a91f0a4a312e45078a0d09e2127449a92a3142646e44008803209a169c8b989fd05aa494408a91b781f246da928ca0f1422108c0aa899f02364a8c509849d09e246e440185a7100e20a440087d909724a9406b845110420d9c03f83df254e10ac50592510786166c30a8644a4a31f6404b9250a54f12e41df920924a2192c046823f01814a960aa899f02364a8c509849d09e246e440185a722e627f416a8801209a40c4868c0f321a14a8e278849d05c217048dc88030b4e493c06b845308a219dc1b391eea543125435f83c30b361b4a94fc32f0e91493e9279030a53b1734301529b895240aa94cc4b1086614ca94bc3670cee43da94ac5bd0dcd4a4e3ef885b0e7d4a462c38626a51f45ac229528d80820dea945c3f122861ce2944c3c907c14a1e24b814ca50b0f9c2648710a49f12dc24a84970786493c37552838fa61dfa940c5c10b6e0dea93fc7010e5549d637986bb24e949f619f927b8e0e1d2293cc7df0f1543c602990f0a4ef1bcc39c52758c221ce2939c5070a5549c68b9868522d549be2648738a4db413486d9147a28e4622935c6f324d31aec39c42fb85f613b2933c43d078a0f041c083670eb6169c22752658a8e1aaa861d0c3089d498e3ec83f6a4c301dc8275249866a492486a525f8d761cea92ec6170e7d496e2ea840307a949661c58408a4af45c48d2872ea4ab0da492051338d6e1b14899525187020e2c9285133a266285a927c677249d494e35d91328feb0e0c1f945a18b421fd440b5251a402282a927c367089d493612a85bf018e03141e08041249701b4045524990ba491e3c68144a48b12cc2955243824a054a920c4f10cfe40342d4844e8e431c84276523f89ee46e408d923d9002413409f523b896e17048eb52398b4e200c8dc5237a2860fc291ac36908a20f84919c7d30fd548562788685242948c61fd84eca45f11442d3922d900614828e0c4f906d24704228522b8c2a20b61f886450ebf1d7c41647c787561f1c1f0522981fa0092913c6bb244b1bcc39d5223824a052a910d1750e2947be25b85c123de0f0a90fc59b0dd5) (q (ReplayFast.packedGroup 6 0x6ea940d26d1001493e1b284eca4670b3c0d85209901240328fcc4f10a4147de30e8406a3b3439480651bd85fe1cfa8d5c6c1235546de2c38702a23b1bcc88e515d892e054a8a3c5870ae2156288fc801209a47b286fc5db00fa06ea3d7c7af0f5a1e3486cc859228d431e2bd902b807e06322dcc5b10b72156250bc5770d6128562bb8a138b9a1562508d0db20ad28362e086ec926b1f043cd48418c42187c2ac46b9a1fa43dc39580eb2041048e3a387490c160cbc42083f6800f001c25a86b9205624d2051c1230146052a505c59f094e1aec28883cb070618441f887dd0fbe228c42d84c50e71282608d918893fb046c0a049358d72001c25a8a0d233a285449a8a0b142227f41968687061e3f2c35785d705c23ed41b48a090b82403c3764a119416001c35c84b5233a28542998a0d01d210e421a8a110c0a28241bc85e7141f0da47ee4a0b800e1ae425a8935233a2854506868313fa0cb418780dd1b51267e227923307d5229e27c90252466113a3eac7d510b9229622791550da5228e3fc87730db203cc165811491430b5408a48418fc61e3c0a146bd81ea4484360877310b11ae60b08006870f141c8bf40db8ae2405406cc5470d59032e2be8376811f03d409f40078196229c451808f070e036c88f8a13225627f400382cd1c49032e507893509ee229c451808f070e036c88f8a13094a032c33b80d88197229c451808f070e036c88f8a130d7e032c08180eb01ae1ae450784a50a12001c25790f7236624d427b91b91002200c86d877b237a285c3808733061245d4963873b133e0cbc80840cb941e229c451808f070e036c88f8a13094a44ac4fe8509095e43f433b8bdd011e036c507893509ee229c4518387223e284c25280ca8d730e1c003924e875b1e3c42040db800e023c2578a0f142a13d41d68a09094624d406d91b9100241348db811101da431a337d2c70b8b40a48dc43ad942a001c1c3808f095e283c2df893501b6043481780ed092a125c4fe832d07860c3c2308e1b0dd60b3450940db89ea0b8416a8a1313fa129434080d981b6032e41f88092371020633786ac800f283c8ae8a09083e023c06c912b21be03ac86c86a5031a1a4c33b88a711460e1c49a911f1426283c27b915d1412128c8dc880510061dec400810701ae27f450587c90ff2413445288a31142229c12a81550366267c2cd85ad02364b2436d86d30ab204cc1b5836d04ce11e423a84730d7a1ae42e28081027e032c1d6875d009a001a86cc08f095e036428490f722ba437c08380eb070e0dec82f857321b146ce2fb837aa23f142434d911ea2bb437c083808f01d603648958387095e118c2df818d21b1437e507893509ee0364047912b13fa1424257911921fa284c33b84a5236646e206cc08f141e285427a90df1412128c8dc8801100641343bd80d9142624d48db915d01ae03b44fe830f22ea42ba8aeca1521be282450784a309ea46e440287f901b2284c8ae808f095e044a8aec2d501b61a044fe40d9941e13d486f8a09094646e440190c9070e023c25782e10b7a036450b86f3126a1b9c33b86a30e2a0c3c4fe50df941e13d41c3808f095e16fc86f8a13094a46e440188050ef61fe449a915d0ffa27f41878681215e036c8ba80d70225437e1c385bf141e13d404784af05c224d48ae87fd24a227f406b830f14161dec401852521be10446e0c4930789282e9638155133d0e1e507808f23b224d427b8387225627f45089281142612948dc88050ff2282c33b84611b8247dc50482cd23f147de06d84af254240ba6e0d1d9020e023c07583872256282c352818d08c219dc49a8a0f142213dc9408a13094a46e440287f913fa370416686da9b83166c90480bb0365282e0478935141e284427b9281142612948dc8805070e44ac4fe8509095e43dc1b38423141647dc5044a0b941e0e1c0478509225627f48ec80d701d624d427b9281142612948dc8803095e43dc956877b08c60634505902f01f2267c16692c71c460a246e04a0b870e023c8ec8935141e142406b80eb142213dc9408a13094a46e440184af21ee4ab42118367100a1fe43e7877b1002436c16581030d7e1b642cd8a0b0bbe18c48de8a170e721bc439551bd8df646f43994a0b87c20f2c8eb8a0aa37b24d427b8309258e46f2956ca1108460d9c3e7877b09ee05544cf92c706121c0439985df0af20f841bd860307920f2c2e68a0b08564a261c58406a3ef0b348fb5281941e023c8ec893509ee0e1c07580d70a12284425782e10d3643dc9448a090a3e200c3bd837b250215e437584970e021ccc18492c7133e05544195289811e12bc1c3869b23b20b84075912b08c617040c686eb0366125c249902f01760f12910c0fb021d47665078a11070e023c88c8a13094a142425790fd0cee44ac4fe842309e614848d9c805226f1fe45eec2cd23650e1e508808f141e285427a838701ae03b4075893513fa0cb4187913714260b845ee8a090a3e200c3bd90c923b219dc91051d99f2e1b9c7e585b70506063474c5137861e13d425286812372200c87cc77b219248825eec4af05c2170489b86ed08c2403a1c3ca0f1422285427a808f095e143487c8a13094a46e44018805100e1f3c3fc882923b22824212859f255a18142f38bdd1fda191421d860b021a0f3c62f838701620e64944840ea3b3) (ReplayFast.packedGroup 6 0x1cb2749c41f2459285e18e8a17277139ce7398f431cf6077c66c4e739ce63a640ea8cf89ce7074c0ec8cb09cc7398c77b8e93037e3cf2731ce730382074c7314e739ce6071c76e4a17848a285a824c1bb26d1285e8249337063a4ddc9b48a16a6ef1bec18e93cea093412499b86fb22820c7496a853d0d924ddc0dd801b05b6098c0c581aea76b4ed47348cc703be3bf29dad3b5039a071c65853b5a76a3a629ebd3d71d22072467953d7839a071c65453d59dea330c0ef8e60a7a732640ef8dcea66f0c748a086fb0e964cdc8a45199a7a6466465f81cb194946660e89198a7a733d474a81c91df14f469e881cd03be39929e8ccc5038e32aa9e6c1d11f71412618e86fb0e96412499bc5cd0bb24da43985049863a450436586c90df6452482490130e621cb426c86a7266d412637d9141090641243a5831d0ffe4e0c16d8009002a4f349e7c6a726d21cba9e6d141092e120c9e5c0f102254f2605580b908114f1e252842325f94f1616792cea787007c008808aa78324442cf88f2802f005c00c9148a77f0b441aa4c7d806e00ec0198c7ca77b0b3c1228354a7770c7412993b985b60d529dbc15702994b9624e92e4a76b33e40e48efca767058c8ce519983c6397a50bc31d2282120c37d874b23be285c398904923314ace959813ea7633ca479b826d04d609a47b68d91262a39ea824c5090d4a412487b5029a05204da9d7c2771b754eb673d8cb103ba3ab29d5c2691b9d4ea61348e68a74f3c047a381bf038a070c74d8fd1079a33ea97dd2fb0db11e1608d92c70f0a1de272dcf291d0a075c7c74ca19cb632840e581c919bd328674081d11941396e7748e5b03c632ea9d1d3a3274e3c940df8e80a74f07140e58e6aa74b006c07853a39dd23b540eb8e5a9b27364c9d18e83050a35b29d1c2830502366a6c9cf731b260a3473e53a1a74232840df8cc8a2c712848b153a18392070c735539f99763b540ea8e5aa73b00f407843af8a02020c09c413b8b260eba098c131098204ea9cdc04500494e6625291b8a72f14242fb86a50e554e561fa84bd0a414e4e3a5874d0d961c0a9c8c5bf08514e3e27984230a41130e2618772a71b05c40b781aca717166c9a353898d7e26f29c3c043008e11929c2c53d0c4d4e0e0c986cb0b261d3a97bc0f50d7e129419a92f726a94e0612880c4a6ab4a048dc51cda39a4d54331537f8e624d5439751fd9eb202dc66c42c5894a10948fe912682d305a40b682c4a6fb179c2f58a04a5eb4bd4401537b8cd6047412d5379895610a29bbc2fd060204a40dd537589ea14829b9c17502e60bf29b8c4c907e11f561e5861107ce1f5439c536f8ce24db62bb86aca6d70d3c297536989ae136418151bd866a46f45045367886e4d962df83c4a6c71e3450445958b2a064a9b0c3d300494d7e2e883d4a6bb12ac1e2535b837617642e98662a6b315142e15357807a010423252378c2e0e0c1e592370e811fde07e87f6a6ab1bec8e591f2a60f1f7c23d50338ade06b23fbd1bf02a303f40a8814f01fe40ca1e6c03f260d0e268ff81ac80a3130c1e583cd0fe21fdc0288388a6a701041bf85790ccd42e638390b8a6a31ed43cd534f82364d368c3900ca3b303d408d833523b20502916c36909e240943e7922ca69716fc3325349a09a46d29a3c485092a0f0a090c54d0d6103f609080fd0299178627885e0a68b09cc1615343886e031a909c1212425212636b88490e354d062d1933f80c24cf63b3881aa677105499cc3cb07e94cde0c9801504c60c02938c4a124e14cd62fd8730942f450437d86c90e5e285c398522981fe48a2859c42107960e0c8595333885e14c28a5c0f522954cc607a838306624b32883c61515a90cf619e852f090612148835287896210d41e2433d89b2135c19e9287067a1d22997c67f22d54cb625884350a654cae1b48e3aa2d745ac22753298a9a180a966c097259a051a4cfc4f906d2267a862d0c508a54c9e7f88f8504ee3a92992d0510edd4c8e2f68716a64316fc21b83c0a63f1a0433f8a5ea6334c64990931f1db2077c65c5321837e07540e98cbea63f071c0e48ccca6334c647378c9f039a396298cd319193a076472f531d837e075c0e98ef8a637071c0e58f3ea633070c0e08ca4a62f151c358531580864c4e2bf818ca623167c8bd530f808a0dfa986c73f2617437429043bb89f2114a1dac3bb076a12622c5c58b0b121262984c4f108a54bd63e783e6a5ab15c496a4795838e074c771431782f61e5418b5113a5ea4c248898f78a61309cc13b8e98a5eb3ac497a8fca90a7214c29053078af6081c0c6528f89e24a3a982c9e5066a2bc2981c68509f24a3a980d1c3213d4bfe340914d8de6453439d52fd8dae4bee85185208e33213438c48a786d2229a97cc1f70f394bde26084bf20314bd61378f92a5e7091410a52f183721562977c3a51c7510a61c5842907894bb627b92eb894a1712974c7490e961b248e590eb25cf1a9c396485390a620022d4c5a922e54b9687291f8a5c7413450452e1a5520fda96fc67f0dad4b7625b85bb07794b6e2c68192a363046c8d852d994121e3442e83350d82483291ac49f246942de0a090b708a54b5e03b8024901701dc40552d58ade1cb2969c5830a714b4637986eea59f09441aa506d8ba641b2966d27907ed4b2e26a852aa55b097c2ac52a180e2)))) (q (q (ReplayFast.packedGroup 6 0x92c192835a9fc70d842a98541095e119487b80ed0d593f867f08f510c6a3f8aa11c625080d50866c98da304d235daa0fc625081d13ae2758730a83b185430b8918a78f13cc9e3517b848245ea9e0d3c1121d505e21b925ca7af0d841b184b907854f569eb93d4a82b11e40a0541384a616f40d853c586524bd6125835a82ef05dc8cc81e127a10bd617a84eca5cb1c043984b9f89fa2e7a96ec36101ae12bc23248ef882a107c47752af89e610541e592f523f149761b0836309720efa90bc43120b942de6658ceb038a32f282ec36506c647da814c5fb06561cb2749c36106c64b725f2c4f1205247e25e5c4ad08c92ef69728140973f037408d90b6973307ac3014b8f8d3a12ec16c9192971b0da44644b8991f20da44864b87863e2e160c182b487a7026c1e9840897074fc42ff85cf0e8d2dce282846488c311841be471b8b5e4aba389c713097e1c6a5b8c4b521512da6252921696cb13dc9aa4b2582362c925b0c52521ca050a5acd2810a492cfe3c7885f24b92c7658e8b3f170e074c5b04b3f8382505a58ecb9916ca071c5c24b1580822c162bc837e806f2c1401b8007162a2c7459f8b9916ca071c0f08b8525f22e7a59fcb05006e001c58a8b1d167e2da40e081db16c24be45b84b3f960a00dc0038b15163a074c0df8bbd25f22e1a59ecb771792074c5d34b1585aa3a4c5e54b0589be137458a941516092c8628b851b0012002c0534b05960a2c8459f80af16b12c165b98b15171a2e0c11a8b89160a2cf25c6cb73162a507ca094b83971a2f0c11681c717052dce58a8037000e2dcc5f2823517252dce28b851904a618a2598cb3103be2dca58acb21278a2c525c1cb73032a2e0a597cab10c2e2a4258acb5f006e095405a80071642137c26e84d106020b545e58299053a2c542e981bb00262cbc0d7856f20b92cbe26e84d1032614ec82e4b218a32146c5af834b06812c565c78b21162a0784597541b82ea05cc18252f980e24be2a04c6c12811505e0df8b68977b2ef45cc81d716d1504e5e48b93039e2f82a08cb9303922cd2992c66b04b52c769928b1d1642074c58a5325a64a2d940ec8b68a64b07540ef8b98a55b078c5f05045974e2cd40e18b929d270a6458c4bd9894e3a4a5e5c49108fe044a5c7cb8f03c6077c5de4ba380c22e6e3b38798972b15143014b8f96d207945b84b8b87961bcc9ee4b51938e0da44e14b439566185c5494b0586962d4211cc25f0ce906ae3cc876700bd00de11c831f006e01fc0de826503064bcc12282cf041606ac5c58b43160a08a45f24b0596ee503c3cc876700662e045824b8ba81a06a25c0c04d00bd2d0616991a8961b0e5c21d4239848e2e040c1831f006e01fc28b851b042a082c16a8b0d0356006400f80a705e608e2586c5d302ea0b540d481b30ade1634956423984722d020d5d41d282606aa11ccb0d044e08e2586cb0d17352d065a08bcb044a2e8a5c0c31f16312de63358688969f4c940424b3989ee128c9aa4b1989be137428c851b16312cde3b88084964b1bcc85e4b1986820c02586c22904462cfca068b80806f0c7c01b423d9632087c5924037847a00dc0c18b0d047e2cdca09941703592cde01b8be4961b08fc106820b0a2e146c586806d014e01540548b4f042e2d42586c5170a322c348228b791672085c59b4b7984365042586cb8d04362d020bdc5170a3218a201bc23d28362c340bd81f704ca00dc0de8229168602b4121863b0c6a2f620bdc23d02f62c325a2c6391613160c2d1417b8a2e146c10e822304522de459c805500da029a01bc167037a1e8c828817d02f205ec01680370ab615ac2b48b0903ee08745c58b45171e2df6230930e961b08f411f81830416088c1148b19281a2c3211ecba7047a2f341258b3d8a32146c1a0423d8306137c26e832f0606508428c851b06660cc44e882cf172a0afc5be940d28262cf411e8ba2a84307ac0f485190a360ccc19892f313a108e611c8b7d281a08f459e541f8a2e14643288628a83b145c28c864d0c51506e0c18b76a83318bc9f854138a2e14642ec9412a82f145c28c85d90b0e18b2099c11b09ee04caa0ac32f060547e624e91f8a827164c316541184422de2a07c03302f1503628b851b281701dc02a80a6a81303d419a87af0591501e25d86eca80b09f41408e96a80700b480154018ba607ac84551058b9a164c3279104a7ff00cc80153fd8c2e1cf29fdc38308320fca9fcc615083a0fd2088c4b502c604429fbc49724221d1a9fac67104c54fce2a3868f20293a069f9828104d63a029f9ce8904ea3dc255bc415083e2ada9f8c5cd0bfd4fbe25685090d3643da4cfc49f133d4fb62b785770dc94fae25184190a414fa62519374a7cf128c29345ef8aba17ba9f2c43127c7093c33053e180aa4e0a9efc4a70b3e4b229eec41d0c224f6e9ec873908de11d429092a907e14f6642d885d0fbe20241f8846d0a414f3e30890b30d824a4a9dec4af01d6043a9ddc4a3084a214a9bbcccd1cde078c79f51418b6e1baa824c5d30af607c43014e459c96381c31f8e449def07bc01f808a942f450436491df063a4ddc3968ef7142e150437d87310a121ac42a7801f277a41229bbcef7142e153c2a0831d2776180c12293b8a6d320a440353378a120dfa00ec00f003a022a916c3970b853bde0b9831d02ea0bf276ec5790afa) (ReplayFast.packedGroup 6 0x13d497ec4a525f94246232909121f95516a868712a86f025ca1b554389fe1c5c26483e0aa8310dc333553fa68643c4a2b46db8b3e129c3fc86db08ea44a28fdc42123f554f625a953b887214caa9cc6811ca554de2f3898aa4031054900553594162a2aa96c2cd149d53b6a76952caa670da4a96553194922a0c35f9464a3f713e41b4859f23f554be1668a4caa5b128427c844eaa5703ec83b43e38fca1fac86d87d307c61ceaa91d523263e29b2a94c57906ed47ee25391faaa4f1afc4245525871610aca234f7b9ef636ac13a8e9aaa47099498f868515c51a9e35386950ab154862169204914b1284452551f8af21cca091c097024546462109190aa3b12c4213852aa3f7113c3f585a70f9620dc8fd551b860654662ed83d4aa2f47241f455158a76189aa73c4a9211951c6a73947114e541fe1b1907eaa271c4426483e894cf1a0453352858f9e4324942517b866e45eaa78d42920421cca94bd1a529e11f263b687628db71fe43e486db252e0eaaa88c5eb07cd543e1e5841707c154361b386772851542e2178608aa1306fc74c55078ade170aa82c3cb10e11c5633f8714aa070d041815501866e489aa7fd005060953f635285fd0e6553ee215901ea9f3167c2108648a9ef1bec99a54f5882e025ca3654f3882e025c0a3927928d953c6398872f0d26404aa77c59b0b3e2a0421584ab219553b63ef87ea81b314ec06c54eb9f2a0a1c74554e98a82154c35654e7a8e21a1457454bd8a7652f2a2ec5490aa61b34a2e54e58b16170aa71c1a920d606ca533c67f14cd507e2a483630a9e0d94a0f54e181f6064a1f1c4c907c5537e5bb8b4d04ea2ec2a6ec2db25e9490602392409fb3167c7ec5307a1660e0c98354db86ee417c2b981b2899f0f2c1c18773099d53662bb8b98a9af1ebc19a82c2a9ab010ca4d54d38a86154430154d1a1b6438283bc38f20ed4ca629f9328a99f074c75643eb82de05cc10543e587ca12f41f554cd84e23dd2795cf2b04e23c72a65c1b30352163480a547b867651ec29754c9876e482a148c0d10522098aa63c4a122b553162bc85d10bfd530e3028e4ea98300ec2b6836f0f7e1e640be830d02fd52fe2e985fea97b15142ff54bb849a0d6aa5cc70f1fe952de21783d4a96b14f42a686aca96752849b654b18bce3932a57c2070c09524ea509492a95b09a46cc54ab9ca2382c31c8e48a953080430254a788fe13b2a52c67128e5528e2bb857908d5528629f854d0bfd527e25084a715714f661e584150c2e4f6439f549d882a149a97fc2cd25fd526e2bd818ca15b026c856549984ae0d62a4bc1b7060552562f6830d0e254bfe35d92fea92715dc35550d98f124362a48cefd1dc6074c734425b8192096a1a4c3491c65523e37d8730a91b0cec80d548b908e436c89051c5894a13cc34291c4a91317cc2ac435786760d5aa43cfbf1e1a073c7f65485838237da167c2cf06a5520e29d8192a9030cec1aa547f882a2a3aa3ec6f310a551ee241927aa8f315e4987547787160f4aa3ac38b288d0f5e86485a709fe128433f844f07ae21c2a39c57f0d5951c633f868114c10f5e1eb8710824314f4090546f81ae19eaa36c615267151ae2588427219551a638b92c5897e4b12a33c6810bce1c4aa32c2cd22d5518e2d685b50e05518673a931b1dbd517ea2f86810cfe2912a2fca4d0d0a2a72a2ec363088a1262a2dc5eb0c8d516628c84430a121bec8045457810e022401251dd895e03948ee54558826107c4bb521b8942486aa29cf610cae3d9aa28cf9d1f560f7c677425d84ba5132a27c47d0916043aa26c0f701a94ae624192b8a89703ec02e5449871e0172a23c3c5077e51162b9837ea2a312e408750c389424542438c43d09f21f0a2f2c87110e60092033d0c307550196076868280030194000806686d710842f2836b07c11b5636a846f0db5510e35d938b8c221cfc8a19338a437486c36d532f894219fc22786db06ce4e2a44dc89b113a00928b5c4a709f20da4342916aa4b310ac92c47d18796179c2cf87d0905b179c2cf842107960e0c41652c989fe0da499747d1894e13fc33f836925921f441f054418a22436c3f884c524bd50fe217852d0902121420484e9029519ee27c867aa4ab128c92a51278946449a924c0f5249148562529214a383127c8e0541385ba504a5ccc5d31731438636090e0956f108c55b5405850a501298dc1bf26354b1e27b92c6a86b1464a1a4327864e50ba230c57d08c14ede07c93b6a7ef01649fb4ef780e23bdaa1ec4b32325204628c881082fb059c0be415781f2055a5b9c4a916e54ece25a93b2867b057419e531585624c52922c5072489118e2558462a8730c8489f425f84be440a9b0c4a1287119be06e866e87271034205839326c150ee28f8425100e20a4325433982c64a6a0abc157067141de221907687e310641c183f0a4b713b403c925aa2c31aec8b0909e90770f2c41d4843879613fc421483990720f82159c2b9056619c43555439a3761334377466f89e21274337543787964feaa1ac44506c612ec3628498a867103c21d543186c20d8c25583bea85f1a74396542d9e163d4c0e08fb8916b50b445a867f117550b634286811215431634390c48fab105c3ea542b90ae432484f54298952141487b542386ca153c1b18549085e508aa13c36106c612c421a83bea84b)) (q (ReplayFast.packedGroup 6 0x1dec4ab804501ae4b1c1bd83092a3d485690a8944a593108ca3f522ba4562002955c4f3094a014409e82550c1a230445f8a41059a1afc9558a7f260603744ab52ab8df6142425786b90cee473420892fca50f105499c9267a55214828cfd10321d5149e293919f00a244ac54b8369072e0b54aab83791c75203e82690db2882051c39f838107060234305880f1519493612c82c8a43b120c955519f8a4e129c89e852700a244ac34180d721a2256a8c5c59b0c89183e82690db028e1cfc046860b0c2253ec54645278a4e046c028912b231612e43079185154203d416a95572a4a1f8e3f18a8c8c1f0144895860ea317149c08d805122562a049a68a7e8a4f0144289918b087a12848cf895f12ba255c27c84230a4e200440188050fb2169c3fc80f50d7e1fc41c0921d249949563088958a43b12e4250921ca49b014425c86bf22561b6416595572a4a43ea90ec59b07861a0c1b380d708a1467e028912b0c1e255a8c5d12b12b5456e36c86d304fe0a1409a459d80fe1672898c4a516c904be09783e488d743f423584ab20bd43eea7a8958a1e3106454750a580a210fc4af508d808603c283fcb5f09d9410e894883521b6483262ad45701791186022846096d3119490e90fc96bb0e0c9f388010fb24a8a471c6bb233d237e04b94428fe716fc9c6875789720dac12a934326ce01b483f46f7804a41cc80484ed00f202fa12ec0e304b919f616a87568c1b1834307c437264216fc12a9353018d012625c80eb0091183621b84430a3212e41b59365272255ac8789459014d167605e80c7011a10441f94441a1ca203221fc50722610eae35494e686db04ec0d6436b84aa462a04acedd06fd014602888e511c2025454e836b15560db4543859f0cfa12d48fd842128be0b543419557022a035c071849501f647040128383152610bc1e9436d80a2025454e84b906da10d482084ef0b3a2da4a2f436d80a21afc04a8a9d154a0db4526952f21490db60288095153a2a9407a84a112c6046c8068b6510022acc82682d5028240bc197849724f50dae028836b2a7a2a921b5c051012a2a749a78962812b014446f88e30a2619f43048411086a10e42178a8715562a4c4b184a70b3e0e0c1e5850101ea1afc37b86770da620d441b883d0fb21fc43e787cb012348bc1f9843f08820dac1d5860f0c1a024404a836c8def1afc2cf84a7095e4234a1480ed06ce54bc1d59043225119f60288aa5230a258a33cc6291ca10e6e06b810c86bf0cdc0a140518cfa014428984ff0fe60d7c21e867f09421bdc33c91fb06d254c422780f50d7e1f9496488a50fe20b2c1c1839f0736555c5478379085e314237bc67f09fe167621a84a1087a12d428980f50d7e499c37b859b0b3919e61af84a10cfe1fcc02884b509fe2a0c4ab86790bce0b5434180d722b61fa442687130622001c3abc1832ab90d7e3f984ff0cfa01444ad8a990d7e179c5ae8a7f094e1d5ca2f835f14891d5e210859f0bce231c46484b505aa555c341811501c6125407d802518aa10bc3ab4c5588420f4c3abc75715152da616a95572aea40ba5aed32d00a11fcea9e80508def1b5c36982cb0b3640bc24a92868cfb4a6c028467989fe2a0c52085e70d7e0d7e18782c5859a2122028c6cf00a20b1454b867f06be2a842f3955286bf01441628a97094219fc21e895d0a06144c07a86bf06be10dc25c92670b361b4c2cec8a5106a0d9c3f88381077d0d7e35f8a97094219fc21e8a8106d24b2422788a505960b343f2859b148e1fc43418255073e06cca6d82b118a90b1602882c52af213d4252895b24aa257c25c84230a422da4401880501ae169c3fc810f021a0b2c99742c580a255e4162408f811a023a162c4f5094a144c4ad92550cfe10dc25c80f50d7e16fc93342bf813e515a0b4d1dd00490146367958321f649340328051148e179c3408e4f2966394a028c5030236144c2529549100241342578b6501ea47b402882bf059654b46f1870727ee0452028cb5d094a552440286bf0ee60d7c3fc88010f56307c0b482c50dae1b64000867d0cf216743b080510a721bdc3f95585861e519aa9fc5790aee43da926d0fb2b0655e455050fb80ca560c281811b088655e446888cd148e12bc07a910d061e1a04553851904aa477487d8bdd094e2a0421b918b249a4d94a9f50fb823620d441b904d0ef643ec09f558392ba1294aa488050ff212940328945258b1a045ee47e3a9ea025c3f1878f027d48ae3ec94f48eaf0f2c1c1922a86db0db43ab5283ab02555494192c4ab03140cac053658926120c9b25581862217b4aaa915f0e2d55fe12380bcaafb0cdc544525592b649544ab557b848e001aabcc4a52aef55249a4d349100155beab7883eaaeb1254a235573883e29faab8c6bf25f942fe91390bf298d55be404954eaadb4df4727556b84aa031a862c4fb218955a62ef90b703a2077476b5567861a554296fc4a125bd559633f91faaac700b40bf5561930e0da44b8425d824e0972aafc4d7060d5576123955b822a55660d981a901f64b6aaabc0e9021955562808083026d06062b68180aaa7393ca498e52aaa317a438954ed86d253b4917550d87c25434388404986e64d5c9c38048a8d31dfc3c187d310a251a2917c413245d553e2529548a98f13eca63554d886a1822aa5c06d018d552627a91b8aa8f) (q (ReplayFast.packedGroup 6 0x4882451c4a711454e5620b8a0a8d73142435c535384ca4ec291bc413246d4a3e250928e8d7b144435e50d7a6e6435a9a6c29b268f19c43595303866e184c98153438b26426299cc0f520314cbe8278306a607200439ed04d21b61cf439f84cd282932960ee8ca4a5871b1c3764bc38d0e559a598cb3117854aae38d81b2a53f15d4949c04303191cce98a94d50e65493e2bb86b2a48f1c4413f8716a42b1bcc38b51f3866e47ca8fbc449088e098a8f9c6f327fa47cc42e8471101255228f9d3fd10ba025c92341338de61cf2047c08f02662a0a047c425011d40663609018a39717a438b51c5a58621728e0c33727f946ce2d986e6a30f15ec0c18602a2b7163c3665155885651da8a5c4b9268e044a892c445249d43ee0e68ee2a1e3167c32250a59cd23ab40e88cb098a313d484f48eba04e1c5a473c5e91f8d237e7df870f1fd920f63dd8816901f1e2c82687df10024e523e5c43123ed183e05b80b50ccd1716342917322aa1b52293c11b09ee461c2904133884a43c2048c4f70b8a04ca047c41d14f9014616a9556802f005c0488051011e141c25a8b71087e14b435f8411085e149ca328a9f2a6a2a62293c08f096a005c0288b710a0e14b4208842f18a2140408d86bf094e0244293859f0c1e282c5218a8b0d060da407a833501ae19ec3f283e3209a01fc0418147000e0234abf460f949e2a7c54a860f0d05149e04780510a0e12d4296842f16e21afc21f8017094e024454c8aad151e292419a80f5070651043f2946f0d05023e04780910a4e291c4ae8a970db70b3435f92708c1f0e0c06b91c0873f1a148fd401780a2005c28384b516e210fc820852d15122a0c2178a7d12ae046c07a833529e50dae24580fb2249024646f8051011e0e7c257836b0db62dc43048411085e3144280860f106a20dc41e87f90f9e1f2c86c87d90d7e129c47588e7155a2a54407859f07060f2c048460f96e21afc89590fb0c1e0b34894460f8236129c1cb8a8f01ea2f7419a83830cee5104a1494e70ef21c0402280d70c1e429287dc6bf2a5a44a4556480f8a26452c54a46db86d6023c46f8051073e12bc284895d1542046c21082cd0db61e2441386bf094e167c36c88350f5603d41988147058e088411d94f886d7023c46f84a7072e01441cf84af0a1210fc4ae811b01ea1afc1b58aa7066a1c0440788350ef22f7433b90f721fa01148d980d70c1e1cca407c4a7101d0dae0478051087e257408d88cd11a2237c2538397073e12bc28486fb06d61ae495e91cb0cee035c3988bdd106e1dec30748df80a2142400b8b71087e41043048a8915061044217833511be29f2852c50929e131468528965141625623f1c30b075d183e1848323075e001a1b5c6fb095e14241b5439f895e14248958a4716e210fc8208609149e29245208411085e282c521408f873e023c28e8017083e13cc8e284a50a42200482691b512b50e7e047851d002e0e5c29384a50a26291420f84f3087a43441b480f50d7e148406b8801100a1fc43fc83831486043416591290db254c41cf82550862314495d80c68b5316a4806408f8a3a005c1cb84a5083e13cc2908803100a1dec3fc860f0fc61afc87d811b22b6167c04793551559023e0288701095e12943f9850921ee43f402291b301ae023c39950fb894a4d544b247e380a2147400b84a509e6107c29088050c1e1bec3fc84af0a120e5c2528bdd0cee1ae2307c51d0a4e200482691b512890dae8f986b8802f149c00b836b154e291c4ae86bb0c1e1d5e54b86f78942037416693028c1f0dac4ae85010236005c55386bb150212e42938a47119a014409e84430a12477402480f5066a1c043ab8aa10c1e20d43e687e308da1bdc82a8a8d08560d047e650558c224a4c8f846f7897223344688411082e2a3428b91d70dee03ec04f902f033e51223f1c2cd0a122f7436c867729de43dc3958a8d06ce177ca87446385fe051a1b5c01708c61f8c252852709e60dac94f91b9100a1fe45b2921486d713cc09e85270fc60dac35f84a512be108c29088050ff2415416690faa42b1afc54f952d21854156290880121b64384527436b897210dc1b585bf272255ac0369055014d1f8e35f91dd09721294293805109e61f8c90a91b90e02200c402877b0ff24a7c955867727ea1b5c70c826b04ce4b1a955c50921fa1cbc06b808ea53f2d94527521589e612944af84230a42200486d90e112c91fce33b8bdc8fc70144284804923ba09543f9460d89e64f62231c4a515122d944ab408f86124b1a00bc527011e2a04523895d0d7e0b3400b9271152d005e09e805112ba1834550811b0a12477423180490fc603d428c833129e62a3404f925901f641dc1e880168fc7142422180f5119a234437d85190dee10ac3f1408f8a4e4aac04791850a4e257c211929f01ae48544ad529f894a13cc2118521100a1fe408682cb0d7e251487dd0c312b5023e29392ab09e6129402886fb265e4a7c06b90fb023646e44008803209a1dec099807f0106001c123808f017943ee25784f3094a149c4af894508461afc1668521100220143ec87f90db2166c8eb90faa53f014428484af09e6129437d810d22a24af487e82cb01e619dc99c811b23722004826929f02814ce64af86bf278d4cbe257850909e612945208a830d7e0b3421193c70a4219dc40190f721fa) (ReplayFast.packedGroup 6 0x7446f255e99be6070c70255e79916325c0e28c88abcb058400b55e382aa57863f3938b2597014401249358962109c96592888adb15b41b7893502f95666af0867aa66b0ca499a500b8976402a2cec38307961674812525f84a202f28fcd59923f145de362917690a71b041f844bd894a106425e93fb0fb21f7c400885b0a4212fc92f44bd894a1aec26484bd10a54c8e35d83f0a29b128433f86bb229949be281831126450fc69f5861710021f6486d926f07e1178633f85e0abc31f943ec922e8e9f1b1493d40ef8a0a12a435194292b8203ba0a7d12d067e1c1c24b874f029d47268e4871685f70be417d55df899a04daaeec5c12b79576e28484ecabb312d4283852b0d364fbc88c80eb2b6a532437349fda09a27f2aebc7790ef6436c401873b08de46e2aeac6171ca1574e0b090b4aba3049407c81550299573e25d82d90225573607c81552445519625d94649adb05846b655cba43a31f2ae4c16305a203b408648a7894e19fc453542585a250928b6c6a322d90bf617e8303024e4fd2ae3c1632b8b0b4418c8356ab87127441755c18ae61b92adfc0f721cd56f625b83c4ab770ffc314559f81f2567a781c1250e0e0cfc1814d4d9a9a351c1d28c0298633c0c1d28c309a973b1c11d8d4a984700bc61155b98ade17faadbcfc91dfa08bc76055b5a536041ca7344c38f161f7c3c485130706025c26183f8ab370b5481754eb81ee038cacd48b9a9d622e2ad9c0f90295558e45782cd11b952e6a7589bc917352e44df48b5916a22e2a75d4eb13ee1a1c4f154eb8d021a144f254b98cfe26daa38c1d11cb14c6ea2f8aaf15361a1c52549098ad6558a45cc90911721a1c48d50c3a8e22bfc538868715cd0dae07b836aa0331aec8614e95816a02ac0a54e6f9cde4c7498d8ed89cdf39bc74a81c51cbd3dbea5c8ff89d0f03d408d90189b3f3f2c3688fc2903b367c40e94ea9cfb0a2473e427384e63dca73fce8704da0a0c73f4e879d0e09dc7b754978676285a973c02520e6525a8c7c5f725cd283627e918e907b12ec1708a0c8abf00ac2af83a5089a0dbc41e85a4ab63042c0828498ab5f15a40f193feab5b1f6486d91f108ea1ce2ad5c6bb0a3d28a62f685e71451472e2818311239556a62118524ab4f1acc37555a586225552966c3832599568ea688800a85f17eca175253894a494a61cc5130706025c61c9236ab430cfc84d474fa4b61d3aacfc159096a0452acec6c529b5566e16c90e6ab330fdc40055978c261cf22c4c72f0dce1ba42c491a4ab2b03ec81755939f8e3a640e58efcab23141c2fd93d18e020c8c3984f77810633e274bd1ed0f0e1decaaa4e83901220326cdc56f0dcd1d36362874c9b2b0edc1bb4d6d896a14ca2e4c1bd0c0506d603585c9036909c61388f771b2a0a241378d9a84e335b41388e9704f239fa138c27105163a0a6b6cd6d1ae209cc6bb4d959eee365413b8da69eef0a3414382751eed46668cc93d103ca073c64e558f805e2e6c030417f8ac605faac6c15b2659562e04b814581ea05129e7c25702be54bc8c1515982c24562984c335279d4a2e06b93088f870284239c431018904b62f383cb0a0618443798511070642cc94587db08e61f3c86487c307ce04b438b54d782c645628a1c42f22854e2e07d8155013a052a39ac6c129ad1a2e20b938a81bf0324226866b01be1cd43455589ab120a0413a8f74ab1336941348d9cab0f35a413a8e18ab07560cac38d7904e23a12ac3c28704de3672ac1ce991b5209d47bc557f989e0e947da429d853a4012abcc5710dba1ab2abac3d1081d557631c863f1ff9415620b9054a887105ca21523d823648f429255538d7e4beaa9ac16f02e20b6c0d45531913a221c44c82cd2a612e6e5cd817ca5f7129497d5531894a13d429088050ff21b6436a8681271154be16d93e0a567046c25284f725654f860af824b27c154b63409546a47f129491f4b6182362d829f0c31b06b544e60af9138a1470cfc092927b2036125c93081528a3f12942cf851f21461b4a9cbc10d0f4e06a29c1c449088603c2390c7290e414596284939722ca1caa9bbc04d23ef00a403051b38aba16141d4863d0b4532969bb8ca4a2bb496c8ae40ffa7064f8407f8152a2db12bc8b64f73a3663a0c7bb827b1ee546ce8d98e9704d23e528d9c26704de3a2a6b9d1f7175d0fde3ec90db07ed329e36386c30ab21a348d94c7d89761ba25e5c6b317961ab2018cc7d006231cc01c8ca6806300c401a8d729adf35bc13c8e8aa6ef54b49bb81d303aa33d29bbd52d19aa077c9bb552d83c2078c0eb8ccc994b54b46528c9f03ca4dda652c1db194954b673a8cab03b23a52a8fc6fb21dd0b1e36082c6a85f0caca17550f8a121bec39554f99b763eb41408eb0a9e3110c22386b2a9df056407c9222a7b31704a3543f787ee0fd423a926ea28702849ec815b09aa13642048495029530e626684c51872051a23cc145028611dc23c84cb099a0fe48a18740a9b71c1c3a3549f83e2526a02bc05300ae042424c51c5a38a4382a3bc2dd22a5367e6cf8da3051235baa37c5090d36442aa36c4392431519616c916ea8b31b1489950c188de4302a24c5d32115510627b91b8901f1e2c40787df08da0fdaa1fc4f50a49505620b946ca7b3056ca1f5309893a4c229b2c43726c94f1e252949e8cf7127c33d53b18972))))) (q (q (q (ReplayFast.packedGroup 6 0xaf46ed402b837a06540d18581008e063414a802b1c26387c15e8ddc805706f40ca8581008e063414a82652bd61e9c0e8863d00561a243a88d591bc237541d48535102a1d64064402b8056304c2268c1080570ea402791b3102a206c3ac876700560af46b080c91c4500ae0158d5e80c700e40138001038a073c2ef81bd2be2389c6fe8e1b0b0240ac0d18195182a38ac6ec804f017238a41d491b310361d9c15e8e0f0532358c015c02b00c500e6013800103a207140e7816b0bbe06f401c9603034237f201ccdcf0fc20a7c81585812045009e00081d1038a05ac0de8039004e037c6e7829f0342322c64b8e0281bf05ac6e78027007200040e281bd01be380c70f810d0f4e0aac29f81951bba401415e8e1281bf157c01c800103a207142ef80df0346579a06fc1bd0aea1e9c0178567007e40acaf581a304ca0a546ae8e091bf217b406f455f804e00040e287c1181e068c60c4537895e43da226c2bd0d110e1695c9406804f009c1d083a5000207440e28c0f17d602e460b4027800205ac013802f070a1a240e881c5045a11321c2c1c5181d009e01c800103a207140b581bd070a14dc2c2855f1b7e322c6e9803f032e57ac6fd8e09004e0994142826d205635742d28df88abf0e142c28537007200040e881bd0abe06840ca8dd7190e00fcaf58de1004e0994142826d205635646ea85a58a7e40122afc16b0002074464283d90172371a1c2c0390ace00040e881c502d606f43b08385103e36fc6458dd3007e11340cb95eb1bf63824368855f0b4a357440b82ab0ea9207e3b08385000207443e08195190e02ac68c47c182d6373a3b0c039000207440e2816b045a1d8440d87670f821a243fdc04d00c11f0600081c51c151d862b381bd0b4a1d846df8c8b1ba600fc0cb95eb1bf61b4470447619b9e1d460d081951bae321c368803f2bd63782344cc0b032a30221c2c00103a207141168385089b303c5f580ab17f10e16027933f0ace581201cc001039e38ca013c6d10ace17b42f58689103e14d2000c16b1b7a009c6f480011bd6076c0d08de48003009c6f480011bda159c0b58dbd0bbe06f414f81a1034a3034af48de51be21d44af387c10ec1009e0b58dbd0bbe00e46f581db1bca06546e883851c2a009a1c2c16b1b7a00e46f581db1bca068c6f881951ba216140008ded181a0e1416585df1bea47bc13f87fb0e1e1b443968a76807300046f68567070a0e5c0b58dbd0bbe06f42268039004e068c0ca8df51be230346e886d10b0a57ec2d2855f19121f0640b8d5b007e1d5201cc16b1b7a00046f68567070a0e5c22685df037a57a46f295e7007e57ac6fa902b0aea37c431f86d10a6a205c3dd80391ab6377c6064039807241f2226c44d055600e46ad4001981a1f046f4816b1b7a011c0de8581031a00046fa95eb053637ac6f381db1bca0654afe47c182d636f402381bd0b0206340d0829f1bca076c6f5400182d636f41c283970f8237440ca81991bca37c431f86d10a6a206c3b380008f8315940b58dbd008e06f42c0818d070a0e5c02787c11ab600ac03187690f6a0af46f382951bd6076c6f281a31be21b4484047c182d636f40de80470b0229540c6438582d636f41c287c094ab0a645bc43859aca05ac6de81a31be206546e88585181a15740d08de90bbe0e146f58a550ff637d470ac29b16f30af46f347fb84ca0e942ae86d10e1e157c2d28d5b102e0a643fd8b791bcd29562ef816b1b7a35940d081a31be215740ca8dd10b0a0e146f58c0d074a37a40138df504fe1b443738a54870b30341d2802f06ce37a40de844d004e37d408686d100860e142d28c89102e1d563dd8dde889b0aac1568d5b1bea41f41568df5089a0a5414f8de70eaa37a26b2c1bd02d636f42ef95e92bce00fc6f281db1bd657ac6fa8565181a35943d382ab0aea16046f88ded074a18fc6ef87bf10361d8472685349bbf00bc1d2836f089603c400d90969acb05ac6de8c0d1ab61d443e0d05f1bd91d4601581bd02d636f42ef95e92bce00fc6f281db1bd657ac6fa8565089a1d443df87c110361da43b08de90eaa00046f383a5052a37c464bc57520551d860cb81a51ba237c42c283a50c7e168a3a8c02b037a05ac6de85df2bd2579c01f8de503b637acaf58df50aca41f41d285ed1be215d40c68265052a037c6f340c981924c920b5c1cb1bed009e0de93150afe4c4c8158027008e325caf4960103460654afc8df31aca38e4af78ddf02d601ac1ae804f00c61d843a880c920c6385264bd5e7192e324c5f581a3032a159c64a8c87074a161402780630ed21ed4b02c5eb0b4557c6af88c911912073c64b56039b7a372c0e78dc2a0e3196483855f983a257e2b00cc1b03a23032affcdf70392373a1c2c1bd262a1e9c2ad857b070957f615e8dd0870b068c0148385032a57ec0e88e432bde377c2c2804f267e1692afdcdf32bf30f7c6f655f78e4a52d430355f383421b9aaf7ce43074a38e21c2c1bd2bde0e14af894d5054a068caf995f50da237d40e68e30abeb37c40e68e2aabe737a40e68e1a870b1e9c2ba857b03420e12af7c1bd03a257bc6fa87a70aea37c40d08e4d8da237a21c2ce4d070a390aaf8d5ef1be6073471655ef83ca07446f555ed9932382c0e18df69797153430344558f4e0ab4af586b3179611549c355eb855a4c4aaf4d5e903ba) (ReplayFast.packedGroup 6 0x50a193c8ef11ea0c9c48a90bb11a10c9e47783271aba224c8d68876864f23bc46888f512260b7c18e881f064d386e0008e049abb05546ae88f491df23d448188ee96bb1054279846f08ea148495491f091df23d44778e9316ba42ec46a4b5d822210545ae8e931c362462749c111082a13cc5ae922b0a493a2e20a8e1a96bb044444a888b2176227c5c58327113923be47a811111fa23bc7458b5d1d26567477fc617113d3a4e08888f511fa23bc745959d11fa3bfc251949d10021f64a1b4b5d9d262d7447e959d1dff386c47c4e9391fa2d744464e8b91fa23bc088854f0a923a2c85d862c9d17182c5ae88fd11813746251922f0fb2374273ec4f307964f6a726c5e71139387e1ef8d089c3b12dc1e14e1b812e185c19b880f08f12e2e2798b8a9c2b4394a1f4e09892e44ca68ec09706bd245e18c82ce91eb044470a89110a2a12d4a1388f50826245c44c80f9219a517248bc1610222386c2a7801f0a92006409e80a71a3a10e448b86271c11385643d8e1d1132046c0888e1d1132386c1e5913b24f2385270ec15711b9386e04680972b9a226270ac36127f64fe447a9321122d384e33f81631ca5384633f89069c1f19fc8004e098c2a347a6fdc15501f240ba6fcc369120d37d67568d1103923c526f8cefd1e8607147e347d1896a05846b6932d2536467420884391182232447287d111a937a621c815b0c11364e5b9931528512e361b09205171a33f26b7c54f0a9252643134bbd977a364c13682771add3746400949c82ef05dc8cc4da39ee6368c73e8e7e9b473dcc13f8e7e864f057c16f83610022153c2a093ef278a180c1938dd1222d33ae3088842920705546ae490181f250d247fc4331d2523f621b8e92918b4bbc72447778cee1dda454c70110dd223e351842882230444462486f8a360494892411190de2404a4b8903022223fc0ab93b3111e4bdc47e486f91522004826886f02ae46d444748a990de044447f88a9101a23f247dc6bf25bd178625280d70bc122ce25285e0915321bc0ab888f023622a4ae3910d120522a6088870d197a154c2a086ab11fe23ec33f8157111e046c25a8011004622cc13180f1061e037416691731b46369c3f7834326d61e0c26b84d906021f8c18d88a8997b14147f14429895e10a25decd93284209ac13a8e8a82232ef46fa80110aa6008c2a08cbd11fa03c416f93b302221acc8534cbd997a42ec4814cbd9bea23ec278849d26aa37c25dec86f1bea23ec85d8de9120245fc28388fd02ae223c08d8cbd01ea33ac5de4df586c24fbc4808de9a176240c6f48df182ae223a6f4c6f321aa21749b1886e9bcf127c343882e964b0cdc5924ceb882249744774cbd866a240a651cca3197a072c67544eb89b213aa6f0c6151529377e28490f69bbb0c7418d86049bb717e4a444909850624226ebc4b30dc9210e1c18369108537562bf934c9ba719041214c95abea3252665cccb194606fc65e475ba1ba4e622d2c5a506c24fba2ced54908de489223dc50f08260e0c21e84f906d21d6c23d87cf0fbe16722d2c4ad0b49374601180f09b833a046d04d65843a3e926b1c1a925b606ca167c251059d357607c900a9ab7107430891f8992f12bc3f38125021e4e2c8b34a3f8d821836199860c9477482442e4a3790b61f7c9174a3382c2024425a919c940b0e0c20d861126e249a24d6d2410359250621c8608885303b42344091944a26b4510800701ea28145198a3701ae25042148a3b094a48fc048808d00fe497a214ca25135a281451984f7000e10a4400926d217628fa647c6850d7e0b349474a37800e2884516c2db021928960ab80069443057c0034a0582c226841cb80071442281416895c90ea24cac5164a21896a2884a9d8a369443288451d89a1073e4a6c5164a1f8632057c16887af84a20d6a39ec2290e7910a625d8a21146646e429284a3143e108c20a8a3708522892163c0f50f5e0b1a510c16113420e5c3678007192e434c1b482df0ea238ea4d0d32d1341287620b85e70de6485450dc611143356b442349a1800e2684a9e8a1a934328640ab89a0943318bc9d98a1f191e28746ad8a212536286433f86050bce3ffcae386ae9ab724dc08d93b3221a287a647d0b5143e51b46474d43894219fca934d2d8d821cfa68cc61324d5325e51d90d31459323e8ea8a1a991b056ca364c878d820ccc91b4c858b36438a60ccbf90dcd305e3f887e52a651d463a8810c9827304c10d82251dfd304e6a182191a5930462178d6c98171734a8a929c98134e1c9894067893e0da4209838300cd2fe690294e728520114a64414182364b1c84e814097d712ec6e09406822f045c183429d8ce20a722d5c6c70b561bb250ac6c70d8628525bcc497201e175c8184a158cce28543324a5583460ad240fc15f22a520568179595021a03dc9cd47e182be04523e0c6190bb91d8625686ec8eb3057ca4c47558662562a3a6c6c50e9a46dc3a44751808a0de2344c16128d910a62dd84288b4b4fbc34d85091dba495a2b3c437279d157e0b29332889b41440be429f8a121bec9bf416b8ade193430040df8b9a194430140638eca017a01cc041211100ae2b9928c804f18f436883a90a6900060b58dcf004e38ec0318039000207140b58e0b008e06f42c0818d052a07440ca802b01be02e46478c8d057a321a06fce1d1c22)) (q (ReplayFast.packedGroup 6 0x2f42722cf1b045e3b4a5dec27b05c62ef270fc49f229d384e25c90ca9b4f124c3a284069ae31b2c3648dda903b20746808fd707ba3f7240ec81d1fda0f6c688481d87b2387a13dc81d04f650146b882831b4d368e5438369153909ce1398e7f1ee509ce1398da29c2329941b48a5684f72074a02827b04fe35da6fcc39720410bde362834085eb0bdc17a4ccb999637e473681c31cb937e60ea81c91dad375e1bb80cb2b8136c627a84a5261649aa6b7c67f2a650dbe1d2836e9abb13dc91e4b8180522e02033c4f900cd1f0638287c08adb00ec2b64d1f82be497a65ec1d527fd324e27991c6990307c48364c7b8d8a375a064c279019105ae2e6816a982f19b4abc4be5a83e04425ecd42302212e3603e951896e741740884b61a42e044235cc4af0d711cd607a873496b713e491a47618a76151c36385af0ec21aca502c0f50281247e0208b1526ba4082486c27504f23ac2485d3af1af105460b9800b003e01dc0a848f19f0636c41358fa0917731ec640826d18f122c62b494029123391444886350c72390a448ce050c62380a438cd091fda078c752484b939e271c33f89cc906713dc5b047d1a25a125c880460d87be3ed22f2c1612a790e6e078802501f620ca193c18305aa06a2088c60d01ea0444193860d073622442f2462385aa044a2f2c7d10c1a0e6c3118327022217944388a1f02be046c458880d100241344258d1d123d212e08d815f11622034400904d0d9e53a44258d1d1179212e40688030ef60d842d490af061e1bcc8ba884b121922c636794e90a1e244c48a88b70a060c3c3798681213e2d6c95f88469157057c3d7484b895e212a438c327073621c44068801209a46d430648718676179431183270d9e244ca46815f1ade0b44a749539116d208637995808faf384448945e58aa6188c2a083270d9e179465e86aa8bcb509c1b094290c1a0e6c08d86230022008c0b185e51216443448695c7217203c416d92b88bcb0e6c08883270c1a188c287843d094217941c187d70d7e03d43f887730fca1e248b98a091176571c48f47d79c260c9a2f2c4a1023623dc8dd88b12b8e443447c439b90d60444193860d0c460e6c43b887d0d9e00442a785530046007c2a0801902c632f441086ab0bca1afc07a83bb10da21c443c85ff29610eee250843d0a1e0e0c60b439b864e21ac311887d09fe044420a88210fae1294a4e88030b4e0044011801f003222ac2f283bb02be0e6a455c87d094a527440287f910e64b14433487381da44e2410c3610cee1a0433f8867085221ca3ebc2cb2ae1188e3068111140a20843eb8a050c461c0430683270222153c2a48b73063a525c12b88f1122a22ac2fd93350e5a142433b89070c5a198c30b843729da23ca478c111064e23c43064b7391a223c625283cb082a527440087d9012e4a9495947d7940a188c306832702221f5c410c86b292e21dc745887e8faf505c3eb8415082623ca3ebc083037a4f0c08d83611042095c3eb8509278e23c45b98df902be324a5b9c0830a020f2ca4e88030ef61f3caaa8b7307cd23c604188f311e22f949578b7383b633623ebc31d010614041e5870122161cc433b85df07ce1f5c3e78783100655541858b7311e61294a4e4b73894e267ca4e8907227e22da410c11b11a223042528bd91042232428492dc940b188c38681110a0e4514ac88a332786478c21c886b1182020c2098b8c913b12d493946238c46525c44e8a050c19188e44e854f0a92188c306813d0222007c00c80a7283a347a502c017064d23d624191f4913b22740af87d1864e04443e888d0913b057c46a815f0c1a0c9c2528111083a149c4354891812e48fa437cb73055250a2306c8910a360c9c36780f910de183425a945c8c1b22440ab860d11a121be86688908fbb1f7442c8a048c1b22440ab860c8e970b2c8d343f78c2e0fda306c8910e960c9c08888ed0d7618323a5c70710de13bc19f8125064e1294088927d0e96125c3058153011a4a1a448cd5d113e2244726889c9123044447a889311223a4c6ae889f064e129427a8521100a1fe4962888711160cec16887589d271064a0b888c9abb0c9c35f88f5112618340884891822223d44498895083a0c9c2528d5d1122227c3088e93113a13d498592749d271aec252886109ee148440288070ff220a436986450cee177c445831d0e59224644a8d5d094a1afc43084f70a4220143fc88911c9b525c4454d5d8b3e35744464891913a129436783612a621b4c33b867f085222423f0c2db0fc135762cd93d69233141c8ac48f59116246447a8891064e1b3c3868cbc91eb0c9c08888f51aba509c4464d5da9da19fc48cd3b3113923d6305948d1dfd21c60b19298864f357443888f5064e04442a785490d123a4c311889f0d12225430888950a9e1504ae985ff1c9a3ff2438c8f5064e21c448c88ed0d123a4a48cc32711ea4ecc48c8b8982ca51b248cc8f5217621c419394d7123e24641b0854f0a8214142ff85e702ca4cb45c48e389a3f025c68f4871864e23d443887370222153c2a4816528da188caea48ff82ca4cb2438c32711ea044443884170826235447f88c090e30c9c7d28505119221ac08d81110a1e141c47286f3079621c442b87db11ea403c34488d4a01f18448f8847524ed3e968ac83269d2723d42a785490d8a189ca6d48ef8236) (q (ReplayFast.packedGroup 6 0x50ae8da89e6a84f43243bd95a5099a49ba926c18f2499508e26a84e70e5d50860419510a83f0c641699152a83b1b9c36186b2a82f2afc8d68abca80b46b457553fb95c6297c187850302ae277c36795230d5e0cc47e9833b15ca522c84f53f98b0e1bb29edc08d1a3d4f3e4ef833115c60c6456f835b242e2b94379912110ae092c86493cea7af46b457253cfa396289a9e5c6371e790d2e7a1834b1f5d4f162a88024a76f0c641ad53af83963d9a9d2c61313c14e862ba857f0dd54e7e739939ba5f21e529cbc9e513c643744db538782be4d523acc33b0eb14dfe9aa8af0a17b046c27b8337217a1bcc96c8ae8a1571bcc8d5833309464ac44e988570b76432485586e691570b7c455481f85be207a592c4f716494dc6a688846a6d7200482691b5138d4d7619b9596a6ab0cc490b4e6d8e0e39b250ac5bd142939b6092851b067e49f4736901aa69b16ec8e453418842390299fc215041654fca5f5309971a0bd2923ca572612297279ac6f30d8203d419a90d510ae216486487ad0e221c5c92393449e3b184437984ff0bce0f2cad687cd108e5432777c6130c2a2b72416c615105928ae25a815901f2043a4ffca2b13fd3a2620f93e69b13362479a82791e3939760aa933e994739747778ca303923a2299fc0f90142488a999d2dd27394c963808e7522154c763a293138cda1b327bac31d05b6207a735ce6b1eea3a141418f92945b057c51651a79ca60a346b44e6ba34e3a3413b8fac99974e849cf4caf999632bc73551cf8bee4fbc8878045239e4082657c26904da32ba985d49b26261cb295fc0090026022a2c2c04f0b0a4d0287dc70106093b5e6628f4321f63362761c3651dad39d626c8304998b331477e81d9198d39be7378ec304323ad2737c217043e3c023cad4910f2a54247a147958f2a070473d4e6586c60d9420381109cb339bc95f8e590382076c7324e599cea073c72c52bf9cde4c740f094609e570d8c1b281110862101c93090df08113c7e77c85589c3f13e470f4ef98a121bf4349872e9daf0d8c95f81109b170cdc572450f8a1e5412666cd8b199a36226c5cf2b199b333413e826b1e3d33366c582671b0d33160e181c119f132fe6668cbf198a070c76b4cc5997e3be40ec8cc4997f076c0ee81c5197d34866fb8e0b0436348296ec01b25b94bbe22195daa5d73b8c0eb8f14a5bf39a48478e7aa57f10c42045183886e460a816c0dd22e640b43f14ca7897616ac3468ca718f93b5600a800901e13a4e2578c089be710ac8c14cab8002377c6558e049bbf00046f94cab837e372a64fccab193d36362528520981314248ff8c091bbd31fe0ee8ed498ef31dc0e181d11b1931de63b81c518fd3a2e7498e8aa1ef302487b528f89ee4a3a847c1bf038a3ab2733c1bf03aa331a66ad2bf1cf532e62e6864d211d327e66a8c9f03c651c264fcc9f039632e2657ccaf0386399a96ec00d01153706a568dc0a1cb56248728d78a5b7075c6db52bf9dc6072466c52b39ece4a960f18cd8a51f4bac09b528780164e9284bc071212d49e66588e7b038639a293ac2811d3549a6a7c926905060a146bc52699b4a0a34746526585063a6a92fc5750f4d495e2bf902aa47f4d4c77881bf038a070c7468fab079a33ba91ec3cb16b548de11f93ad03ae075468852358a764992915ce4f06a23d9a90bc33b1c6923d647a919ca413127429351f9a8d618a26a5cd4b1fdd47c607a94f2a3df140ca1551e3a76e13648ab51d582be0432818c0fb2061472625c91d68e83057c1289397035215d40d84463880e1024305808d08c61d028e3c423240546de16b91eea36749dc8bcd1790c893b7e383830699ab32ac73a8edf039233522ced0db101216728d4c6330c7638128d3c26904da3ac28aec1bb21be04a42764f2fabd2579a72ecca303a2078c72e4e79a012425a736c48922b939ae7368e6b1e4e09a473c4e6b850609b47354e6d9e6a39b413b8f1c9e433c84797826d1ead466624485d5221d285694a8253142a1bb287cc50321f145fe25d82d92351459e2b19002a29f1d948fb4b958a762e528a3c4b7077d45167858d0503923a828a0c57b040a1e9a89cc4cb099a47241f3512d859a3e524fec77908e227f2892cf431a7e088476050e59d1a09ac74250b7893a46ea139d0b704e5438e1c695b0a1bb1294340956f17b942de0838270a15f1b14259943d0ae21bb22c8c591072942462579090a13b03e40ac814ca11b01542ca503382763b0275fc22d046a3afa5ebc57b20652f460b0810c979f2f445e78bd69b2b0b5c8a042b785aa0ada5e0c5731b292dfe5bf8223178142060b98447088a174c2bd8558a0fb111c2229146a0db0c7c003505d88864902811c443090e11f41e2952897a30f6c5e840c98f520322807c48b08fa044a7d2c62f295d3e862218449091611f49e54f83888611248464f738ac616142d14a138b0e284a515c6870d0228aa4ffca030cfe27fa509c447088a15bc5094f3f8ca23cce2e686269dff00f49c14e7f8e4a39fa76cc47d294d3b5e0e08cf498eb06f40ed81c5197e1e9c63a4ccd9dae3b6465c81cf19993b660f281d11db13b5e66a8edf039a3cfa749d569216e070c7774e8baad23cca655ccab03aa07740e18e649957327465581bf198932760e281d719392f3e1ef8bce9cff15dca784e4d8a7614f43124bd187ba) (ReplayFast.packedGroup 6 0x8b4760437186e211a25bcc49900b606a20a5c48502950f1e12a9367264216fc1e34b4189b24452578c4b927212bbe0aa812501f25782576c4bb05c242548994aeb886e56f2574c6c70d86376a573c49f25a12b9636091bc95c7170441e82e116f10cae1958b8495c345d439c4adfa43e192a4efc0dd13bd2b4e9fe850f10ad2b460b8816f03512b3e27e868721824b4255fd30108a52af62df954093bf1a1c87c47c1896a058433e44eb93be0cac37d8b6129ee17ec8c784d509d643ac3e094da8c47120c24b862293bf1a5412f48239046277c9074abb8b6a06ca55cc0e90c4525a6124896894cb15e41e048238e0e208a531d01704c5298605789e493c7278c8804a5f998a3d0a50ad1f50bea45224f3c33f2035279693e89e3867e125c92149e1867e049418344eb89d6506a4d6d383289d0f1e1e389ac93bf187408849d981ba56624e9c54713011c0e38192b4936f0b848c949818a9a189a4bac50b24b5029634e82d72879028e05180a500491f068a481b90f8125a62fc85b50ccd252e38695911465241e1e381ac90470c8497445678ace1ebe1268a988acf09342b38a9a8eb31b043454567849a1d642b38a9f0f5e141c25a8161232e14b453f842f272a2a2a3d7c24d0ace2a7c54b84a5136d159e3ac856702c22dc22b3c24d152e43342b34759849a1d643d789c701f205644118a9f22ae136484e814b065e0234a2191431515208e3ac824d0f5e56844e347af849a57943acc24d153a2a5c252938f1002142c86d87591cda346454f4759849a159e252936b271d0eb61d691b487eb191c41188250fb2432489183f4858b211c90a424d849a0b140ab8928858b0b147ba824d058a4ecc4c084f31306108ca4b8b5913110b1612682c5105a26044c3856712d2107c9f4880121b644844c482cf85b61d62162c24d130e0b1485d89890de6260c16f84bb0bce13fc0af8a6513022e2c4ba83351e6a1b044a593bb23aa54944b442c585b6057c3d7824d1306261c4c285e7063237744a586af0d023ffa126c2c51eea241c16282cf02ae14044f2824d02ae42ec4f382df02be454c18490aa849b241c0ab89e5058a0b3c4f184a52a9e4e5c40182d10632509c4d2824d290246ac4f34907858a3dd416782c502ae057c2b3935518722416251841f0a4d0b1616781570a020b14a4b8907120926dead1938e920f0b3c1629497063a22ac280890708464d24292490795d64bdc573490593c251844f3435789725492162c2cf02ae1404482835713c227944db85e7061e0b1485d89e70de61b0438b884721b64e9493b42c5936e27944f188b9094a1afc162435786ae0b3a482c15f02ae14041ab89e113ca179c21195c513ce2e2c37993a50d820ccc4ec93bb2366274c2cd91c886af057c0ab90bd26fe4e1c575942b08463852167c2cf1eea0b3c1ab882d82c654f2239c2db06b10d5e482890715c60b3c0af825706ae42ec25d82df22a62b9418d86f323062ae46438acf086228521abcae302ae277c08d835727f62b821abc25702be055c4ef82d1283e1d645708d8b15ca03d4913885d0f1a051c046809708e62b3a167c357292e4ecc572815713be0cd407a811b15be0b3c52f8a2905be2b84a79882d159d28a60af8a27863a1eba416c15f0d82055c4ef833501ea0b34870885910ba1fe43c69129028e2ae4046842b27010b3e0af949727662b9456f831d05a20b3c25d921d16810b3e48282d123aa241c12e815713be0cd407a94f3159e42b40af86c115c2438442c885d0ff21eb43c6814704a20b3c0628ad108562ae49e3859f26221b4c12082210cee289c1648259170d0d5e0ab8357217620b45148ae913ca2b8c982811b01ea486420890bb15e2055c4f2932d085e2af430992cd15a528a65148357217620b40ab850114c6486455d8aeb0de6298255dc5e714cb486416f90bb085e2afc3148ffd1bba4bd43024a6395be277c5728a5f0bce3cd2514c357217620b40ab8a2915d2279457193050236486407a94f3085e2b4a530d32d157528a61ab90bb105a055c53092191452179c6f9842f0c0a2afc3148ffc94c3055c9eb89de905b055c98f435785b6055c1ab931f27da20b47ca4a29a80a2782416c157265a20b45748af115da29949828abd0d820b34821482d84a21abc514831b105a2b9c53090c3061e44b2416d32d096a055c28085e714c61afc41694bd0fc25384615482d8bce4cb4357882d096a2f443f080c701ee4e72514c6af02ae14043028a2915de14040ab8a2914c61afc996882d17a24ccc0634aef93c22bac79a8a6094c72bbc4f18f3514c54fb61ab8157263e4fb2a0bc0fb02293feeaa580c4905b10442178abf0c5220b47fd8fa70da246ca9f6c3190f5d4f3e2f58090a63f058c4ef93d715c50d5e16d815f279e1c1c19d8f9528f60d5c26c831b0e92523436492b9250e40148278ede9f2b1abc56f8ae315c2297c98f85e7061e0b347d48ddd1f294f3e0ab95c705a24f3a8eac0e923a9441e25185269be7057ca124abb885e2aea508ca11108d2b460af841115a212e4a97838b22aa37cc1df834710292b46211842115712afe55f86170c262b4261cd41713a52b5619b8c38957f441c575412d882e04b255dcad1190e2aea416caef15d62b544168abe97071b149f68b82a8c3108c8e2545d817602d46845437a1b64472a1ac423287d)))) (q (q (ReplayFast.packedGroup 6 0x10063ed80a3000e100437c8f1d154e18ac5508a97148e046c506935d0ef11be678e911901ae2a9c2f7c11b13be49b43bc917488031f6c52380a302362a8c20080a30fb62a8c5538f1d148e12bc16685090e1a232c46780070236277c9368ae50e6a12fc26486f9106a1de43e6860b22ea463406b86d508ca166c2f7836707c2104431b8aa10bf64f8a78ecaa5235a2a9a3edc9190fb5277e19a9338902b046c5708a0c8fb7028c3ed881502c6277c16f920f0122572c890867723dd277e0518339241e02444ff948b13bd39f635d86f6977f2afc06b8a2c95c349b43bc47e582361f9240ac0a30fb620549078a06934b0ce447f882d049a2964ab28a74902b028c3ed8339049a058c08d920f0122379c4d047db8fb629348d68a4e8fbb20541df47db8fb61f744d285e515c22efa3eec2e10ead1f6e00387db0fba269634489a48fbb1f743ed4bbfabca2aba570c503066a3cd486789408fbb1f748d68aaf066a0b347cc47db8eae1a243ed49a5a35a4b6455547db956623a44768aad0a060584086900b048e035c07b80fb0bce515c62a80c7011a104421784350fb62a54544923d153d228e06e867a8fcb1a1c506915f13bd1f6e0b090bd2a9a182454a8a8908220f2c3fa87db0f9e4324aa283e08fbb04f41a04757abca2ac236bc6130c2e2a3a181d03706051a2e00481851ac50fb620b8f1c81471a2c1f680a315ce0ca40af94dc8147028c34583ed12062722315ca47152e037419185fb1f8e1cb46d48699261e3ed41b483d9150210dc7df40a38d160fb405181572a5e269a051c68b07da001c05189c88803458c54b40a395462a9c35d8a470eae049428d870125de14242578443064603e4553833301462a84309872f1f5e3f24314916708021262051ca4715460b3419981250a361c049778509064603e446888cd0c5619dc0aa93bd24461b5c540915101ca0a740518b8d06091b5e07c92230a124ef425786bb11a223341cb84a70dae20d486d873f0c2e2a3405180e516d10fb638685151466141c1f684b3216a4ecc8be89b111162224aec89c701ba1c0419193d10e5e2f1c6d485fd0bea041c080910f232a1a321f6d3b30e1a28cc8be89b1276627444e686bb2b22272c30983ed138e03748b987e50fde436c3c18ae087db4eccac88323139a12d428381610a5a0fb421789c487db27444e58613096a0fb43148bbf0fba55344e147dd8d7614442cf87dd0706228a345c68b000e2694573c157134d26963458091000e058c19c89a102ae26744d78ae7134937ce3438685160527a634389df8a06427a345c9df0d160c6c0ab89b913da27bc28186f306664ac442b90c9213e1c5c34089eb05be057ca5d85e713d1277e3458aa513922a9c0aa89de97f3179c55049df948e03e4911850306664ac442b90c9213e1a1c54b812511a223349c5809902d125062f38aa88eb31afc52786f7153d1a2e9078e7d0d16273c4e889b1139a1b042818333244a215c86489df213e271c33b8bf88d17426ca77832f011a450c4a08df30d1629245278759148537ce5558ab30eb22a4a345c159228653bc84d921f0de6140c046832f25621b0442b90c913be1c5c84f85df0cee37cc54c868b151537ce28a84430a0a182429b954d261202cc0568df2a43f240c558494192821a245588a4b155e2b3c54d4e7d9cfa483e18d81631c6539f6367920f02b24a6ca2f8e7ca41f273c4e891f51361433e2818681219d47d628186810666433a55dc79d03c63d9a0c3c187157540ce7e490331a7d47569b790e4a39f09547a351cd9e5209d473d42bf886255ac15f80c48987129c261462b864617ec31551bd822202847618be4a36712e41e34169a77a05a2863c1bd037e070c6e190c71921468612e95e2a31f041c0d84a618de6472a44eca61225d0ed61da85c2885b10b444e517181ae28aa411c33f10452afe250867f157d39f625a80f902b2394c71991a10d5d0c0e97883029ba7105473e4d9583ba374a50ec4ff14390b1e19a82c6917322e4a5c43939cca0e4a55ec25515791a863508d94a2cf163c98e4c9d83ba32721b7c56106dd278638389e0a2cb0b448ea509783e6425a384c02d22cd08e6384823885370a6ca524cbd8ac632f24adc24d12b5186e02094c88c33186c30c861d022215628abcad12555454e27f94689a8713ec6a1481586c220521b5c49106d52dce5b991cc90633bfc4184de7861e379a22ac57f08a944b62bb95f6914f104c45348b98d9e22e2891cd3f04423d0a0a7c125029d25060b0894085470a8415194e69873185c61c511b900650fa6b8c61d0862536c6b886628feb0f2c3fa51159a7e43e610d8efca1d712bc07691a2a1832bec4f591ad15f116ce36285b30d1e430262ac24718a92fe65fc95b50dcd4306875959ca17b0584a8550ab8a0a456284ed4e30181419e9f7869b06c212b48b88509223644648e7870122c92bae2de82e103611b9634d84ad136d1a7e08884311cc916ce256869f0b661b923fac4130fe90f3e2dd83cf15d5410e2f680832b0249bc2659516a02f509c4014f958b762baa736c61d2b3938568d68a6e9b171a8c16c90a71b1537ce82f820e9b1703b4ae74c39882a30e499d4d198c2e28dc9fe4c87888654fc83343d581f205543f3851b024a1c0472e938b09da4f141ea4c39a5521492615c0e528992e2e02383c0970b) (ReplayFast.packedGroup 6 0x294e4ca861512fd28761b48972941f085c10d821d206527ae5fc8aa493d3258433f895a934b28744bd48cb8c0a1be47e348218c0a1f847e348159f8e54a47da47e589fe48523f1c5e7139d1f863f0893d0bda264a3f0c5e70bd628ca37cc6f9279e2bd23d3d53713191e06824857b1dfa4fc410e8fc88df317b42f38a2e85570ab4155846a8def2abc00b89ce89fb13f4a6387ef0fd21e0c4268139099a1c5224dc4172b5911be25a840181f246ba1f1c0011c590ebe0418cf4868b1bcc9b891ca858f06f473d8cd915763352051c3e3068a11bc0ab84011eea29a44dc82c7066a1b0408d80a3145a035c90688570ef60eba200c34507c61be44dc434588de028c1a282df0976057c0de8a2d04a21f8490e80fb1ac6010c9d0818c873317a437987e50e2d0d1623783e3058e028c1a281bd02ae0e64749824d1cfa27ac08d8f7515e606f4749824d01ba438442b877b0fc50e6618e8f751196093427e80dd1cfa2bcc16d815713d603d4360843d0a22205424d84b904824384561885710b2169c3b9825108a20e6461b4347837a10021a2c46f07c60b1c05181570f021bdc12689a5068a0d1c16d92ce868f12bc0de83470eb2135c26c8cf923fe40ac92b8ef70a7e53fc23443478f4e0d1c74c8cf91e861e540eb92f91f8d1e9e0de8f971d3233e4141826925ba3f2c9fa8f78868b0b1c1f1846f02ae1e0437b824d095e028c0de834505b61e9a1a2c0a308de0b1c1f181570f021bdc12684af068a2694410834d13d20cd49d3909705d63dea410c0a308de0b1c1f181570f021bdc12684af068a057c41049ed8a7e2f2a1a2c1bd06860b94171834513da1e9e51687410fc21e9c07d948293db06f49a9923f1cd644b49d1908f275127a619b8cfa8def1b0437b8335159e2be24d2c0830145208612883588f030f8c163878113d90d2e1a58e328fcb50dc42347d582ae26e23c0d1f513d51d662578751a3fe43da237c3e3058e028c23789a5139111be481815501f2291c5518e7d152e4ef423745ef866e2cfc68e446f91a2233407c8c9687c70b1c05185ef276611bc0b183e305be434c126875911fe20b460887510f02491c5394781837a1814ab68a530bda283a3acc16321a609340de88ff105a304430287e50c521d6477785eb1ff91d665648adb01ea1b0424f8ad487c7058c25a811b037a0f8c19c824d0a0223fc41686050eb24df44108a7714ae020c7088421272a29742178d0525763f523acca73177e29c21f1c11b0672093428080dd11fe20b43ac87811cfa2b2c041842106d219ec19a86c107c51e0606e8bc3109e1e041d7475994b240b457f446fa76606f419c824d09fa11bc3ac937d02ae26fc36086f301061f5460889b48eb3055c41689ba88df0ce412681bd01ba11bc3178605010617ac68893331b6d11be2378157105a27ca237c339049a037427e81630de64b444f48abf08de127c423884f21b61e0439d832f14da486420880830bda1d62536c16323c627c494c89d494b3037427e92d1157e127c56349efa38635ba2f7c2c7014617bc4d2c11b119f14040418ae1026d1f6e30185d125111d5e068939c8bdf0b1c05187572ba617bc3ed89b1139e271c37992d113d211bc24f88471386436c39c8689139618449ec89c48fb706f419684b30d12181446780830fb633d2467c5eb0bda2aaa3abc0a3123242ac0de832d26361abc3ab8e308fb74ccc8d1475782b226c44e689cf26c2271a200cca5263254fc82c42c781460b1c2008aa70eae0b7c46787db144d233e3ed8afd0eae2a9c05181bd0bda530c25d8e090fc11d5e5378aa715f61d5c36d824c8eaf028c3ab8aa7037a12bc60488cb895e0b6c40ac7e104a255623abc11b0fb629bc57d8afd0d022a9c051875715ee559c427878105b6043406b83ae8eaf29bc57d8afd0d022a9c05181bd04ae460ca4a8ac5109a1fe43ab47db82be2a9a3abc4a717b9100608d81bd0eae4ecc0b1840105be434c12687db14f623fc41685ed14b21d443028a0e8fb7058c90c841121a609349d980dd171223fc60887db16022b3456e85eb24791f6e06e8083075e17b48a94401a766100453d89a514f110069d98339049a046c06e8df3205a0ebc2008b028eaf1d5cae980830eae293c08d8ab30a0617bc54f80dd0d0e100409c45ef8a0a058481f44018f062144a4a42c7858e293c0ab89c0858f028c16389ef02ae2a9a163c2c7276617bc28184010672093406e81632432104404185ed22a61d6689c83ae88030b1c9d985ef0802093406e815713f2128486284cd205917be0ab89fa88030ce4163c9d102b203e4805815915624a6c3ac40a3858e10043ed8815140228d405191ad0bde024406e946f0499205620082c705be4f82163c4010fb6028c1638a351462280419a82cd219e0244315c31d06930d247cb42c788020b1c3ed80a306362054126862b05961afc9388a6f066a0d2240ac401058e09343ed80a30c56092c18d84fd02361afc0af8353065e1b6c53780f50df23dd4534920d10ae2174516877b0f1a035c09c814700fe4f6a315ca6b102a2bea163c40101461f6c315831b058e1424380933511964b6453448cb866e0d247cb82cd25b22bca1a4c3491f5d0b1e315831b027a430416386f99c2a29b2163c2cd0bde2b94163873501ae088c12c824505b63332315cafb14de0b3418d82db1f2d)) (q (ReplayFast.packedGroup 6 0x3d0c013807727360e5c74c802d0b7e288c5658fb506c21da4a0181790ad609947e585d71b52560c14081750ce23e5c37085b1202652ca3b4c7990ece283a30dc3971e863a6401680270c3633e473988171f6a0edc7e18563197a20e43cc876f1195186e7a18e99005a02b469f87fb0ec61da43c987b50c363f0c2b18709168a06f453287948c373a6430d8a5d1f6a06f40be4771989e1dc47df8a591ce633e47a18077158a25dc21187a504852b1620f807694b33d0c01392f915b91dc66278f431d3200b40138a5919f239cc5628fc30ee232f2562c02714b239cc67c8c4f1d3200b42b786570ee24ffc0be81790ad63ed41328fcb2a52408488493f3001a098cac14a59989e3a6441080ad1f6a34fc0268a591f8655fc56281bd2b1d29667a18a5d03ee43e2013cfc7004e33e45678ae1004e33e47e38a59159d2b6e1108d3e94b3313c0138cf91f8e3d0c0ee8a5915b60e5c4b5c7a712d634fa56dc02719f218347e34a5999f200a47e38f4303ba3a64ad787718f321dc483d8d3f0f4f02c471940279f8e1e9c05c80ab1f7e34fc0138ef71dfa08b40ca8ec0804f3a6401381bd03963bf40388adb01151e9e7a18a591dee1e9a52ccc4f1e863f1c74c802d03ae22c43cc876715e629641cb8a0e95ef085c7604af58b9a199256cc64f2539288e2b78fbf0b7e180c94e85d11f924a2431d8a229597563c02686bc958b3a642b18c4f009a3d0c0168fb52afe1fecac787690f2a1ed45a28a658b2e3f2252ec56f0cae180c94e85d3125324a47e44a23882a288a52ccfbf0056283e3fd86bc931b18c458440279d320f647da8c4f005a22c43cc879b0ece1ed44c685730afa3f0c7e583a90c7a009c52e8f96931b313c946839700c201344c5c0ab1a7d25de0148771119525ae014907b0f921fea2d1ce99189e06f40e480df1dfa3f242e99401173241c469f862f1f86158c2c19377267a168a465c767010a21d60018060907320643b28b4500c21fec7e4804f1a7e4414760481799f200d474c8e7302fa563c3cc8003166d20561ed8fbe8a5302bc71943f3843a3bf42e983a50ac22d1440b881b0f261d9c65e93771d3234fc0f8908a849f01ac0348ac51df901de40a83f3086e093c03b852910ea21dc41c85bf2642199458a85790082247c2e6838d071e156481b90731df2181c0fb945704c20c1241cc815157a0fca410c57925190fce62780770a5225ac1f9802b87520e8c7e1802b1f69205603b8af31f7e14a44c5824f1e8601dc32086430c763f1c7e18fc90ade4a740fb87a79dfa086c35ecd3f0b1f02a471943f395e63efa127c25500ee02e47df80ab0a522f1c5e4898b0842105c4b5897724b2135427383d1049e080483880390781093e2948fc70e621e9a03bc24f19f214a41f9858f086e030435e893b00ee297a35ecfbf07ba3f1c7a186bd0fb707c456e46bd8b7e0db4332458f87e63d0c12785290d7a10ac4bb898b14b218544ae8fc9141e42e477e858f20751af6294898b07e63d0c67c8fbf07ba0f6c321863b1f8e3ed47e18fc90af24fc465c949712b90fce57082550a5233e47df83dd1f8e0f6c7da8579049e262c20b8977048e037c3ed43a784523f22127c52912d633e46278815049e24ec12a8f431ce6077482f8fc71f6a55fc1d18fc30cae3efa1ced05f2afd093e40a8cf9189e14a44b5824f1e862b542ef85fb131a13fc1ce84110862195c32789771f863f241e58383074a08a441c83f2873b14a440a8cf9049e2b542fd898d189e25ac43a8877178a3efc0609455073a0e9c0508d7112561af44c748158a5225ac4c584211f7e10ec40a893b119617ac7e388210c064a747e48a650ba6297a532c0b31a7e2e6449448219dba15bc53b48159316091c7a1895d15b23f24a468613131d01de03b935a8f030f6c7da45298bca2b2c7a185290962465c996843524e614147df88210f0202a40448d3f203a511c1c690f903ee40ec7e38fc90c820fbc4bc47819f7e3d0c67c83dd1f8e20543c081b9041520562ff95b914c914a6627852919f22b2c7a1881515e702dc7194815a40a3efc95d8fb5074625b4321863b0c823f0c7e48fc70ade161ca8385cd248a17fa294cacb00fe14a4410870d0a0e1c043978731146615dc82c8a5e8a532b2c7a18add189e00a440a81bd00fe2b2c29480b125362b540f895291d323ed40be87990ee20214001958f06d2256a294c42f15963d0c5e38bc91a7e02f42949309044a3eba565cacb232e4cb421a8507015e02d47df88211a7e407467c83dd1f8e07aca5e8efd1e7e08d47e44acb959624644104acb95e633e405a80b90112080494d8fbf06f22b2c7e34af3902a2b8605d8e3295bb283c77e4adb80822b2a3b5c76b01092b661ff911507fe34fc11082251d823ebc2c9833b21312b5603f8fc7042a183682f860c959f0f747df4815a40a20547df4acd845a34fa565c3d91f692b265c28d3e958f55f44e14389a64216fc1c4447b893e11ea40ac3dd07b62052562d4011a7d2b0e1ff903a95772a5c1b48a80956b0cd45534149829238ca53dd25512c929e611d8fc894ef55fc7e14a718a0e523a529c61314a529b620b8421156929760d381a103363f0c6278e991d82158ca0193511ee5296652c86291f92184c30a8ad894b32b5c57b86290c2e3f2252bc973082625fa494c2351df9249e49383691251) (q (ReplayFast.packedGroup 6 0x1e8c77e876525f2232a1a4c02b0c9a2052127c45b1f91089e0de92610f2a089c6624245848a0d240159401049e3bf2465d1f719f10d266278ec1009e00ac7a18bd706923efc1118fc91032232c7e181ad0c860ea4113824319f2453c3d148cb9e8600ac65c821f11630cec7d7481980560ffe0de929c869300ac5eb8f43048a3b0440c938d03620b2c40a802b0b9a0ffc08895bb22921c1c3a4832f069120667a1802b102a17341ff9290848b34fc7608a791d82449412288190056091406f857b05b606ba40ccd3f005629e43edc56f01bd18363ed860c902f07c4a2445458a761514303436f805e0dba2fed10f0d1a17f235ecab71582104c56b46758ace260a17ac51905e918367db8c4b074a3ec22fed1a50cea404a2d1c42314d9163e2b1897683df15bc0f743b98ba60ee22c5c3fd171915a65b38b9703aa2c7a1dcc70122b9089e91983cc83df452445841498aee366a093c5fd142900ae0158fc703de049c0ca8f4303323f0c627863f02920ee467c81dd04861e8c3b2813b1a7e1ffc9bb839715a905267e38127005606647e1855d032a3d0c31f8c4f032e3f240a4835b045234fc0548cf9016207741218fbf0f460ea440c898c8293049c01581991f863f247e381ef032a197c7a1863f032e3e5c0138aa10ad234fc1138faf05e63de42c58183149209ac50281491395162e00381dd0b1e33e22b4cfc9032a07a61148f42824f07bc01581e90b16049c2c9856921320cec9dc45698ad23a62093c58b03d23d0c7e4812725e608a469f80a929b9049e0f4802b03de3d0c7e48229024d162e74c8fc703d23d0c0eb802b0b46484402581ab189d15a67e38f4303ae15a4317858a8b4707a474c8fc71e86075c00382151f9208a435e458b92ee313a0f4ce9903de00ac0f4858b048a1ffa2c5cfc703de07a42b5892883d30944015819d1f863f1c0f7825512523f2431881e921be02ac05c8d3f1f7e102c1f78a8e8697078c67c41ef83de3bf401582511e8608747e48a0f027634fa0f7c02b03de06546f88007141e1af410841ef9f8e3bf474c81cb000e091c10640778cda51ca031ced5258100ae7e38ec100c601dc7a1802b069633e42d18fc30aba18fc1108d3f03de162a2d1cfc71e8633e41108d3f0b1606941aa82231f92161c19d90990b7e18322c5cf43042a205a1a5cf431d820d2c1108d3f12d606b21a5cf431f8e0d2c31786350c823f247df85871586448a1cec1bd03750d2e7a182211a7e262c0d285a2805701dc0158f42849f3b0411f822b069501de12880639d823f1c0318fc30aba162c7a1863f00ee33e40ee8007042a07be6278029073901de031858b1e863b040d6807703de093a2c5c58b19f23b040318fc31f8e232c5118fc31f8e18f45708fbe9447313c014855d073b16141cb839c9197162c67c8fc711963a62507d0f91e8525ae0f78817a4c22052031cec11f8e25ac7a18a0f19f20774003821104463f242c380630f4636541218fbf0c5e205a031cec1141e33e46278029009e018a507c96b1e863b0411086bc80ef01dc7a1498b9d32313c2b481d712ef00b43d0496b9f8e068c74c858b125333e4465c1e32af5162e4c58ec10b1629e2458d4630e8d20e677a93cd19e506ae01681ab1161205e5618ada902b088c7e446958d2a1862405c04f23ed0ebe2f683ae8fb71f6c7d983a918911f6e1d083a318991e064f489628ee314640d48d6327ee1ef23b0c7610dcd054e91481528ed349041db92048c370e5c1bd45a381520d6a2c5c56b1dfa14a4566456b8bb20fca22dc23b1a7e5004adb43f383d24a821dcc1ef0b2d093e1118fc924c22b6a093c80b1a7d01de10b8efc80572bdc77e4027804e049c015857b03f6037c7e4807719f20fcc7df8e6508b620547da92410956068c0ca83c51d820e3411783b90ba63bf2100d241227e47fa03bc57b03f6037c77b8efd0156065475f8d3e8057049c013802b00ee3f0a015cc4f07e63efc0158cf9024e009c1278e9907520f6c0bc8fb50af2168a03bc6590ade06745cc8ec11dfa08bc7e4824721e900ae1f98127004e08040558d3f005601dc1e080410af2022c06f8071125101de69f8fbf004e01dc32c90f51f92407c1f7842312f100ae09383f31f7e313c03b802b084609544b643f395c2049a0bcc02d169e1c22093c02700ee3d0c0938a5919f20fcc7df845b0ad60f041b092410956432c1e2838d0b160ee40bc85d31989162e3ed80268ad729641f980271e8603042b5858b289233122c5c3f31f7e3d0c013856b21ea3f2431d812714b233e422d85bf127915ae0938a5919f20fcc7a180270af605bc0f888151dfa3ed41b09241043a3f24326858727e23be4809445ba0be1e021f9cc4f14b233e4093802707e60e5c21b904914be25aa1f9cc4f1e86296467c8029004e049c2bd905f1f6a116c7e1957f0ac220e43b7856b15b20fcc7e4456b837a07c4042806b1df9116e7a1802700ee147432b904908763bf410e8fc907fe066456443b98af605bc78f860682f3105449c41279e86313c0138bc717923a643b8839702f233e4739881712ee3ed43cc83610af232f49ff940f1f8615ac13283b91f96175c6d49583050205d43388f970dc247ac358858b08b61564131812720c905e662787710c360e5c74c81791f860f040208769037a481c3ca4769805a1da438441798c36) (ReplayFast.packedGroup 6 0xd5494d824d06d20b4c19283870c0a1f847ee424fa07e13bc94d824d2432104485a8931085e25f412787e10d8203d4125847a86ab10444b8896d085e1bcc1aa8a1b12cd05fe217817f129e33ac4a4446f91fe0572227c16302b910060ab815c873f1474184822701450e1e06590350dcd089e18c815d873e04b40ae83870ffd05761cf84011566057452784031512179460891591ada2ab454a85050822179c1e58a9f01ba2d6a0aec39f08022acc280812d0966057454f843d044e274428982d908062a2424f83690bca30446b68aad152a10442f380f507960e0c1628c850f8d100e21a8d6c88030e7c28e830901460e7c280812d06121d94113868902c235b4608932d0822113c2008a9d0e2a2a62200c11b0a2211bc37986c101ea100c21e8a8308022a3a237c43d0a222a1c5558a93093e1b0407a9306889f1e9c4e54405a5c61de2200c49f099d0e7e09695d3073e25921fdc68902590e7e096830912c61a244af840307f50b161e5838308261fc43e683e0855749b416242a3863e05842f286050fc2393a127c97d12e2264cab08611073d09165e98bdf07be2cca0bfc4ff0489057615186a3183104b609687e502b904b648c815d02fe2ac455781610bca30449968aa9152204b4542417f82ba147418480a306421474184815d01460c640bf8ab3049e2a7c0b085e5265a2ab4ab28a88849f1474184815d0146481494d850505560a8c21a8439017610020bfc51d061205740518319061205740bf824f02c2179494d85668803532c202424f8de6112c0b0846f265a093a0bfc17f21562a720bfc15d0a3a0c24051844b02c24cb4113824e82bb0c24200815d02fd0e7e1c1883a82ff24644cb84ff12a226640bf88ff067225bc4c2824586d2127c3439301089d05fe4cb86f713310576122831d048a0ce40ae824508020c2412688ff02fe266c4b995650bca26520bfc8ff049a13e41cf85e513250576122840102ba4a6c12686af11fe450c0bf899b12e6295c53395651fe210e44ca417f880209140ae929b049a23fc2f2817f073e264a122c49b08020c24ac6815b25361afc12289551312192c8b58972848b56340ad929b0e86258c28e89e904891d0e0ad919d090a1f9c2838531253604943808ed9296e04842e8872a88030c6420046f78bca30444d28aa88803258418c840089f3256c33f84a109fe427c423884f21b61fb42279501124d10068558401044e35b42f295e5086a1d0c4964401844e0c84af289ce82ff19fca6b84ef096a0c240bf8abf213e0b2c06b88470802436ca8086f6848b028c4b1895b09f24c04122439f92e20e7c4a947ff8612147405147e58a3a0c2418c80a28f4f27444e189c5138e33ac4e7475f8bce1d7a3d1c341060d11be0cd884f109a1fb43fc94c701ae11bc16588fa8e871d0c4e147938ace256a3b2c50522d91c5654f86f30e291d7e27f867b16b61fa4264884d0e2d1c5654f871515151d164e189cd0e8755944e347158c2228641aa46f7859a248a325c2cd12a917f629e93588b1f1b5c6f04529866a273a24dd5e512491016a1481b303520edc2c6904a868b0c7c1a28006880728441aa43fb924a25948a185e70fca1bcc4ac8a7b0936211a1f7c61510850ed63af922e874f1f3c864954286ab179c3f24349904e192a113c159044d0bd619a92fe849f005c37b89c3138e1bcc4f7819a848b35bc4ab4227896a28ac15092a6833713ec38a417f89f619fc2509160805700b41d48ba30e11009e0138529044d009e11381e9189e34fc0138ec1033a3f0c0158fc902fe3efc31b83a907de2a0c80f8a8e82ff2b84113402b844e009c760819d1f86065474c8c4f005a066c7cb8d3f009a00ac1278efd048a3efc1d480610ec61e4c0bf8909050209a47e58da9053a3de2127c1eb0ffd091611380b919f207a40e4957a804f34fc53c8d3f044e07a4013802b045a3bf40f5856b1eee001a113c227048a3efc7a18fc30c8607a46278aa128fe3efc7a18fc30c860ea47098a82844f089c835802b0ade09141138f4303d22f245e38ec104463f242c38819000e085c77e81f1207606a420284031972087c7d78da72b6238ca122c7a7044f3d0c0f48c4f0056089c7e182451f7e190c1d48aa1150603041e0891f071651fa122cf431a7e0e9c89282271f863d0c6278d3f0056283c8f092f90ffe33e40f88e99197a1e643b3921126ee002421590212afd089e69f8f43074e34fc0f4802b22463b040cc819f044e283c97c80c0844f3e5c74c81710b0e00ac2e6856f1e862f245e38a0f268647843ff83fb044a3ebc17982f50e861d147bc93f704d24fc41da87230bfa0ad445741e984a2089c7e4824503d218bc7a18c4f00560d241aa8fc2844f091409d8226848b07a47a18227189e34fc1d38d3f1e8609147e1862f0056193c7df83a9049e3bf497c8cf926ee1d9c3d2824308b706f43ff424f9a7e086c7a142458056193412741e9844e091462781e91f863d0c015813b1f9218e41aac21d1dfa512440b81bd0b1e3a62122cf431a7e0e9c7a18d3f044e00ac2e68593044a22c431241e9844e09140f48349844e06640cf94e283d33f240f48d3e849f07a47e442458056067c1aa833b1971089e0158ec1048a089c328824e844f3b047a188151d82313c1228f4306923f0c317804f0056193c7df83a9044234fc1138243042e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc64559416b844e0c644b18295139e0cdc27b831f01220c240b58aaf0d764e6404182a082d7089c18c8963052a273c19b82d9044e0c640b58309140a035c1e78b39150d0a56a32822706322abc35d896309ee0a5472e8a8707e22a4a150c8011006436c3bd95df0e75089e15582270132019c15042ab844e019c18c895d063241b419992b1284e215a113c09905560c7c18c800712ca0b4c1138ab085a702641aa82ab05a60c7c18c8965000e05ac18482d902364d3c54f80ed079e2a242f680832b4a107c8a942d386322742155c31f0632001c16984f5061217b415542d386321bcc1aa84f506120e6416989cc87330c6449286f309ea0e6415689c68733223c1b3904286ab0e6404c831911da23a412e80f9024a4e2c0aa82951cba519487587e715122a545588a9f004a106435f867f01d20d521ccc4f506120c7c18c80070bda4854199832486e34eb491b92a524550d1691b92b327590ca666a8e6724f10c96423859d109d0a5e66381e31cd105ae033816b052e0abe18c8aa4852f05ac04c8067052e0a8618c8aa6852f0c640b582c700ce05ac18c8345154105ae04c816b06322acc14b831902d62aac4e7896305422abc981880c8543362c54e930320190a5e04c831902d62acc18c816b15560c640b590eb2b9a39740468a9d1ab62a4a0d7c0bb1c9d05ae18c816b013206bc14b82a1139646b44af42a1813205ac14b86f3035e13d418482a1063e001c2f49215108e436c86a8924854302640b58345052f0a840d7c1af052e362c1568a98852f13d41848296855b12748d541af835e2ab20b5c319055a026415086f3055e12940b5895f16ca272a0b5c6f309ea0c2418f816a855f25844e683351d0d0a861848965155a274418f811b05410ab618c82ad1552257c18f8227000d0ab604c84f5061206bc14bc31f0732001a0d7c4f506120c7c00385e92b9a397414a808d011e2a542c7824107e905ae192800681330c640b59459013105ae033816b052e27244ae8331063e001c08d83091d2d05ae16a809902d605c40b788e111a613d418f80070bd22b440d7823f0b361704a1d88be82d7026414b816b06c221ac445888f02360cc487488c882d7026436282d5280e026436282d502d60ab463e416b8132170418f86c509761a8400382d52b3a05ac63e8691055e2104960808f1ac61a0c05d80b510e10a5e04c84bb01f22ae4362890105b20dc437582af052e4b04909833f065227821b8c099067e0d0c25d86c50d4224043a6434382ea05cc4f0432982e64b5c41542a1800e17a404184232505026604c906c852b47941508dfa81330c6414a8aaf0e0e0ca419f812501310ca614a806706322a944b19185139d0a56194829506322582194c343225e0ca21aac10d0596551a1a1c15506530ca414a83190612553c400904d09ea249489d84cd05a717b41694329852a0c64163c06712b9026607f889d01310a5618c82c7052a43344e642c7a19a089c18c80671392046c28180670612020c2f695552b021dfc3c184c90fa621441f4871306ce19dc33f8429152d0a568da94270f0d0266897833f037a27948518e6f015202644f08295058d0c962f482d391d6553a151c0011c9d08c611282311dc5093e0e18f14844f405caa7417f89560dc20aeccef1e6e07747d5412d9eb208647864067825a0c6c033412d82ba019c0b1812d067611cc096806721721b24a46833b02c6535c26c84d706720d3495c9287200a4cba0aec31900cf2464033812d044e1c1c2f283090a0256840bf874f256a0cbc30591591822100c6b6850508220a8c08d824f02ba2a648f88a8a82bb046c16985e7064a1a1c06e80f502ba53cc53e43259486210c52042d394922a0c4ec8a8e849f293454e80dd049d0a8e4e589cf138e271442189c282ff56848ac84031ada1414208856702fe57945548a4b155e2a1406e875e844f0c8415185e500ce04b40b091591822100c6b6929b09ae10441138aa9155e25045488a850ace0f2c4218b5b0c16035c3118746858b1b1441e42a3abca1b3c2f28067054642ac2b342a38d9e1794096844b0546100c0b08b7102ff05fc4e7424f95265664543417f8e8a272a0b2d37d1f55019e127812d0e0e05fc0b2833900ce141c1948f7511ea42d42af8c0b0e560484313853b262d019e0bf833902ca093c09687070612019c25986c517121d3c95a9219068610bc857943d0dda1acc858898080cf0ce4126843d11fe0cf4a6b8c110bca13bc1698325093e0da41aa839f0a26019c4cb897b0bce42e407a86b70589019e34295650b3e019c4be439f926255944974355925a264486189790d7e03d41dd432592e225bc4b6868709420b3435f85e710910b4e4a88953128e55944a7417f923204b438385e5064a1b1495a860b02fe257c8ac8c11080614144ac89571086256a0bfc4b322b23044201850505a605fa192d5a1124a57944b042d38b36148a151d5a10259093e19082a2844f0b5ca1e82af222d05fe4c3899312e225f424f8383245e1f148c8415d8cf62d6c3f484c90e3104b61cf817f049e04b40ae899b09fe113c90c929b0822093411389550d0e11bc4b98a1d1c3e1fac3e9946d085e26548e9897e82ff0e7c0bf424f863a05720bfc46f080204b40ae830907f6113c90c929b216a09341aa824f02fe04b40ae846f07f6113c1849219216a) (ReplayFast.packedGroup 6 0x5262494c007105a24ec7ba809121ba001c168893287db28cc1f686111086242211cc2d70471249e33b870f15bd11e627a947c85ff470417f8478924742ac484416382c6001a484c24d000d23ee35f9126913b08fc44e88aa91eb37c40e081db1e2923aeac988eb1d5a073c73448eb838e078478a48e38a1253f2465c8cd1187012443448b9948229245278a431416292a459c17325e122c60f992a0915f1af47a88f5b0c663d7235ec6bd0c7a18dc7b146bd8d7a3d4a455cfe10c7619047f9489d8c72190c7f448978092028a447c2550351221e9769554910b259419b892490a750445bb484f96ee4ab459a4841839a3bc2418ce1b0382377a415c82b03a60784702482b9b7e076c6e5482783ca3d9a411c6f31ba5207e4ce8b25140d20660e88ee28bbb18a42ee48179bba393a40ac2191e351ffe6e78e4f03c632623f7c30f219d1fb6442888700491fae09481b721f51f9621594308fbb109487846c78d8e4fe23e9c509252d12fe25f89de8f9b1aec25292fb097e238a3e2ce1f09f243423a0c741298d1f0e2a385af0d8e569a3bfc63d1e791d862d792c2860753346d24301a83a1bb2130d03720e60094180826106051d7e19889b8856b0ae406882b48e7b413419b873d06bd1d0606b8098887b0c2421e44818902125408a46ef9e1a3d6410b8ec687af12941eb8bdc8d2346ec4fe8a0c8a971024205839121310f5e741883e878f452493d42cf861e028a00dc01f0026002c00d82ce874f0c44aa8434390e604aa18dcc15183a1c3c60d42cfa6e64b9a13fc423269250fa12ec423238e4da4a1f412f8e2619dc3e780d708d20d9c09783a684970cec11393be827309fc9a2412b849a4d3c50f824d093a012427b825d04963dd445c83430256037418786ef08a613343f785a70fd21e0c401884d027214841ee8712825701247ba834302560b3c4e0412b809204ac4de424b84ba093418d824b0db6012427b849d13e2525c4fc82db0d82225c0af861306664c34208841d084a276c4ea9155071612e43ee424b849a0c6c06e8a1f04ba057c24e804909ee22e422987ef0b4e1fa43c1883710062134290841106861bbc26683c7061e04e4125807f018d0f1e5ee89f12ace26aa1a1c3d713ed0c6e1268a1f04ba057c24e804909ee221c44289bd13764e2418d9497063a270451682db04a24a1c76a83531ac60cbc3098043261a009421280f7205e0d0a18dc049137a09340af88b907ae54bc4ce83110bd2350c38982cb078e213a12eca1f04ba207c25d82df063611462d5869084bb097418e88aa84bb42ec50f824d093a012427b825d13ea27044fd80dd0d0e114c2d38803271d097616f84bb009213dc12e89bf13e60374360849d0c260ccc870930d10ae104420e84250b4e27744eb845107160d9c8a3425d82be127402484f725a21bcc4dd86c10c260ccc12e930c82571bcc09544bd865e43a21ebc6db137d0f1e3f6928b02190d0e36d89b284bb104444293bb083a26cc4da838b22aa1f72024ce5d022209740248157219a23a43b4425da19a0974481804902ae2ac454f85a9149d09760ab8049078e09741eb834310450f5e07c88ed11d204948d0425da19a09721e3d0cd06a903a607483d686ab055c0248aad1cba055431484cf1ca10976024815711d21d82024c25d078e012439b81570ec2397451f88c280931424024844302aa47741aa425d878e049439b80f902ae09740ba854b001e00840b98551118e055472e91e5205e230c31680f10552185c11382d921f6236470788e088330b8465343f78a92153c3128e64878f39740ab84f7078e230c45f841927d65734400808d07ed0f1e088876904bb09744818e5d097a12e40ab84f72ba20cbc3af849d078e1b5c36092c9261912f60ab84f72b9a5744046832f0ebe1dfc3a084bd0db629023d3c6132619097672e811104ba2bba3bfca9110a62a123b0c761237a1da609280f902aa1f9c9c581688ec3055c48180f9237a1d845588a9f024a05543f3938b0db6293c12e92ca8ec31da472e81570ebe1d8455787430db629323b0ca3b0ec11d7e0ab875e8ed339740ab84f70ed22abc543932315251da60ab876110ba28ec4048a7f2ae64fa23b0d5d1065e4ac23afca3f15151d1607682d90d46223c82f82b88e8703e40aa959a8e831b6c521473b82ea05bc15a4719a756386238ace251c320af46f146f7801200541cd46bd8c623d52348d2950b7a094c0d9857f031a0024325c1932825168e120945a83374374048412b901a200c864812b03351676a1f83dd0261163e2dd95408abf0b5c15c455d9a1a33bc3688d148a47367c7cb43d783120ae2095d54f10061434459812b07ad13e633b80d70571133e317858e871309541c4449b8b5e1d82159c1dd056511ee113908288e7019c7cb446f844e20c2227c5a30d7910f611380a2880315744c643fb8ed2417a1fac82d2bc90fc6113912c87ab09344e343cfa2563a4a15cc22705710ad611382b4865b089c19643bb844e39fa1cfc2271dfd0e66033951e806f089c01b435591520f52190c22714a90c7e1139502863313cc61c41178e16045a169c48f23310ace63a8c9c855f05543e1409981320aca0a7c51b029d0aae18e932485430b6c3a0423984721c6c37542958b822faa113c321013105ae8958a988133019c04c8227055d02660b582270132)) (q (ReplayFast.packedGroup 6 0x4401182f5044e03c445b818d22e603743f48d7709fa21340f1871285eb54bc00382570256244c188813512221f5c2a985410d563f2a12bc135067a0d4c12b89110256237212bc353067a0bd412b837111a2222c476880d02362004826935d06be23540468ec286e30d4c19e82572a5e001c0958f7507ee243c09a81110a9e15242a0842b0c064f0c2e193c10bd6020c6854353867a0bd412b813510fe21ec43092f710ed0cf612b8bd9085a0442119cee31ed608cc7a342f59cba044212bc257292e21aa12bd49711922d8446a813511ba1284088825705ea234421180490a4e222a17ac5072a39095e46a813511ba0d842a485410b863f64460424b83763b7a09ac2572a5e007c09a854f0a82180c9e182f504950c96a978371000d0bd617a90bb04af095c10988d1026a235443584230092222c1b093ef2412232217ac13507ee04d40598be484af084c12b88d104ff23b443588e500922c944454257826a084c48088d111aa21ac472827f1115091e12380068427304408841358d122d8409a821311d904d61b1811116c246f4218836504ae224c46883371eea04d4489887701ea1bcc08d846284af0bd45b091bd064a084ea9782571eea3caca97854f0a824f0c3038212864b222c59c886a85eb2d848de88fd118223cc44688f91eea23dc592886c85bb50bc003426f83c239ea125c1bb042754bc00380110a8205dc64f82270319084641883e283d3153c00f81bb0121066e25d9095280d05de65f8211000d058e47a8df11dc6073c7b341358d822452098c1f7240d026e0008e2d1bd6431c6fe4091842605dc0034065ab0e373a003c163012207a451a80651402001c0ab813480cb058c04881e9146a019421e819b000e0994137946f026102460cd800705be026c16e91ff00ca001c0cd812b28de024485d84f70092092c197881f061e0bd408d8a0501ae47b45de8787209a19dc3bd90c910021c4c09b83dd287d0bd60328007033604aca3780912176012416e824b103e0c3c197809b23fe13dc4d792b110ae21743bd90c91012314490a8677177a035c2ce424b80ca001c0cd812b28de024416e80490496267418790bb135e026c8ff8333064a3e649328c508497026c16e91ff00ca001c0cd812b28de024485d824b061e0cc450292751f310b761f680648137066c00390bb02c60194003809b025610f451a813182c60194003812b033628840ab89a715ca51dc098413582c6066c03289a7235a1b0419a8a0901221e3c8cd885f241a28ba098c613145d026e0cd93ef0136362c137409b8336362c0cd93ef01220b743798065000e0124510850304960c3c19e888111060b7c1a982f5026a04c4265807f222e03ac072839b2016347c24b809b2266268c9ee89a886a7019402480070d821bcc28187790ef61e0caeb90db100621441979277287e4854a4c863313510cf60cd93ef01222c9403242dd80ca28840cd93ef0122281c18782dd05eb035c88b42dd80ca001c0cd82df009226bc0488a05258e0cbc3bd9499100650d451c424b8092092a137c09102c601941678a00849726748d68a0682c7001c19c816283d3001c85d819a82c724240b181e9265626820f4c16313420e5c0cd800705ba0e1a0cdc0650496066c0f4826f01220bd41678a0306a6281a17ac26f0496001c17a83390122058c35789ff1ca50bd60cd81e90496001c1988a0114620b3419d82db1f3109be00394970336092c3868a33140228c40f48065000e028c51a86db121214243ac82cd04dd07a60cd824b00ca001c0f483d7067a0bd4518433d83d20194003824b03360f5c19e86db124628944d3433d94020cf44ce43d78122001c1678157133907a60cd80070e1a28cc573419b849601940038049025607a420e899d03361424380831d22d20f5a20ec065230a07a60328049135607a40488331009226ac08d910d147a001c0af921683d30194003824b140601244d5812b079e07a420e862b065e0cd450b8a3c883b26ac0039497147a09be39a826f05a30b6c74641e980ca001c095824b140601244d583cf0a3a0b2c1688a3d063a07a41339409031e09440d442d1a92e001a125c2d100ca001c1258091225604aca4b8a35083a3dd4517441d800e04ac0ab92d9134d092e003825100ca001c168815704960fb44d391ad14690fb61a1800685a3089c003816305a20d6c128800686a703d48d842f5867a26aa032c2f512420cc403242f580ca0cbcae84065800e019485d82f5126e2884003806505be487441e42f5800e0bd449d89430d820194228893d0946109423c809128de242427887a685eb01945108451127a001c19c89a1216a486448488ff0c0a1f8421783691fba24e40658bc107da31ec4a140659442114449e893f00ca24ec51989a12aca248a032c93f06a6001c35f84a51442094416d8a2d01ae0bd404880651266323c48484af079e556a032c007145a09444a18a2108a224f4432886322ca0194071890909e2184c9868411083a0314856893885eb001c49f82db04a2289449083531286129451082f5276e24ca1a9c0070676001c50b809109ea001c35f84a51442114449e825105b6245c1a9893306121a04166952d109219047964451800e057c416893f000e0b7c12b835b044e12ec228482d800e20b449d8f75012224a492989429253288400389290676) (q (ReplayFast.packedGroup 6 0xd2c7e342df83c2077c688416582ca0b7c0af82db2a5e001c1ac82e500010a8613c8e2282cb05940ca952f05410ace192833b04d60acc6be433b98fe32ea192cc77038a07441358cc885773a2c192826b0575084e109833b1ee209e47d4433b84260a141358f8c864b3c9466f81c31dd10b7e0af881685a336dc1358f8e857731dc6c142139b6a36641368da082cb37741098227003e0594128952f044e0c749be952f000e3ab47b381bf1e2a0bac1728e5b05763f420b2c2131bba089c00f82d12a5e089c18e816485a3084ca978227063a007c9be8ddd069e393a109cddd04a2084c16883252a5e001c0e581d7068a0b7c7714325aa5e001c75683451ece06fc78a82df85d6425c16f8e5a842709446ee952f000e0b2c109815f1956425c08642139bba084a17acd6b1aea0744639428185ea09d41408e8103963b9217acdc1039636041348d7e85bf09d496d8d9085832dac5b684ec855b0d347354273995e332a0ddc06721dd05d67788fab03a233ba0b8c0011c7904d60e48e8c804305c409a802111c222b40dd886902de05d4024830f111203d4198814101ae43920b8c135055a0b8446c40dd8bf6001a010c135055a236445681bb02de0084007817510d2012444480f50582231c078849d01ba05c416f88e923be0cbc0a08273173d0b7e434849d00922d9444442c1826a21a40dd804911120ab446c88ad02de05d434d86e505be101447441718092222407a816f02e205d488c8d5f1ab2355c4638277058212745cf42ad826a06ec461813511120ab447081bb094a22b40b7817510d216a440688c7100620143bd87f90fe60b7e23380d7258e0c2488942ad826a22b486e81ba855737dc6e781c9193109ce184867704e509fe6e78e1904ee394a0ddc24d026a22b40b081ba84e3196c04841bba536019c0b78021001e05d407881bb04e1095e486890a849b04d4466420d82e605bc1f59319000d07a61068e59000d06ee2aa85430d6642d43584135826a54d41a6835102e205d438a4135aa5e001c0b9816f0269007e00f89bb02ae29220d4c53b2709007e524801f02be29cc4a791ad26aa29d2095c07f07d1008e008817325ad007e16d8a288027057ca9782db04a228b4009801f0046358a088c111029204ac0d482df144d06a60888a468293057c523412b822204ac5348f75148d04ae0888a470faa04445358a4702562944a4b8a6f066a54bc00386bf0bd605247278111097254bc18e862f26521c8c0d486031dba4b541e191c90702415452d41a98ba60aac8f39005021d05260888a470256294425c87012a5e001c18e862f0e62442c99485770c061ac42e98c09026b09443ca412b884204445239497148e54bc0038a6b0b3e29bc0ab917b1371044628393b32ba612d40b08b71087e14b48cb8411085e22e2011d4832525004e00880130ded007e0d8929f03510066008872d0292141c2598588802304ac0f48509002204d4008811103d24ecc43b949710fe4bdc0dd4011825607a42848111292e06ec1b08257094a44ac29b86770022510413f8805226e22f2008c12b03d214241b085370cee44ac12b84f700920444a4b824d03760044011801f0032227c44a87ed0d760b34ad592fd111a104492e427f84ae44c40dd4257825607a489581e90222525c9d9952f000e22dc125c30b014504d645488608223093443588d5049623042808421049a23540dd824b1182167c0f4812b026a044485e912b11a2558caa9424d825607a428481bb0222145c1b08365088a0d8ca908f750f961a7c468860b094a13cc1268017237212bc400846521b6040424c86b704ae133408d873910fd095e08881e9025654847ba88d103761294279824d237220048268ec3011a0d8c1b287cb06be23b2126c36302220d943e591bd03d23dd444541e9849a3b0c046869f0c160d8c08883650f9646f40f481bb11ca23b4445926b066e21743c688ef10d509360f481bb026a153c2a485410bfe092c2e188c111ca44d446a424b82561f9408841e9849654bc003854f0a82181c9e181e9122621dc2f680831a2107a6095836100ce364c0f4424b837612940088023003e0064125887d009244f444d424b83761294a97854f0a82092c9e18607049a21e49c788050ff24b14433887302550936088843105e9092ea9793c32a5e001c18880110a9e1504303824b031a089c1d7424baa5e07a4109d52f000e0c941a887fe837704d410981bb1221084e1268339025506ee126952f026a21ec0dd891b0256153c2a98023003e012444c8343235a098c48e833b1fc6136412541bb826a06ec48893b3049906ee09a887b049a012427b9497113224745ac8ae50822182c732412b8426095c09a811106ca04ac0dd88e511ba232433f8c9311820ab4408827e855b095c09588e5026a2374464867f0aa61504355854f0bfe444446a424d826a23720ddc8d1025704ac43b812b2a5e001c19e824d037617a443c41bbaa5e153c2a08257049a1804a9780070aa604d42a082570d5604441b2854f06c6007c1568fff279222d411381bb02c50ab6a9780070aa604d42a082570d56153c00f8d111ffe22d41138fc7039a06ec78a424d867a04ac2a985410aae093430c948c849b0934156887e867b04ac12b887c85eb0d8440e412baa5e001c12b812b12260c4409a89110fae09342a985410d56) (ReplayFast.packedGroup 6 0x4adc30f862107d626da0a0c22700ce05045238067044e0504184894d02ae028c4dc90bb14d6059409e80670282089ca4690b9129a182c30e86b70ebe046c07a8a5b012e051c261936514a1050611380130282292c4168049230a20aa0a0c22700260504527882d009220ac4188013044e0504527882d009220ac08d8309119e0c8a0a0c74f0026089c4168849148a012441580f509760084184832f05c60504256854908c521264168049269e20aa256c013105a089c3728a4d095a0c2400f8423223604be86484230bce04ba418cb25149920b60098227128920ae00982271361207e7b28f570c7a3d7a08bc1170ec90d564ad8355152d205e457889d0c7e22aa341c0491549161607186828ac315841d285848a1f338c64182791a290cd66c88f2904f23db20b5d53f0bf104e6009816b1492257c09c8aab061e028c4af813915562ab41aa8b25139504e60b58a4912be2ab438086c10a1e0d544e5811b01ea462419a92f70f0e1e24554877b0f5a205c54c849d173e04e450648178a12446434d80d70e5e0c24502416b92be2ab440b89cb103e143c08d833521d205aa40fc95f102e272c556881f26c6217240fcaad15561bcc40b89cb21aa2ab240bc95f06aa143a1b8c259065506f60de83708fd706f44f640078fd6001a408c8e3000d1a2e34580068b13162400345598ab2001a3a8c1bd0ea109861308006830f061c003401b8036001a3fbd52f000d15160de85448fb706f43ed43b9837a0ee23f9c1bd21e908060de8200871306f41c447ed837a4a4a3acc1bd0eb10f3e0de83ce8fd306f456c42bf857e001a2a7c54f000d13ae27580068a831504003432b8656001a093c127000d1e760de879c8fcb25a4003467d8cfa001a3e0c7c1000d1f860de90888faf06f492547d5837a4c2a3e9c1bd26651f2e0de92dc803b06f400e47b7837a4afa3d3c1bd17291e360de8e788ef306f492f4769837a495a3b2c1bd22b90c9e19380068a6f14dc003474d837a512239cc1bd2bd511560de84548e6b06f4838447b837a11ea1f8c1bd07e1037e0de80de807306f401c4733837a47fa38dc1bd20551c569e880068e0706f486f46f9837a1cca37bc1bd29351b5e0de94d48d5706f499446a7837a534a222c445000d1a7e5c380068d1b40a4003467f837a498233ac1bd209d18ae9f280068c3306f49a94607837a4c522cbc1bd0b2d18160de906286b70d6c00345f58bea001a301c1bd200d08161028006840f081c00341fb83f6001a0c2c185000d06360de818c83ff07fc00341f983f2001a104c209000d080e101800686470c8c00341f383e6001a0fec1fd000d07de0fb800683eb07d400341f183e2001a0f6c1ed000d07ae0f58006837306e400341e783ce001a0c1c183000d17ce2f98006849309240034601837a18122fcc1bd0c0d022e0de808a842b0854003420f841e001a2f6c5f9000d082e1058006865b06f41964087810e001a044c089000d06de0db8006868f0d1c99f80068a1f17b42e184b30026574c0b08aab11a6257c300876505b253aca328a99282e272c08d8aad0de6058419a912110ae2174864850f0f1a49bc54788ef000e10bc0468445017d1806167801e8bdb17b42e181610026170c55480170a0e41044e58aad1506450c35d8a8f0dae0ccc51b873e8bdb004c2e18aab15522ab40b080170bda272c2fdd09b065e45c485f45eda53619d22e1c01315410bd65c882f5038206fc5b342f5972e071c5b142a7854a0a9c2344281850209ac17a45b99f723a440eb8f3a8b6720ac7168dc303ae37f22cec5d9052d004600891be8b1300443e94559802222ca130c01104c10f1e00883c68833004420c455780221da211cc011047107be00881ee8aab00449c941538022054a2a9c0110e050afe00882be82d300440b4454f802231522a4c0110b6515060088ae8824f0044093453b8022467a169c01105a514de0088dda8a4f00443db450380221d3214fc011053d13f600890ac89e300443534479802248a2231c01122ed0dae008836a88a300448ab44458022515a21fc0110e3510b60089072883b00443fb4405802216e21fbc01123490fb600890ec87d7004434640e78022039a1f4c01122910f76008903687af004481c435b8022404a14bc0110ab10096008802482bf37d485281cb052d004e128953505b6057c1ad82270025045623e848b02290ebe97c8c3284970994125430d861a258a1b8d04f01210d9637c952f13d5014e00884910916014c83990470049023e0478a81151a106c550435386ca0d4c25683ae86a70dc41a98165065a081411391d4875f05941b88353065a08148728227073747a408943878922044a1b8c35302ca0cb4102926886cb0d4c0b2832d040a089c93490e50aee4d1a1a9c165065a08140ff835303650d361a68bb486c740147354353a9420d4a1b0ce69043a3aba1a9c011044e40142b78165065a08140fa81ff004252f481b8353060e39ac9b6924f0dba1b7c00884df09ca03ac839835f81f62de21a9c227200a0594196820505ce089c735936d249e1b7c22f8c8706a32ed45bb826917610d365bb828317d10d2e73d8f3705063db21a1c98f066e24aa0eacb77166a07545d3433d97222e940e18b3286773ac40e48d14864b343475381c91e2503f607e82e324250b7e16f8e991962079475642df85be)))) (q (q (ReplayFast.packedGroup 6 0x6149289383053a080c0f68aeb28b218bc25d80d3002a41d4078844b10da197c09d83410b2a012c08587f70682034c5fe802900be1d8c3b387bb0f4a059c1b782431e9d059e6098f5b07be3d2a085cbfd021600bc02f87630f760dbc6098cd2821731b4660821b199d005611382e1048e16f40d992510afe2bac25d801501ca1f0c0c940d3844e042c06e816702fa4dbc0bf93f501a649420bfc167053a05f60f7817d02ce07d410281ff02fe089c80285470366041c0d6819300aa3482104ceb304463c5a0f7c2e302cd05f60b382e302fa067c0ff81f502161934737823282fb08140858167044e00840be853703fe08240fa8657028219c41a582e31cde41ac060417d8b5a042a0b3c17d03de0824102810b0be617b40b383bb0a6a14ec0fa83608a77089c01081410c9a193c2c9853b0c5a32c499383db1d3e51e49bc91088a6b059c0f7810b040a08242eb85350c9e32c474f83db1d4914d61dd816703ea08141b043bb82ce08140ff8e7a84ef0fa4a6d417d82ce07d410281ff1cae39a410b8e7a82cf05f40f7810702ce21820c8cee11ed208bc75b417d840a059c735814082cf089c08581ef0bae06442b1816701ba07d410481ff02fa09dc3c883bb26da19a429a8ee31e9e3dac2e5835d25a514d6113810b01ba07fc2eb83bb0d5e112c32785350ada3d3a29acf4f07423d620bec10b02fa07bc2eb81910c5e08242b18d0100661e820bec227021606442b1816701ba07d41ae817d0f361ed429a858320d22d1436783a526da19a43ae85cb186914d60be87990f7e089c085819101ba14d436786af089615b41b785408a6b05f43cd87b5021606443178535074a15061d08c610c9e31621ddc10b044e0eec899427782fa4ffc6674191904620b40c881410a8209dc7fc4541904620b47c44191904620b40f7810b03ea08240ff81410bae064437182691e463b9c2a0864f043a3e1a371cf311f3633a477683db1f3e193c6b245419f0233741ed8f7c877703740108541110506461dd882303de042c06e81f5044e00843fb887b10fe016c02c81910a6e19b424c86e308b21aba43fc7f703ea208c43d83bb10fe120c24b859490ff208c08580dd044e064c89980d890f7146c28c886d89ba137c3d1482d840a0504416819f1cd520b6085865703de08240a085d7033e220443f8f84904707bc08581f5041205044118411105a193443685d710f62206440826919c60f6c7bf48819f3a0f6c677487b821607bc10481072ad521b64498140905b20b40ff8f60905b208c0f78209028220b475c8cb504ee3b242eb83db1d8920b641181ef021617b40fa8141105a0f6c10b8ee704ee21b2416c2091a19208e411810b0cae3b1c085864d0cae07d47f7822f1e19208e08581ff0bbe208ca298f5090473b2c08581f5042e088c784864f1e1d07be113810b004220b40f74815a1ca0502366c96512c62574411895883df07bc366810b01ba089c35782270042155a3afc0f9095e043a0f7c2050ebe089c0ff82050d9a0eec08581ef0cae21ec06e86af102a4db4336814121ca12bcad88105035a016c2ca487b8216089c010882d8a8244ca40ad4df028107be102820903fe427436683bb021617cc06e81f5040a08240ff82270fee0b8435784af044e00840a0956b018204140f7834110fa537c8468e6e83df146484681ad0c9a07ba366c20504ae05022aac1410e4a095a0bfc141109a21ac10c817e88d32d3c801417f9cd236141468f1a829b47ac17682e30299042e44c81f5040a07fc0a0810b10fa11a40bf8d85043a085c10d8db91af604ec68b4469828207fc102889910fa07d4734821d042e086c7578e570276349a0bfc14103fe081444c887d03ea09d4775821d042e086c7c88ebb027634da085c88b044e042c392857705c24182085c88b05c205040ff8205113221343fb887b113a222c08581f5044e0084416888d06460b8c4358815110243f4234817f294252f49f885550d9a1344ad8903d120d213673d8d91051a3db2416c89d1116042c44c81f5044e20b487e846908ce134426c857906f60b8c006884c905b1fdc43d889d11320814191889f105a22046dd489f91023ac2416c2051116223408581ff02820a345f48c63113e20b484681ad17ae539244fc2091a2a02c4a948d551fbe2e6c5c0489d91320814433487b9132222c102810510f647ac433487b90f622664458109020e040c0fa81ff11320eec6908df716be382c84682171bc52266445810706462264430c20510c122360a08227111a35ca44dce7b1eda09dc7944899a9420a42449c8931c8a09dc775822f1d75225675788939f2209dc800488d96ea09dc5f3488b82820c8c1a948838cda4db2285c6c50a32019c28587070e9e0b9c91894da9103089c98d487f84d23e8a43ed1cd1b2101e603c935e90f708143af487988fe1244087487787ba0c1a439c10704fd21b67828b7d1e21218613f814084af095c74288611f2521ae7e98e9b051a36aa433c14110cb469c6e748639d4a3fc41468db290c30a346ce484da942321c131955e90932a4c4ac8a95235a2712418c06710624b2420b882a906351fc2e1408f80ce023a416c1ff04120302415c067151900060fe822700020fcc175853d0e361d7e03281408a93249436d89cc80c7018c0c944ad81ca0092231ced31cae09dc75d41578976) (ReplayFast.packedGroup 6 0x149e6f78e29038e371a292cdc71c7a078471442338916121c22482328a2314440e781e11cc1144678581c71d41142e68281cd1e1513d66878fc503be3aa224ecbbb165a077c5b7449b8c021744a1185770b911156033850725c909c6138820a88a3174c2bd85f8884b084421281d903a607046de83cd191110966f281cd038e322c1e68dbe870b0e143ca43f58f3a002ca4f43f19e86209c66c43dd8cba195c10a43bb8bca004c1ee89b10776293c4a28a4707e2461452543f1928a39b43a78a43065e025c20a883287bb004c1dd8a4f128a0124ad08a468777004c1dd8a4707ba29341f889b11bd2323452285fb14950fc600983bb148e004c34483f514950f7608883bb802625140a08021009226c45928a4d077629142d292f714950eee0098945009247644d84389882a47421c2c163079a3b5a159c72f05661cb21b0ce331c9e07846e7435380e20e721a7cb8d26be07a219cd04d06710d2e1c0840c867320041864319a56e464c363861f07d50c3627995a8853b03d414e408f8e0a023a185c2470d15061e1248186805f00bc2b0430786a605020a4c16102910c06185830c85ff0ce4af241818026579201dc03b030105f60b9817c800f0c8c00340e985aa03a2173cc9f041d0b4e39d8020859f294c09c42bfaa52490495d821484173b5c10542bb812e185c17f42b38dfa149a14ec29d098e13144ef429d8a221b043b990d8842b329410a429b89ae39d211ecab3047a259214acb91052a07040e78b9c852b2e5c0e28bba849f0c441858a4c84870994167423d859e293a119c05d004908c64ab82cf150d087e0c28214843345343a590be840b3d4c0f08e7083eb10b4182411782ba0cb40b281f50c0e045c16585bd03620b2c0cc819a82bb057408b82cb044e1da40a086070e4a0814302870305750816393871f0e4a057408b82270ed2181c30282cb02820aec10282ef09da2eb41358b48840b2eac1358b4683eb057408b82270ed21ce430381f5053652d41f882cb001605041ce82ba83eb050403383090cee081418e8aa302fe25844e683cf0236570c54d415d82ba07d2102c117059a05020fac5df022e089c3b481410c0e15fc30282b282ff25840248aa282bb0bac08b82270ed2181c0a0815d03ba04620aec2cb0c32050208ccce304d6320a08bc1f5065a05fc1138769023205740cb871f0e4e045c7b382270ed205fc08c815d032e1c7c393811719b2074477182270ed204640bf815d032e1c7c3938117174e2e9438184ec822f0814175820505ca045c7e8821f1d9d045e10c811703ba2c5c10f8b228433077411e420583fe077412741ff998e071468841f582ba0d3c113876902fe07be64c8e4f03ba382a0aec2270ed205740bfc1ef0e7200240bf41ef8e4a18020bfc72507e211ec2a2864a8233136408c87250fd6115208cc119044e05fc26c87590ed20bbc74581a50cbe1ce42bf86b10cda137c2728009032e0e2433384310b2256c4797411982fe1364113857f02de19dc3ac812105de059409281190282089c03382e7078e4e9c0f78ab50f260504184849d105e4034940896483df15241ea417f85c2089c3b482ef1d1505f62c3859c80bf017c3c6416785de045a097c74d018104b6395805f8a121f4a029c1410fee437402f8961009255dc029405f80be200482687f7028243744b08049236a014a02fc4f50a4a10443fb814121ba128c54289610092017c09680531522023408d910d203e2ac430e8423155104b602f81410fee0124029811b216e0c2407a90dd027e2a4454d8787209a1dec40092c7095e55242518a8507164d9c0978aa880bf1fdc02f81410092014c085d1b5019b4134400878b0fbe5274236920080bf05043fb8049012e014e86e89cc802b089c00a805305c203349fa829d2b7d014e029801501ee402a029c2e10492014c02f81b281e706dc012405f830a0b8411393f5002a12eca0b8227004200940668249057e516425d94170492089c01080670fee402c575854f01e63fec02f808d0822042c21e8d5d10920c644e8410b92ba25944b1895923e62492066c053002a034c06681f90afe061425d9417070a042c448959d0271042e25d822700420c8c21694070602117c16940cd802a042c0a04053802a05043708053034603340854053802a014c066c227053a1b848f490e680a71b8400a810d044e00842d785b707ba1b8436f80150282014c22f80cd02171c6471240cd830a03c4066900a80a7505c1138021201603dc2a7868b00a5023e28c85d52569018e031863b0c823ff2031cfed0c6a3fba00ac24705c21a2c00a8141044e023c085806303da0bac22890e51ac61a3c409410b811e089c191806705c2126c12380150976008428c874f0e0e1b1495a82e70dda189c21f907d0d1e1dc4101850b12ea0302047c22706461fdc03382e10936091c00a84bb004214f438581b929e2018c2a986c50c3e1bb441e8771011e066421d86ee80c71fdc12382e101a604e41a08063110a10f408080b1052a2b1c212812c820308c469782191a69018e7e88f011e8e19047e680b10436351200ac24709760b8411385bd28b22bac0d981ed0afe017c00a849501ee040407d8f9527ea008412385bd0366061421687f70682064c18387c309ae2da202fc4bb05c2089c01090670b56018a00ac2270fee0b8412385bd0366)) (q (ReplayFast.packedGroup 6 0xd0404f821285ef1fdc17086e70b6e1b0c2a98559044e0084249944b05ee084a136c14123023ca41368f6c8b8f0b842d084bb0dba06cc30385a88b430b8425d91330dd216842ea85a9a2de00522d0c227107a12ec17086e908c24fbc76a832302ba358a260c6930d4a0a5a25fc1d917e912b60ed81e517d9117e76d81cf1e75116622c86410efd11667db863f1e750a865878b5303b22d5a142c1d916a909ae15082851ace09ac70b428584da0a146af4213885a21da000c141044e1da40d080010425111602182e6873701244ad435d844e0e6a125c1410612092c1ae85c70b510e6e301835e854338341508d6086bf0e741e7928686a32d6426084be85030924333422b99460504113839b05023282094c0b5054503960b3815e80fb04a480484ed00fa057a06dc32301a3172c0a0822701b639ac06880e50eae03c402280d3028239ac175820f05c60674a28822b1cd20a0c78d422b86a23a6c1158e5686a30a0c769822b1fa503960a080db1cd60bac1a685cb01a6089c80286730a7e110c0688021048e083c22284af01f641dc24c94e500b6223a06dc5cb044e15c4a7880810d5e305c830845f08b2039406d40eb81d612b2072c14106a2172c0698227004209242d080eb01ca0d7c01240db844e15c483086af182e036c0a083512a56091c6b145cb828249a42b880d3044e205483087270e2915d601f857503190826104821d042e3b422e3c11b110d0d764b0835d153516961b785828b4340242d2820e8b3b108c4e44583859a25822b2c06712ba014c4b1453980ce2a8c0298aae84f3084c13c81dd0be6362213cc27911750dbe2e585a886bb0504033830902fe16744e641fd844e1f4c0fe421f859623c4142826d1b2d07fe044821e803f0eec00f416da46e00bc0ff8d1102da076c6898cf90cfe0b94638822519f500be11f81dd03b2070c7e38f150282045c7ff802f00860bac1eb402f83ba07647e382270e663f7411f81171ffe05040e18f15031a15d41758ff51f1e09b47d5819718be00bc767416da46e08fc0ff8d110c6a171c0ed8cf9044e050408b87331a2a34042b2835d0bf606342ba82eb1a1a338c2c1816d0cd6168429c86850f720dbc5fb45fb8282010c175850e8603212c4e189c719262722127c24f060225122f9c5f3050a09ac79345f39b1e09b46c3427984f233841358cec84f30a1413c8cda8bab059419645b989da14dc1468b4a856345142dc81e30561172e0a080670612159c08d866f22c62a8a2d4c14100ce27244e689250b520f522dccca91a0a072c66145ab874a3f9a2d2c07b180116763378aa28b23018c7b38f6b0c663d622b4d26902811586380816785ca0bac0b3455389760b843b0454f8006563a2a2c02d1746500a2a0c16f02e607a229dd51b09d90cee19d8f1a89f713ec90d453592be105c4ac42058b7208140ed81d31d4114a680d87490b9a0fa215dc3370575140e8bc873e89c73a940ef8d0889a714a4559447d908215721ebcf8f04f236da190ceeb1b0a09e478d43059d5e3c640e48d12856339840e88ca885330e9440d876710150a56038808a82fb07346fb40a58a6a15a40ec81df16c5003e8558c1109665164ae98b83052a029400786c500ce456426c94db13a606a435982d90dda1b1c0be81e91baa0f5a14ac4b328b20a545c190b50176491214ac06714e20294a2c86c50966019c14a9205243214ac05780b509aa135c26c92b5053249644e981a90d660b5c376817d012237541824299852a486405a86c5240a12cc6eb881c852b516436284b300ce02e405d842f207e135c95a89d303520a54376817d0346024214ac42f017640fc26b92b525360294a2c89d303520b6435940ef8fbe0fe2052d43d18f6003c03380a5034a16bc2db855301de09462ec85cd03d103be0078c7b0b6e140ca1e81a5014a0e64a2c84b300ce10fc88182f301dd0296a1e81a718f5003ea2c84b300ce05bc0b98021001e02945c1809103d202d4996400f804205cc0b794590966019c052800f01df2e0c0f4400f80ce12cca2c8021014a094445f88e111a605cc0b7800f0a861b145c1837b01de024446385e708420da405c8fd4848b176432f405d848a00fc0d0900f1f420a6402e4245852a08cc221905b04890a965e78b270b222cb214ac2950342403a14ac48903f61b5c14c81950346181c8a084e509c6121c269830521021664328872f1901017601f816f09ca138c224848709160e7c182819500e20094055805c8483089c39981f8846741742a781830a9e150414c82b1054a121c23e823306420f0a119c47d0466121c1e142338a9e089c11982411722121c23e83bf0ada14ea119c5410086153c113816f090e11f42ce8545052a01c42b080ad046606641e14545890e11f42a2459d890e11f42a2854f044e05bc2ce8b970b4a284c0cc8b7e8b4b121c23e83c28b3b121c23e83c302de121c23e8a130b7e06641df9049015a2e440e08ba116f608ec59d459187b22ca22b6c65720911586243847d077d153e7c185408a8b068c1e14541890e11f41e181a5201d14ee5ef8bc703b62e92120c241163e070458d4241839a070c5cb402f848200ba29ac5350ad114de5ba8b7709d914d658d81d3162510f63688ea6884b165c20542b98f96098a13dc2b904f60eea04dc42501350d0e033843d06850546808815108f1) (q (ReplayFast.packedGroup 6 0x1c042bd805d04aa06842e485d120ca3b641c34063800200bc113815f01d61ccc163405f8002004c196802f0282017c031815f01d606840ba811903a20b42031c141044e019c392855501a21bdc2bd82550342068c05780bb01be17245c585d10816113c107405f8002004c1968141007a1c942aa80d1034209aa01ec02f054500061138101007a017c3b480ff0252018c05a800080c7050419a81e7038a018a094c22700be1c6c29f82b881ff00f4113805f0ed21c6c29f87cb005e0504131832080bf040401780fe807b04043db8013065a1c04017822700420e7c01e805f0fa610b426884db17262f843ac81cb0a6d0406009832d0282089c1e68725020211bc1a6810716bd0406009832d0e4a089c1e6802f02821554171886b025202a405a81008253004c1968227079a1c9443340c98282032427685b917cd03fe09480fe8483004c01781390c52133c182421f81760a8a107c21f1f45034601780d102810746120802f03f207441ef8f0683e7279409d89e683db05046138c07051a318a0f3c02f1e363ffc0e28f6c81ff00bc96f80ff25d506fe6fb8dcf037e382a0dcc02f065206e20e1c02f067506e6069820e82cb089c37b80ea81ff00bc96f908f275d03ae017816d1ece206466c40d18642143c0e1833480fb170c024895e80af22540a0402f80fa0c8c01740318cbe048409c402f81fe089c03e87f7002a00bc35780d900624c4c06882ef05d630ac22181b701a607cc0f38021020e41d407580bd00ae2f8459a83df17a903fe11382e500fa1fdc00a802f0d5e12bc01882eb03da05047bd91a30fee0d0c02984d281a301f400a81ed03ce03440d94031844e01f43fb802f05ca07b40f3927b182e06cc03e81b905ca406c3fb802f044e005406c80310c4e1abc93d86c903da07cc2218497182e12bc0f3827b212213bc26a814105d63dec16586b70926146433b82f105de019c0d68539211a03fc204841125fa0cc44e44031844e01f43fb802f05ca0054357927b03da07cc2218497182e12bc0f3827b037200841e3857d00620bac0a0887d04ea156c069862f0f423ab41ef8e9e82bb1904705412184e63fdc7fa86351ec1045e0198468819305045f48537051a2d3203ec07d02ba11ec017407d822e0504175807d005e0324156407d85e20bbc113870300fa1ce42bf800b073a153400a86ad0d621c9c76c875080fb1c0c17882ef022e089c0b28727002a3b6403e807107e604849ab808a80fb059400a87270e060bc417782eb044e213c9778121073a4a1c0a094df04da01f20b2c32d02bb0594129811784f2004c23d8279022e05741a24279802600ba0aec013005e05741138015024222c20aec44302ba1c9c14a935708fe15820aec0130659032601782db005e1fdc18e82eb05ca050406483590baa057413c87790cbe116c8c740c9805e094c0b2402f819207b411383f505620bac0a0802f04d603240f6835d065900be17b80c903da0ac40d0802f1c150bde0648ef719320ac611380c903da0ac4301835f06590ac606481ed044e0fd4158807f0e660bac0a0802f066a0b1e05d881c8563032417581411dee143a064c2eb0282032412b42a58bb20f1a13dc519020e06b484680bc84eb05046718cb104ea320a139d55d1ece18c431f8f6a84db05045d78b7504ea2d2a134d027271d091679d93cb1e8108ae2a185510bfe1502109c4550426174c2f281bb0d3217220ddc7010375084e92290b50176019c1c241fd848a05da0a4c16100262a8c16681830291073e0b683f08333076468641679e9e0764680415d844e0f342ba860e822b15a413d40e59072142c0f281cf1985033e0d195f2819321cc735408f842e3b3a021c0d302820c84287804300c606d41ef879f1b5a03247bf406387ae0502021c0d31ffe0f7c7ef401589760b840218015214e044a00ac06300860b840a0822724a203e407b801527ea045c872406380c6010c17084bb222e49440cd900f092203e40d18015065a02d439387250e3e059c115406382ca2bb4021c063011e010c0678253065a0922067c165011e010c031832d048d023e03182e10282089c63e86e70d86068c1b140438e4e1c9404780630d361c7c0fe8227019e03c402184df09ca0394123408f80c61c9c170869b0e3e07f41138ed50d321c942a9802107d6050403385d715c606640d185bd0dba04541ca843b089e084c0ae82c12142023c1718ba904d22eca08ac51707a213b408a80bb0549084e57180630aa6019c1ca843b089e057443881e70bb9057625d822709c2136c2ed849902ba03e400a419995c6018c39382e10d3612ec38f81fd0d321c942a9822700420fac03386ed0912123c27685db07a2095421d844f064605763f682b080c70b8425d85a10332018c36e81b302ba16a2031c1990b421b0c11390050aa60b8401081410dce17042db843f07ee1ae403184d9019e1cac9ce80d32282174c1394063844e0b8437385c1004216843618553033216dc1fb843f0d8a388490e831d200a124c247848900ce240c0968063016210ecaba85d90f45018e09c82270612018c21180a3058d04b6394906480c70504790822700c6176419187ed025a09ca0ccc5a10d86089c80286c501ae154c17084bb0042050490e85c71c421b9c2ea8139060e16dc3fb85591cd6010c0cc916f04da0bdc05880630c52) (ReplayFast.packedGroup 6 0x3f02172c00119ed0b8e0008fc885bf000469e42db800238ba168c0011cbd0b3e0008e8e8123000404842c78002370a0f4c00103d10ae60008da88563000458342ad80023eda151c0011e750a0e0008c9085030004694427b8002376213cc001182909d60008c3684e70004691426f800231aa136c0011df509ae0008ef484d300046954253800237aa125c0011a3509060008cf8844f00047df422380023f0a10ec0011f9507760ec81dd0231075e0eb8118843700041c24211800238ca107c4ad188108260ed826e84073c340e68d0883f31b4478d41ed82fe167c0f3ca810092255a0e8c0491519073e0008e288397000429340278002009a0e3c0012769070e0008f02837325140248a46836b00049cf41919a020734783418d9e260734686418582c605d60b283a3186a070462241659e9e070478341639eb20704786415f8002313a0a9c0011e8505360008ec08293000474c4141867e054a09bc3e9220104d60008593015a2b0c048412d8e064a22094c39708c104660008fc6821314ac05b852e8207000473940ff8002181c07f8e728203000422382f502e6174c14b40ff8002181c9cd40fd800214249778ed9006e1d4458e40eb81ba00fc00983cd006e05bc2fb82330b7e4c8421b9337123e00e41c683f681b700047528fbf038e3c32069c0010f29034600088eb0b2e0b7a064c00111cd026e0008e2a811f000401f818d0a7a0d4c04d407980020842035c0fb0225019e000816280c70004396405f800212740f081e51625015e000836080a700042d9404380020b7a017c001039d00a6257935706d500561048190800300bc113800100a600a406b8057040600540aa80f9021e4794257905b2ba20c8c17186af0085015e02b8001048e00a406b805302aa04340a0887d029a213202bc01500a6000411f81b9010e089c010808908f200a406b8155021e107425780d080530054031805f0052014c00087f70282160c092832301a6089c01085572ba23974ae686af05c60ba402b860b059e092432f8f37034a226a02bc00100ce07e4124862900ad019e029851b00ce2e944ba8f6a8053014c03180010fee05042c180c90a36034c035807900522f7c7d5810302125734846808e80f3014c00087f70282160c28d8b0b188e040c08495cd211a085c614406b80a6018c00087f70282160c06481250646146c01782270042019c5c88ef1020604242ab95d12b9a42341748eb5044625d478c4029847e014c00081410646146c06982270042086c014806b020604242ab95d12b9a01e435782e30892423410b8cb70406118a035c0010fee05042c18d3901b633ba014c06b00521dac0da40db8002080ca7140c98192014a068c05302aa0004113802102820c8cae680fd05c61abc008818504ad03260aa8d6880f300bc113939d088a03c2031c053044e0c2444b805fa19a014e00a80010fee014c191856480a700043fb806300ce014c4e4801700be07e41918149075a050400087f700ce2a9434089c90612046c8b18a97095e034c01792c50daa11b4253859b150255048eb85c317f220c441595851e2a3d9c10e88470436498a029c0010fee014c03c8323139d01e68c2806380021fdc031405f80021fdc02f8063864614e202fc05f0002034c3fb802f00ce01e42cd80c904920b9c06889c900c6014c4e740d1800201fc12481410b8a1fdc1848017023602dc068928f01a61fdc113802100ce0c240518a9716e6543a068c14100ce0c2428081370efa1dec3fc88030daa20343408aa48193050402f80790b36171400080db0ace032412381b8819300043fb830900fe034400b811b0192041c23386770daa20dc3bd8501026d034600087f700ce27244e584f70b3a554a03cc00101a61fdc017814100ce0c2412382e700fe01e419180c9139e27244e584a504d2519a064c0010fee14040a080670612046c09b877b0f06200c428880d154a2fe4340871280f3000412380d30fee019c1408abd0c1e197c21880170c1627144e48dd11385018e000832280bf000416580db007b091c0d94001805e05041138013065a000401e807900be018c39286d70372214c0e18e6b05060bb45ba8cb1025a005439a843d01062582031c013065a1c0401e8001005e057c303872b0a1203ac067825500f2017c03185a5028101e6000802f00f200f40838001005e089c36b82aa80c705540098125007a00040178141044e0c248978015112e160c02f8e5d00c601e60af81a101d5018e01e800100260cb411386d700f20954120405f805e089c0ba8cef1de21b5c09a403d80c600f4031801300be0bb4000832d005e01e406880bf0cb603242e885c90af60aaa064c0630026017c196800105da01e439287290e02032402e907e81a3004c196800100be0bb403180790e4a1ca4380822701a2032437b805d164213b2068c013065a000402f82ed00c601e42e880d10af609542e440d180c6000401782aa80f300bc19e9045018e02f439083fd00f1018e009805f05c600541768001065a1c0401782270042018c394872501a20cf48228329274e1c840b2857b08d6002c294935f1cba092c44240d184aa004c19680630e4a017c06881ed01760504431802f00021c0439482ed0192174439a8325075202bc1718015044e172435585792946298c1e0836f12ad0346196872905da))))) (q (q (q (ReplayFast.packedGroup 6 0x2512292c0131565148e00986cc847b004c11e435580260d52290c0130f01146e00985488a1f004c4e8450b80262aaa27ac013152513c600989ce89df004c6d144cf8026133a272c0131551137e00989e889b7004c3f144d380262d4201bc013006d0d36009834c89a3004c46d449d8026235a24dc01310d1124e00988888923004c4ac448f8026290a244c013151d120e0098a9488ff004c4e2447d80262a3223dc013153d11e60098a9688eb004c552447180262572237c01312c511a6009896488cf004c4af44638026291a230c0131249116e00989c8875b004c4e54361802626c21a0c01306810b760098aa683f30d847f8417d82fa326207dc0fb0ff906362ae83ad039a11f40fc818c811f014c04781ee83fb0b7401080dd0b7a106412481fc853f004c14f80f288b3004c465444585b248748bf43ef802625940248aa68737142434d832086eb1a543464357878203ca191c4d509ce0baa15dce491c820e8471d417f86ae03ca091c4ab26cd03be15d84cd01dd042e009837508b2042c09189cd02fe10d421c80f3219a2aa45588b2f245e04fe3ef885b21c1048e009837508b2025c085841112c2048c30a8aa9087210dc1cd80f309ee128c93387f48247004c1ba8459012e258408d810b0822048c1cd843508b5048e08d84f7101e04fc238847725c21482085c01306ea11644b0810b15622cbc6b6817f139a046c077c097057634742f784c90f1611d4077410b8026042c1ba845912c21bec191850724e614c48cb848302b603cc2f289cd07062aa408d841b02450c8e009837508b20fbc4b0410b80260dd422c8961064605840aa810b07350c8e009837508b2258419183ef873605fc085c9cd012e042a191c013155e0dd422c89610c122a6c1f78445139a1d0c52583232366105c554444580260fbc1ba845912c2046c07a833129e64a6455443ef80260dd422c80f307de179455443238896099418786870d5e0c8a1bacc1100260dd41cd844508c227349048960888b004c23089cd088a03cc5788aa908c60e6c0098961063f0cc418f446380261114079842b240a2a6a222c01315360dd423089cd12c242f4883839a86eb0dd42088d6c86eb0dd4079839b0946004c4b08461227a27321bac01315e22aa41ba842307350dd6208920506ae1044578919709620e2c1df804700820dd48aa84d50a0e4a249f8844504291186009914302fd116e99880f288b3004c548439b80262a8a1b4c36928ba47f21b4ce0b1c8202e464c435fa51203ca19fc4f105650ce638082ea863f046c19c91ec802f004c00b42d3830606ca14fcabb06d20e6a118c6fb2872008414f4219802607444ac41c3867e0d7c80d89e5038602840d4421382ee082c2bd85fe826b441409a401985a600620f3c69d042503ce00981e70a3a116c079831f04322a14a3282308433004c18f8a8708b62a24079833301f2079c0b084b512ae1fbc10c8a4121d629fa18fc91903cd03ce00981e7138603cc54395d303022a12079c01308b62a2437989571386046c56381e702c212d428e88bf0302090c5428a410e8a1a2416c94eb14fe2a0ca0b8ad320ae116442b842f219214c453084d709b20c7caab80f288b7004c0f3800f150a116c0c089c288bf060c01e42318462290222dd5a103cf004c22d895703ce270c22f91851509117e230801312ae079c4e1801308b646d43c7885f0662046c45f945908be419c8748a7e88c3004c230904d03ce255c8da89c288c3004c4008a8308b6255c27b95a888bf004c543911d1511116e0098a8088b3004c53e444fa1c22174404830c85eb0b2cacf42b98cae113a13ac2a304ea0e8c17a428d80261a0c4b141e78026079a03ec01300f9087610e82b885170a2c0a4421d851a0872227c30702be0e8c113428b85120a1c6dd41499d6205241458d788893060c2af444780262d0a155c0fb0f790a9605d82aa849f004c12740e381ee038c08941c393ce0cfc15281c2888b06f4123420999260a2c86841d7836a054e0a9820903ae0522104c209299d054e0a982091ecd05b60b68cd8848b207c7f2863f1fd500060008244887f000430642a180020a8221ec00108b109c60008270883b000422f41fd800207f2115c001045507fe00081fe814b000405240e58002039204ac00101290ff6000853a84a3000412843f5800213d21f9c0010a490f7600083dc869f00041a742bf80020afa1f8c00119290fae000849a8537000414d41f5800207d2159c00105650fa600086f887c700043ea43df800229da102c001040906f600081bc8033000400c420d800208321ebc00110210f1e000858884c30004130431b80020c6a17ec00105f9006e000801a875b00042914201800208021cfc00107c50e760008b40872b000476b438780023be21a3c001068d0e160008ccc86df0004a474177800205da14fc001053d0dae0009582842b000410a436380022cc21b0c00111bd0d7e000937286bb0004a434359800250b21a9c00116790d360008b18868b000476e43438002398a19ec00127a9082e000820a8677000486b4335800232ca196c0011ca90ca60008bb8864700047de432180021cba18ec00119e10c260008d3a860f00047da43058002312217bc0011de50bd60008f3885e3000471342ef80023af2176c001176d0bae000873085d300047dd42e78002) (ReplayFast.packedGroup 6 0x50e11f836881df11bc0778475051a13c413b852502862d9457284a3088e184c07991c90b7604e2077c5e504ee0a0c28584f50c52105c292861104f210d471f80ef02b613c2141c279126a09dc2f2827923f209e42e08142850302a40bb427984f213d421790bd0bca142c13b852509de058407984210c2638fc0b08e4d06ee38da13cc0f30bca142c13b8525027f04fc859414384ee050c23a827904f7179409c427984ee18bc0a1847502161494309818109e2056c8a18678828709dc292810b0d7611bc02484f709e24e6408d880102860cdc9ae873d239e04e20a1d0db209a11bc13b8525009213c408d832f0e7e050c3058447045202349ae813904aa53ec21880f3083e3d6213bc46f04ee0a34278811b08ea44ec8268801101a042ca2c830d0a1509de866800f02160604278427384aa0aba137d34d01e509b621380f284d7093c07e421d98ca088464d41fd83ae1144017414982920a2c10e402184aa09ac0fe80211c421a6c2c780f3247216f4307823a84d70084710869d04aa075c3b4802e8043388434e80210be21062134c4b901e5094e2e9879d0bda09da11dc8c5183d08d67058e410c863922117c40b07260f441f682b4845b38f471f86351c010576720815d1c9d079e00f80170a69078e2438233286507265f881e518a506ee59481df0581057e278831108c105366028d49074a353a098cf49074a3d42091c0c10e9a0e5207ec0fd026205342b581230ca6057c05a839e82bf15bc1ff412381fa04c4091815e829b03f40988123029a057e05c843e829b053407e813125f20674055812302be06ec184823b05dd06ee08c80b501720f640e7415f81fa057c098414d826203f40a6815f816a0b6a0a6c13101fa02ac05a8234826305340f3815f04e604c416881bb045a0cb20ddc123037610fc0ce80fc8377053409881e3045e03f20afc1c9026304c40af81ba8393078c0a681c902460bdc07e83db067a08be05d95fe83cf04c407e940103c6053405795fe83c703f40f1826f015e0a0a0f1c0fd03ce048c09880fd087e067419a87db04760b92098c123029a04640f1813107b221c2098c14d026203f20f3c0bb0505078e18e81e3059d057e0a680430246079c07e414d824603f40a6815f03cf196c32c843e82bf03f40f3814d02be068c09180fd087e15ec059828117321fa4134822f05bd057e0a6857b03ce048c07e815f04d610fc05d87e904f608ec116826c82bf05342bd8b9901f905360a68027024609ac21f815f048310d4079415f84d6048c21f80fd017609e20a6c12304d610fc07e86550232079c0af8253060e088c120814d05c60a64200426b834603f20f3c19501f906ee07e80270c0253640dd412381fa095409181190bd6007a098c0bb0ffd048e178857903ce172415c826b0262048c00f8329008a0dcc88c80f30bfa042c2cf83248653079c15c84d70a764082152c2a506790bc615c857903ce1a9c3d383f704010ae60f3860084d715e407e81e7173104c62bc83770262079e12a80fc824703f441081230262196c32c891e8263180426b853a82472c542218821008215e407e848d071a095430086a709ae0fdc3f040fd83ce14e41358041104215e458a84ab003a022c098806f00e603f415c8123091a0e341d9816b25de0ca207ec6010f4e0fdc07e412383ce14e4135882102462c5215cc1e70a7209ac21b882084eb0f0c079426b84d609d401342b18846105c23e427584d614e4300826b0a721e9c13a92450a7209ac26b843f232e541a13ac27504d6007c29c81e7016e10d430090b50f4e03cc08595070b3e4be41a142758a2a09ac29c81e702de00fc2bd8275016e10d430090b50f4e172404580f309ae0fdc2fe82b1201109d6135801f087e0ae42d8858701e60bc413a42b9887e09ac29c82b9096212cca8342b98a7209ac939860084d714e415c932101e5071608c82a3040a071477b826a8a73079c176c1d71dee019a0f3c2ed005d04b633f812c8033079c00c44d78a0e009a194caf50bf105ae26b85cf07ee05aa176c53907290ac615882ed074a0ca229cc5392092040a29cc5390a7a10dc07981d720be0ae229ec0c10cfe199229dd197004d14e62b785d30e9a030432b85c885e3089c31d82e284f309e404d83a505e114de22881f087bf48149204253872e417c1ef424b842a15dc2014235849608d412944e5839e0bc41d0809a85730ae41ef443f878210fc07944bd886e03ca244c609248107561d280f2814b082c0ea80a50771119e82980f288070854a5f820a87370e2c07943758b36167ca3580f284730b8408541c3896203ca041c42106bd01f606e83750cc5007e00f80830b86119c03e83ad0386461427241c382721bec1cd91df04721eba041c919003f007c1d681c30271007e2338083003e04e493d874f09ca0bfc3d7934f0302170a17fc0ed0c45020e00f80830a1508e62338139001e170c08d84bc81070cbc09c84670236020c085800f1b16170c87487ae8107119c11c8c1108060bfc24480f30f5e229c04187c08473119c08d832f0b86447caa7401f8662007c285813908ce046c18786910f5e08e4085800f004d08e617f90dd0b850746362861f0c420fb411c4013802607420f6c01303d906e600981b881fb004c07e453580261672180c013060114be00985828a53004c29a45278026)) (q (ReplayFast.packedGroup 6 0x2b400e856f00e602940378037079a0d4a039c233020101be00c806f00e50296056801d0ade00641fb808b82de075a039c0670fc10076056806d00e602dc0458821162a01042bc891f204612341c6801d0956019c0b587e0811701b403980fd003202dc03d81c1078203cc056808b014a02ac1d192f91e1102ae97c8f04814b03f40e083ae811703f40e080b7078203cc04583a107524be4617408b816e4be4618407b878203cc03d808b026230f2045c3a1075230ea03dc3c1011603ca039c01900e6019c05280ac80e701cc0568019072a01ec21b904880f702b400c812280e703cc00c83cf20b603f403d8167074a01ca045cf51187e0e8c7a5407b9ec206641114073988a07645fb406d803201b403c806d0156006477b805280db02ac00e807b00d901be01f81d680db01b40558019011600fc0df406d8032034c05580b30f4e00647fd806f00da01cc03383cd0af600dc8c387e907ee419476c810903c502ce00c8ffb015602cc410827701e502ce03380ab00324be438081bf046602ca072c1d31b89037e6e481d31c05036e6e381d31c0102ae00c80ab03dd033e010810a8157006403380ab2bda0a841dc40ab803203f41428b1080f701c43ce405f9fce0e947eb405d9fea00e662f83a51fb9006612a801900be00e402e817101c9017600c805f043d006603d80190dee068c0558b8b017601ec03386a70f4e15ec1fb80fd00ba02cc02f817c815701ec00c81a100ce1a9c3d3857b07ee0fa439981a300ba02cc02f80ab007203cc06f8bd10875006603d818900f615ec02e80670d4e1e9c1fb80b3019e0064100807b0af606840d180670d4e1e9c1fb83210c0e452a00cc1a10032042c0d1805f007203cc1bd80df003e02ec2cf83f0819f01ec2bd81a300ce017435387a707ee02cc02f80ab0072033c079843b06f6037a067c07b0af6068c02e80670d4e1e9c1fb80b301fa017c06783c1079e2c12059c03f079a00dc3f0407b80be00e40e380b901b5017e02f80670e024be4175405f815a41240338701015a03f4381879d00f63b6400585d3003e017c0558039016602ec0758765091622844d640eb8a32133c1b140b38f3a01ec380870300ce0b040dd81df16560ee202fc0670ad617640bd87010eca0174059805f01f902ce05581a9173102ae033851701d61c0405580fd016617643b2805d00be536419040b3825a02cc07587010e06145c033840f090e0ee4175412d81d602ac380803900ce04bc0579401025a03f4438905f034607540f28e3c825f1c0c28b854b0812102c30f84870ec902ae38180ab01721092075c0eb01721edc055851700ce1f2c00e812f00ba00fc01283930fc20f4c37f86fb07221892097c0eb017202d401c81ca81d700e407581a3054903ae0e380eb085603cc05d905f047503ae01c820301f9037e07e80df03aa073461840df855a340c0e68f08807300e40798255017f108400f40ad80ce0ce201cc067232e095400f8067056200e4057925907d60c8a01cc255015a007c158925909d2139c270838b0a2e104491d80bf021600e40f3814b077d02b612a801f056202840f38083a476042a033c4d50a0e019c208808304aa007c158809524b243fc1c580af03ce5774085408381061424056924100ce037c07982ed01fa03ac1d1820f095a12fa075c28b03ba07947a640df815a020c284924100ce104428384d5264241bc00f810b05624a2492c90ff0cfe0a040f34083815a019c28384d501d615ec0418395082204ba041c41104aa037c00f8083056103ae056857b0a124904033850709aa00fc77b87d7028603ac079825502ea03f20a1c411003e0ffc20582b0815b075c03384110a0e13540568255003e0ac404a928901be1fcc1a283c0815b019c28384d50822095400f82b1012a4a2492c9155015606f204ac42101e5019e04a81430176019c07e81e5015a393a0a1c067015a01fc01740ad815a0254033807f0a1249041a28103038e196c5cc40ad80ce03f404a807f015a040c05d93d2815b019c07e81d9012a01fc0a180ad0ada068c1ca414383223d3c32d9048815b019c07e81d9012a01fc0568395188a3d8482483a5097902b62bd80670e46025403f865b173202b2067c0bb02f902b60d080ce812b019c03f8095044e076427182031eb215ec0ca940101be352a04ac06701fa07947f640678a0e142426c814300ce02b40b1809504aa3a540b6801f090a12542f583bf053e3f520b1c14300ce02b42838509162a3f5c11381c5053e036c0b181a3078102b626c80b7015a56ca033c1430a12019c07992bb03c202dc05c81651dee075a0b2c0fd0a124aec0b2821b09a6005c222810a83c33f5c11381c501b6058c0d185ab18b1071697c82271fda0d740f08ef71d49025604a81c482e302d40b84095840a3bdc13c81db06b1019e0a1809500cd0a0e0b18226812b1424020809480cf03f40a182830a0e14240eb803f1dee022c1f1806702c645542ef8723016e46dc085801708b60f54957847e8507142412a80b905062c541e081a30ade2e6406d4283817202d40b683c103460fca0b6c0fd0172490402082950a21050e0a1828302d90a2e6678cff03b60c72141c5091a120e54081856d248241246868d01086e03cc0c6c3a517ed033e067818d0215075667e8bf31a060f040ea4279883a0d6213bc6570475) (q (ReplayFast.packedGroup 6 0x46e4400904d236a0eb4a2c8075077601bc04a82d528b2060c0c3809900d703b425782d5030609240358d62813303bc08583d50bc2026204ac01909d501d6085851b21ba0f54039c23101dd01b601e82dd120a143a01ed0cd07dd006e01e806d002e1cdc09c8273002e1cdc09c83410036116c360833309ee128c039801900420374085841f261a182c12484310c563d142cd82290f9a01d46a0407388b646ac077401b8e6e0d0400b8139072e2ce400d84a7093e042c23c80210e8a03bc12184628037046c00d910d01dd006e2188255049a046c00c80dd13be2b9414e86f10c160e040ff801b0c5610342d685b5013e0982036c47d0026128c5b2847e807b005c39b827a802f01cc085806d0c5e159c00b803d0db606041b0806f0f81020eab291fb01de19dc1cc407380da005c0b095d301de0b8488b900b015603dc3e080a480db42ac00b406786660cc4287403d802e563400b914302b6147407990cd099e00f408590b5096603bc28080670b3601b41c1841b027e08f42f38843107611ec1b3850510a901b600b851d01de090c241848f21c20b5c42b90c914c2117a033c0ef099e019c24186c1066610842f3850280cf0ed4077841b240500f600b914301e6433401e859f094e1afc41a82f50db100f626787d921b643849178482806f18bc0134017802e433401b810b0d7e005c024862f07de4384309885910b61fe4414803d01e602540f684a721e21b4c2ef83650cee018a01ec01707de438442c87f9006e1d0c1f7810b009211640dc82cd2032155c23c4037802e00dc1f790e110b620a442b90c90b4e0ccc30986c1007a025403385a301e618bc03682d70e8a0d5433d84f91c3d01b607980490372028c18780ef0e02228c23c93ef22320f5c884406781e60fbc024862f20be019c00c93ef03060d5445181b880cf03bc53082430306118a01ec7cf07de012491d847d0b8218bc280841720aa0f2c1c094211c3a091c1b3902507c201fc2ef807306c900de8668017806e0c7c01b80f502360cc4a79847d0a02093403691b50f0e1e243bd87f90f5a005c00c8157048e042c35f8067007a03cc0418111059a0b0c8c686d4810712e400c912b05aa0c2ca92403d8d7e006425391290da60b2c166867708c60cac9268326802f03bc00b84bb095e12e408584792aca03ca00bc06d006e03d408d833129e611f48da8787219203bc38380ab048e1e243d6862f002e042c35f958508c60b540c18327061600f40c7858d27ee0b243fe82592a4a405434f4017806e01b412680f502360cc4a79847d236a1e1c86480ef0156091c31783650a02005c36282e124760c2c05684630d42038c041818303a2100c27e85af016e08ba056c0f3236a1e1c86485010236379c18784790f0a046438980d720421dda00bc24d002e042c0ab84bb222e03bc06b80ab0f0a19f4187846281570c4407e40a584d60c2c078408385b2424c33b83a708bd01d616582cd29c6060c1b0406f8032057c07e403788b60c3440287f91006169c29a806d00de03cc03a847f0106182c0528019256e042c47d82cd048e00dc1b0912b057d029622d80ef0e0e5674085830121ba1d1c17f8360810703cc03a847f061a201c41488032192020c07784db04ba509c3ee859b021612ec36282e10dd600f433b81830e260c3c1b0408381e60c344038829100a1fe440185a7092600640ab810b11f600dc165905f007a091c2cd86450bbe07fc905403789ee1afc47d851f059a19dc1b08429006e0f5203ac6151ba101be22d830d100e20a440287f910061f3c40087d90f5614d427b806d097201bc23f861525460f2ca0a8b5d070211dc2369421058a042c12380750786166c12e86490db21b4c077822504420b2c166867705920dc41b0407586ce40941c4807f0bbe136c039c007042901be8aa91c90856166c04184b9061a20143fc8493094a1afc36c86d305960b3433b836101d2038ca3a80fb004901b6036845b089e143a036d2d9063e0b72033c59b0b3e4724079403785aa060c18587c502fd00c621e8118803b133c09c4007a482417c25580470b024cdc0b78019225600742358693006206840034031808e490482f8581266e00742358693225612ac0b780190062001e089903101ee479c0034031808e4174920905f0b024cdc00e803700621374175403182de011c2c0905d2482417c99b801d08d600dc033806d06de05dc3499119006217648ad806e8063011c2c0905d2482417c99b801d006e06941b7803080df438c260406d803206940b783c7095602dc8424067808e490482f8581266e0074235816f00324ec48ee810d210e001e0038024804705dc01180bc806f11ac349816f003217d40fd82070e3a0d6c202838d006e21e49d891dd257a043405e8025032e01d492d8598806f11ac349816f00320d6c255912b071a1c740f88037020a01b40aa806680db1464365849880cf44ac38e834105f900de089903123ce07d200ec0470b024cdc2eb806c8033006403380ad003a15bc01b820d014a17c432b85bf0b5a01cc079829705660eec1c3867101fe032c07e806f034a0e140ec80ab04ce09f463c40ab99ce33941d18bee814b00dc00c839500de4124056406d8e020c8201bc0ad006e2084079806d016e006497c818501f901ce2f885ad067d01be00c81b5015900de00e85b10032) (ReplayFast.packedGroup 6 0x49fc0238411000e009c12a84310366012c148834c8097001c12a81b3059606b4022861b0a8607a410a807f069e028c22b8443025249fc077836705f601dc025805b00b2126435b82e10216129c06f93752a8e200c3e7831b07ca1c3c0d582c6804f091c00f80ef03660b8408580a5004d03260338e34814b167c7b7407781ce09fc061407580d2050a023c007014a007c03b8075042a07a42178089299202dc023407580ea001c03b85070a2a15e430d80ab0016010402284430416539c1d5871d01860dac17c82f3085e0ff203bc0a5003e01d42088367047e03242ef85790c3602ac022911929ce042c33b807681ef184c09740c988aa01d2052c94b00eb01d421c801e81031a8c0804075848e01d203bc59f27be0d2203ac62f000e008c2bc857303d210bc0098047835a00a68f088908047186c0208402802702dc05d82150af2100a000c0c90002190c31d82e6800f011c2c092410c36059428280f7000e11ac0838110800f060c07b82e1034249040b285050b02011c30d80a5000e05bc2eb808100ea14c40878013005252cc0114075a0ba1604023861b02ca1454052818301ee0b84003807724821414ad880750a5503de0b283fb02ca060c2c080472482029407b85d702261b9c08541138306001c07780c30d021b3c2c08047014a49040b280f70bae05747d640f78a0a030c2358113092e03dc9fa86ed02ba0c0c23941658b02011c30d81650216005c17086e70bae066a0b3ca3f025d05960c1800701de030c0b1d0dd01bd057e1209204827f042c0778131028e13ea096c289027d0046008812c822f004408b415d802214ba0a8c0110a51052e0088522828f00442904143802205e20a0c01109bd04fe00883168277004483d41398022126a070c01101c102160088084826f004424841318022256a097c01108d10486008846081930004156863905d102ce07780b3019103f6008836b0a4d008e910810f01ee008a052c269095e0292062c2f3067502fe16a82d280f3105c1e583e110761f3c1c088252316027a039cc5d0c7a316a02bc1210cbe007a029c05724320844039801901de031c0298e4104aa108c00f4073817e091c062801f00e601e206fc01108e1031605f8057002e08d205fce41018a02fa063c31108e1031602b825500a61f942de80c70575015e06280df003e390402b80fd0fca01cc0638e3b0746307a063c61b0112031a02bc0530cb2068c02b405380a6382a096c4130921031606f80fd00f3031c705801f00f2014c33281f71bee085c6f1813b018903f606f80e584aa007a06fc0df1c821ad4158862f0216079c00c82470142031206fc0ef01fa037c727815d0bd2178c9a081a3033a373c60f8de3009e151206fc0ef01fa039431793f12b72174406f40fd9c8208d4724863d1c9e18bc0568246813b15e404e40df81be3904158840726820e6a072c2110ade15c409640df9c8214cc21081c281b7004418940c38022149a03cc2350cce007a029c05300f2521407e4079a5f21d34061405380a607bc03c80710cea04bc091808f80e6007a029c0db011e06fc02985d3015a032c2da80de811f036c09881ef011e039401f818b0c3504c606d80190a6e15ecaf6803f0c3604c40e080fc826337b41d18c0c81b700640e780db03b6070471e85371bdd039607281db01f9039671c83a31835037e2bc80df09ca0e84072412f845a46a470386411c9504b6727870f1ca5049e218801e8247205c330801e82370e6c03e809881f7070c07d411184821822084c4bd003d04062be80a481ff516400f40fb848214b207cc09f288a0262079c39b081103c627f928481db05cc12940eb803207f2074c173026d037e06f809a81b7036c0e740e383920c1206ec125028101b6199806c81af13cc1c440d382e60542067c019024d033600c835a819700642fc40b38032093a056c0190c0102ae1cb8376814b0e5c1be40a3872e0de204fc3c501e502761de80f281330efc0794095876e03ca03ec42b01e501d61d880f280e716fc079406f8b6203ca02fc4ab01e501461c780f2809312dc079401b80be316200bc5c101e5004600b85e50021004e21980f28023014400980110092006c037801704aa124c085807300ea0eec16a8183030e358c03e80fb0131004e0088049003601bc00b8255002610dc51f850f28b201d41dd82d5030602546b180fb060101ce00d801109ee012400980670a1e1d6c0364051802e006c00880490026516451f850e8023006c22d80f9049a005c0aa890324461f9c085809d02d211e436d83bb0b0a0144008401b802e004c08d809701ea0cc40a3878b0fbe006c30580730fea03ca039c255086e4d2a00dc11b002e006c0098331012e03d40a3878f10be01b416e945902161afc3c587df098603cc25c936707020f2c1fc406d8c2e34b200dc3310236004c04b80f5019a051a00bc017003d004e00b801f003603cc2f2806d15e211f4009848308fe2d9459284a5019e03ba036c01b01e62bc42f2847d002611fca2c91b50882042a00dc01b002e01ae2f2801e8037006c00b806d00d6129c251810b28b2170a035c01b00da00f400b809f08b6170ca2c810b236a1e1c3c485a70ff201cc1dd809501de02ac03540738db64b14039847880d75164085809505aa01ac0c180ef030e1d0423c409f89ee006c036803d002e)))) (q (q (ReplayFast.packedGroup 6 0x1c2400180a10f2e1e6438687b30ece018430d8315008a049a00ec09500e602540f5800900d2007469880b11bfd007603480030b3602540f5800901160e9400e80b1181d022e04a804703d601f4ac78bff016206b4020940b18861f4408940738ac6045a015c073012a07dc02381eb011e022c208859b0182023466b8e771886050c001802a811b011c04a81eb06d901ce047808d00e63d9a057c069022d01ce123808d01160414039856b016a392a039c08d011604b408284110b36034433f80af00e61c0c1fa8fdb09120ea41af810e81a30414045808d01a20fd46a8819503423b347d382371f9e0af41798f8a81a304b4208859b0e06034407183a906ad034620880d107be025c079810e820b023c20881050cfe165c060412d874210442cd836706ad04a643a8116824f43cc73d40658af20194069835e81ef0024295400d81ee0032092c591001901e603c800c8107020c00640018002003208ac375001902ce059800c80e701cc0064113899e0032018c03100190316062800c817f02fc00640bd817a0032056c0ad0019043e158800c8213091400640a7814e0032052c0a50019028e051800c820f0c34006409b8136003204ac09500190246048800c820b1af40064103924e0032080c25d001900de01b800c81ff4e5400640818102003207ed565001901de03b800c81db471400640eba1e2003203ac0750019039ea7a800c80cb0194006405980b2003202ac055001903967d2800c8097012c00640dda3b60032069d4190019011e023800c819f44a400640cb985a0032020c041001902de31c800c8153179c00640a1a0f2003204bc4210019023e321800c811b18f4006408b8c6e0032043c4230019009e013800c80db1914006406b8c8e0032033c59f001900be05b8103005e14dc1ca402180b6484200fc26901f1003603580df003e04dc0b3800d004244bc0904021803e04dc03580df01a6008407f810b094a5274014c801209a1d52010c13d019d007e093806b01be0034720841f011e0e6c2334011865e426c033400d81ce003400884f30272021c04480a9016e143400f80dd02420cc407f80f50216129435f91b91002201482691ed0eaa131c09b877300520d2a00fc0e70a3a04bc0aa8121019e4bdc069841f003e042a008c0e5002203fc073851d004204bc07786f302aa0484067924908220234060401181ca039c00880c1011a042c27984a523722004826803f02aa048201fc3310289004600880e70822049c08480b127ce20043ec81370fea374404b860b13c60482008c0110212039c20893e71002436c093812f00da04da008c0e70a3a0394060812f021613cc9cc92f71002048486d80a100da0862006c0e501d2003407282ec801b0394045801901d614dc2bd80cb0b9a0e5405b80a9007e1f2c141800d0726004404740eb81ca06d2074c0eb0729039e0b080de81a7105409b40cf825e04841a880de8193014413a401f84de007a062c62f24590086010801e817f18bc12540bd8c5e100a056c62f0425029e3178134814b18bc11540a38c5e054204dc62f1e65025631780ac812318bc1b240818c5e0d1a03bc62f2b7101d631794bc80cb18bca6240598c5e52ca02ac62f2925012e31794a8808f18bc82440418c5e4782014c61d003d009e317862680473dbc111401d97fe34c41d28d32802709a404c400d8cca007a005c2d501850026004807d097a02540038247035a002c0f491e100ad002e009857d0012001c25e807d001a091c04a81ad00160dfc9c6801d27e217342c984c0803b091c004800d012a12f4a55801e801715f40058041069e082c10a80bd04964784a0585d3281a1c7439180e9024a00745f184ec8027004c0048095048e02fa009c009000e025412381b3035a003425e801f00fa030c0098865004600a40f44023818609fc58a8291070e5282009c20b042a02f45c68579281a502c02a84030e0204940c992ef0a8e4c3c0628256801b001c05b80bb001212f400980b100fa025410a820d041606b48f080cf003a3fdc6308eaf1aa601d46894009800e008c05b80bb042a37e4022857901560024009800d070e44ac061826306d500260038023016e02ec10a8df90016082c2bc80ab0012193c07680bb016e0f740d9844302aa12bc082834100ce2f341ee82490b2a06b2011c02300b2009c00380470012010412a8431042a02f42bc80a70ebe02aa023c02300ee016401380070146110ca64817304aa06b42578879257a47741558024804701940858007003e167c0118df90c3653242ad857d1b92391c721809b0e1e04b2011c041000e012c0238b0d0a2e010403b8027000e15e40f580ab004602f422187010a12162c17d84ed073a1aa407e4077800e0244020807680cb001c0328091008209c404040919bf207a405c809080ef091c1054065804e001c032857d0c3602ac00686a327ea01da032c065000e009c08a82d90292030a032c065010301040138007048e08542bc8023223202aa03bc36b01861a8c15b4065800e009c03280770102030a03bc07706d502060138081089101de13293f510c9019603b806505e61d3c064406580ca030c04082b680ef034c179921280b3001c0058df900b1012e1238214804f012c01380451bf2001c02cc087036e0242025c04508ba028a013c0450c3614fca6481291bf2) (ReplayFast.packedGroup 6 0x12406f810710024134090800500fa1d5409b4005900e20a440187cf01be021c2798013013e0d9c2cd83e101ae01b41e481370c160012004c04901be041c40087d9000e04bc36280870242146409c80e7026e01f418c8bdb2b623902001c0df000e04bc09c800301de0064005800d04d20022006c08709e6042c6c688050ff2000c07786bf094a166c03795530da6057433b80c304be0334031400b81be021c279810b1b1a20143fc88030b4e000c07780190d7e033c165815d018644ac0c187c50261001e00b800b0a0e1c3425a8161000e03ec29680ff085e04da005c737001a03bc00080a90de6002c008813310b620a40b0801b0482044408684810026011400f401b82c2025c68c80eb026e042c2179218801703bc379873701be052c001800b108a3a22004c09f001209d200bc0df010e13cc076401584823902005c04900fa046c03280dc800f03bc85a810a8007037c38680a9010e000c003800b09fe12946c68801100a1fe400a801b0f5641340b18017006d006e04a8fed017600ba00bc0f50d7e030c06d8247064e117c3d8818f0b360cc489d87a905924dec369401580a6393c1088095001238ec0b180c301b6060c3d8844d1b9d002e268849d000e021c27f80a90662041c4008803209a1f3c8f6803f0996047c08e809307c20f9c01a807f0ea61dbc042809501d206bc7f640078216021c00184ff015236344038829000e048430589e70019001e036806b1b62166c11f812f024207cc0d840038e1a000600081a7001500060038015001600040778003015204647ff8289034a3ab2003c00b0b3603bc165810b000e037c27f80872aa5001e08580210016166c00080ef00060b2c05484ff0232005c06186810daa20dc3e785a721921c442648007026212842298287034a3aaa003d429095214141b380070256020200bc0210006006ca1484a9002d006e132800101de02a408c84ff02160084005859b00060b2c0988141027e128436a88370b4e4324229871101b61bd43d890510f5200ec12d8eab051e3e32005c00101de000c011801b0016000407780030042001c004824703d200c4091802b02121c3c750828901860b5c08580670039008600082d50165006e005800101de000c01180370036008412380c7008602e406e402181de07a40a9802b001207e200dc00703420bb4074400b800203bc00180a90036002c09882e10216008c7ff80390d02017c15380c28037000c005800101de02a408c80231d5a3f7401c94c08017000407780a90006112c7ff814102620b5c34380c2800303bc000800b0d0208e200ac2d70185001603e835e80030014000856f034a069c05e4001800a0254001824700360004056820b0b9a065c00a401b80063fe200bc50501ed001607784ff000a006c40180210822025c0878065002e0d5a010c0df1b1a08e2002c003000a025c7f8807f0bbe025c4cf8095001250a40984005802e070c04a81f7009601d400180050136034c1cd826d0139001600a819300b600140644017803620dc165859b0daa005c085401b8096039404a81f700fe43243e785df01de000c07880250822025c1b3835700ee09440cf801480070b2c33b82e10006166c2b880ef02161b5441b87cf219200840d280bf00fe006c2ef809500b2015403a81f705520a4c062805f053611941b3802589fe544a00dc021000606940a980bf00fe19dc165859b01de0b8408586d5107e202441b857101120094062861b246a03642c3886f0036049420880f0804b008400181a5017e01fc33b82cb0b360b8408586d5106e0094357815f01de037c054808701e100960108003034a02fc044806f03d201c405286770596166c07782e102161b5441f880905520a4c012954f01bd00962b882410386156434b80f9092a0144012842d01a900860d3800385c203bc08582d500b21abc059824700420024001802700ad000e077800300f9009e17094b501b2009a010c1230c1602a427f80cb06ae017c1b3809f00f20e6c09b401d838606b4010809e803703bcaa78090800b002404f400381520172000c09503ee00ac00180b7003a158c00080af1a12344c0048d01044232dc020818d00f9000604a80010012166c002814d012a07dc00180b7003a00040048005003601f40208c050ac61c2401687990ece04a4030804f18cd006e2cd8c031a8e3534637854f0285001604a8003016e011c0f5859b00d202c47284001800600742b180b7012a07dc0f5802b0b3603040268cbd00661e643b380010252023462b40018056166c00d8003003a02dc04a81f703d603040268cbd0f2e1dd42b18117000a00cc015859b0af237e40558045089602340008daf050e0382026c09503ee00ac2cd808d1a0d007604a8047003a01340048c27074a3a7a034d1050359013600180b7012a07dc02381eb0056166c026401d800602dc04a81f7008e07ac015859b003a0136060808d1d45007600180b7012a07dc023859b001201f400e804d008201a45fd8221184101a66118d270ff61d8c3b6813b0439013605b8e9d184a349465680350ff61f2409d401d812a011c0f580b1035a029c6e64003812a011c0f58e7b012a07dc00181eb17da02540f5800303ee00ac6688009199e0e94ac7804d18d202c46454003812a011c2e981eb0056166c019801d054601ec61e80730af2)) (q (ReplayFast.packedGroup 3 0xe6c217809702c23902001c12101ea144c003812f0006003c08586bf123203bc0068005814604dc002816100290016003812f001e042c07e80050261003600190bd0006246407784ff000e04bc007810b0d7e04c40a380fd038609b408a88a506ce0262002c3cb09fe02a4253806707061f1c1b394290cee1b4c41a88370fe2432426287108007000c090800d000900260838801209a44ec01f84cd0011003606f810710024134003812f227600fc266800901de1b945c78131006e082406140098976041c403882910064324362808709e61c3405480010e221c5c33b8103212608a42cd8100800b000c00480ef0152) (q (ReplayFast.packedGroup 2 0x42c0018001010604c42218505029e00140ac8002800300140018007025e070c00080ef02b642a2000c00500061c34000959e800b000c003803c8007001406f80030242001c0978139001a04dc1cd800b0012055c077400d81be04840148106800b048407a8513000e04bc0078919021603bc35f80050006) (ReplayFast.packedGroup 0 0x1c0978005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33818 : (runProg 6 (evenMask 217) (s33818,get4 s33818 0) p33818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h32 h38 h64 h72 h76 h78 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R (R Z7852 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1137,Z5438,Z1137,Z1137⟩,⟨Z2034,(R Z6740 u68 68),Z2034,Z2034⟩,⟨Z2782,(R Z7337 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u38 Z256 38),Z4194,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1321,(R Z5756 u32 32),Z1321,Z1321⟩,⟨(R u107 Z2228 107),Z6915,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2959,Z7440,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z592 76),Z4668,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1515 93),Z5871,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,(R Z5178 u78 78),Z908,Z908⟩,⟨Z1784,Z6372,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7217,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,Z7718,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1154 23),Z5480,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u38 Z2061 38),(R Z6779 u68 68),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2830,(R Z7358 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z335 72),(R Z4329 u32 32),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1345,(R Z5779 u32 32),Z1345,Z1345⟩,⟨(R u43 Z2245 43),Z6935,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2987,Z7475,Z2987,Z2987⟩⟩,⟨⟨(R u109 Z657 109),(R Z5058 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1552 93),Z6068,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3193,Z7637,Z3193,Z3193⟩⟩,⟨⟨(R u84 Z1026 84),Z5213,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1849,Z6482,Z1849,Z1849⟩,⟨(R Z2650 u20 20),Z7253,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3546,Z7757,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1205 23),(R Z5608 u32 32),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6825 u68 68),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2856,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z4556 u32 32),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨(R u27 Z1371 27),Z5807,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2301 45),Z6964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7538 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5100 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1623 u87 87) u91 91),Z6160,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),Z7146,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z7657,Z3237,Z3237⟩⟩,⟨⟨Z1097,Z5246,Z1097,Z1097⟩,⟨(R Z1886 u68 68),Z6590,(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨(R u84 Z2674 84),(R Z7297 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3641,Z7788,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4124 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1299 93),Z5639,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2201,(R (R (R Z6882 u64 64) u68 68) u128 128),Z2201,Z2201⟩,⟨Z2889,Z7417,Z2889,Z2889⟩⟩,⟨⟨Z484,(R Z4582 u32 32),Z484,Z484⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5854,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2322 109),Z6990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,Z7576,Z3093,Z3093⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R Z5154 u32 32) u78 78),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6300,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7178 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R (R Z7681 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1113,Z5299,Z1113,Z1113⟩,⟨(R u38 Z1964 38),(R (R Z6700 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u38 Z2737 38),(R Z7318 u16 16),(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3686,Z7833,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,(R Z5464 u32 32),Z1141,Z1141⟩,⟨Z2044,(R (R Z6764 u16 16) u68 68),Z2044,Z2044⟩,⟨(R Z2786 u102 102),(R Z7341 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4214 u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1325,(R Z5760 u32 32),Z1325,Z1325⟩,⟨(R u107 Z2233 107),(R Z6919 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2968,Z7449,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z607 76),Z4684,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1519,(R Z6016 u68 68),Z1519,Z1519⟩,⟨(R u109 Z2361 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),(R Z5182 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1807,Z6420,Z1807,Z1807⟩,⟨(R u113 Z2603 113),Z7228,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R (R Z7726 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1158 23),Z5495,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2081,(R (R (R Z6805 u64 64) u68 68) u128 128),Z2081,Z2081⟩,⟨(R Z2837 u87 87),(R Z7364 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z381 72),Z4344,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1349,(R Z5783 u32 32),Z1349,Z1349⟩,⟨(R u107 Z2269 107),Z6940,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2991,Z7483,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5067 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1560,Z6078,Z1560,Z1560⟩,⟨Z2476,Z7086,Z2476,Z2476⟩,⟨Z3204,(R (R Z7642 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z5218,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1856,Z6510,Z1856,Z1856⟩,⟨(R Z2654 u20 20),(R (R Z7264 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3557,Z7764,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3874,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z1240 84),(R Z5613 u32 32),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6849 u68 68),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4568 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1386 27),Z5812,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2309 45),Z6971,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),Z7559,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z758,(R Z5120 u78 78),Z758,Z758⟩,⟨Z1657,Z6220,Z1657,Z1657⟩,⟨(R u113 Z2513 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),Z7667,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1101,(R Z5272 u32 32),Z1101,Z1101⟩,⟨Z1890,(R (R Z6600 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z7302 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3654,(R (R Z7795 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4150 u32 32) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z5643,Z1309,Z1309⟩,⟨Z2205,Z6889,Z2205,Z2205⟩,⟨Z2893,(R (R Z7422 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),(R Z4586 u32 32),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),Z5858,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6996,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3101 u128 128),Z7584,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1742 38),Z6316,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2529 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7685,Z3359,Z3359⟩⟩,⟨⟨Z1124,Z5303,Z1124,Z1124⟩,⟨(R u38 Z1968 38),(R (R Z6712 u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨Z2749,(R Z7322 u16 16),Z2749,Z2749⟩,⟨Z3710,Z7837,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,(R Z5469 u32 32),Z1145,Z1145⟩,⟨Z2049,(R (R Z6768 u16 16) u68 68),Z2049,Z2049⟩,⟨Z2795,(R Z7347 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z315,Z4232,Z315,Z315⟩,⟨Z1336,(R Z5771 u32 32),Z1336,Z1336⟩,⟨(R u107 Z2237 107),(R Z6923 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2976,Z7455,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z614 76),Z4700,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1539,(R Z6040 u16 16),Z1539,Z1539⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3179 u64 64),Z7625,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),(R Z5187 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1827 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R (R Z7731 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1162 23),Z5500,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u72 Z2085 72),(R Z6812 u68 68),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,(R Z7368 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z388 72),Z4436,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1353,(R Z5787 u32 32),Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2996,(R (R Z7488 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z692 u16 16),(R Z5071 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6092,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R Z2485 u128 128),Z7111,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3208 u128 128),Z7647,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),(R Z5237 u32 32),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1864,(R (R Z6532 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u84 Z2664 84),Z7281,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3601,Z7776,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5620,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2177,(R Z6863 u68 68),Z2177,Z2177⟩,⟨Z2870,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R Z4572 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1451 76),Z5839,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),Z6976,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,Z7564,Z3067,Z3067⟩⟩,⟨⟨Z775,(R Z5124 u78 78),Z775,Z775⟩,⟨Z1665,(R Z6244 u16 16),Z1665,Z1665⟩,⟨(R u113 Z2517 113),Z7167,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩,⟨⟨Z1105,(R Z5276 u32 32),Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z6638,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z7307 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3674,(R (R Z7814 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4166 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1313,Z5647,Z1313,Z1313⟩,⟨(R u43 Z2214 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z7428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4600,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1501 93),Z5862,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2330 45),Z7002,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R (R Z7596 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z6336,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z7193,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3378,Z7693,Z3378,Z3378⟩⟩,⟨⟨Z1128,Z5307,Z1128,Z1128⟩,⟨Z2017,(R Z6724 u68 68),Z2017,Z2017⟩,⟨Z2762,(R Z7327 u16 16),Z2762,Z2762⟩,⟨Z3716,(R (R Z7842 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1150 23),Z5475,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2054,(R (R Z6774 u16 16) u68 68),Z2054,Z2054⟩,⟨Z2815,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z328 72),Z4244,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1341,(R Z5775 u32 32),Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2983,(R (R Z7460 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨(R u93 Z1546 93),Z6048,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3183,(R (R Z7631 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5191 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1841,Z6460,Z1841,Z1841⟩,⟨Z2626,Z7244,Z2626,Z2626⟩,⟨Z3495,(R (R Z7747 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1166 23),Z5505,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u72 Z2095 72),(R Z6821 u68 68),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2847,(R Z7379 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z395 72),Z4460,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1359,Z5802,Z1359,Z1359⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6959,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3002 43),Z7517,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z696,(R Z5095 u78 78),Z696,Z696⟩,⟨(R u93 Z1601 93),Z6120,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),Z7653,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1877,Z6582,Z1877,Z1877⟩,⟨(R u84 Z2670 84),(R (R Z7291 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3632,Z7783,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5624,Z1254,Z1254⟩,⟨Z2197,(R (R (R Z6873 u64 64) u68 68) u128 128),Z2197,Z2197⟩,⟨Z2879,Z7411,Z2879,Z2879⟩⟩,⟨⟨Z466,(R Z4578 u32 32),Z466,Z466⟩,⟨(R u76 Z1455 76),Z5846,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2317 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),Z7569,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z5150 u32 32) u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1676 u128 128),(R Z6264 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2521 113),(R Z7174 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R (R Z7677 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1109,Z5292,Z1109,Z1109⟩,⟨(R u38 Z1955 38),Z6660,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2720 113),(R Z7311 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3680,(R (R Z7826 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4176 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5651,Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6906,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,Z7432,Z2947,Z2947⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4620,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1509 93),Z5866,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7008 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 Z3117 45),Z7601,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z904 u20 20),(R Z5174 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1779 u102 102),Z6352,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,(R (R Z7704 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1132,Z5311,Z1132,Z1132⟩,⟨Z2022,(R (R Z6732 u16 16) u68 68),Z2022,Z2022⟩,⟨Z2773,(R Z7332 u16 16),Z2773,Z2773⟩,⟨Z3733,(R (R Z7848 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1138,Z5440,Z1138,Z1138⟩,⟨Z2038,(R Z6745 u68 68),Z2038,Z2038⟩,⟨(R Z2783 u102 102),(R Z7338 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),Z4196,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1322,(R Z5757 u32 32),Z1322,Z1322⟩,⟨(R u107 Z2229 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2960,Z7442,Z2960,Z2960⟩⟩,⟨⟨(R u76 Z594 76),Z4672,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1516 93),Z5872,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),Z7022,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),Z7612,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z920 84),(R Z5179 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u43 Z1789 43),Z6392,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7223,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3458,Z7721,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1155 23),Z5490,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2063 38),(R Z6786 u68 68),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2834,(R Z7360 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z341,(R Z4330 u32 32),Z341,Z341⟩,⟨Z1346,(R Z5780 u32 32),Z1346,Z1346⟩,⟨(R u43 Z2247 43),Z6936,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2988,Z7476,Z2988,Z2988⟩⟩,⟨⟨(R u109 Z659 109),(R Z5060 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1554 93),Z6070,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7073,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3201,Z7638,Z3201,Z3201⟩⟩,⟨⟨(R u84 Z1028 84),Z5215,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1850,Z6484,Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z7255,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3547,(R (R Z7758 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5610 u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6826 u68 68),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,(R Z7388 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z403 72),(R Z4562 u32 32),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u27 Z1383 27),Z5808,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2306 45),Z6965,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5101 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1652,(R (R Z6168 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2510 113),Z7147,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3252,(R (R Z7659 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z1098,(R Z5268 u32 32),Z1098,Z1098⟩,⟨(R Z1887 u68 68),Z6592,(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨Z2675,(R Z7298 u16 16),Z2675,Z2675⟩,⟨Z3649,(R (R Z7790 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4130 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1304 u91 91),Z5640,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2202,(R (R (R Z6883 u64 64) u68 68) u128 128),Z2202,Z2202⟩,⟨(R Z2890 u128 128),Z7418,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4583 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),Z5855,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,(R (R Z7577 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z5155 u32 32) u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7179 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,Z7682,Z3352,Z3352⟩⟩,⟨⟨Z1114,Z5300,Z1114,Z1114⟩,⟨(R u38 Z1965 38),(R (R Z6706 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2745,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2745,Z2745⟩,⟨Z3688,Z7834,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R Z5466 u32 32),Z1142,Z1142⟩,⟨Z2046,(R (R Z6765 u16 16) u68 68),Z2046,Z2046⟩,⟨Z2787,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4216 u32 32),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1326,(R Z5768 u32 32),Z1326,Z1326⟩,⟨(R u107 Z2234 107),(R Z6920 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2971,Z7451,Z2971,Z2971⟩⟩,⟨⟨(R u76 Z610 76),Z4688,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1536,(R (R (R Z6026 u64 64) u68 68) u128 128),Z1536,Z1536⟩,⟨(R (R Z2381 u78 78) u102 102),Z7027,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7619,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),(R Z5183 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1815 107),Z6424,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7229,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,Z7727,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1159 23),Z5496,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u72 Z2082 72),(R Z6806 u68 68),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2838 u87 87),(R Z7365 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z382 72),Z4352,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1350,(R Z5784 u32 32),Z1350,Z1350⟩,⟨(R u107 Z2270 107),Z6942,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,Z7484,Z2993,Z2993⟩⟩,⟨⟨Z677,(R Z5068 u78 78),Z677,Z677⟩,⟨Z1563,Z6080,Z1563,Z1563⟩,⟨(R Z2482 u128 128),Z7098,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3205 u128 128),Z7643,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1037 84),Z5219,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1858,Z6518,Z1858,Z1858⟩,⟨Z2659,(R (R Z7271 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3572,(R (R Z7765 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u72 Z1241 72),(R Z5614 u32 32),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2155,(R Z6850 u68 68),Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R Z7392 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z429,(R Z4569 u32 32),Z429,Z429⟩,⟨Z1413,Z5814,Z1413,Z1413⟩,⟨(R u45 Z2310 45),Z6972,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z772,(R Z5121 u78 78),Z772,Z772⟩,⟨Z1659,(R (R Z6230 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),Z7668,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1102,(R Z5273 u32 32),Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6620,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u49 Z2694 49),(R Z7303 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3656,(R (R Z7796 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4152 u32 32) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,Z5644,Z1310,Z1310⟩,⟨Z2206,Z6892,Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z7423,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4587 u32 32),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5859,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2327 109),Z6997,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3102,(R (R Z7587 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1743 38),Z6326,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2531 49),Z7189,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R (R Z7686 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z1125,Z5304,Z1125,Z1125⟩,⟨(R u38 Z1969 38),(R (R Z6715 u16 16) u68 68),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u38 Z2750 38),(R Z7323 u16 16),(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3712,Z7838,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z5470 u32 32),Z1146,Z1146⟩,⟨(R u38 Z2050 38),(R (R Z6769 u16 16) u68 68),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u23 Z2796 23),(R Z7348 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 Z317 23),Z4236,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1337,(R Z5772 u32 32),Z1337,Z1337⟩,⟨(R u107 Z2238 107),(R Z6925 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,Z7456,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4704,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R (R Z1540 u29 29) u32 32),Z6042,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3180 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5188 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z1828 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,(R (R Z7732 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1163 23),Z5501,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2092,(R Z6813 u68 68),Z2092,Z2092⟩,⟨Z2843,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z389 72),Z4444,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1354,(R Z5788 u32 32),Z1354,Z1354⟩,⟨(R u107 Z2274 107),Z6950,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2997,Z7499,Z2997,Z2997⟩⟩,⟨⟨(R Z693 u16 16),(R Z5089 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z6098 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R Z2486 u128 128),Z7113,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3209,Z7648,Z3209,Z3209⟩⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),Z5238,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1866,Z6546,Z1866,Z1866⟩,⟨Z2665,(R (R Z7282 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3602,Z7777,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1245 84),Z5621,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2178,(R Z6865 u68 68),Z2178,Z2178⟩,⟨Z2873,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),(R Z4574 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z5841,Z1452,Z1452⟩,⟨(R u109 Z2314 109),Z6977,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R (R Z7566 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,(R Z5125 u78 78),Z776,Z776⟩,⟨Z1672,(R Z6246 u16 16),Z1672,Z1672⟩,⟨(R u113 Z2518 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7674,Z3321,Z3321⟩⟩,⟨⟨Z1106,Z5279,Z1106,Z1106⟩,⟨(R u109 Z1931 109),(R (R Z6650 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z7308 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3675,(R (R Z7817 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4168 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1314,Z5648,Z1314,Z1314⟩,⟨(R u43 Z2217 43),Z6902,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),Z7429,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u93 Z1503 93),Z5863,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7003,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u45 Z3108 45),Z7598,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z6340,Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z7195,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3401,Z7695,Z3401,Z3401⟩⟩,⟨⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2018,(R Z6725 u68 68),Z2018,Z2018⟩,⟨Z2764,(R Z7328 u16 16),Z2764,Z2764⟩,⟨Z3718,Z7843,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1151 23),Z5477,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2055,(R (R Z6775 u16 16) u68 68),Z2055,Z2055⟩,⟨Z2818,(R Z7353 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z330 72),Z4246,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1342,(R Z5776 u32 32),Z1342,Z1342⟩,⟨Z2242,Z6932,Z2242,Z2242⟩,⟨Z2984,(R (R Z7467 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z622 45),Z4724,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1547 93),Z6054,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5192 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1843,Z6464,Z1843,Z1843⟩,⟨Z2628,Z7246,Z2628,Z2628⟩,⟨Z3496,Z7749,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1167 23),Z5506,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2096 u102 102),(R Z6822 u68 68),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2850,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z399 72),Z4464,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u27 Z1361 27),Z5803,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6960,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u43 Z3005 43),(R (R Z7521 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z697 u16 16),(R Z5097 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1602 93),Z6122,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),Z7138,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),Z7654,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1091 u87 87),Z5243,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,Z6586,Z1880,Z1880⟩,⟨Z2671,(R (R Z7292 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3633,Z7784,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u29 29),Z5633,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2198,(R Z6875 u68 68),Z2198,Z2198⟩,⟨Z2882,Z7412,Z2882,Z2882⟩⟩,⟨⟨Z477,(R Z4579 u32 32),Z477,Z477⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5848,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2319 109),Z6982,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3078 u64 64),Z7572,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z5151 u32 32) u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1677 u128 128),(R Z6285 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨Z2522,(R Z7175 u16 16),Z2522,Z2522⟩,⟨Z3327,Z7678,Z3327,Z3327⟩⟩,⟨⟨Z1110,Z5295,Z1110,Z1110⟩,⟨(R u38 Z1956 38),(R (R Z6670 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2726 113),(R Z7314 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3682,Z7827,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4180 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,Z5652,Z1318,Z1318⟩,⟨(R u43 Z2225 43),Z6907,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R (R Z7433 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4652,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1510 93),Z5867,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2335 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),Z7602,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z905 u20 20),(R Z5175 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1780 u102 102),Z6354,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2555 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,(R (R Z7711 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1134,Z5312,Z1134,Z1134⟩,⟨Z2025,(R Z6733 u68 68),Z2025,Z2025⟩,⟨Z2775,(R Z7333 u16 16),Z2775,Z2775⟩,⟨Z3735,Z7849,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1139,Z5441,Z1139,Z1139⟩,⟨Z2041,(R (R (R Z6747 u64 64) u68 68) u128 128),Z2041,Z2041⟩,⟨(R Z2784 u102 102),(R Z7339 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z268 u8 8),Z4202,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1323,(R Z5758 u32 32),Z1323,Z1323⟩,⟨(R u107 Z2230 107),(R Z6917 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2962,(R (R Z7443 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z597 76),Z4674,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1517 93),(R Z5984 u68 68),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),Z7023,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),Z7613,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z921 84),(R Z5180 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u43 Z1792 43),Z6404,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R (R Z7722 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1156 23),Z5492,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2066,(R Z6790 u68 68),Z2066,Z2066⟩,⟨(R Z2835 u87 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z344,(R Z4331 u32 32),Z344,Z344⟩,⟨Z1347,(R Z5781 u32 32),Z1347,Z1347⟩,⟨(R u43 Z2248 43),Z6937,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R (R Z7478 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5063 u32 32) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1556,Z6072,Z1556,Z1556⟩,⟨(R (R Z2459 u16 16) u64 64),Z7079,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3202,Z7639,Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1030 84),Z5216,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1853,(R (R Z6490 u64 64) u128 128),Z1853,Z1853⟩,⟨(R Z2652 u20 20),(R (R Z7256 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3550,Z7760,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1238 84),(R Z5611 u32 32),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6828 u64 64) u68 68) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7389 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 (R Z404 u68 68) 72),(R Z4564 u32 32),(R u72 (R Z404 u68 68) 72),(R u72 (R Z404 u68 68) 72)⟩,⟨(R u27 Z1384 27),Z5810,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2307 45),Z6967,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),Z7547,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5117 u32 32) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1653,Z6184,Z1653,Z1653⟩,⟨(R u113 Z2511 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,Z7661,Z3255,Z3255⟩⟩,⟨⟨Z1099,(R Z5270 u32 32),Z1099,Z1099⟩,⟨(R Z1888 u68 68),(R (R Z6597 u64 64) u128 128),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨Z2681,(R Z7300 u16 16),Z2681,Z2681⟩,⟨Z3652,Z7791,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4132 u78 78),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1307,Z5641,Z1307,Z1307⟩,⟨Z2203,Z6886,Z2203,Z2203⟩,⟨(R Z2891 u128 128),Z7419,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4584 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),Z5856,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6994,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3099 u128 128),Z7578,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z5156 u32 32) u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7184 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7683,Z3353,Z3353⟩⟩,⟨⟨Z1115,Z5301,Z1115,Z1115⟩,⟨(R u38 Z1966 38),(R (R Z6708 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u38 Z2746 38),(R Z7320 u16 16),(R u38 Z2746 38),(R u38 Z2746 38)⟩,⟨Z3707,Z7835,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,(R Z5467 u32 32),Z1143,Z1143⟩,⟨Z2047,(R (R Z6766 u16 16) u68 68),Z2047,Z2047⟩,⟨Z2790,(R Z7343 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨Z1327,(R Z5769 u32 32),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z6921 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R (R Z7452 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4692,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1537,Z6032,Z1537,Z1537⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3158,(R (R Z7622 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z934,(R Z5185 u78 78),Z934,Z934⟩,⟨(R u107 Z1818 107),Z6440,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7234,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7728,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1160 23),Z5497,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2083,(R Z6810 u68 68),Z2083,Z2083⟩,⟨(R Z2839 u87 87),(R Z7366 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4430 u32 32),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1351,(R Z5785 u32 32),Z1351,Z1351⟩,⟨(R u107 Z2271 107),Z6943,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2994,(R (R Z7485 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z679,(R Z5069 u78 78),Z679,Z679⟩,⟨(R Z1571 u78 78),Z6086,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2483,Z7102,Z2483,Z2483⟩,⟨(R Z3206 u128 128),Z7644,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z5220,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1862,Z6520,Z1862,Z1862⟩,⟨(R u84 Z2661 84),(R (R Z7277 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3575,(R (R Z7768 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1242,(R Z5615 u32 32),Z1242,Z1242⟩,⟨Z2175,(R Z6851 u68 68),Z2175,Z2175⟩,⟨Z2867,(R Z7393 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),(R Z4570 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1417 27),Z5816,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2311 45),Z6973,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u91 91),Z7561,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z773,(R Z5122 u78 78),Z773,Z773⟩,⟨Z1662,(R (R Z6232 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u113 Z2515 113),Z7164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),Z7669,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1103,(R Z5274 u32 32),Z1103,Z1103⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2708 113),(R Z7304 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3671,(R (R Z7807 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4156 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,Z5645,Z1311,Z1311⟩,⟨(R u43 Z2212 43),Z6894,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z7424,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4588 u32 32),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),Z5860,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6999,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3103 u128 128),Z7592,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5161 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1744 38),Z6328,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u49 Z2532 49),Z7191,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,(R (R Z7687 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1126,Z5305,Z1126,Z1126⟩,⟨Z1996,(R Z6719 u68 68),Z1996,Z1996⟩,⟨(R u38 Z2754 38),(R Z7325 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3713,(R (R Z7839 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1147,(R Z5471 u32 32),Z1147,Z1147⟩,⟨(R u38 Z2051 38),(R (R Z6770 u16 16) u68 68),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u23 Z2797 23),(R Z7349 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z318,Z4240,Z318,Z318⟩,⟨Z1338,(R Z5773 u32 32),Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R Z6927 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,Z7457,Z2979,Z2979⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4708,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨(R (R Z1541 u29 29) u32 32),Z6044,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3181 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5189 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,Z6456,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7239,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3491,Z7739,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1164 23),Z5502,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u72 Z2093 72),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2844,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z393 72),Z4448,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1355,Z5797,Z1355,Z1355⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6954,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2998,(R (R Z7500 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5092 u32 32) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z6100 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2490 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3210 u128 128),Z7650,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z1067 u29 29),Z5240,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1869,(R (R Z6568 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u84 Z2667 84),Z7288,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3613,(R (R Z7781 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 (R u72 Z1246 72) 84),Z5622,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2195,(R Z6867 u68 68),Z2195,Z2195⟩,⟨Z2876,Z7402,Z2876,Z2876⟩⟩,⟨⟨Z455,(R Z4576 u32 32),Z455,Z455⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5842,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2315 109),Z6978,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),Z7567,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z5126 u78 78),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R Z1673 u128 128),(R Z6248 u16 16),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,Z7675,Z3324,Z3324⟩⟩,⟨⟨Z1107,Z5282,Z1107,Z1107⟩,⟨(R Z1939 u102 102),(R (R Z6652 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),(R Z7309 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3677,Z7819,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4170 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,Z5649,Z1315,Z1315⟩,⟨(R u43 Z2222 43),Z6904,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z7430,Z2942,Z2942⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4612,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1506 93),Z5864,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2332 45),Z7005,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3111 45),Z7599,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1773,(R (R Z6346 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u113 Z2552 113),Z7198,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,(R (R Z7696 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z1130,Z5309,Z1130,Z1130⟩,⟨Z2020,(R Z6727 u68 68),Z2020,Z2020⟩,⟨Z2769,(R Z7330 u16 16),Z2769,Z2769⟩,⟨Z3719,(R (R Z7845 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1152 23),Z5478,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2057,(R (R Z6777 u16 16) u68 68),Z2057,Z2057⟩,⟨Z2821,(R Z7356 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z331 72),Z4248,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1343,(R Z5777 u32 32),Z1343,Z1343⟩,⟨(R u43 Z2243 43),Z6933,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2985,Z7471,Z2985,Z2985⟩⟩,⟨⟨(R u45 Z631 45),Z4728,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1549 93),Z6056,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2435,(R Z7062 u16 16),Z2435,Z2435⟩,⟨Z3189,Z7633,Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1022 84),Z5209,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1844,Z6478,Z1844,Z1844⟩,⟨Z2633,(R (R Z7247 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3517,(R (R Z7753 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1168 23),Z5507,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6823 u68 68),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7384 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u72 (R Z400 u68 68) 72),Z4468,(R u72 (R Z400 u68 68) 72),(R u72 (R Z400 u68 68) 72)⟩,⟨(R u27 Z1362 27),Z5805,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2299 45),Z6961,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3007 43),Z7532,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z724,(R Z5098 u78 78),Z724,Z724⟩,⟨Z1608,Z6124,Z1608,Z1608⟩,⟨(R u113 Z2507 113),Z7142,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),Z7655,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1095,Z5244,Z1095,Z1095⟩,⟨Z1884,Z6588,Z1884,Z1884⟩,⟨(R u84 Z2672 84),(R Z7294 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3637,Z7785,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3885,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1286 93),Z5636,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z6878 u68 68),Z2199,Z2199⟩,⟨Z2885,Z7413,Z2885,Z2885⟩⟩,⟨⟨Z478,(R Z4580 u32 32),Z478,Z478⟩,⟨(R u84 Z1457 84),Z5852,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z7573,Z3080,Z3080⟩⟩,⟨⟨Z813,(R (R Z5152 u32 32) u78 78),Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7176 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7679,Z3328,Z3328⟩⟩,⟨⟨Z1111,Z5296,Z1111,Z1111⟩,⟨(R u38 Z1959 38),(R (R Z6697 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2731,(R Z7315 u16 16),Z2731,Z2731⟩,⟨Z3683,(R (R Z7829 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4184 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1319,(R Z5754 u32 32),Z1319,Z1319⟩,⟨(R u107 Z2226 107),Z6910,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,Z7434,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z551 107),Z4656,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1513 93),Z5868,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2336 45),Z7016,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3137 109),(R (R Z7604 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5176 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1781,Z6356,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7215,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,Z7713,Z3454,Z3454⟩⟩,⟨⟨Z1135,(R Z5433 u32 32),Z1135,Z1135⟩,⟨Z2026,(R Z6735 u68 68),Z2026,Z2026⟩,⟨Z2778,(R Z7334 u16 16),Z2778,Z2778⟩,⟨Z3737,(R (R Z7850 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨Z2043,(R (R (R Z6763 u64 64) u68 68) u128 128),Z2043,Z2043⟩,⟨(R Z2785 u102 102),(R Z7340 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z276 72),Z4204,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1324,(R Z5759 u32 32),Z1324,Z1324⟩,⟨(R u107 Z2232 107),(R Z6918 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2965,Z7444,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z603 76),Z4676,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1518 93),(R Z5994 u68 68),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),Z7024,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),(R Z5181 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u43 Z1793 43),Z6416,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),Z7227,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7724,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R u23 Z1157 23),Z5494,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2080,(R (R (R Z6792 u64 64) u68 68) u128 128),Z2080,Z2080⟩,⟨(R Z2836 u87 87),(R Z7363 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4332 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1348,(R Z5782 u32 32),Z1348,Z1348⟩,⟨(R u43 Z2250 43),Z6939,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2990,(R (R Z7482 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5064 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1558,Z6074,Z1558,Z1558⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3203,Z7641,Z3203,Z3203⟩⟩,⟨⟨(R u84 Z1033 84),Z5217,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1855,(R (R Z6492 u64 64) u128 128),Z1855,Z1855⟩,⟨(R Z2653 u20 20),Z7263,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3553,Z7763,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5612 u32 32),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6847 u64 64) u68 68) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7390 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 (R Z405 u68 68) 72),(R Z4566 u32 32),(R u72 (R Z405 u68 68) 72),(R u72 (R Z405 u68 68) 72)⟩,⟨(R u27 Z1385 27),Z5811,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2308 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R (R Z7556 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,(R Z5118 u78 78),Z750,Z750⟩,⟨Z1656,Z6218,Z1656,Z1656⟩,⟨(R u113 Z2512 113),Z7155,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1100,(R Z5271 u32 32),Z1100,Z1100⟩,⟨(R Z1889 u68 68),(R (R Z6598 u64 64) u128 128),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨(R u49 Z2682 49),(R Z7301 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3653,(R (R Z7793 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4140 u78 78),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1308,Z5642,Z1308,Z1308⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,⟨(R Z2892 u128 128),Z7421,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z495,(R Z4585 u32 32),Z495,Z495⟩,⟨(R u93 Z1495 93),Z5857,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6995,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3100 u128 128),Z7583,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z6314,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7186 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R (R Z7684 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1123,Z5302,Z1123,Z1123⟩,⟨(R u38 Z1967 38),(R (R Z6710 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u38 Z2748 38),(R Z7321 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3708,(R (R Z7836 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1144,(R Z5468 u32 32),Z1144,Z1144⟩,⟨Z2048,(R (R Z6767 u16 16) u68 68),Z2048,Z2048⟩,⟨Z2793,(R Z7344 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u23 Z314 23),Z4228,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1335,(R Z5770 u32 32),Z1335,Z1335⟩,⟨(R u107 Z2236 107),(R Z6922 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,Z7454,Z2975,Z2975⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4696,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1538,(R Z6038 u16 16),Z1538,Z1538⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7031,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3176,Z7624,Z3176,Z3176⟩⟩,⟨⟨Z936,(R Z5186 u78 78),Z936,Z936⟩,⟨(R u107 Z1819 107),Z6444,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z7236,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R (R Z7729 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1161 23),Z5499,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u72 Z2084 72),(R Z6811 u68 68),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2840,(R Z7367 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z387 72),(R Z4432 u32 32),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1352,(R Z5786 u32 32),Z1352,Z1352⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6944,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2995,(R (R Z7487 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z688,(R Z5070 u78 78),Z688,Z688⟩,⟨Z1572,Z6088,Z1572,Z1572⟩,⟨(R Z2484 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3207 u128 128),Z7646,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5221,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1863,(R (R Z6530 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u84 Z2663 84),Z7280,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3578,(R (R Z7775 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1243 72),(R Z5616 u32 32),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2176,(R (R (R Z6855 u64 64) u68 68) u128 128),Z2176,Z2176⟩,⟨Z2869,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z437 65),(R Z4571 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1450 84),Z5838,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),Z6975,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R (R Z7563 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z774,(R Z5123 u78 78),Z774,Z774⟩,⟨Z1663,(R Z6240 u16 16),Z1663,Z1663⟩,⟨(R u113 Z2516 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R (R Z7672 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1104,(R Z5275 u32 32),Z1104,Z1104⟩,⟨(R u45 (R u38 Z1899 38) 45),Z6630,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u113 Z2712 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3672,Z7812,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4164 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1312,Z5646,Z1312,Z1312⟩,⟨(R u43 Z2213 43),Z6898,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z7425,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨(R u93 Z1500 93),Z5861,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨Z2329,(R (R Z7000 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3104 u128 128),Z7593,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6334,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7192,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩,⟨⟨Z1127,Z5306,Z1127,Z1127⟩,⟨Z2006,(R Z6721 u68 68),Z2006,Z2006⟩,⟨Z2756,(R Z7326 u16 16),Z2756,Z2756⟩,⟨Z3715,(R (R Z7841 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1149 23),(R Z5472 u32 32),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u38 Z2052 38),(R (R Z6773 u16 16) u68 68),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u23 Z2807 23),(R Z7351 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u23 Z320 23),Z4242,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1340,(R Z5774 u32 32),Z1340,Z1340⟩,⟨(R u107 Z2240 107),(R Z6928 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2982,Z7459,Z2982,Z2982⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4712,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R Z1545 u32 32),Z6046,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3182 u64 64),Z7630,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5190 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6458,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7242,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R (R Z7740 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1165 23),Z5504,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u72 Z2094 72),(R Z6820 u68 68),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2846,(R Z7377 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z394 72),Z4452,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1357,Z5798,Z1357,Z1357⟩,⟨(R u107 Z2276 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7510,Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(R Z5093 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u23 Z1592 23),Z6116,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2496 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,(R (R Z7651 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1076 93),Z5241,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1875,Z6574,Z1875,Z1875⟩,⟨(R u84 Z2669 84),(R (R Z7289 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1247 72),Z5623,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2196,(R Z6871 u68 68),Z2196,Z2196⟩,⟨Z2878,(R (R Z7410 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4577 u32 32),Z459,Z459⟩,⟨(R u84 Z1454 84),Z5843,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2316 109),Z6979,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),Z7568,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z5148 u32 32) u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R Z1674 u128 128),(R Z6258 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2520 113),(R Z7173 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3325,Z7676,Z3325,Z3325⟩⟩,⟨⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R u38 Z1949 38),Z6658,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2719 113),(R Z7310 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3679,(R (R Z7822 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z5650,Z1316,Z1316⟩,⟨(R u43 Z2223 43),Z6905,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z7431,Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4616,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1507 93),Z5865,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2333 45),Z7006,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3113 45),Z7600,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z883,(R Z5173 u78 78),Z883,Z883⟩,⟨(R Z1778 u102 102),(R (R Z6348 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2553 113),Z7200,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z7703,Z3418,Z3418⟩⟩,⟨⟨Z1131,Z5310,Z1131,Z1131⟩,⟨Z2021,(R (R (R Z6730 u64 64) u68 68) u128 128),Z2021,Z2021⟩,⟨Z2771,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2771,Z2771⟩,⟨Z3721,(R (R Z7847 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1153 23),Z5479,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 Z2060 38),(R (R (R (R Z6778 u16 16) u64 64) u68 68) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2827,(R Z7357 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z333 72),Z4252,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1344,(R Z5778 u32 32),Z1344,Z1344⟩,⟨(R u43 Z2244 43),Z6934,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,(R (R Z7473 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z633 45),Z4732,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1550 93),Z6066,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2456 u64 64),(R Z7065 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3191,Z7634,Z3191,Z3191⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5212 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,Z6480,Z1847,Z1847⟩,⟨Z2645,Z7248,Z2645,Z2645⟩,⟨Z3521,Z7754,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6824 u68 68),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R Z7385 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),(R Z4554 u32 32),(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u27 Z1365 27),Z5806,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2300 45),Z6962,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7536,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5099 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1614 93),Z6140,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3236 u64 64),Z7656,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1096,Z5245,Z1096,Z1096⟩,⟨(R Z1885 u68 68),Z6589,(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u84 Z2673 84),(R Z7295 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3639,(R (R Z7786 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3886,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1287 93),Z5638,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2200,(R (R (R Z6880 u64 64) u68 68) u128 128),Z2200,Z2200⟩,⟨(R Z2888 u128 128),Z7414,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4581 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1458 76),Z5853,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2321 109),Z6988,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,Z7574,Z3092,Z3092⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R (R Z5153 u32 32) u78 78),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7177 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7680,Z3337,Z3337⟩⟩,⟨⟨Z1112,Z5298,Z1112,Z1112⟩,⟨(R u38 Z1962 38),(R (R Z6698 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2734,(R Z7316 u16 16),Z2734,Z2734⟩,⟨Z3684,(R (R Z7832 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨Z1320,(R Z5755 u32 32),Z1320,Z1320⟩,⟨(R u107 Z2227 107),Z6913,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,Z7435,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z556 107),Z4664,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1514 93),Z5869,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7018,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 Z3139 109),Z7607,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z907 u20 20),(R Z5177 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1782 u102 102),Z6366,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2557 113),Z7216,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R (R Z7717 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1136,Z5437,Z1136,Z1136⟩,⟨Z2032,(R Z6736 u68 68),Z2032,Z2032⟩,⟨(R Z2781 u102 102),(R Z7336 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3756,(R (R Z7851 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33818 ok33818)
