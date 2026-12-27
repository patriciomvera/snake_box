import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s31622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 4094042149) (lf 1080987063388209176) (lf 4094042149) (lf 4094042149)) (node (lf 1679437) (lf 630578718649188360) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1099008062188847212) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9195012228) (lf 3383707) (lf 9195012228) (lf 9195012228)) (node (lf 16443138213) (lf 1116998268757737512) (lf 16443138213) (lf 16443138213)) (node (lf 7583965257) (lf 7674701293364533772296) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 7674674290458467172394) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 927848737836482614) (lf 1220755) (lf 1220755)) (node (lf 1126004372998078634) (lf 8855337977568157040698) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 8707691942095406694412) (lf 5973286937) (lf 5973286937)) (node (lf 16712016057) (lf 1044942872669356092) (lf 16712016057) (lf 16712016057))) (node (node (lf 855771350710796430) (lf 1117009268907638868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 9150666041026793046100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1071946882005975076) (lf 1876131) (lf 1876131)) (lf 3473689))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 12819243175) (lf 7379535385880762466334) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871693) (lf 87970057519112) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 792723698397610020) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 123151745048600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1008922871206674472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 8707502790911056789516) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 7674647272159237783600) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 12953575611) (lf 9150666026733141884986) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 792721504877281294) (lf 614427) (lf 614427)) (node (lf 1711434935858593852) (lf 8781713156148537688168) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 15369281669) (lf 112155286634520) (lf 15369281669) (lf 15369281669)) (node (lf 5302181895) (lf 116009886548010) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 1044928582776586282) (lf 7047258149) (lf 7047258149)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731369614) (lf 8855337962174994251806) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1695823) (lf 747672308961034248) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558553) (lf 7822284278442500816950) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 6272631652368769122316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114405) (lf 7674728336952530599984) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269899) (lf 927848738507571264) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 8855392024062220468288) (lf 1564855) (lf 1564855)) (node (lf 6510321741) (lf 882783596854083598) (lf 6510321741) (lf 6510321741)) (lf 1843393)) (node (node (lf 31339370061863) (lf 900822184887795736) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 116009885728810) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 936846589766008882) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1080963973643681832) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 8707655911099364409352) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 1044926379994873894) (lf 1958119) (lf 1958119))) (node (node (lf 1225023082331226124) (lf 113262784528424) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1531963) (lf 8855392018564662329398) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 8560054939110678544396) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 882806686598266936) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017735316) (lf 1008916274136809539) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953575585) (lf 9150593976835685220424) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 7010555462912068419604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 1400875) (lf 954873077803057176) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1062965522482430002) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 134151156957244) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365937) (lf 837756396002148382) (lf 7315365937) (lf 7315365937)) (node (lf 59928820162629) (lf 720654014831771656) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 747687702123823140) (lf 7449976939) (lf 7449976939))) (node (node (lf 13422895238) (lf 107214597963800) (lf 13422895238) (lf 13422895238)) (node (lf 16443187349) (lf 1008916274136809512) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595533) (lf 8781587002582412951560) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194345) (lf 1044928579018129450) (lf 16175194345) (lf 16175194345))) (node (node (lf 1745045) (lf 1080963977066709046) (lf 1745045) (lf 1745045)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885013) (lf 1044912086343712780) (lf 16711885013) (lf 16711885013)) (node (lf 1007731) (lf 1062963868517138492) (lf 1007731) (lf 1007731))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 112713432342661) (lf 950373879711924232) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 91270203015206) (lf 1892515) (lf 1892515)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 16040583345) (lf 8264979101420431556638) (lf 16040583345) (lf 16040583345)) (node (lf 121510062301325) (lf 1044923083607834632) (lf 121510062301325) (lf 121510062301325)) (node (lf 925805) (lf 8707655926492527198244) (lf 925805) (lf 925805))) (node (node (lf 630797) (lf 131952334995480) (lf 630797) (lf 630797)) (node (lf 105015777091751) (lf 1117015860944044072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 8707529812508821061644) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 8560118009296671146032) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 1080971125435793466) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115691372703) (lf 8265042170506912530496) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 936836692953399310) (lf 1810635) (lf 1810635)) (lf 2056383)) (node (node (lf 10847144912192706764834) (lf 131948911853592) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 116012436684880) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 801737501433020464) (lf 7852564517) (lf 7852564517)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 4362477609) (lf 8265096195010743402526) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 6494019600652427411464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 9003074047650059616292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1006739465) (lf 1008893184392323102) (lf 1006739465) (lf 1006739465)) (node (lf 66524279136281) (lf 7527172402059630149686) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 7674584201973245181964) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 1008911876090257472) (lf 12550660251) (lf 12550660251)) (node (lf 35738356260921) (lf 9150666030031676768320) (lf 35738356260921) (lf 35738356260921)) (node (lf 761933) (lf 1098956382189092878) (lf 761933) (lf 761933)) (lf 136355549806784)) (node (node (lf 57728185999399) (lf 1008908577555300376) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 1044951123436044330) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 855785095008075832) (lf 7449927719) (lf 7449927719)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 918836583665713192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465225) (lf 7674647250169005228040) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 8707908129171172032550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 131952334995496) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 9150666024534118629430) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 792710504258076684) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 1098979471933276216) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 8855365009061525962828) (lf 12953460897) (lf 12953460897)) (node (lf 15101304993) (lf 936830091722719252) (lf 15101304993) (lf 15101304993)) (lf 3408145)) (node (node (lf 15772115115) (lf 927853678659469336) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 116011630624828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1098982773421408318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 7315169293) (lf 1080950779504033822) (lf 7315169293) (lf 7315169293)) (node (lf 100344827885064449117683724) (lf 7674485120582419595272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 6494019616045590200356) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 107214866432024) (lf 9597722763) (lf 9597722763)) (node (lf 134152768077972) (lf 954875276826345512) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085556937) (lf 9003056017858387312648) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 8707718980185845383210) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 3691192343) (lf 3691192343)) (node (lf 532541) (lf 8265069188806141919290) (lf 532541) (lf 532541)) (node (lf 1117015867454554312) (lf 7674728317161321299980) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056427) (lf 1071984262045827132) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 918821190502694936) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 950356287794053132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1062940782262845478) (lf 1990851) (lf 1990851)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 16040419495) (lf 7527136360068471586846) (lf 16040419495) (lf 16040419495)) (node (lf 130305886822541) (lf 6493992579054663139336) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 8560118002699601379364) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 136352529055768) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 7527109351664846848054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 792721504743063564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131123) (lf 936845484885508144) (lf 8121131123) (lf 8121131123))) (node (node (lf 10330573028832560988168) (lf 1116999922454822970) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575583) (lf 7822338327135587500096) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 738668408241160206) (lf 2056403) (lf 2056403)) (lf 16846348527)) (node (node (lf 12282290311) (lf 900819985864507416) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 116009483075620) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 882802294725836848) (lf 15638241477) (lf 15638241477)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 9150666011339979096094) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 8560054936911655288840) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 7674638259462424887334) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435940873) (lf 1080971123556745246) (lf 5435940873) (lf 5435940873)) (node (lf 66524279021593) (lf 8855337975369133785142) (lf 66524279021593) (lf 66524279021593)) (node (lf 974919) (lf 6494001588452941152268) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 8781713125362212110384) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805797005) (lf 1116999922857476160) (lf 10805797005) (lf 10805797005)) (node (lf 11806208975238779568176) (lf 9150503904843137646664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 9003056021156922195982) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 57727649128485) (lf 918839882200645656) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 950360688256548912) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1071957877122252856) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 4899020807) (lf 3219847) (lf 4899020807) (lf 4899020807)) (node (lf 12550824083) (lf 1080966172666970152) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 8707691939896383438856) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 7231916403891613597738) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 837769590141796387) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 8560081960708442816524) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 8707800052675719594040) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777367054) (lf 1080976073842098252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 8855446073854818779212) (lf 614467) (lf 614467)) (node (lf 843877) (lf 792723705108496420) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 3288686605) (lf 1117004865827602456) (lf 3288686605) (lf 3288686605)) (node (lf 7181295691) (lf 134154579509308) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 1044949473497514064) (lf 132506789404873) (lf 132506789404873)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 11879669927) (lf 7379517371482252951582) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323595) (lf 738678308946083848) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 8560054952304818077732) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 112161125400600) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930803) (lf 954876376337989672) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898670284) (lf 6493893502061884063756) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175145137) (lf 8707800044979138199594) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671546515) (lf 927848738104918074) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 8855392020763685584954) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 8707908114877520871436) (lf 680011) (lf 680011)) (node (lf 7852630077) (lf 9002947964452679057476) (lf 7852630077) (lf 7852630077))) (node (node (lf 1400995) (lf 100059182333976) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 950352989393338382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 801734202898137130) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 16040386703) (lf 7527172388865490616350) (lf 16040386703) (lf 16040386703)) (node (lf 8707800064226900869260) (lf 8560027915313891016712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 1044925280483246116) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480971) (lf 837759151492251678) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 9150422830154240180278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 936836692819181580) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 1098975073886765104) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595979) (lf 918841539252813888) (lf 2080595979) (lf 2080595979)) (node (lf 12819325087) (lf 7822347334334842257472) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 792711603769704462) (lf 2056347) (lf 2056347)) (lf 2040033)) (node (node (lf 26940786663461) (lf 1008906378532012056) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1062965521677123622) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1098975076840013872) (lf 15906676901) (lf 15906676901)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 918834384642424872) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416623758) (lf 7010555456314998652936) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 8560118003799113007142) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219405) (lf 105564055535656) (lf 5436219405) (lf 5436219405)) (node (lf 12953526455) (lf 8855355989767643299894) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 6494019602851450667020) (lf 1777875) (lf 1777875)) (node (lf 2023667) (lf 1062947375842558002) (lf 2023667) (lf 2023667))) (node (node (lf 14832377997) (lf 954873083104755784) (lf 14832377997) (lf 14832377997)) (node (lf 1441187618913452080) (lf 9150512912042392404040) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 6494019607249497178132) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 31339370061833) (lf 1080969471201902616) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013001) (lf 1044951123838697520) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 114359947362364) (lf 66528037642343) (lf 66528037642343)) (lf 3506497))) (node (node (node (lf 4899151881) (lf 3441021) (lf 4899151881) (lf 4899151881)) (node (lf 12416606373) (lf 927847081589604392) (lf 12416606373) (lf 12416606373)) (node (lf 6510223437) (lf 1044909887320457224) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 8781442906086034505770) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46730922074117) (lf 900819985864507427) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001528610987) (lf 7527172404258653405242) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 7674647252368028483596) (lf 6510288969) (lf 6510288969)) (node (lf 16712114409) (lf 882809985133166652) (lf 16712114409) (lf 16712114409))) (node (node (lf 720663361889681550) (lf 1080977173353726030) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 8855446074954330406990) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 882795697656070180) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 7315218469) (lf 1117005965339246616) (lf 7315218469) (lf 7315218469)) (node (lf 13758980235) (lf 720652915320127496) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 1062977066146562152) (lf 136905372803273) (lf 136905372803273)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 3288637453) (lf 1117015860944044056) (lf 3288637453) (lf 3288637453)) (node (lf 44535388921925) (lf 7010393326728413020168) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465800) (lf 6272640672762163413028) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 109960357789828) (lf 107212987154456) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443138197) (lf 918844280247222312) (lf 16443138197) (lf 16443138197)) (node (lf 7584096337) (lf 7674728314962298044424) (lf 7584096337) (lf 7584096337)) (node (lf 13577312604388730732592) (lf 8707691958588081111082) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408787) (lf 954870335600754742) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078618) (lf 9150485882748046737466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 855760899175579660) (lf 8120901657) (lf 8120901657)) (node (lf 136904835801273) (lf 1062957271447273532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12953329823) (lf 1080987066810892384) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115943859833552900) (lf 9150666047623862812768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 792724804620124198) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 11879637135) (lf 7527109338470707314718) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323589) (lf 855771899257929736) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194667) (lf 7231916400593078714404) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 123156241842200) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 1080980466318344232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679955) (lf 720657313635139596) (lf 679955) (lf 679955)) (node (lf 111830139851395719213236274) (lf 8707664940288851722288) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 819742003734659206) (lf 1008913531397734458) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 7527172407557188288576) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 828750301896310798) (lf 1007643) (lf 1007643)) (node (lf 1711431637323710524) (lf 9003074085033454960744) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 125355399856260) (lf 113254932480024) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 116010289201200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1062942981286101034) (lf 7315693637) (lf 7315693637)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731336846) (lf 9150485867354883948574) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028331806735) (lf 7674593206973476683784) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856929871) (lf 8707800041680603316260) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892706439) (lf 918841536971112478) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 6493992581253686394892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 8560172052492199690288) (lf 16712114389) (lf 16712114389))) (node (node (lf 1532059) (lf 954870336271843392) (lf 1532059) (lf 1532059)) (node (lf 12819292319) (lf 9150539929242110165056) (lf 12819292319) (lf 12819292319)) (node (lf 794717) (lf 936826793187835918) (lf 794717) (lf 794717)) (lf 16712081633)) (node (node (lf 26940786663433) (lf 918836583665713176) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 950363986388828202) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1044932980823097394) (lf 1892455) (lf 1892455)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 1116992771199516712) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465229) (lf 8781442887394336833544) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 1062940778772791334) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225023082331226120) (lf 116561319460904) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638710399027) (lf 9150539923744552026166) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 936849882932019256) (lf 2039929) (lf 2039929))) (node (node (lf 120957017735308) (lf 1008916280780783688) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115288670369) (lf 9150666034429723279432) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 8707655917696434176020) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529)) (node (node (lf 7181131819) (lf 1008916274136809496) (lf 7181131819) (lf 7181131819)) (node (lf 8560226109437932765320) (lf 116010825252920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 936853186835775550) (lf 66527500509225) (lf 66527500509225)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 7315267597) (lf 864777994169024542) (lf 7315267597) (lf 7315267597)) (node (lf 59928551661581) (lf 6493893499862860808200) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 7674593222366639472676) (lf 7315742763) (lf 7315742763))) (node (node (lf 13422895236) (lf 102258473984024) (lf 13422895236) (lf 13422895236)) (node (lf 16443023509) (lf 1080973869248479272) (lf 16443023509) (lf 16443023509)) (node (lf 123709085573321) (lf 9002947931467330224136) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194321) (lf 1062942977796046890) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 8855355991966666555450) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 1062926485121630220) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 1071971067906097212) (lf 1007723) (lf 1007723))) (node (node (lf 123158188531870) (lf 86864103194648) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111478853765) (lf 950349690724188172) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 855775199403425830) (lf 1990891) (lf 1990891)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 16040468623) (lf 8855274911780210950174) (lf 16040468623) (lf 16040468623)) (node (lf 130306155323533) (lf 1062937482117349384) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 8781442902787499622436) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 131954482479128) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091735) (lf 1117024657037197352) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 738678309214519308) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 8707691961886615994416) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 1116994970222805027) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575607) (lf 8855337980866691924032) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 1062937482520002574) (lf 2056413) (lf 2056413)) (lf 2023663)) (node (node (lf 10847144904496058220550) (lf 136347495235608) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 129756533358700) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 828759099197292592) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 401449) (lf 8855392005370522796062) (lf 401449) (lf 401449)) (node (lf 100949364644900102929432590) (lf 765686707470549000) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318350) (lf 765703200144965670) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3288457229) (lf 1008913529518686238) (lf 3288457229) (lf 3288457229)) (node (lf 35737953443865) (lf 7600959378354602573878) (lf 35737953443865) (lf 35737953443865)) (node (lf 680007) (lf 8560027917512914272268) (lf 680007) (lf 680007)) (node (lf 8121147507) (lf 8781587024572645507120) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 1008913531800387648) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260913) (lf 7600977402648716738632) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 7674701296663068655630) (lf 15101305045) (lf 15101305045)) (lf 3162371)) (node (node (lf 57727112241161) (lf 1080966172666970136) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 1062965521945559082) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 882806692772347960) (lf 16040927463) (lf 16040927463)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 927843783054671912) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192783) (lf 828737102253850632) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 9003074048749571244070) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 131954482479144) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 7379562422871689527354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 7010555458514021908492) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 8707718987882426777656) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 927853686511222860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194036617376) (lf 8265096220299510841420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101272225) (lf 1062930883168141332) (lf 15101272225) (lf 15101272225)) (lf 3440913)) (node (node (lf 1053944578863022218) (lf 954875276826345496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 116012436029500) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 936856485370658884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 7315365901) (lf 1116979577059868702) (lf 7315365901) (lf 7315365901)) (node (lf 100344827939109294114947084) (lf 8707502788712033533960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 6789167521225479897124) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 107215269134360) (lf 10403029131) (lf 10403029131)) (node (lf 134152365310100) (lf 1008918473160097832) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178579145) (lf 720654015100207116) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 7674728333653995716650) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080563219) (lf 900822184887795747) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 8707745985290935238668) (lf 761931) (lf 761931)) (node (lf 2056379) (lf 1071986461069115452) (lf 2056379) (lf 2056379))) (node (node (lf 417827) (lf 1008893184392282136) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 116007872462860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1071947981517602854) (lf 1990819) (lf 1990819)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 12819193999) (lf 7600923336363444011038) (lf 12819193999) (lf 12819193999)) (node (lf 130306960629901) (lf 6789140484234552836104) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 8707691955289546227748) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080497675) (lf 819744752982736926) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 7822257256844736544822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 828750301762093068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 1044931877553012784) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560971784) (lf 900825483422728227) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819325111) (lf 8265060184905422045248) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 8707601871202370748430) (lf 1728667) (lf 1728667)) (lf 16846282943)) (node (node (lf 15503646887) (lf 918834384642424856) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 936845490254381104) (lf 15638241445) (lf 15638241445)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 925745) (lf 837769590141796392) (lf 925745) (lf 925745)) (node (lf 1071971074416656582) (lf 8707628889501600137224) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219407) (lf 1116999920575774750) (lf 5436219407) (lf 5436219407)) (node (lf 11511056563710617518104) (lf 9150485880549023481910) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 581655) (lf 6789149493632830849036) (lf 581655) (lf 581655)) (node (lf 2040055) (lf 9003074054247129382960) (lf 2040055) (lf 2040055))) (node (node (lf 10403094669) (lf 918844288233209928) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047702584) (lf 7822347338732888768584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810645) (lf 792721505279934484) (lf 1810645) (lf 1810645)) (lf 3260675)) (node (node (lf 31338833158153) (lf 927847081589604376) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 116010288382000) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1098979474886524984) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 1677795333) (lf 3375485) (lf 1677795333) (lf 1677795333)) (node (lf 16308986035) (lf 1116994970222805032) (lf 16308986035) (lf 16308986035)) (node (lf 62127843418185) (lf 855758700152324104) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7674638261661448142890) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 8265006138411358617658) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 8707655913298387664908) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 8707908139066776682552) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 86441664369572064459407374) (lf 1117004870861127756) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 9150593979034708475980) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 828752502127525924) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 7315267627) (lf 954876376337989656) (lf 7315267627) (lf 7315267627)) (node (lf 99740291179273090748661770) (lf 1062977069569114216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 1062963872007028816) (lf 136904835915977) (lf 136904835915977)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 12819243179) (lf 8855256897381701435422) (lf 12819243179) (lf 12819243179)) (node (lf 114912724082829) (lf 765699906710355976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 8707628904894762926116) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 112163272884248) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1008919572671741992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898670280) (lf 639588116927201292) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 8707908131370195288106) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 954865381221548067) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148511) (lf 9150539925943575281722) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 8781713105571002810380) (lf 1007699) (lf 1007699)) (node (lf 1711434936395595868) (lf 8707908152260916215888) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1466531) (lf 102258474024984) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 950352989795991572) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 93469226270762) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 855780697633505422) (lf 7600959365160463040542) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854109071898132620) (lf 8707601867903835865096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957302051020) (lf 1062939679261163556) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 7379562420672666271798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1044923083876270092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724918087124272316500) (lf 7231979457584931782704) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959676955) (lf 927847081589604387) (lf 3959676955) (lf 3959676955)) (node (lf 1564859) (lf 8265069192104676802624) (lf 1564859) (lf 1564859)) (node (lf 1126020867216195738) (lf 7674638246268285353998) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 2040001)) (node (node (lf 31338833174565) (lf 1080963973643681816) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 950356289807319082) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 828760198708920370) (lf 16443547845) (lf 16443547845)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 7583834161) (lf 927841584031383592) (lf 7583834161) (lf 7583834161)) (node (lf 1071970524325265550) (lf 7231916385199915925512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943823) (lf 8707691956389057855526) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219401) (lf 107215269134376) (lf 5436219401) (lf 5436219401)) (node (lf 16711622839) (lf 7822347328837284118582) (lf 16711622839) (lf 16711622839)) (node (lf 1777863) (lf 6789167508031340363788) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 8707718984583891894322) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832279693) (lf 954873085252239432) (lf 14832279693) (lf 14832279693)) (node (lf 106115691389089) (lf 8265096218100487585864) (lf 106115691389089) (lf 106115691389089)) (node (lf 778271) (lf 765693304540315668) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 57728186064937) (lf 1116998268757737496) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035209) (lf 1062965522348212272) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 127554087092284) (lf 66528037642341) (lf 66528037642341)) (lf 3522881))) (node (node (node (lf 4899282953) (lf 3473789) (lf 4899282953) (lf 4899282953)) (node (lf 12416606357) (lf 954868679756480552) (lf 12416606357) (lf 12416606357)) (node (lf 7583965261) (lf 1062924286098374664) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 9002803834970951778346) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243006692703223812) (lf 900819991971561526) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 102816351084699) (lf 7600959380553625829434) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 828739301277106188) (lf 8120967257) (lf 8120967257)) (node (lf 16712114393) (lf 1062953972912341052) (lf 16712114393) (lf 16712114393))) (node (node (lf 855771900802187414) (lf 1117005970372755534) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734412161093) (lf 9150666037728258162766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 4093992973) (lf 1008922871206674456) (lf 4093992973) (lf 4093992973)) (node (lf 15772278987) (lf 6272523563778688778248) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 1071984265401319528) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391821))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 7315267621) (lf 1117024657037197336) (lf 7315267621) (lf 7315267621)) (node (lf 59928551710789) (lf 7674476113383164837896) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621449416) (lf 6494001601647080685604) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 109960357789828) (lf 13086556184) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416491669) (lf 927851479636181032) (lf 12416491669) (lf 12416491669)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 882798990016872490) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220741) (lf 1008906383028650038) (lf 1220741) (lf 1220741)) (node (lf 1126004372998013082) (lf 7600977394952135344186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 882782497342455820) (lf 15101272277) (lf 15101272277)) (node (lf 9187586568371679461560) (lf 1071964470836232252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813471) (lf 1080987068958376032) (lf 15100813471) (lf 15100813471)) (node (lf 117111747322053) (lf 950352988990685192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 801732003874881574) (lf 1990887) (lf 1990887)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468647) (lf 7600896314765679738910) (lf 16040468647) (lf 16040468647)) (node (lf 114912724033677) (lf 882793497022201864) (lf 114912724033677) (lf 114912724033677)) (node (lf 893035) (lf 7674638258362913259556) (lf 893035) (lf 893035))) (node (node (lf 5167489035) (lf 123151745310744) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730989123407757334) (lf 1117009263874179112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 6493920523659648335884) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 828759092486406192) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 1080966172666970147) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575611) (lf 7600959383852160712768) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 87970460172302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056439)) (node (node (lf 1368103) (lf 116553870016536) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 116010826072120) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 1071950180540858410) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176328683662) (lf 7822338308443889827870) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465414) (lf 8560036922513145774088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856897103) (lf 8707908128071660404772) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892837519) (lf 927848736225869854) (lf 13892837519) (lf 13892837519)) (node (lf 31339772715033) (lf 8855301946572114755638) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 6789140486433576091660) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 8707746005082144538672) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579283) (lf 1008911876090232867) (lf 10671579283) (lf 10671579283)) (node (lf 1564831) (lf 8855446067257749012544) (lf 1564831) (lf 1564831)) (node (lf 6241820749) (lf 1044913185855340558) (lf 6241820749) (lf 6241820749)) (lf 16712081601)) (node (node (lf 57727649128487) (lf 927843783054671896) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 950367284923760682) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1062947379332612146) (lf 7449944167) (lf 7449944167)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 864793387331960872) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412361) (lf 9002803816279254106120) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958095) (lf 8560226090190170095654) (lf 1958095) (lf 1958095))) (node (node (lf 1225023082331209736) (lf 123156241842216) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638710399019) (lf 8855446061760190873654) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 6567833600744187363340) (lf 1728663) (lf 1728663)) (node (lf 66528440393785) (lf 1044936275599523896) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120956615032972) (lf 1080973874818842696) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953526449) (lf 7822347340931912024140) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 828743699323617300) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 10994736881380117200906) (lf 1080973869248479256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 1062950674377629752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 1044939577892864062) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 4093943821) (lf 900806791724859422) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114947140) (lf 639585917903945736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 102265520603160) (lf 2885804043) (lf 2885804043)) (node (lf 101167016476820) (lf 1117002666804314152) (lf 101167016476820) (lf 101167016476820)) (node (lf 132505178595529) (lf 8707908112678497615880) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194289) (lf 1071950177185005610) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 9150503897146556252218) (lf 4362575931) (lf 4362575931)) (node (lf 16711950553) (lf 1098955282677465100) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 1098992666072973372) (lf 1007675) (lf 1007675))) (node (node (lf 303139) (lf 837756396002066456) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 950352989259120652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 936839992696242214) (lf 1925315) (lf 1925315)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 12819194023) (lf 9150422816960100646942) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629957) (lf 6125057697579801018376) (lf 130306960629957) (lf 130306960629957)) (node (lf 893029) (lf 9002803831672416895012) (lf 893029) (lf 893029))) (node (node (lf 13758472325) (lf 136347495194648) (lf 13758472325) (lf 13758472325)) (node (lf 101717107859607) (lf 7084387493895012302902) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 747685508469276684) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 855780690384879664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 1116994973108994106) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 1071944681774759950) (lf 1810587) (lf 1810587)) (lf 2023615)) (node (node (lf 88859811120682653817520134) (lf 837769590141796376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 950352990869733412) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 96767761154096) (lf 15906709733) (lf 15906709733)) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703081) (lf 9150539910550412492830) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 7231889363602151653384) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 6789194543922755797030) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435940877) (lf 1080950779503992862) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023593) (lf 7822320307239519846454) (lf 66524816023593) (lf 66524816023593)) (node (lf 974931) (lf 8707601870102859120652) (lf 974931) (lf 974931)) (node (lf 8121147495) (lf 8707908134668730171440) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 35738356228145) (lf 8265060189303468556360) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 8707800029585975410702) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 31339370061861) (lf 1116994970222805016) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 1071972721200316458) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1044936279357980728) (lf 15638257831) (lf 15638257831)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 954865381221548072) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 7674674271766769500168) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 6789194546121779052586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 136347495235619) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 7527136375461634375738) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108004269683425430) (lf 7231916387398939181068) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466164280) (lf 8707746009480191049784) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399830) (lf 954875284275494988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 8855392030659290234956) (lf 565315) (lf 565315)) (node (lf 15101206689) (lf 747687708834709540) (lf 15101206689) (lf 15101206689)) (lf 3457297)) (node (node (lf 3288686629) (lf 1008918473160097816) (lf 3288686629) (lf 3288686629)) (node (lf 5302231115) (lf 127557509644348) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 1044942876427747396) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 11068532859376584917004) (lf 6863008537417445982238) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100344827939107644646129676) (lf 9002650693891923230728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 765702100633337892) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 109962102112280) (lf 11476770955) (lf 11476770955)) (node (lf 134152767963284) (lf 1080976068271767592) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353737) (lf 6051171644292049518604) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177905) (lf 8560172049193664806954) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080563207) (lf 900827140340645946) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244535) (lf 9150512904345811009594) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 8560226075896518934540) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 1099008059235991612) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 1080950779503951896) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1062965519932293132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1098969579281874982) (lf 1597603) (lf 1597603)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 16040583339) (lf 8265006123018195828766) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898132676) (lf 738665109706276872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 882795691481989156) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080497671) (lf 878301993499017246) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 87970325954572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 1062946276330930224) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 8855355995265201438784) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 765690006005432334) (lf 2056395) (lf 2056395)) (lf 137455464202430)) (node (node (lf 15503515783) (lf 927841584031383576) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 950352991003951142) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1044931881311469616) (lf 16443613413) (lf 16443613413)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 864791188308672552) (lf 4362477609) (lf 4362477609)) (node (lf 936862535504150670) (lf 6789194527430081380360) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 8707655927592038826022) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288440841) (lf 107214597963816) (lf 3288440841) (lf 3288440841)) (node (lf 11511308769138242404392) (lf 7822338321638029361206) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974871) (lf 747674507984289804) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 8707691962986127622194) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747853) (lf 927851479636181027) (lf 10805747853) (lf 10805747853)) (node (lf 1441187619047702576) (lf 8265069196502723313736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810637) (lf 87970862825492) (lf 1810637) (lf 1810637)) (lf 3293443)) (node (node (lf 57728185999397) (lf 954868679756480536) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 950367285326413872) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 104464342564924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961))) (node (node (node (lf 4899020805) (lf 3391869) (lf 4899020805) (lf 4899020805)) (node (lf 102816619585683) (lf 900825483422728232) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448841) (lf 882780298319200264) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 8560081977201117233194) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 138001528610995) (lf 8855301948771138011194) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 8781442889593360089100) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 8781713129760258621496) (lf 16712130805) (lf 16712130805))) (node (node (lf 88521357582479) (lf 954876383787122766) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 9150666036628746534988) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 90170691387428) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 4093992997) (lf 1008919572671741976) (lf 4093992997) (lf 4093992997)) (node (lf 13893214411) (lf 1099008065611399276) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 1071971071261786192) (lf 132506789388489) (lf 132506789388489)) (lf 3490121)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 11879669903) (lf 9150404802561591132190) (lf 11879669903) (lf 11879669903)) (node (lf 130305886871749) (lf 792721504474628104) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8781415881189735350308) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 113262784528408) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 1080977167783411752) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898653896) (lf 7010402336126691033100) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16174948529) (lf 9003074050948594499626) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671546503) (lf 954865386523361338) (lf 10671546503) (lf 10671546503)) (node (lf 1432179870104240182) (lf 8855446063959214129210) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 679963) (lf 9003074034455920082956) (lf 679963) (lf 679963)) (node (lf 1711434936395595836) (lf 8781695128555888640080) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1351717) (lf 105557411561496) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 116008409333780) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 855777398426681386) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731369638) (lf 7822320294045380313118) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854107422429315212) (lf 6494001586253917896712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 1071946878650122276) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13892706443) (lf 878307491057238046) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 7527136373262611120182) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1062937482385784844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114419) (lf 8707718983484380266544) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302683) (lf 927847087293972544) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 8855365002464456196160) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 8707655914397899292686) (lf 1810525) (lf 1810525)) (lf 1974497)) (node (node (lf 22542605918217) (lf 1116992771199516696) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 950357389318963242) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 97867272781874) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 16174817457) (lf 954863182198259752) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 7674638242969750470664) (lf 1712209) (lf 1712209)) (node (lf 1958123) (lf 882796790993616934) (lf 1958123) (lf 1958123))) (node (node (lf 1225005487863463944) (lf 109962102112296) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711688377) (lf 8855364996966898057270) (lf 16711688377) (lf 16711688377)) (node (lf 2023641) (lf 765688906493804556) (lf 2023641) (lf 2023641)) (node (lf 2023655) (lf 8707800049377184710706) (lf 2023655) (lf 2023655))) (node (node (lf 87971266199692) (lf 1008916274136809507) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953575609) (lf 8855392028460266979400) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 8707628896098669903892) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 57727649128457) (lf 918844280247222296) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 1071972721602969648) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 129753110380604) (lf 66528037642313) (lf 66528037642313)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187379) (lf 1008911876090232872) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192777) (lf 1071931485487333384) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 8707664936990316838954) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039678052057092) (lf 900827140072210486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001260109995) (lf 7822320309438543102010) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 7231952416195958210572) (lf 6510288921) (lf 6510288921)) (node (lf 16712114361) (lf 1098982770468175932) (lf 16712114361) (lf 16712114361))) (node (node (lf 855771900802187406) (lf 1008922877850550356) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 7315365931) (lf 1080980466318344216) (lf 7315365931) (lf 7315365931)) (node (lf 13893197963) (lf 6493884492663606050824) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465828) (lf 1099005863165591656) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440973))))) (node (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (node (lf 4094042125) (lf 819741997224230942) (lf 4094042125) (lf 4094042125)) (node (lf 42336231399437) (lf 8707493781512778776584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6789149506826970382372) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 100059182293016) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443187365) (lf 954873077803057192) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573325) (lf 8707800026287440527368) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194349) (lf 936842186350624810) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 7822338323837052616762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 936825693676208140) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 1044949469739221052) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 1117015865977405536) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 116007604027400) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 828753601639153702) (lf 1892547) (lf 1892547)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 12819243151) (lf 7822257243650597011486) (lf 12819243151) (lf 12819243151)) (node (lf 130306960662733) (lf 936836692550746120) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 8560081973902582349860) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167489029) (lf 123158389325848) (lf 5167489029) (lf 5167489029)) (node (lf 101717107957927) (lf 1080987063388209192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 666609714691473420) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 7674674293757002055728) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 1080966176089964602) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 7822320312737077985344) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 855771899660582926) (lf 1810643) (lf 1810643)) (lf 2056431)) (node (node (lf 10846928731713944436742) (lf 123151745089560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 14161281084) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1098971778305130538) (lf 7852564549) (lf 7852564549)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8855355976573503766558) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 8707610875103090622472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648379043718709350) (lf 8781713118765142343716) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136297) (lf 9150449851752004452406) (lf 66524279136297) (lf 66524279136297)) (node (lf 974937) (lf 738667308729532428) (lf 974937) (lf 974937)) (node (lf 1117027414004498644) (lf 8560226095687728234544) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671579275) (lf 1008911880586788928) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 761941) (lf 1062927584633257998) (lf 761941) (lf 761941)) (lf 16175079617)) (node (node (lf 31338833174537) (lf 954865381221548056) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 950373881993625642) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 101165807665208) (lf 7047274535) (lf 7047274535)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 900822184887795752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 801715504489578504) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 8707800042780114944038) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 123158389325864) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 9150593966940080570422) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 6789194529629104635916) (lf 2023623) (lf 2023623)) (node (lf 66528440295481) (lf 1062950674377441336) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120957017686156) (lf 1117002669690388552) (lf 120957017686156) (lf 120957017686156)) (node (lf 12953526433) (lf 8265069198701746569292) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457315920) (lf 855765297222090772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375377)) (node (node (lf 12550758539) (lf 1117002666804314136) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 1062965522885083192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 1062953976402378814) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 7315365925) (lf 1008893184392364062) (lf 7315365925) (lf 7315365925)) (node (lf 100344237589254090412032012) (lf 7010402333927667777544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 8707610890496253411364) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 102259078152216) (lf 5033287691) (lf 5033287691)) (node (lf 134152768077988) (lf 927853678659469352) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353743) (lf 8781695088973470040072) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177961) (lf 1098971775351881770) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579607) (lf 864793393975787578) (lf 2080579607) (lf 2080579607)) (node (lf 499771) (lf 7822347331036307374138) (lf 499771) (lf 499771)) (node (lf 16711885001) (lf 7674701295563557027852) (lf 16711885001) (lf 16711885001)) (node (lf 2056435) (lf 1062977062656868412) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 900806791724777496) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 792710505801580556) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1044926383753330726) (lf 1925283) (lf 1925283)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 11476983951) (lf 7379562407478526738462) (lf 11476983951) (lf 11476983951)) (node (lf 121509793800333) (lf 6272631650169745866760) (lf 121509793800333) (lf 121509793800333)) (node (lf 893005) (lf 828752495416639524) (lf 893005) (lf 893005))) (node (node (lf 112159649513604) (lf 136347495456792) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669479) (lf 7379535399074901999670) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 765699906978791436) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 882802288551755824) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 1116994970222878778) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581247) (lf 7600977398250670227520) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 6493992582353198022670) (lf 1728715) (lf 1728715)) (lf 1958079)) (node (node (lf 10847144912192639614982) (lf 864791188308672536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777927) (lf 950356289404665892) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 855780696961564720) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 532529) (lf 8855446048566051340318) (lf 532529) (lf 532529)) (node (lf 131405666967695) (lf 7674611221371986198536) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 792724797909237798) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288457225) (lf 1080953531370700830) (lf 3288457225) (lf 3288457225)) (node (lf 66524816023577) (lf 8265042165009354391606) (lf 66524816023577) (lf 66524816023577)) (node (lf 679959) (lf 9002749775282748817420) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 8781695110963702595632) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797013) (lf 1080971125838446656) (lf 10805797013) (lf 10805797013)) (node (lf 35738222010417) (lf 8855355999663247949896) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843421) (lf 9002947934765865107470) (lf 1843421) (lf 1843421)) (lf 3219847)) (node (node (lf 26940786647049) (lf 900825483422728216) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1098994318964588586) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1062950677867495480) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 1677795335) (lf 3187075) (lf 1677795335) (lf 1677795335)) (node (lf 16308953267) (lf 1008908577555300392) (lf 16308953267) (lf 16308953267)) (node (lf 7583965263) (lf 8560117987306438590472) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 792726996932493354) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 136352529055784) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 7600923351756606799930) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 8560226100085774745656) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 9150539935839179931724) (lf 581699) (lf 581699)) (node (lf 1013430876934635680) (lf 765702107344224292) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490065)) (node (node (lf 4094042155) (lf 1080976068271767576) (lf 4094042155) (lf 4094042155)) (node (lf 7181279307) (lf 129756532932668) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205353373736) (lf 1062957274937262148) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057385996) (lf 7084369466302363254814) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100344827939109294114897932) (lf 7674512142180183867400) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 7674611236765148987428) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 109964249595928) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1117004865827602472) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 6272532573176966791180) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175145169) (lf 8560226092389193351210) (lf 16175145169) (lf 16175145169))) (node (node (lf 3691241495) (lf 918841538850160698) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 8265096210403906191418) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 8707800028486463782924) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 8707800055974254477374) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1116979577059786776) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1098994316951322636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 792727003643379754) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 16040419471) (lf 8855301933377975222302) (lf 16040419471) (lf 16040419471)) (node (lf 8117504253868195217548) (lf 7674584199774221926408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957302051044) (lf 936838887815741476) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301854223) (lf 837756396002107422) (lf 5301854223) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 882793497290637324) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131093) (lf 1071953475719888944) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595987) (lf 900827140743299136) (lf 2080595987) (lf 2080595987)) (node (lf 12819325111) (lf 9150503900445091135552) (lf 12819325111) (lf 12819325111)) (node (lf 1663131) (lf 7674611224670521081870) (lf 1663131) (lf 1663131)) (lf 2040049)) (node (node (lf 1035927981061849222) (lf 954863182198259736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 116009617293350) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1062946279820984368) (lf 15906676933) (lf 15906676933)) (lf 3227955))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446953) (lf 900819985864507432) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416656526) (lf 792708305234821128) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974511) (lf 828753594928267302) (lf 1974511) (lf 1974511))) (node (node (lf 5435924489) (lf 107214866432040) (lf 5435924489) (lf 5435924489)) (node (lf 11511308765289750265880) (lf 8265060179407863906358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038938879508502) (lf 8707610877302113878028) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 936846584397135922) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832378005) (lf 927851487487967304) (lf 14832378005) (lf 14832378005)) (node (lf 1441187619047669808) (lf 8855365006862502707272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 1062937482922655764) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 57727112224777) (lf 1008911876090232856) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 950373882396278832) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 107762877497404) (lf 1908841) (lf 1908841)) (lf 3473729))) (node (node (node (lf 2751668233) (lf 3416479) (lf 2751668233) (lf 2751668233)) (node (lf 8929061901273685835922) (lf 918839882200645672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 936823494652952584) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 8707655929791062081578) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46730922074131) (lf 878307492667850806) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 9002803818478277361676) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456441) (lf 9003074058645175894072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014166282383) (lf 1008919579315667022) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9150539936938691559502) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 855774099891798052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 2885984269) (lf 1080977167783411736) (lf 2885984269) (lf 2885984269)) (node (lf 15772262603) (lf 5239505895649074839560) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 1098992669026058320) (lf 136904835899593) (lf 136904835899593)) (lf 3293515)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 16040468651) (lf 7084387480700872769566) (lf 16040468651) (lf 16040468651)) (node (lf 112713566560397) (lf 828750301493657608) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 6789194542823244169252) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 116561319460888) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 1117005965339246632) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 7674485122781442850828) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 801737494722134064) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282224791) (lf 954870335869190202) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 9150593969139103825978) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 738678309348737038) (lf 1007691) (lf 1007691)) (node (lf 1711434936395464764) (lf 8781713142954398154832) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 10773348921001831055364) (lf 109955994943512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 116009483894820) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 936842191719497770) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 1071953479747289230) (lf 8265042151815214858270) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898083468) (lf 6789149491433807593480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957302001868) (lf 1098968476816998436) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671480967) (lf 900806791724818462) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 7600923349557583544374) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 1098966279404814348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 9002866888664269963312) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 927847081589628992) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 8265096213702441074752) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 8707691943194918322190) (lf 6510321749) (lf 6510321749)) (lf 1974465)) (node (node (lf 57727112241189) (lf 864793387331960856) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 950360687853895722) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 855781796473192498) (lf 15369543845) (lf 15369543845)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 16107700401) (lf 1008906378532012072) (lf 16107700401) (lf 16107700401)) (node (lf 44535523156041) (lf 8560081958509419560968) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 936839987327369254) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225023080049508360) (lf 109964249595944) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777815) (lf 7674611223571009454092) (lf 1777815) (lf 1777815)) (node (lf 2023607) (lf 855785088431390776) (lf 2023607) (lf 2023607))) (node (node (lf 990879889287708812) (lf 1008916278633300040) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953575601) (lf 8855446071655795523656) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 792714902304587796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 57728185999369) (lf 927851479636181016) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 1098994319367241776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 130852622024764) (lf 66528037642281) (lf 66528037642281)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12013838485) (lf 1080969471201902632) (lf 12013838485) (lf 12013838485)) (node (lf 6510223433) (lf 1098953083654209544) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510795824) (lf 828755793951522858) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243039678253408260) (lf 918841538581725238) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 855786745484361882) (lf 8265042167208377647162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901705) (lf 8560117989505461846028) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 936856480001851452) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 855771900802154638) (lf 1080980471888609364) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 7315218445) (lf 1117009263874179096) (lf 7315218445) (lf 7315218445)) (node (lf 8634004080183119200394) (lf 6789032397843495747592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 1071986464424575084) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p31622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17442764639832e174c7d54007887e30dc0038fae8b8721ac1f4c8310f050e662d685fc80d306647e240079f66320431c8c69190618e4634839919161a8421f8c370b523ecc640818d17123e9c62787ad1886065c112822307d23224608808d03ca1eac42f87b7106e099413482970532001c636857703f2170c2e28c87036e32143ce806900ce1bdc38184ec8f5b3e9c627863918d20e6464586a1087e30dc7d98c81031a0a7c13287b910921e8c3d68fb1182208ac644860d0b923f1a7d8c08d00aa3ec40f24fa78c7231a41cc8c8b0d4210fc61b8fb31902063410e8219043e30446218c89053e01542e482651f0a06ba1ccc43f186e0e642cc85a50b42321c64286911f1a3eea1f4c219044a3e9c627439987320fa46434c8385c631da1f4c43f190630da1ccc3991f7e32141f48c76833f06340cf43e99f66320431c8c69087e30dc0c681f5189e087410c8c111886015414f81bf07d23ef40cf4fbf8d223efc12f4fc7835e000c0f24fb398ee3f1c7d98c4e9f8f10fc61b821b1f5f3ebc62e4fc5812a07aa7e1c09d0a753f063088fb69f7f0da4613479d8d2216b42e685fc835306343e187c710de21243ce87970352069c2b88001033d3ee603084ec9f6710fc0fa8c369f6315cc0d74639887e30dc31c8c871907083c63b46399f66320c0a1863899073ecc21f8c3705fa3ee231ccb890c723edc6418c048fcf20943f34c83887e30dc1068c768c733eec30a8fb1087e30dc0c68219043e08746218c891822172402a86950c7216642db85ad1906321401b81bf033e06ac7dec83b0f253eee21f8c371f73313c0fa8c769f6f1084219853a9f6b107c29d4fb3833610fc61b8c77041a07d41078c05189e321c3a6c0950e99305e1d4802489730db42578380873316d421f8c37004e00dc01980311906305c602837309720e627d8cc5d087e30dc7d7c20118ed3eb628384ec9f5701a40db4619809218627d4c60f0c6d052e0a6814b00493e9e3068c888e971d2c0044fa582960c0a7d1c5b90c6d3e8630e853a9f3f1dcc31e4f9d86e60e662188398885b0db42d384af07051076216841d0a7510fe21f8c5d032a3e740d18043180a081c63b4f9d887e31742dc8c87041231da3d9c86f0f651e16098875f8ebe1e127cdc53508753e4e03284ec9f230dcc1cc4f878b9617f242ec7e5109221723d3c7a710de1f7a41dc86f0f391e862e586f90bf91d463a887a08eb715dc3ad883a9eff18d43b9c6110c2614ea21fc43f191606543b98043034616e47bf477398ee3e4c7c3443f887e06542de81a30086301463b81fb0432313a21fc43f18ed098e0748262887f1dcc627843f191616f47c88c050426321c30a86950c6d3e660a183029f2310fc64587a98b7a1d3e0ca874e8ee710fc64585bd032a07ec602874f8086068a303c7b310de1f0a21fcc430ee631b40ca843f053a320463b8607190a16cc0d18043180a086c7c846078ee631b414e8c8118ee063c2e381c90e32321c2dc86950c6e181c30a8c4f044e30440468f750f3e1d3c3d4830f03c93e5e1b9804b0b7e0e527cac58b0c6d3e261b9804b0b7e0e5a3a6c61503d510fe621843f182e1dcc6368f7b19060db42d38035095e3e2464286e90b8e07247ca879d0e9a1f7c41e83830bce100433386270c76321a7cacc6d0392171c3bcc18f03511d5e3ab87789f2730142dc86951f253e260ca85b30346010c63b8f891f0f3e1c6024f898b6606540d18043180a31dc7c48f939f1a3e460fd8c4e9f1f21bc3d34f8d8c2a18da7c5c6150c713e2663b8c050d223e1e1098c86887f0654023843f190e16e40d14f858f3e1ed643887b4887f10fc6028155184d10fe1098c76887310fc29484389f073d4c0b24f818a0e3df62a984be8fc7217c3f147739ef6320c7c08027008e305c13c828718d2322c63b819301d21a8425780fd1efa1dca7c0c19503460a1c2dc8c8b1eff31dc38c8c869efb1d343d9826905ce0b8c627821b19013dee0ca804b0b7e068a7bcc61f013e07aa7bbc751106e15da31fc54b0a0a15ba31dc63b0af618fa7bac19100aa06aa7b9c8810f0d3dbe52880b716f52d2e7b78b4b169e118c5ab4b4b88f611bc5a54f71859a0b0c1678998935f0b1c16889ae9edf120423a846916d13db602985c703553dae55586b715453da604f853a9ecf1aa42d786c69ecb026c29d4f6386ae3d8643288670fa918163028a0d1486177c5204f5f90ae1fca302c6051426177450846058bc2178c52846038c0a15e43014f5d894a14142764c39838a06e461c4f5b890e0fd422a4179827a05e27accf590cf619e47794f599d5219d47554f57860e3d5638b87150b2d051e0a3802487d3171c0d643e387d2136c1f1461986e612e42dd83988c2f186430b853a9ea704fc0a080249ea320a42f7c877102117b62f785710bd93d3e0a380a09e9b21dc414480b89da1c9429d475d8eba202a7a5c3a507ea121422a4f4989163d1e1d284589e8b0e9424584549e870fd421a4f418dbe1c4c39a8f3f846e0c1279ecc3d18aa072462f4f3b82620c063c388810ef50bfe180853905fd3ce608c814503013cde2d785fa9e6b05240bd4f338a060b243774f2d86323cb2798c55709e214fc2b14f2f827a05ea796c11702d93cae2a08479081d3ca62ab848309fa159a793c5410aae11e4792c4fd0abd024e04980970a75) (ReplayFast.packedGroup 6 0xe0a223c559088d12d624f84b48963127c25845658aae15920b9c55b02e505ae2ad816a82e3156c0b8444b8ab2112a222c559088911262ac84488a4b20c429247e990621fa23b7c8310edd1fd641887f48fc321c43f0477590e21dd23cac8710f291ffe42b87fe8f63215c3d8476d90ae1db226bc86709ad1fee43388648fd721dc3f547f790ee1fea3d7c8770f5d1a8e44086a28f9f22043fb47c991021f223acc7cf0eb120863e7884c903f1f3c42143f3904a0fca1d1c82507451d9641287648f8f21243e3477790921dda2bbc86f0aed1d2e437874a903b21bc42246a390b61a8a2bbc8350aed206e41c85768a4b208c29247f7903e14923f5c8210a49135e40d84d68fd3207426b43f38fee0fca1d1c7e907451d663f583a280131d6400447538ea60022858c5c7035b063c0d6455f8aae157a857c11702db156c0b650ad89fa15862ab85608977141c2a884ba9e671b3c7994f2d8ab63cb2855c1831fe11eae25287aa885b00d4216439186e60e421cbc373072d1ab625486ac81e712ac07941a3832a068a0dbc197036d130e25284c2897b129425e44c1894a13021ffc37707fd0e4e1b98392872b0dcc1ca41eb833207aa61bc43f186d09de0cd8276a12b142c84a5057866a415a7e3c1831f8d3fb636c8fec8e9b06643a64f7983323de2854c13d214f047c19f8180897f14242a984a5021212fa852c16b0a42111a25fc6c3097d428e0888f2589fa155c0988fff1e491e1627e8f310f0a20ca84ec4a52139428601c8080a13f16bc36385850bf942762a986af021212fa84dc111054942661d284eca12f01b41bc83e0879b0f3427650958a9a12442b74faf90fa20064188800905f1f7443e477f8aae3ebc417882b1062219c435877f20f51fce42b84d10fe60f0a83dc50305a201f42f1907a8ac7155c2b15093858e1b3c37750918a060b4403e85e3211f04c42e186f0a11b15342438434a117156c087816ca1133d841a8508781ea3f923c3c4c90f0d1fc643387f0a10b3ffc09550838efe219c3ea8352a0f741ec0985081895613b23b5c07b0ed541fe163907d8d9e1bc23f6c1330fd912ce24f84b2a0d741ac1ac50338ab640ca3c3c55b06ae1f443ea888110ce1e1c432816d20f71354378476ba0ce038c3f888670ed541e6341886510ce214a83bc2591d8d41d60ca828ea0df0a3c83782908eab00244128754a007156c8015073821e04ba838c077026141be02381a2902f3d7c3c0480389023b1a3eec831102d1dc63ee877082672204401412b82661324095506d8f7a1f42835c12f20d33ff43ea44bb894a12ea3c1c4a50f05419e2f184ff00f60e7423483c2a0cb20cc831c7db06b1215642b88549e7b394c0ef8f3ca07f044415181cb02611ede2ad87b690eb40fc43a47ad862e043c1a987ad102141863328f48a0bf322c3e950478e26411a82ec33702923d0482b50418a06410282dd02d0ddd416607a812c9ff3042c7fc5057823e41560a48180a0a713a427382b4a09f1b7c827505187ea14ea827c337209b1c4c825d0450e69412629b843ca08f050c7e550458cae1d22821c0ad02c9410609785c30ddd40fe43b8862856709ac17f821905630ac427582b2a01b4034375503d8a5614b4181503b893e1adc25a5039861a0d4a81bc0f5206b050c0b0503382da40c63d68356a05f19a438d502d8bde218a634c55709f6150c6344f81894a3e023e5c8770f9540ae24f837b096140a601c80ae8f7b22043de502790c61bba40cc8811032135a7f1c6d90dba165a7d5c3191f563f8a7dfcfbf06ad3df62528f7ca04b1abc3774fab8f0e0c347d547db8fba1f6a7ddc82f061a3eea404c8571011408e03c8130a04313fc80fc5dd0de140760c2900ea037028c0705019863e0daa7e3c13d1f8d157e27c847d0abd405e254853aa02b17342ff501388fe404603c8006a01f047c19f8f2ea01b13441e1500b89a604b2804c0790259401e27c847f0ac140162758f3586463cd27eac7d10fb222044188787105e3f540b650039f5e043c419816d0f231f743c847bf90ce1efa800c12f1fff20ac7fec8670efd1b5636a86d10b2d3fee2a78fe49ff3040c01247b78f6e05b27ddcfbb06a53fde43b88750e413fd63e887d9110220c43c3882f02da145c2b14ff386723cd27f8c3311e5d3f267e487869fdf1c4438785969fdb12a438786ac9fd716b42ff478f8f1e3eec1aa4fe98e260cf439a4fe7894a154425f4fe5894a12fa25dc38509753f8e08b88109fc3150c2ab87d1104e21cc1aa85650cf21c827efc5ad0c6d3f766e4834f1b5d3f6e25284ba9fb320c44174fd7860204ba045c10f10210226044800b01153f5626485629fa7197433085969fa31af436085969f9f09ac17f4fcd8e1a0c3438f4fcb84d60c0a7e4c881104d3f1e194811f02f5321e27b849f190d3f161a98fbf905e3eee41887d89f6703d40b046fd8dfa0daa7d8c335023e3cd27d7c4fd0ac53eae44087d106a53e9e1d283e69e9b310c38f4c8b90ee21d2408c55b062e04ec0b647ef902221dc3f7481390ce204a644c49f09e212d47a88f30990f12d40978c83902221dc3be4c698e3e158c621cf4d10e9304613582b4971302dc071485f90621e3a41bc06d01c51ee6417883110d51ede1a987ad8f0e22043e847ab8a0e154c25e47838aa20e1425e45d3859e140c09845d18ba6)) (q (ReplayFast.packedGroup 6 0x5f408e814682cf154c7978119027a137c08e817d02be12f40488045004905760ae852d02cd4876386871ea4371c6c0549166a36f104c20b83ef236e0e0290cc4fd0ac5485e40f879aa42b04f4909c55502c148466d48dad05ce365a907c535086948360a4817ca343137c27483e4a15f4684857520b89be0f82863c48313953f267e490aca16714fc8634145828a42ca904c6ef10ea1c8a08cc1191e5d481e09e8160a40b113c24c520388c248061f68448a0831abc82050c3823a430a8ffc4f509fe278282dc6b720b547f6313870d0e4147ee062817ca0b7416c25851b3a36605ca40ac54506f620527ebc1171fae42ba897c39d225d47e636791d8a3ef07ac11b87110e6947d63178720a3df47bc8fb91f51cde083466c51f783da080c1008cdca3eb07d40fb8ce8a3df47bc7108cc303f638428f7d1ef1982081c70a51f383da08141008e8aa3e307d40fc8eb4a3df07c40f78cc6a3db13ec8f6512f80f244ba8f6c4f50a0627ea8f5c3d7079213b28f4c53f0969479e27884f709e6278a8f2c7f70825478e8008f26a3c3044409751df9ffe158a8eecfd90ac1476e37787b90ac144de35b9136a3b313d48ebc6b70a8e44da8eac1112081474e3ad879a9813324c60480d51a4147462418564a39f0c6408b855706a547360a1918ca3970e2c08387aaa3930b4403b812aa38f1adc37751c58a1e17e41ef51c399161e228e0cc8b0e3d1f163f087c4a37f101c3e751bd813200928ddc0c508b50ca619482d920ae09ac158822f05fd46e63138412a36f15dc3ef51b58c2a3e8a8d9d10b089541c61689070a363017485051af86ee14ea8d6c5bd0d8d46ae80387b91e6146a603d80e2a34f20cc3b880e2a34b14fc2b051a38caa114a8d0cfc91e61467e35b90eaa33b13ac0c0519b8656411a8ccc0790bba43e2608c4df09ba0c7c60851978f723cca8cac07705a23c928c9c81b0fce0dfa8c8c00d230d463e135918d8e260c0a8c5c077230a0b44435918987d204c28c3c55501563e0a8c2c2d10bbe1bca89ec0b7227a11228c1c0df02d6028c09a8164a30307a4182517f816e05aa8bec5550a753f061fb8555086e10d40a88fc08cbf01dc438465b8cbe196c2cb43958b6e0e528bdc8730e35436e05b90da902b12c440a8416a2f31c343e747e98fd221aa8a3d14702d545de1d680c31eb545d61fc843ca2e71e4443651719fb2158a8b7c0b71a5145b63898734a2d7139c1f35169874a114a8b3c51f082545963fb8c8b2233189c88c840c8da31b443565163808a0e4a8b0c5bb072d431e86384b4a2bf0e5c2db843aa2bb06048adc0b9017e00928acc6e91b9d434624483f521a1455e2aa8f5302c145561ce910c9e8712247a151538eea1f128a8cfc90ac1453e1fc86210879438605690e0a29b16fc7c8514b9be236340df8d7aa2930a347b38294a28f134c22349af88c226ba8a2c31b027642ba8a1c4e30a7545063328452a27f112c22484d3227b14840b5513b874a126289cc4e708b544de82d84b4a26b1d542ec881aa26701141ca5131905e1c6a897c10f016e04b4896cffd100d44ae04880aea253050405751278a9e058a892c48d21c5448e24a854f0a1615ba890c11f067e05ea88fc39d016e44744034c83990612d288ec7f10785402e1e283c3095e402a88dc4132233147c38d5117824e12d2874c5010d5e130c1bc83c521d20f0288ac4d30261444e01f8082a2231b7c1a18734a04b40947f2510f821e443605b884ca21720243c651098a0e04243c1510789aa1bba882c5d707c9440e01f80390871440636d826f0d5943fe0f38304a1fb024c057464d8b2e0fee1fd864d08a543ee17e853aa1f343742e1907ca1ef00ec04150f58a461c6a879c039086d43c62d78f3721df161436350ed8cca115a3f7c3c50fde12c285ec11b2179437e05590de900f1e2c403884ca1d743742e18f32a1d3134c873c6e902614396310867ea10f1abc84344518c2e11441ff507d859241f2871c3a508a943860558024a1bf0fe421b50dd82220b2409850db873a111a86cc03f0725435e2ee900ca1ab16d431b50d387ee14ea42dc12110b5434632c8456a19f14fc35b8f311ea33d4425850cd904e432e7b9816aa19312cc863c5ef1052158a40ac7ff10291d763ae8858a18b042436350c382320092860c6270cfd42fe27e8566a17b09b407950bb8b760e5285cc3f508a5409e27b86b70a8e12d464385ef09aa409a1dac6cf09ee127c35b85471e66218443188190bde0ed425850b78a42111a85ac53f0d6e15847a884b4a167046407950a589863e5c14a50a38eaa206a7eac5b10729320e641812c98731fec61c8fd506f21abc261503f8c3607aa803c6b71e653db60988ffd1ed93fd63dc85669fab17743794f6d9056159a7a0c16b19133dcc413856698731fc43fd85dd077e134437849af87da1112440c26b056121de20c853a90e30b14851486f807600fc25e48678242219602f84ec90b7046c0124857858a40fa426c55921491dae234876a8aaf155c7fa48498aae3f52422c53f1911210e1998f409073155c80348358c2218da418c2cd135d20960e18c3884c7064c131482383963db20b7c55b02dd069e0c781a68acf155c2b342678326099a132c19304c909a60c982688357063c0d541af831e06ba0f2c19103c90dfe1b6837e87030db41c0438386da) (ReplayFast.packedGroup 6 0x33c1ab47ad86161eb298fc549021e2184431886b1ee61fdc64583e90e36174c2918515019205aa98ec13b062e40ca8b3cdb70ada3b2228ac51522cd47961f680b702d6038428b91e50ed14c6e6d6856d1d614c662b68ea686030c5c087908b0602174a971c54f0a0a4b8a989c503059e1bc2860c62b1e8a3d241f5864108264c4c860508f8a06423a98bc13b062e0c2c976531588f602a431584170d064c4e40088589db721d438d4ed99c52437473b4e91820a057273ece7d1d223b6c1738efa9cfb3b6474582e31cf93b6617482e51db14c4674186e91d394c3e1ba84a709d94c3611282210e69329667b84af19494c2e7578e23041e3b12984c52b0a72057a983c19b032e0ada982ceaf1d7212bc6af5303875201aa826c33b20994c0609f819b04ee16447a946ed893e15143f544c78dda131c37952ff8cb245a28bcc13b22f14b4627a92d0916b0a5414686a904ed22ce45988b500494bf619c920ca5f7154c0a192f98212058297bc54906f6416a97ac6af25e3153c978482f8a921adc1bd8fcd105e12c2979c4db0add4bc628281091fc94bbe08e80eb0049499e2ef85dd133d3d661bc92d29ddf3d6477751fd8a9247f28fbc09923ed41c62819070a1d7140c87551858a06461287cc50321f11e862d787a0a3e300ec040518f8c2a499a86ec1ed23e1433e27890cea0fb0cdc8c746a38a0641f2250c50321b90fce25086a286e30dc41f9475986de1d621d1c36f074547fe28191fe98230b6460850df8aaa437a823c337208d4af628292bc9fdb09cc7f652ed8f1e05ba914c45908ae0eb4914455f8abe11f441692eb90aa1a0a7d6c4a51f594ba67b9855b0e1a204409d84cf0f9d11462528553013714ec04d8450a5cf0a5414686a90d8d4b3623c8417259a4692972c3730aa64b8e08484bca5c30fb493152df861a47f27eecfdd06920d2c6d552dd9dce33ec2058ee0a5b73a6476481ef1e114b6627e84f712f947768ee887ca5af18bc31489709e4717ec6168f22a5ab322c38d508d86e60ddc84652d38a0a152c7ed44f389e613fc4c052d18d6e44c278ecf1b1d8e19b478e52cb8a72058292ac8b10bba225a616d2551309209661692cb104a38340e78c44a59f01dc792419d833a3b741078ed685ef0bdc29d481588ea20524a9c95308c211c44ab495392d611944a952cd8ffe20b2965cc2d18be389c0de8e52a38b0dcc1ba91c4a5931424963c55309794b1628484bca587047c15c52c1859e48ba898c547226212d295fc47b21814af62a584bc8e47094c33f471d8e3a1454391467f8c5219fa85ac4fb21693f5e18d82c91fad4aee28a852320054ae61cb8434a56f4a8c1b552b586421d32959c27b06054ac62d786f90c014abe0058f9d802a02ba329c0450b6e3e72327c6530c9e165a956c6b714f54aae13f8302a553066c0cc83069047063c4114fbd9f7a067a953c05d01014a960cc81eb0b1a0092951c1550529493e021924ea54302540f5929f80864a762bd81a2a5234a440cf529b8b661d3a94cd0651e614a5e3508268a11704ec84552958b664a4e01e81a2a42f485c0cf52918eca1e6234dc69b04bd173e2e781b6a51f0f6c042528d8b9a06da945c05d00b208fa944c05d036d423e087908ea50f20ec93d52859f7a49ea941c05324ed4a06174829904c949fe338927d8b8a17a293dc05524ed49e602e8024a4ef17240d5527580aa171c0d5527388da120c54e52718aca159c28984c5088d469627891a4a4df06ac936c5e924d7207c3d2526980b2031a043c50f010d323e62f8c8f0cda3232933c5b90c79499605b846d191205ba931c39d08ca111a328c6510756114a1eac3d50b6200fc1cb481589e62052930c4f908ca158292fc4f90acd49766748e2104223ad2777cef11d4e19dc77752458bbe17745444c3d89f630f42b3523590aa20b261ed235105930b661e81d1038a07746164c3da48a075c0df8c3ca48b4914618525b9c5a083467b5259a4b23a2471c81ed1d65496692c81ef0402386292cce2703ea39d292bd2571c7234241018eb2a4af495c67882011995495e10682071c4d491e14a80ed04ed3b7676e924719ba07e4663524783fe491a76ecd0b1c7607dc7454ed79dae07ec1068e1a9daf338c0fa8ccc99f33b5c67c82131db949564c385dd12c5494e2eb801b00260dcc47588ef01020f942ee88dea4a300f4927c5b90345119e4c2896308ce25da926c7711065492e65781f51955492671b8d0704063ac2923c2111c29454606580d922a205aa922c1cb1c09490e23c848313dd487e0c1921ea48313ec2b1523f889248f628985609fe3137c7f840c18a82158205dc0c10176009291dc06d234148e627e847f00f2159c7ff90dca46f011c02584bca3ab154c7ed50878286059280fc7fb1ffa421a7fac4fb08fa3fd480f47838a0e12ec3c186af01ea47520c9c18f03260a8a91ac8550cfd48ce8f28828a463154c81a48178eee03f228cc78d10121e2c2ad8518878b140c2ee80790262205c1e24519816e0e7426b8519088d48be281812ea45b140c8cc522b8286058a843c5031e66421c09751d58d9e4752812c52b0a5a0c127ebc6cf0a06451409d878b1fae1fec07a9024a4530ff4012522788b2115c2748537030148962838782a447141c1f352218082011425e521f827a058a7d0c1eb1ef23e820a3c11902fe))) (q (q (ReplayFast.packedGroup 6 0x491423d8f1aa70f1abc13e8ddd1bce371417189c9156a29bc03b90eaa6ab1d1c1a3936108024e1c1b083690c764e4c2a984a508024d542008553214a1afc3139385273a059429c813f028207ac30d873509ba1b7c25e82771ef60a329cec553094a05449cc538584a63af475a8e77270a0b949cdc2d114dd4e667bc8095272f14ec9cac71103d54e4e313939184a63aaa9a1c3ff1fc64d0a9c7d36b13720b1c4d3538d8b6a16dc261538b8afa162c31a535582861c4c7b4935506094e261878eb4a70f0d1c9b086270e8e10049c3536b85924daa9c3c553214a1afc3628161028204fc29c815d246218ec05780110026010c91091cb051a137424e827706561cd432d8b4b1be54e1618789c8a7072ad452f830f049a3ad23a3c3470cce1d1c9b051798ab645e29c0d1ed207627ea76dcedb0ddd4dfe04a80aea6fb154c99ccf8126714dee8388aa0a6f340f481a53778b6a1b1a9bac2c90d9e1fec3df8f3305421abc1308290a6e70eb422d53718aa614ea9a0cc8b26814dbe2a4935ea6db0264121536b85a2297a9b4c0c30049103e414851f0fee103a9b3c55309854d969af89c6a6c714dc0b053618e7e1f3a9afc70d26814d5e09f90bca6a30c3c6345311a6223a6a9a0c30f23e94bfe16c831f028609ac81e82ff051a0594902c0952681478e8388a5ca01718bc05484129e4b486c4144b5d891a4bfa3e7c7cf16ba27645a291e3165601e47928b410212150459584fb08e215844158ffd0fe220a403c8f251682154c874921a9e4b13ec2a084710ac220ac7fe87f11ea20dec80583c10dd2134c79251e38f9e2d745a2854109f6158c41485ef23c603d4084903b1681478e3e78b5d168a13ec9028b411f021abc8f15347852a4d0602180aea40b1f3c5ae86b726922d128f1c541268d2d767e391e316ba28045728b5f0a060b249028fc715ca1b3c9ab52059f8e2b943678183027a4bdc9a08b7c96bb4d7c9a8920502122d729afd351240a4d829a8d20526a2060c09e81610aa62d764fe923916b94d460c18fc7027a2b849a0c55302c1481627d8541240a1adc7a852059f8e48148d589e4a40b12b427d85410d6e4d028f1d1e3140248145be933d8212154c0c19206a40b3f1c57286cf05924d5c7e38ae50d9e0b242a28503130626140c1813d080205840ae852b20b60de40c1813d066242ac08c817d09be13a4275811d01221cd4012920526a1478e99e935f26c203d427d810913fa0b2408891e2a6c33f1c0848ae0a6bf4cf49a486af1f8e3e044fe8ae10d5e3e042a086e308f2197c7b552ef827a3cbc0be809125dd4d4601c83e0a2770f9489d83e2a66f150423893368f9f1f3c3718748a6832b847a88ad08ddb322c2f7854909ea1adc25893410dd93d46238837b1ea215823e7c7cf132a4d4450d8a4f05b2140c2a484010ac620ac3fd8ffd14220b44281907100ee135409586ef01ea1abc35b8a4b0aa642929a8ca4f132a152408882c90a061b8c2b191ab1056292c3fd85530d46407c28386048f9f1f3c5009351208e2c7409d86df0656043c2008aa720e21dec7b9816b016202dc5bc935d8cca4d6e39a853526b3115c22d83a509394d469a88a00a6af03d408491d916f94d4657282c90d9e043c9ab9351163a451418d878b0ff63ff43df86a309420a940e58aa6a6af03d4084902716f94d465728143064a1c4c182840126a212942a98f6926ab05949a9c713028612942a9853b0c3e0ffc05792210cca13748b653518a062df48cf8077154d4cfe29d8617267d3da63898f6906094d3e03c90e8a69b18bc38e534b861e377299fc66507fd23a603c8a8a8f9f23a427d85490ac620a441585ef1ffa1f3c07a8109207627f483982d115451f3e99f84012486152427d856310520b6482389cb0f9e27f42a990a50d5e486a3e7c54909f6158c24f90cf0d6e1f3a99fc2d908024cfc2a990a50d5e4d22852d0a51fc94cfe087854909f6158c4158ffd267a4cfa9a4c54909f64d1e2b18f2b10511f3e4148c8b104e156c2a4813b0e1a1f3c9a0c4050e353cae23c921a91d3152427d856310563ff423c88e901ea042485a89fd15c20b2483948e988f2152427d856310563ff43fd88290fee209c7b99341057a4d1c36791450dde1adc474865f115222ac4fe8f2b139523a65518a7111d223ac7955347a68e26ea9a0c54909f6158c41487f7104e3dcc9a09349115222ac4dd8f2b228a272a9a4c55309f6158c41587fb0802043c9a482c91e66407c35790a58a0e42929a4c4fb0ac620ac7fe9347821e4d168388a609e57154c252840102861c4c19291cd02ca0c1429d8273014602541f5861f07fe3cac1bc84c3097a1b1426e93438cb645b29a0c54909f6158c4158ffd267a27f4087933fa0e22a8a99ec4790a9213ec2b1882926771adc90dcc8b0fee1524317921aa6733e5c2615183821e03d40939182a59b12bc96653378776105a99ad0731ffe4862999c875098d458e12883569d23458c7488392a6631abc35b92f1136d4cbe1a8932da0be1c7296fc549061a4b7c995d05f06a93e9e285848b1f4d4ca681881708f0f04ec18b878726394c9e1f680b702d6442c22353258d5e1adc9788a6ca6334c646d5506da0da0a82991c30d23fa417c1ac53218632043c16790eb1e6621844368f730fb64c8242fc10f059e1f043de83e910be1f442e9932182e2) (ReplayFast.packedGroup 6 0xd4418f817313ae411c4dc85d585860c6408b85d49fef1b3c16186ee920b26e41618fab13910d460b9831f13ae27249d083508f7f176c89a4351a6de21fc3ed8351059a269a1a8c30b06a209244d342a5859e1fec7fe87bf0d463ccc96085d305420a9435080e912093e1618b93a690bf217c150490584d23e1441141738a0605cc1678ff7273e0c7c3718313062e0c6455a8905120e050c389904d0a920c1426e86c90db21b740f483110c5e48242cb86b715be4eae08481e29fef3fdc0b982cf273f043c2ea4ff79fee05ca9afc52b273d3fde18f90471fed4d0612483589fef152418b8313059e1b8c18886df0c5e412c383872110fe1f6c1ac824914dd3dd635b932092931adc38f45d58a920c442ea49458fa6148c7fb47c1821e03d4084922f0ef63dcc8459027162d17561a985d50f6d05ce18f817305a229f2292c53702c905ce087831f0a4a2b0c0b98af31292050c56186cf1296251c3718713067641348e6830509ba139c36c86dd04c207a42cb82a1128a1f0407a83e9245d252618f8525158605cc57981431296251c37183130e264734826830504e6137427386dd03d2165c4a280f50212409c59f494595861b3c2a485030dc6078c59f919f20b64bdc036837916520f942d982df2291078e3628f7c82e71b3c2a4831f12922514087850302761c3418d830f0c5e4d7c904887310f21abc35b86b50d623dcc3de87c90ff62cfc0b982a505da1a8c08485c703c63e043ad8b290f4a178c7ba4525a08e0c7c2a48af30e1a149484593410f114e8e07a8109204e4e8a292c31f15e61c3409d8549021e140c317935f10e621f443c8f7307d21fec0b5812f026202c407a852507d60fb459d866508b601e41d28b288a4b200418f8af30276156c292849f099a4e8c37786f10aa61abc7c084c316520de41de840c8bab1f4c291862f1fed0ebe1d785d4a753050429d53a786322ad29d2c52b25954e8e59f8317162d4e864eb831713914e7e29c81649fab216c7ea539b859e1eb29c8c52f08b54e2e2e881b69de715fc2c385fc9cd3391477981bb1cd14e262bf85870bf54e1622d868b08a91bb62ad813b0e1a1bb29c1c07b13494c562ee837b04a64c528a6c04b22994dee2bd85830bf94dae020937ea6ab0f6c301534b827e09da923d247051d4bfe0848f80a5d7154c852c10921494ace78a8ed304023922918c5051ff642ec95e51bf82a614ea84fc62b04a602a4679502d84a6459a7eac3a91f592a8630a81ea882f3b9c75582011c6510462088513082d0c7e3a0831e86b746fc16882c914b90c7e97f835b0d6e0c7c3138aa113f53bde192836a95432a842ef810f26f61e0423d825925d50f3e1e78fd49cfb1a0c42a878086b71d041ad47478cce18ea30cc4f520750d6e97f8747063e189c07a85490c32053c73e87070e1a40b477b835b25653bde2a480f50c4e39f4386902d0e0e053c3338401213e48c431d8ef6a463411c9c7509f85060d841814619863e189c30c8e01063e199c200863aa05b47b458b89c914de40ec81691849cfb4b4438d89fb154221e43fd918497cb050c38983048c330cbc2a48747063e189c371840125fe199c918909f05120a0c78b861901ea156c8e6934b02761c3473e92d10e3601a44fd8aa110e60b445f2534b939229bc2ef82d11de54d1e1d483e4a5ff04243a352e78cca45b2806c4ff0bba11cc80650198fce1e640cf4a8780f201dc543431f868e1d049b042b3863e0acc80c51bf934a0b1c4db4eed816e111a5f2ceed17ca46fc680524580b20202894c6271c013c5e2bd858b0d8d1d1e3a0874699f3355c0938c2a90cf15ec0f5474790ce0d9c433834726c2189c3a3840106d218ec67c92ff271e4e4267cc8670e8e44a41a3936106d2100431d862719f21adc78b8b1699f30d1c9b0862710ce33e41b484010e8e18ec1298ed299f3219c1b38cf8a1f30c3c9cd89c899f344a43a38867068e4d841b0836919f13bd67558ef30ce23bd267cc6e3080248c43138cf9208e47347b39347134e4dac9c84cf98dc61004918862727224e1487c8cf92292495c2ef8a6f1e2f094c9c44cf98dc6100491882810b7a1b1c38786a50e6a08c433282b1093211ec67c92451e120b8c78b50f9812a4dfc0f580430af64b9a433c34726c2189c89487470a92100443390f9269618ec70050f98d6e27ec55082d90bbe01dc87c8adea69747b437186af2462427c16c827d057a0d941ae91cd27061b3c76d870d14de4d1e2ef824d1d99219e2008867269640d4192815d204a02549a3534b88021d1c894834726c2189c433863b1c021adc9a58b1690cf1b8c3a3834726c2189c894840102ba48c42dd8867206a0c948e6902506d63d9c9bf821f007245b426e913b2715219e371840124621abc313855b26aa091c43389fb139211ec09d870d0dda214434185df134d219e20086e32462189c9c58dcf1aae049c615803908f637cc1ec936b17561b7c4338080a73b00e49bf538b8802127423d8df2a6ab189c2a4836b26aa373a2ddc5bb008a3e42918d38b26ed44a68949230a727043c8bf51298a0a06242a9840102ba05849109128a70f152420b8faf0e354d56189832b248a1c3438d88731ee6422c8a289b8a48b27241648ab4a2f71c348bc917aa4630d1c9b086270e8e1004371935506ce0d7491882d90c764e1c7c0849d0c06)) (q (ReplayFast.packedGroup 6 0x47fc202873d0fd61adc4e389fd04b6189c2ee868310a6411c3fd89d3136d1fae42889fd1396411c4dd86cf05864bda202c54905c220bc2029364899702dc1f685490ab604ec18b870d02de132c3c484cf0fd520de3fd9106880b446c1868317027611d42a4887310fa21fc7b992e90fea1f6c408816f080a0d5426980cf07810f1610b8009106e0f1439e89e4878b100412d900d078a2702806c31725bd20de10b883725ea214612d84750c4e177434188530ff621643fa885119161fdc4278f7309fe152438e871b201a1bcc291851501920d240b74837801244d4200873d106d44d6317911b8e1a0c3418b85490e4221fc860c7db20f3093c1aa49d38d9e0b0c8104837878a272a3b4c64122d9085e86080090e7a276423d80090152094c10b90790ed221442eb87230c8220dc4e990db816e038241bcf491f4e02c441b50c180121cf44ec89cf0bba41e6313847b04a6085c42886829eb3118c22347b188ea0fb486d43c5828641e210bc7f7015218bc90d933b08221abc7ac89d480130f1416780090e26050c19d83050152093c188862f03c20d6410b87b10fad217e167810f0632217a84bc24f212d3fee2828ffaa17703d49608ffd0faa0c441ac5097862218bc9968358982f0dd460b493b99161d4e188934c878b24ec0048753078940b63fb8c8b22351d4e285873d208e1d4c23d84010c7618ac12f902c8ea7043c2ad8b41158a151435b86cf05923ccc3a9886308ba4cea49dc009078a153c8e5840102861c4c25281090fd343f40b24753893e140c49d86ef07361fa21e2c0090286100483c9047212e0f141648ac10ea62aea1e2d097001211ec8238401028641e4281854f078a2c9c55d86cf1db7151431386b7226e1bbc76d80f510c605943fb80a30a290f1608783c50a06466456050978012411c84b82c92175425e2008009028641e48239097226a140c85d86cf25ed42ee39e8ac4a12f1cf45a050798212153c0b28e7d8a0a4884918493f8b6e16b41ef493b8a061bbc431886b0bde0fa4258909702610f1623d83c48ea7151498a43c586f60f12008c2cf021e42ea004c009059e043c3d680110e7a24fc3a986b7163211ec12d8627264a41c42ef8e7c8ea70b3c3d6893b0c4e11ec3a982570bbe41e48c2508f8c0637c249fc73d059e1eb4087893f0916423c35b8b190cca096c8b4853520562acc85dc6cf06320a943ea8356a11f0b3c24587ad264219948b4853520562acc1f78ab6a0571b7c1a08734927f1cf416787ad021e140c49f902b15fa2c0435b9060a057152416780790ba61df43c085ef10aa40ac35b8b190c4e096c2ee8682a057140c2e1902b163124fe23d847516011fbe03c80b7073a44b42e94011859e1eb40878503094a4bc4971850502121abc36286bf06e60de400891cb0fde24fc313847b23161d4e3a98a6a927f129428292f10d5e4b8c1b9837902121b1435f801123961fbc39e893b859e1eb449d8b128fdf4c8416787ad0a92043c3f7862708f64c7c26385d71f4e01b42e991650ef900463579321059e043c1b987ad080242ec8998011007e1cf48478fd3127d423e55785c3156d24fe167810f0f5a140c49f85c320c3462c533493f8dbe2c0403c84750682001c39a856d261124ee231862f0ea51fbe39e892721322ada20ac52302d5101e32c869e880711ec05491b88013043c20a84030e7a00245788af5080e2bbc23d862701524cec129878923c9101e20a840300122bc439e8af507df11ec2a480a92676094c860876901620382004c73d0a92043c281813b0e1a132c3f7849f0d6e1bb43c4876902d602c405980b50012418459e862708f64b448bd871b024e21f43ee84b1080e1dba004c6ed0efa218c35b849f0a92043c28190270262131c37780f701f201b42eb86cd0d963e9c59e893b127e189c2ed800922f60fbc3ad47ef821e1524386813b09962ce43f78789100b322c9b747ef8276043c0b580b120c1100e2a4850308062bc457586b700f211d41bd87ef0bba1cf457a47f3a11e1fcc3c04403900a0b4495684028edf094c072440381524dbc43988790ff621f43ee876f0fea18bc38685490a061cf496a849f25a212c48bc812706f6100c072825316554b565938b4100f24032402c10f26de21f41f48503026241c403c8a74882b4bc497186c5100a0b2420a44cb8ab6132a20ac3730d5e1414252854f082a243c55680a925aa472c39e909915ea2bbc23d8253016e486c7a2c76901c1105631783790d5e1524087813b0e1a4dbc439887d1ee620040b580b1264e1cf405480b7270e105423d83eb1e8a2cf2993c62f06f21abc054938708f611d489ac73d1655201697192f10d8a2012265c3ed016e118c993816b09961fac3c4480586f20dcc35785030a9e18bc89a80a925aa1cf457a847b24361d4c4318aef100a1bba96ac505080242ec8998aeb10de01e423a8c050ada2fe289ac62f021e140c09d936f10e621f47b983e9100205ac09880a901a2104284cc6df0a9e42641d2848b0242216c7a983fd0a761c9c22950cb81623d12402c54f09160e948e5890f094a1b243678f5d155a048442d8f5307fa45a4393853a8ea715240878503016e1d4c2688edb0dde148c86588608ea702dc1f68549264e111c29192d51009170e28180790bba04c42e184c680af015c09b813906a31d4c3bb80fa82e7) (ReplayFast.packedGroup 6 0x18bc2cb93371bba2b34349893e8f63023c1d987b1120a0ecc7c282cf0f5a2ad418883530f821f523d8cc39201a1ec44d6500d89f6476c4138f7300ae3cb484781351ec7154c97c4c3989f6476c16788a58b8620ca450c31110bf093c1ac47c1821e4032047c7ef011e1f04167850323b620ac7fe88a120e51f0642f82cf0f5a0ecc1a3817316121f0445291988f834e8c3e048a58a72484a436c25518390e363628351871a130a047c7ef076621b404784fb0a86476c3d8882906a217bc30c88a181ea4e948cc47b189f6476c41987db1052322c41387c90a8604ec18b830d0f610d464e3855302124b2c8cc408f868e272445288a1274204ec61c91ed13f6151c35b8fcd10e621f47b992e90fba20440b793810962044c08a808f006a0d4261cc17313da0d1c9d08109244a278c1a089a7011201ec611486d8fde217e389919888fb11f461c47ff80ae26ca3f7c6e3068e0ecc3a447b18e1a0bb41aa877d83e61c823b5cb07161e1ec457e475d84b60d5202bc6b70a8e13d424f855b0d9e0b0c18c81171fee416c8ec886106da00d47b987bd10323cb40b8819300ad1bce188907887671cf41d945c38622093c83143b39ec6425496891ff10be1d7416787ad07661bcc16786b70f5a043c2e1810f212a4182379d0950dc62bf42ee84810fdd0ece16787ad021e42545808b1900f2151c35b85d30ef61df43af8f73026617bc43684b10de60ecc1db910f255a2c4a3aec85f25a2425437190990a8e1adc85d875d226e1dac3ff90f1136144de22e8487226e04ec18b830d0ffe48c44da5137938226b48bd89c48ebb217c96890990a8e1adc85d90950a9a1d742b784db0ed604ec18b830d1f9a4c5c43983f508aa3dcc058816e8ed71b8c87889c08ebb151c35b90bb212a1174243876b02760c343ae476b9382271412d80b70ed6266a85dc9cb02764ab4990509993fa271c09d830d255a4262847c9b70ffe271a42fd2d10a9a423c42f810f059e050c12890bb02c1217e167854d208e217c81b902690bf2b84367885f04c24b52847c7130a9a423c99592ad212a44dc1888dd8a65715340a18163083614ec993c311174d423e4fe9047028626ec0b086cf05864cb23f7c7ef211e121c58752ad8cca4ab298bd1371bb142664e3909913e543c624085dd1bee43c46f852ed84b602dc98b52d18c7e4b8c084842502b9426612d80b7062e4bb23aed32104b61d7418b92d08ebb27044e284ff0bba02dc1ce90990eba1354320816b20561e2438391c0a64327dc4e580b7062e3f348e1816ea1331bac43088630266322c223851f0e3d0e3e1c7886f264d3dd62a790349ec71cf47b143ff81260ffa7b1d09926563d8c16182cf13653d8e7b187ad26424cbc5588f75160d4cbe087854f0286058407a9027245e2b545b68ffd06321f548b153218f5a4bc497d86af26422ac27b1c54f13663d8c36792fb028627ac0b0932d81ea4762995d09926560b3416789a0a657411c84c8f63021e140c3d68b0b265a2c1c35b932aa65b2c2c28192f10d5e4cae8c58a68a65318a438e4f63938604ec18b830d1ec61edc3ea87fb220e1abc35b92f113d54c9e91b804c8f1f1e3c0b653259fa640aa98fcfd322d94c5627d91daa61303d497bc5470c314bd6270853aa5e718a4128932ea11342242634fd5870a489486f8fd4a5cf151c7e652dfa5be2d3c2f18a94a5bf177c2ee8a82a5ab0cec8e652d3861a4b46386932b0e3d4ab62a6848725e642e2918c25b016e4bb2904c38d25a547d623f925e9fab472c7ea8ff8a3cb0c647fb8f6106a5476e2a18562a37313ec8ed47878f0e1d228ccc65720551d76340875d089545ee05b84ff0d9e0c6408b851902e11fbe08787eea2cb418c436513788de12044ef51078992441a89ac2510cfd20de41b87b6a237199481550cb8c5e02a428a8216a13315740b948378faa132441b509784ae0d62806c6cf06320a927b1c31720713d66343916c9e9313ec16191ce866f1b7c19b92e69e8b0dec2a24edb87da3d624e9c33b13a5151627a85450961274e08b86cf054209848e641e383c63f8a43dc9d30a751ffe1618faa8fd3177c3e747878d16196e36f833722d9175612b85df059a1e1a1c8c5b7072110563679208863f322c10bc549062247d20b9c31f042e05ca1e2c2530d05085e10b8009082a0f1435b873d13fa096c80689c7208e1754998440586220d521e2c415042e002439e83c5212e0b0c2029047136a196c4db44058fd2271c32d89c487df177c26343c58e7a105410b83c50a92002420287ff058621ec82389bb07de26da43dc9c707de272a3ffd097042d1fe67b186ee8cb702dc23180a9049e4cec7a24415a5ea196c1e291cb094a085c004854f08021cf4971810906f210543f4c317099627dc12d92de882b1fa42a489c513960fb405b84630c4e10343fc87ff1ee604cc43d8f590e36134c20a49d38e263da418288518c3e0ffa417c25b06b1196e97a83c50a164b948e584a5042e1524004854f08021cf420292f10212078c35f865b0fd3050c38987e88cb7142c44689cb2132196c12d89ad1e920b0c18c811701624ca2202c13b062e3f344398f7325d20fac865816e878b085c00483c523fe10144f0854f105e27040a1873d13ca11ec82389b10d9e0b0c76d482f862e0c3437687d306aa1cf412d89e48fd71fdc805440588ea)))) (q (q (q (ReplayFast.packedGroup 6 0x190c2918139026e40bc35b86b10d6a0c7448d910912250c767bb90a30f9a01cc250831c877f13ec241856710561fec4148c8b104e04cc7b9888b111e27142a180b705a605ac8aa910d227a148c4e084d1205e1abc35b84bb138d0b4e05b854309f6120c2b3882b0ff620a464588270266134c26a8117088e112c290851f07e21914932902f063a1ac435a8f770f9901d619784fb04da120c2b3882b1ffa209c7b985550ab604ec03a810f211605ac05882d307ea199422d84e70736138439a853906d209049cc816501ea04b406780c919d22e3c171881919ca41cc372828319ed0dc6084934e85a701d427d84830ace209c7b9813b021e05ac05b882b1ffa41c42ae82d3093602248088a8485a713ec2418567104e3dcc09d810f02d602dc4158ffd20e20b4a1a8c6410e450b4e38693510d5e1adc25d8a9880eb13ec2418567104e3dcc8a2813b10561fc43fd8401068e133c1fa86650f060d444d885dd00ea05ac058845b07360f0c03d899880eb134c26a83c3077e1bac378807b00ea169c35b82d30f8a0e0a1a8c4cf0cca1e0c1fa844102760cbc27d84830ace20b442a882b0fe21fec4148c8b104e3dcc371902b06ce0da483b816b0162116c121839b0756065c044860324ce02cc3838483080213ec2a183510dd61c6c26686cd0c42188c8bc8c8f06e2033c425864b0d0141de36f848309f6043426984d523da0ae493381b30dd60d46357855509f61adc1a883c3077e01ec1bc89a51347042426143518aaa225c4f08fef02120d42267c55d20ee0ec424d84fb0906159c41688551346177427d84830ace20b442a882b0fe21fec41381331ee6155405b839d24c6455422583bf07d613541bc86eb086a10dc357862102aa130c2678682a0ef13ec2418567104e3dcc8a2813b10561fec4148c8b026641dc4da89b1016e150c386816b09a61354225902f0d5e1adc25d89b6a05f40bc3755077827613ec2418567105a21544138f7320ee05ac05b89a3934609642ef86290d0541de24186e30aba461c24d83690c06267c9339076a30f135427d84830ace20ac3fd91871346177c37586af0d6e12ec4f95187865e1b7c08691ed09a604ec27d84830ace209c09987c902d202dc223844b0a3e0d9c1b482b9056a06c413091870c824e9a8c3c0c7045e003401080ab230e09fc8f753a7a74e0902267c2590ce2269435b86ea84db09b422e846d08fe133c5898b01274319943c144cf89f604ec26783f50cca1e0c22b89e50162043c866d0cd23b5133e27d89f7275e476a136c4fb0ace20ac7fe84cf09f6159c4138f73228a09b44158ffd0fe21fec3e486650f064e8456889bb20f629829d6c45b0482139c27087350a724e640b253a18cca1e0c197813b07ea40ac383836706d24e84087816b0162116c829c241275a414a9d0c66513ca4ec40b580b108b60e6c9d053b189a64e869d089a8a1c301ec1e1478387ea12148b4426d89f6159c4158ffd0f0609b4267c9cb021e41c4538426d86561b7c27d856710561fc44148c8b104e04cc7b9855502764ebc45588a913ee150c05b816b05b2043426784d305720ad48bc844b036206cc4d4826d07d61904833873513ca3fbc1c393b121c210f29d8c70d0c42400a9d7c13b10563ff44138f73021e41c40b580b715394eb613093a783c20c3c177478390561fec4138f73274e272c55b900724720b2458c878316014e9e09d914513764e4c56e53a380f2038a91ec78d1ee62024413923d088d4e8603d85e307854e7e23685410ac2209c7b98133273d405e2cb8f55202d4e7e1f69387816e451a9c0c16b227a145c0998827215948fe3c68f731012209c91f534d87ea12248d153378212421a99ac555096212d41bc80f50a4b149421b427584ea03ca998c535205532166428e41037a3992997c5dd0abd4cb629b815ea1ff052c87f8024a0ff177c83f532b9fc64c7a990c5b71f214c5e0a192a8a5f307e46cd52e9805a4b462d2819ea5970b0c16789b8a55b0c2c3ae523190920d52410c8210f4926be1ce925f104e04cc4d7522f82e62a4a8b8d1710fb1484e08b831902e147b60cd8197057527760b989dca3cb070c941424984a2092455351c786920d346d6517b9ff23e028afcfdd1ba944de0cd819905fd44668238ad4a1e30e7422f83c0a177018c0db480d8b6e16d47ed4791901a1e440b550998b6e18da847c31b15bd418e2c18636a0c3150c27d93610c4e11dc2b0902d1051412e43e8fd9262940de29b8162a067163c31b500d821e3cec0b55003861e1c827dcc0651f713e1635f910095bf150c8014ad78a864cd24e9c0590049241627a91c6906f152488c47ffa2be10da3e0c319022e40ca3d8c2df1b911dee2a386d98d6e3f3230cc83706a50ece23f80e4811f1b7c1a0904a80af023c1d987b10c321b644dc805725f627ea36cc10f059e05cc36c83190f8203d4917877b0f7a274a3e0c17325f6140c16790350aaa2dac35b831123c91b6697d8adf15ae409c2aa90368c331b6427d91db1052322c2f787f70a861ec404792fb0f8226dc30c80f5206a15543ff87ef88f2432a3e0c3111e911b663d8808f0fde13ec8ed882b1ffa0b3c83980f502ba028c81a85550e26050c95492fb021e04c43fd88290fee0b841d983470dc6413419d87c109ba139c36486d90dba0c1437786f103d21adc4818ad50622) (ReplayFast.packedGroup 6 0x26dc83f89a480df13ec8ed882b0ff601d41a3855d016601bc799816d26c2411c56c416d80ea1c4c19283670166050c18291cd255209cc0b684a50aa64bac29d8f690d8a0ddc30f934282db01d482384fb00de476c41587fb1e663ff4087907114ba150c27d91db105217bc81d849f00de20ac3fd87f10906133408788330ee2322c4138075064a156c0b6916d0d921bbc3758819024e17643118671205e038c38580b5816e02d432583a3109505b624184fb23b620b442a835080df02cc27d91db10563ff40879071068e15741b78075064a4734130806f0d5e02cc27d91db10563ff40879071208e05b42a992eb02120af47c0847d14ad01be35b810f09f6476c4158ffd0ff6209c3de8f730ab648e436782c90d4612841518ad71046176403780730f3e1e943ba80fd094604dc40c816b016e1d620b6c6b709f6476c4158ffd021e478a059c10f09f6476c41587fb104e04cc7b9807502861c4c19291cd0aaa05b4059831d1e6619f457084a50a760fd456e846d22aa2b4425d8283244919f62aa81430e260c948e692a904e619f4169c4a5032614ec362837705a519f627d91db10561fec3f88483099a3ccc08788291916209c0998f730a860c94566867d22da1e0c3648adb016e44f40b58523205d19f632084cf0cca2b6a18ec0750e260da405984fb23b620ac7fe810f20e21abc18e819315450c76192848309f6476c41688550286188c320916d09ba13ac27184e706ce1554405862904a61a0c2eb86e91dea106475340b382da155427d91db10563ff408790710ff620a42f7854300ea050c3898325060a078417083470d6e40ec80390cf01ea03dc1b681650146298427d91db105a2154419877110563ff44148c8b0f5e150c241862904a61a0c10a871b01c217642ed818d0e164aec38480b501660c72311c4fb23b620b442a84830e45133e236913c880702dc89f43718aa64cda169c3f72655064e2aa8143094a4cdc0848fb5098505b68238074814f0a0478640a585b20fd4386866508b60da4829407580ea0b4c05280a709f6490c2b388271ee64514197855d07d620a42a184030aba13ec92185671052209c7b9854302da1354645870d07d645144198771027605bc1898193099e1bb4313871b0d5e0dc44db810925d63e0415e8ff513610dc61b89364899f226c44c89b30cca40ac05e80c3022a14ac29c8025020a26840b28259203505b61f59145027605b40b58313080702c40c943eb868e4d844f7419399161c340c989b30cca1bb4313935b136e1c6c26e909c814f043c03a834709f615748ed882b1ffa41c4053836fa6c22a52053c0a50276043c27d91db104e3dcc0b580b110563ff483885431052322c41688550fee2b7c18d83130e1a0b4c03a855d0906029c38d862714b2064e36f935c814f02c483886af0d6e029c31381930c824d6c273845b0a520fac29b84130146032482c81648327189c95f867d019e439a08ac10126ad029e52c837115210296169844100ea15741b7819309f6120c2b3882d10aa20ac3fd88291916270c2a0888f11160d1c2ae86270806418438d80a5014e148c3858709022a454434192bf0bb2176c7bb88470c95045626a811502261efc375440389f61abc35b89c70aa604249758f81057a11f44e041938aba01d40c9836f868e0dba0c9c10f09f6476c4158ffd20e220a424184030326486c53441938906043c27d91db10563ff483887fb10521fdc41387bd0a861adc35886b5099e48e436786a3059212842ec819300e60324534862708220db48db44cf8d6e1abc52982d925d629b2201c10f09f6476c4158ffd20e220a43fb88271ee6150c0b58a690a42100a169c075068e13ec2ae82d30276133c9b08b6913de11b405b810f1e81133e27d84830ace209c7b9914510563ff43fd8829191604cc09d85430e1a133c311871b0c4e27a405b816b09a61354817844a8c4713ec35786b70c464e7c4f583711365188e4da837113e5133e645813b021e41c40b580b726de2a3a1b8c2d925d50b4e1a3855d05a60dbe9b08b0a85a713ec24185671052322c3fb882702663dcc1a3854306de222c44789c3138a189c9cf83ed05a6443489e8523027204dc20983a1073e190c38d80a70d621ad4851436f8a8613ec241856710563ff43f887fb1052322c413813306de0dc42668af915f6189c87a939e86e3043c83886b70ed6154c1b8436f89f6120c2b3882b1ffa150c3fd88291916209c0998f73068e0dbc05b8b0524361abc35b84ce86df043c0b5852306de1c6c3138b05221e44f4268902e86df043c0b58137027205c435786b70d621ad4267910f227a0dbc1d0839f0c860c7497f891a899f4bfc58744cd80f2435a1f8c3f5090a1e0c21d864121c90efe269844a84db460c096407589f609b42418567105a215403a83bf0cca1e0c1f889c10bba0f1631483c487e313ec13684830ace20ac7fe810f20e201d41df86650f060fd4197855507e202c422d84e709c21cd429c836904824e640b280f5025a01e453343f18a8613ec2418567021e20a464588271ee605ac29184cd09f6120c2b3810f10563ff483887f10aaa1adc1b8ca6706e229b21dfc347077e13ec241856710563ff40879071068e209c7b981331052322c3fd854307e229aa266c6290e350fc608780b7221e455489e816b02e20dbc26883a1073e)) (q (ReplayFast.packedGroup 6 0x2dee2fb85f31fdd2c6e0998f7308052c3e12a91a88a3f147c2ae81690e76062a225c78d247e2024262844a889315942b3851308912be62368ad794d6209c56b49f98eb2159228fc543014a22644fc846d005227342ae816903161cfc2b2851f140902962ae816903161cec0524a8f9912422a497c14326011e8634487a092570b2480f483986ea494a3aac50323150ed608883b48a3311a428c46b989ea467a136c46922a904e627b8c82826f426421b40a589fa043c09b813b014a04e47a580b1219904e609b813b021e05a42ae818b11321cfc5bd882710523dcc645816b0e123dba052c1370276043c0b4855d0316226439f826d13d2209c7b9914502d602c405b80a5027109b6241847f16c502964f4882710521f2464587090e7e0d840528ae88273157424d8b590eaa323a09bc0291132150c41c81690aba062c39f8b81164204dc9d08b14826f209c0998f7309060ec42a1892f125613f40878555016e443c54783bf02d609b41d08139026e01cc3a5883d22121ae458d483989fa043c0b4855d031600a444c8b0315f211fc41c884d10562c547fe8b0f01ea0fd42aa836106d209b4058866527593bd6798853f0a3d3a9e3ac856698cb1c646324cf79382339603d899a998f01dc5334c8f80f22e3e044800696f713f4794856708da2dea5c0c9cd1e522c823b7c70d0edd2c3e4e68af9021e13f40964af9960601e44e64ad7816e11b456b85670a2e144c262816f22163bb2224c4c908911e4628b8564889302dc3c8844895c71b4c4ff4add8da62b6e33289fe80eb02dc2368ad70aca0c4c41387351ee604cc3208074936f19544db4ad788da1594535882695a31a5c34784388aaf155c3794a9f8cc6116a426c46d016e13e441c839d104e48f4099884c953340042b349ff867645b2476c46b2269178629191c10fa5157e2f0855e915f082c66348ad9ffe04b23c1c36706d2387a3aec37706e610f23aac48316f51ace64f80d51a75133e03c8a8c89670c443ae44a39fb2476a1f8c4fd0582473a1f5cf4b04561e0a0c9c3f526e500a60b4855d031622641f590470e7626f408b88af115a0c9438981430aaa1cfc0c984cf140a27fc129882d0906215439180290c8227e439a83f522850fae27e810f02d215740c5904702861cec2aa88990e7e064c8ed8829105620b42f78ffd10aa150c1f5816501ea41cc09684a3153212cc3aa836d058a23b4241825300f200a454683f1153d0fae2a180a302d215740c584fd23b620cc3b8882b1ffa043c82381430e76226454c875509fa043c241825307d61acc32f80e100f22a7c0588f4b15191d56419877110563ff427e8a6309061d5254ccae91556206e03b881a89472b8c5c08aa503c7120c32f419382861c4c192830503d2473413992a90aaa212c08481e303261b14251476f8c521c823aac0770d67155409680f50ede0592267c9e909062812014c4f110661dc441485ef104e04cc7b980b7099e2134322864307d6038c0b583a1014600a409c8137210e1d5407a86b323d1206e16281308edf028c3b746b9905a21544148c8b0e46094c31486830e36171435c85ea8d671acc35c881a84db043c419877110563ff44138f7304da04c2547c0b708da209c7b9810f151e145c0b54a8f89fa043c419877110563ff44138f7300ee09b49674a6b82663dcc05b817102de134c85b4a57821e05c24f9c4fd23b527a62a18564936f0fd424492f5217126d636f834123da4c924d9c84908f92696127888a9237010c89541e389ba4b940f1489982d21574037818a842f1c1c10b488f8c8219fa05ec6af0179222e161831906ad1fbe3fb8c8b0fdd221e317841281430fe4050484b894e46ba41bc10f059e4c723e6c833059a170a1f7c2cd07dd1f168d6828c8f7f11b459247af88fe120c59547759e2a3a3c0f98eb88ed7094c99747599052322c384c5430a351bb635b93348dcb120c2b34681821e4b0233ec2cf13591946386864b8a86476c311cc430e41176e3bb87e48bb3150c8ed851f9052322c28dc70d0c52400a251d2a9263d11f6185907887d711b486d43bf88da02dc1d1c1331ee6148c28f9146871f0fd424486511e8618cc318901680df1cfc037436f88fe01e47b6431d815a0e3a169d225097603d482042158856108422940bd86f220da05ac0bd26d102ce2aa853702a210f203ac3bf099d01be03a87130aba01bc05983eb09f6476c41587fb208e26ec05a9093135105b62f4837f0fc220fa05ac6af0d6e064c4fe40b380de01d40a18713064a0c1482380b302da02d42528553266e3da49a940b589f6476c41587fb1052322c2f788270a860c94311864122da1b24375902f0bba17642ed85230e161c2410a851b136e045c05a42158a8613ec24f903b219e0db401a80b50226045c07d8887031b1d5c40d40b59ee6156c40c80b502d505b619291cd04e6411c0a1871325521554169848309f6476c416885510561fec4148c8b104e3dcc2a181430e260c9418281e102da26dc08b86cf0dd617744f086290e461c6c32085230f0605ac05b89f282db155424184fb23b620b442a8829191617bc3d785432076433c07a836d006a0594051862904a61c6c34182150e161c242ef85d90bb606348e9819e816701d4823806f09f6476c41587fb0d5e1adc0b680b306ce4baa0b6c6b70d5e411c38981930167) (ReplayFast.packedGroup 6 0x369e9328d6f0c4232bc3d48da70e32366a2edc42d006a12bc2ed526f80b60202886c1bf0b8e015493740fb81d24a5a002c00501f532be8868cb5195e07f465e52679ade35fc0fe8d74a21f443c932c20f25f13a4e2e38e92a4bb49746b7820d1b3549760fd81f71ae9494e41d8822a487049c20584af13d54906913910d247f1a5431d523d9b4207ec6ed51599c0245646fc510da21a368c0fd8ddca21b084c88652279eee47ee8fd9227040e07c46cd5227996a07bc65751fb9eee365c65881fb1b5947862c5863c9eef47ec91391e103de3dda2edc5db01fd48ce1d88082a44f47ec6cb8d6f0402366a8fdd24f232f465c8fd8da303de37728fdc20903e6366a8cbcd971b6e07f46d647f3821e140c16785dd090201e43f99022854b1b3c15243c38786408a260cf7b098143ee26a89049257044449550e99be637c43348df4a183430c276504182760c343c7500b815218bc2084ff587da402a7e2c2c319112f7e5e9871917bd3dd618c831b15e93cee8cb924095cb1adc8594ae185f643ea562c083000d2ade12a80e2824b43a407a812b025a1ba40924a618226099a2b2cff50ac9286e29384ec876701e41d949bb82123df23f7c2cf1141057e0af8a608a2b3cfc7c041678fde20a20afc515158a0c4428a8ac504aa057c55b816715ca26ec165807706b21f547fe812b01ea3cec57084f702623dd4087818514353cee28a8ac504aa26ec165825f097e0b7c75241678a2a2b1412a816710661f6c1ac82cb1375059e8ed84fd1375057e28a8ac5061a057c0b38317143606144dd8ae50a8613f42b188330fb62984574c2cb2681059e0af8515158a0c340b3818515ca26ec2a184fd1217158c860883282cf059c50d4909821e0b2c79d4167937604ec28a8ac5061a043c127878e82bf057c57481670e722b920b3c15f15d212fc57085470a2a2b14278856310661f6c4dd8167059629820afc9bb0a2a2b14167815f15c21adc973887f0fb6059e28a88a11589057e28a8ac5059e015c50d830d1212242c08481670626057c5728fc52629057e09e85530212057c0b384a50a0a4b8c31f9221084a1ca487e4ad982762b7a28ac5150e822b9228ac187143626ec08784fd23b620ac7fe873b268a2ba20c3c90b12120cb48208ae11376061c57281831e5e13f42a191db10521fdc64591fb2186041490a815d0c762b64051862f1aae11e428a92cd0e3547ee19681831e5e04347c081871376024490f815d0aaa47ea820c1830aa641040b351fb95ca2b64793882b1ffa13f407a812d00ee29820c3c13d1212242c1968186a3db155481b843ca3d3066c0cb82b0991f167c64751e382921c4c19e83049d2706ac93585e6989f3a4c1dd8c4ea3c3365c6d681f51ae1474e1a280c50e6a14d429c845b09d20602842d0850ac53f0e7bc86151f8607aa8e0c4990976126a184c19b03320c228dbcb35146e05cc5a451b3849e092c1298a7ea35f32c40648c1ca35b07ac2c58276a33f1b1c149519d862e0c64529519383fe3842831c57920c53c5e78b90d4a31710ac31d51878e4e4cfa86ed18723e6437473751879c4238ec0f98e149e7701dc27b8f3b2115460e0078276a2f3074c0e38e08a2e3397c0dd8e3696370e7423480b723651b462378b1a8c0f165c2fe8f550d7a09cc368426785ae181c1334187830e153c8b844a3894621f2825d04b0a3545c60b09041a43e11c60829040818313e4238936f188603021aad17106a9434e8698596a2bf150c27e9171216d455625484eca2a3226402b5093867e424a097c111059204ba8a3d19d0e69450e3198596a27f0db48c94fdda2be3f748e38dc6a27b0c840f54fe5a71a130c7f284310a0e44ca543ca8727062782891c5b1072d217620483b906fd1aee25784b910ba1aea033c4df055a019a174cd9d1baa0b8c1748d9aa21f37740fa8da2a21b07fc6cd4d9d85c60b9c6ce40678c7206dc03384eca217083c6db5109a50a067a87acb2908d22cea873c0cd19613b7600a800d01013b5e76e8ed7042607f46604383870603f2133c6a104cd43962d0819ea1b706ec0cf50d7823e3d0429c8180a19b0d1433280c5244d42de1608c88a1470b048f050238a02408a84ec32d23f5424e08f80c51d2304f40c044ad880212b41bd8e911849178628b85e08707176c1c1507f81d203ea839d07320f344ec24e50778042004c05750738a1e143424e50618a92414e1f684610c4e48cc2b24ff5a49a03827b7cf6f1fe941060aa92eea077167c411837f0fc21e7a81cc49d03122caa7bbcd7503da366a457c46d13d121ee7bb88ae89a70cf40a4871310f50f0e26484d30785407e9b681ea9e7f05243898f3f1fd1049628084d3024a0f0a80dc13d1095400e27d8566a003140c16786ee9fff387c71881c51c0d3fd66b88d7303b635f27c0c13d02f93dde7bb8f810402080c6854f819eee33cc106925c9eef083c108820519d122be7bb88af1986084c92e48af841222ba7bbce29199a081c71d4f6f9ede07440e68dcc9edf36d40ea8daa9edb04cc7b99386898b150423c8564888b213c42c81331fb215942b38513098a11127a1c47f27453d0636f87348f230614891444988da2c6c413879108913c360c28f2e991f0eec1bf4c89862a40e2641c25b20ca47423e2c7c5052105be09d831702dd26ce18b813b0a8626ca5c0cfef2649))) (q (q (ReplayFast.packedGroup 6 0x3fdc47e44cb8182254c17693890026006c04184cb030a403c438834509e622c4455889f11120c3412d92550d6e0b0c18a908889e701e46148c23062a057c2ee890c8997004c00d808305da4e240918591004215fc063887109e61b1c265875d11a6234446380790bba1adc648475d81161e343b6810f02760c5c2348079016e2c6c180911f01c619c44c444cb8b2215fc36393891162220c455889f016e495435b8d5081831cf4060447d92e6132c46940c192a603044b182ed12d20c34386837318d21abc35b897712b503064ba80c108f914861b98977120511f64ba895305da11f48fa882919161c34186854312f111f64a9897506160b842c6802103d6048c23284f905da159c41987db08fa1d744bd81230cae008400d82410a42031a23ec31308f91d7634e86951189148632b858700360d143ae89010a411d762aa901b0e0e04f423284f90ace20a4645882702660dcc1bb84a706ea02c40ba92631016144c288871f0e421abc31084c302aa1d724bdc12308ca15dc6ee86931bb125e638f86af06e625cc35b896d12ef04249b3497585da048c4a9898712ea1f543f8906711cd25d64c387ef114d25ae972897c92af02041f0495385da25444a9894b11ef13ec091846d11b60dd42a1856110561fec3f89067126e224c16891950cbe043426a88f70dbe3eb4482894292a7236c449807705da2544168801b002602044a985870afe1cf40c2900f129e17f416f85df18dd254e46d82ed12a2048c45e80b71126250628182d124c9246628392e492030d0c86b48718a0a4b92176c2ed0e72240439d85431126048c23690ad10661dc4009801b0102236c03b887111ee001c39b894f0936096428780e325fa02dc45e49018e720bb439d894a830f3f1c0c348e189e23d4244ecdd51b3a36fa3e5c13b272506760ce8ed68a4306dc12242ed8a420bb439c88a68a430bb40918543097e227c290882919161c2439b88aa8efb155421e4521a4c2469444b845d08d6471445542ed8e1a0c34290810f062e022c09d90410f122b7c3e58c8b05da1ce425f897d0a8e1df2290c521113a1ce4465489d89fa150c8ed882919161cdc28d88d08fdb04ec85745218b1a15fc39b8637113a1ce429086d3068a1cdc470887d1fb21fb479889068fdb13dc3698123023e4be4748850f0162126c8ed88c512c6119c4b780790fd923862a3830d0e1a1c8428d92d702be231497c850f093523161b983770aaa10d244ec52105821ce48af854719121f4c645851b0e6e2612290c5210e6e1ce44bf897d25b20c348ed88330fb6238c16590968a43142497241238246148439c897a8a43048c44e904b12820dcc1678521118a238448c8185201e240436792e32601238620681228a4322748258941059e048c3d68919081b1c4c2a781431095048e206889d20962504091897b059e25dc27e83730a86476c414883319161f6c290891919123f3448086af0d6e023c4ba852b1345148644e8713259a154c4ba91ab208e2402206c12312f625dc825894122a22312091c97712f2227446288e112321c4c369904b128213f42a191db104e20a47b987f70286212c2a9855512ea25ac823890102460b0479691cf0a1e14844ab89531ea20dec38c840c92f325dc47089190e261b4c9668fe90e6e19044bc889d09fa412c4a0853d0ac620b442a855512d611dc89a48e18da62274825894109fa4c7c46291db22be20cc4808771023e4be41a1850f12ae3a44058847f161e238298fc89d2096250409d831715bd4c064ba92ff920a1adc4318c8b25cd4b360a4884aa0971d044bb873b12f64b3482592fb0e8225dc39d897b259a412c0a192ff01ea05740b0855520ed4bfe39d897b12ea1d044bb8ae589f62b92933c1a30525412e3a0897712321cec4bd873f12f2150c825510fa21e499a97ec6d725f3047c98752cd80de060c46250f18a6213b283ac10f259941be3b98fdea04315540b14f5f808e068a5fcc0cb17f11fb61ce837b07da43c43f684468eb741d4837418f831e17243ad486b986a070c70442a5854a1f52434c0790bba1204810886910d63d7c1f483c2a5eb06ec75450ffa62e43fa977c53b083643f2975c53708694b3e79f90548a3b031497e441589ea1adc20a451981620c4c7c042b385b20aca26bc51909ae14748bf50098a024022896c0b708d20e74087912d20454b362808079223d4b066c781d51ad9323e0178c8e8247006c0118123261d4aee19582b8a55339640e88e4ca52f45e4620481b89fa044440d526580ee04ec80646858b5a1a1431b43cf884a0f3a6d3c127005601fa2bbc5771b4e07f4932862124ce3dec6eb528589da0abc9c552538b8a17a4929883c9f6b01147da90fca503064404680510e95210617082768c17072c305481780724912305c5c7077600bc2d1903b104618ac93645778c4249949338caf1b4e07f40f98dad25361ea46ed8de10aee35543058dc704f236f40748dc7006a12bc2d18365108212e440b87e490830edc6ec86bb8d3a097a305cde10dd2182c01a85a309721aec3f386290aea179642085e48aef07f43d48de12536376c142827f1b8e36f42bb860b87620eec2f6c089184115de37481fd03e636b42d185770c5217b42f281c90b8a36241128dde8aef1a842d1836d0c16064441e87b30aee4a042e28dd50452377a25cc0350971) (ReplayFast.packedGroup 6 0x11841be84df09d63fa43a486410d161a244d783df06f6256c80388fc86fb048c0608713259a14f427d8563104e04cc3d8833d0aba1f1423083ed0b221b8c2bf86c710561fec4148c8b0fee05242c681810162478c826822f0c7a1b243a4866725c2480c223839f07420df4865894286fb13ec48290cf0d6e20c41be86eb0bd220f441d881d24ee191c3048e6a8f8b23fc44d91ab12d91ec6389855d01821b8c047476981821da404588bb0246008c009801b0042232c44187b1208e22ca3d8c54309f611b42b0882b0ff60dcc8038f33118e1abc4bb479184d60b643e247698116103445d46d180ee235a289c37306ee16342bf86370869131e23786d10a2503060608737098e1da4091898508de022c491858d0afe112c4b784990c6a189c83b878d8152345a3b4c7390181111622288ec899b076c0ea8c30898f133406084c70e6e1da23c4c8330ee2037a3b4c73b0aba126400d8021018e048c236808b0b1a15fc31a87210da61c4c3c48d4d0ed223444b8854100e91da6236878d15ae112418987688f1b189c461478988da02dc46188d1117a27fc12d8641088a4afa390c57f0b1a18d448b88bb125202dc3138d4c898f0304266855d01160dcc009837500361cdc24c8721098e245428789568e4315fc2c687370c6a157424c812308da1c8496b8df28e43060c39087370a86048c49c894f0152414a390c737024611b44578829105a1fdc6458855219625c436983511fd11c7e28783e48a27213c39144cd8182112c045812306e60ddc253857f08da1cdc49484c7122a27a4413882b1ee63ff444884cd117602dc087873b22fe244409a85170aaa096c29d8565014620d421e44cd8a1e4bf447a881b11ad131e2ae808b02460ec424d8891076211b4009801b00f22b12225c71306ee129c0a1917c81830304045840d12610c0603b8ab68183048c04589310182261a176c10f016e11b42259380818322c40a1846d0e26212c29e8555215a25cc41483ed0fd5022e180812301820bb40458987131211ac233c54313f1117e35b897c877f118c8b7437b86e6226c44b889f08be1adc1bd8f1881830c04060812301160efc4c288ab099a4c521dfc12308ce11ac060889909f6022c09d816906ea008400d9003104e20a44158f7319161fec06384c70e3e02dc22483bf22fe3db436f8d29021a1354289849b1f5a1484817471f88d6400c266c8271ee61f2a263d1450f962222233c08b08ce177c47344678116030445381230f96022c453850301820bb41b985910afe1e2c3fd87f1098e1abc36390c50f56258c23384cc898f1e34404878b0fe21fec3c485ef02e625bc2aa850302d2048c010801b0e3e1bac26384d1018e02dc23784cd1a9e3544776896307b647042898c15222e25f238fc3730d6e268c4be45e38e3e17742f188ea8e3f25942ef88de81171d0404545218d6e227a23ec6b712fd030606083018e7e022a155ce8d1cf2080470e416f9d0e39cc1008e168183022c3a081230182232c468846b09f63a9a060c2ed0afe161c2fe808b02de42ac060834706e6004c00d80812342126c4628b4b05564b5c78d42aba5be1fa441c416f8b1a15fc31b40c18116060c7f8408b8a420aac04580c112a6048c0b7847d02d20c5c42f837306ea142c38f92ed11560c04036856d07c11c7e84a817312e2096c41b889a88fb05bc155808b01820bb423e871f201e425446188d10b1a16442bf88710d8e18d446386b722511c7e060847d0a160aac176837306ea15b477983de88fb0aac176874882df0aac0458953024611f405b816f1ee61f449768fc502bd11f629082ab011603044a980130046008400d847d02be22cc4838185212a222412d88ff059e4c8a23ec5210556022c060895306e61b3c161871f11a226140c2909512e24b8c2a4847d12fd1c7e17689530182022c290831505861b3c8b187d50ff63ff439087910e3e2414277896a8f230b0c2a7901b030a1ca43d8472186e60dd4465850b11061a8c39084a08db3096c16183568b870c2c1ac45218116254c15580c1061a1c341b9931518d220a435786b7191621d4384897e8557048c4a980c10116148415584fb0b8611b42b3882710523dcc64587910a0e227c29f86d88b870aac4a9808b059e048c27d846d114a159a155c0c10eba1484155850712fa254c453808b059e151c36c85c310fd217e06082ab0a0e25f44a988a71196242447342ab92a6229c04582cf0246008400d86df25f24c3c465818b018e0c5c05b8d230556349a290c08b0182254c290875d120e229c965885e88fb11f436c485f8a061c7e36783731f8a1f543fd8ff7120a1abc43a897c8a43022c4a9812309f6217c23685671052322c386830d0a861b6438f86af0a4121d628391d490bf3f143ec8fd908da400a405c52b23311e4636f930f25f2043440888828ebb0dcc00983750036142c24a89568e4301b4882447d90ea2412045c2ed12a6022c4c380c1116224644c08f3110661f6c186885f059623ba045c2ed1162254c17680c1024624644c0854708fa21cc43f8f730fb6022c4698185201e42dc486447d8a9e0c34386837306ee1c84310875d08fa124421a475d830a1e4484a898923fa25ca279c8cb099705cc4b740c189960bb406087488997254c17684cb112e25a4281887112b64e6c35b92e7118221e40c2900f0ff6)) (q (ReplayFast.packedGroup 6 0x171c5e783b10dd217aa2b8c4a50ca62f2c02285c70cea17a42f383b10dd245845e741ad835a2e6a132c265094a15c20d2c4a5034a15c62d585a50b5216845e28bcb179e2f243298b8d04062eec34886f91e2d06960d2879f0f2a099686d803300622e6c5c681ad82aa2e820d2cbc3053a06ec25281a50f661e4c13290b1035a2f242b890db006e00b45e283d5170909960dd84a50002014c86d90e5170a16ac5e483d5178906965e08bc3053a138c15e84e5034a0ae40dd85330a6212a4255830504ee2ef43bc82e30aea0992253c039094e12ac04889d28b47083c0fa8bca8a27136429d44438d2e1a3c34c88850a26110c6798ec9019a34f221dc5550875110e28986990d1e1a5c44284431a7633bc1088e25252a032421f44438a261a643478697110a110c64c82111a5e4a5406b8c0a8887144c34c86890d1e199c22180cd19e9110e22180cd19a208b466c81f919864a540688bfc8887110c30485c90c92211c3f180cd10f616cc94a8f7b03462ff467680270b45144e34c868f0d2e221444d8887040a22f428980d3192922f634b9295117a327c067843e917b4a5406980db17ed22ae410864891371a643478697110a080c105889b1a660334721489f9e12034c6a3489b8d2e4a5434780d5000e034c6094889992e034466f48879a2e034c6504885846621fc43a9295110a221c444489783de342a444cbfb03e6301a443c88703e6036c66f488781b6345a442c87f041607c406c8e9890ff21fc4428cd903fa33a2442c21303fe39ba43fccf31cee07ec75a487590ea080c10581f11c3521d643a8ccd03da338a43ac1f3040a330242fc47f09062d3a42ec4a526e121465948b2d113228ba427c47b09062d32426c7fb1ffa41ea425c56d0939007e00a801f004202447c147b58f3e1ed413242f785f20bda41ccca519d920762b385430c4520660a4918c90131adc7a247eb81623a423f4c3bb0701019e27580668f8b0cf479f475d805e40ea1b7c50106dd1c862a3875c825f140c09743298a920ca2206c5010819168e2d1885c8d0b1504470460f80421c822d3c60f0d0912e62d384b8813f027c42847b1a11a01ba3b4c11126e91d7627a905a829b05347b44721803e4642375c54b1cf91b4609d8543061a48c22f1c25b0f820d5c28b87d91fb247422b4c1b3057114f6093807e8a4315542a98f90872b0114329843124460e5218ec5510639144e712820b1991132e26585131c4a07147204513837e06e476344cb9cca39440e88e0a88cb3b5414f8eea888b11142328f3d03b607646224465888a30fc72681dd1cb111162228465038607146374465888a31540e58ea8888b07040e481c718bd0efe22283bf1ffe07040e48e26888b111495481cd03aa394a222ce071c0a076c70643bf837206fc97a417b8a7613940bd437b88f211d44f1432988c63fd2092cff309d63fa2091c66523a503061a28665018a474c3929146811711ac222406f8652022c225808b024a0304232806f25f603041bd812508ca022c03782b30f8a006c0b48021018e048c1df873f093111961bd812509960302206c469225d0ca6194808b024a03041bd8173089625ba1bdc40d01150ca6194812522a20302194c8f70181022e045812301820ca43a0873f1122248c494846b09f6150c2b0882b0ff60dec48f86b7230a235a1bdc08b0246049419487411122248c087854325ca141c42689148653022c488812502d2030409180210036031c194915112450ca6488816911220b3c89689150eba24a423780570ada15a42898720824b030404583291122140c09289230ed204f42a7818506f62444167912110e223d448f86cf1f66475a1bdc08b024a0ca43a0892286531da4194832383060c8c0a4817d200a3cfa194c40d024a1da406088a712960b3c19489070d9e0dec4be86b7120a218c645844b0ea625ba1bdc5530e264b32194c0c1024a1034453894b059e1da408f833520ae0ca407a9027021225f2194c32925ca137413582ff045e0aea194c6e3002616442bf86c704d6499a092c769024a0304045832906f6224448a8fc7247223d2223c6cf022220621bdc18306f50e867ed828b09790e7e13f828109850dee79a84df25ca0c8c9068fb10652006c00980830aba030437181230b0e15fc1cf825d044618041bd85e3093611b40d18c84873f004c00d80830dc6161c2bf81b70c020dec0d1882486f7238c46a91ab11090ca61d086af06e621d4091846d073e0ca41bd83a10646030427d83730ace20ac3fd8ffd088e240c35184a103063cbc2eb923a888f1adc060437b874203041bd8520874324641cf83230182048c00981830742227c223889b08c242d407a903502ba4dfc8124447a42a03d423690b487433f1c06081230742240c36782c90a8611b48dc43a1830603047e384fb024614fc79890b3105203d43fb921502ba1f1405183ed08c2221a1cfc0c10116224448c891f1f8e46ac47a437b8d5e0dcc43a41258ed20304045812306f6244444881250182022c3688543059e13ec1b98563210a20ac07a87fb1ffa1eac2e990fb123d04964888891059e2454232925f10563ff43f887fb073a13ec03c836f078204ac88384af123e154c092437d866a3f2a1bdc713259a154c225859101821b8c2bf86c70e264b3429e84fb0ac61ec441587fb0aba048c1b983750f8a) (q (ReplayFast.packedGroup 6 0x3f4a4a9c1d31c41146e28d905f2559253e16090832145252e2ef907109aa4c4a268c4d122390ad636d82b4925f01e48064923a6b2126248fc5350a6e0c0a48ccee7040a38ba484c3611211245e2958535086d244606a8daa921b0d9c6ea490986d23ab2318c63122851ee63dc8ff690af16cc2de8704903b116c03747ef87ea199489c89fe8a2b1b4c39a432586ce36b204dc515148a242459887ef160e026c5b5873b16de150c4f5921910563ff43fd88270f7a13ec19291cd208e098456a86cf0d46215c54847ef93d620745b7809b16d6150c90c88290e6e322c3f7481d81362dac2a18515148a242459893151052322c39f87ef8a362db228ac515160e1fbc4868b308fdf026c5b587ef16de13ec28a8b070e1a1cfc5b6830f0c52120c40e47ef8fde1cec59847ef9222145619e87ef2156060c27585148fdf2cc418887ee81371d0404d8b3092232c1c486c30d0fdd241e12d90648fdf026c5b589eb0a861fbc5b7873716da241c64147ef9212291409e80c116ca026c5b588af10661f6c3f789ea813724245228345027a153c0c2901d01363c3439c8f8115aa2c1c26f84e509d62dbc05880b90ade1cf47e2918708ba2db43eb873504b61db49ca924101c1026e19e8713027a153c0c28f0d024a3e04272809a921324244868ad4921324245b5891116da245c583865b0c8219940458b64922f24245b5891116da0c5c3688257152124464848b6b22a21cdc5b7490992121cf45b649098e722dbc48489ea921b27ac4888b6f121a24245b6491192221cdc5b6491193d60b0418c85e30e722daa486d1510e7a2daa484c25b106e2c1c0089118920f0b2c548459d9046171c2ce926c9207240c4838e390426332a483c20f04223422481cd191c8a083478748e58a9a414246ec195032e0f8c41288dd08fe239247fc1bf1cad23f647e88ff0402080c68648ffa4b63ae247ece3f1c5a081c667416f82de23fc0fa88fc91ff23fc71b490183ea39c247fc16f03de389247ece8703da3ac247bc8f711fa07d41008d9691fb35c40f78d6e91ef35d46cd81ed1b5923d61ba837708a601ba477d0dd11de23d40f782091c3523d671481fd1c2123be86e91f3041e3b62476c8ed11de339c1048d0091df084c1038eaa91db3a9467d820b1dcd225e1388fa48f0b043c3c2464f8cb201bc327487f90fe23b447781f1112d23be4768e8b040e338a476c209041607cc66e48eb812a4a92474c5771b9d239e8ad814690eb15dc6d141f790ea07dc47382112325239e66181f919b1238e36b82b891c3091c06d80cf0d65237e6fc8def076e37ca46ac57921dd234614d8dbe9197050c18246618cc21b744ff48c7918e4b046c348c7918e37340dd8d7c918f06fc0e48d72917b01e4506489d8906469c79446a58e1e1a9439a489b851a22d40b08017125d1a46241847915290ba644e82e90d220b946cc488791d226a2356c2730d59221644281d303b2389a442cea9039e38c20fbc8751c5239dc0fb8cf290931f1c7b882cb057e26f240cc13b062e21241a947ff823e0cfc8ae43c18a021fc47fe911507811f8e19e88188f8f1f1c4ce8f7113551f1e3e38a5505922a023e3c2c11ee2298a3d1c68d0e691e6e2a890508ebb143c1f0469185d236f22d4c5a918811a2609d908e8bcf310c38d45a98b52398209bc1370c7516a60eb8e088b472fcc5fa86e917cd14f61058bee87a3071493a439185aa1f1c3d1403f894a138426c9321072200fc1f342218b921de20d6c03d010106960d68bbb178208840d28bad249e08245e54221835a2eec5e08207171906b60d28bad0a66149c0d6828b0f5205920d6c221179e0f440d28bad008e2f3c5c284e109c613647bd828503462f145df85b317921c141f286e903be06b21e8c1a5175a14cc29383d117924a6c0b243d1973606945d68f7b178a12bc27084d90442175c1f28b85094a2a1a110c1a5175a065429784a509c6149c26c853d177e08842538b8d07a22e6c94992951ef616e42de8bc90e0a2f1421e8bcb179e1ba4257840b16dd0f46110805923e108860d28bad04420a2c1e8422197362e6429e8bbf034a2eb4299852f094a138427184e509b24a4c94a8f7b0b7a2f245e28bcf0e0a12bc3748aa503922ed4112845b04422ddc0c080b7149914f60d28bad050e0f465e792930b722f2c38c8bc084cb00fc9904229876202220d2c1a504ca097c132869504510f3e1dd875c834b09940d28bbf06c62e82114c5a31781089e299852702c906965e08229034a2ed429884e3261906b61dd8a8c834b069425281ad0b5616942d08bc517962f2432983d50a7a2e320d6c1a5035a089c132c229178106b65e081ad045308045dd41ad837609940d68bc5006e2e648848bcd045206921c9c28302c906b60d68b8d0b521e6c40f81a5037612941c983cf170a0f541e890d91792458421185c7179e2f2c37485e70cd219dc5e6822917750f3e1e781a48b53069401f853d970a0f3e06480d51732089c5dd4393835a2e340dd8bc7072600fc1e74393978e2e343cd881f0a5e1294293853d1792171c2d483b10ffe0e4a2d4c5e90bd6199c33a866f0dd22f2c5e68bcf0ae316d47d4453d894a0f541e7c0d7170906b63cd881f0f321d940dd84a5008a0f3c5e3857117920f548918b85076200b4029853d03590f3e02284a5079e10945e485bb0726) (ReplayFast.packedGroup 6 0x1f4a76cc05b00be3d7226ac503059e1dec97f887d09aa462276bd06909412e262378b88983f19949988452958f490465e4a17816e285a418c831058a2b1a5fdcbfb12912c1e60e8db503ae35c2488cc1f122232ca406c4a51019251664589488fdf08dc906478f81621fba28bc6cf213512ce314825109661e3c28b894494d70b2c583441585861052429c9cd00ae2632400c80120151e364ca805714091d4e2378a6a8e17214c34146cd88f618ac3c646cb821e2c3a316d36f1f5e0ca2258cc1d1b620eec6da40f9859e22843ea8ffd0ff61f4c64585ef0a061adc2a39027120a2524883871d0ea612c407c86cd0d961c2c811862d227d2fde06980d917ed326606b8c989dab01ec4e74ea990621f1a4a4c54712913a9e2bb8c2a9a6f01dc03d89e6899f133c4d548899112032406b8d369cf331d473c4ca18af23a9a156c2ad19411276215849c9d4f160c31e47e9805e1fa2745c46308f22cea73ccf0718ee0eec77f4c9b993639e47454e93811242842878e8d80be0f7a73ec1f11a0d14962aa8524993739f464d4e8b9a7203347584e7d99d2034c683444d889a027a73cc0d90196350a6cecbb117a6080c5c94d0d9b3a0572653cca71a0a12bc6864e7799d2035c7584e7183060572735d27308fe0fac5454e05a4ba32d20dcce050372393a732c47914ed36760b2813d0315338e6718eb31d4a077c62b486b90d6388462b81d71d6530366068d9d18ad21964328c209a9b35344104e599a8e07cc69a4d9d9b3a3ac2672cce51b59394e1d8849c90cb32d40648d248e07016c43243cd8dee1c0c93783cd0111393629692ea9c0b06e47028e209c8314ac7cd4e31887a248a0c9c49b03261272714d1711dc507e673f8ee703f238ba427c481109d31e663c92971cad31e663c81bd22f238ba63ccc35037631aa63acc791e020ef463a4c79876e0ee463c4e119c223c3a70ecc3518f607e46254e0b9c163c2270dc28506c60572706c155178d16a670685a89c2338e40fc8e889c1b38340df81cb1869383671c8c79037a3982108cf091c6e08446834e0b9d0e07e471b461782a2185c1ff4e078c5e026a702c1bd18ad37863d58f37098520864108ce89b3b034469c4d9b8b663e1a6ccc18b178d05e686181789b2f430c0c043ff82b20ffc6664ccf81b603546834c0d999e31dc0698c0c99cb33946924d6f82aa1baa355c2fd0d5609da6a8c85b056d012e021804b087934f60638d3d1f25353e2718ccc9a9b353460080cb1819353606780d5193534f603080c69a67036c6ec4d2f82ee062a5cecbf117d212bc5ce4d2797762672672c0cf1841325e0d88c9699c7338c63c81d91dc9338e0ee81db18d533761028f0e8797017401c83ca90d721ac61a81dd1c7121ae0e881cf18f106e643581cf0372310266ccd75040a3772667c0db019e350a17bc2f7272d22ae2e488ab250533360ac81510a75332e0cc8f552729330e30a8fde99832a742418a9a997f00dc8844cb787b60222000c5c70bd220f441f883b0fc206ac000837e994b00f49534ca39dba02ba650c2af09d90f2e937808507960f649424c9f80724a3a42fc47910bd325e08a8024992b01149bf4c918cd249f2642c5b7226527764ee898e98df0ec424b4c4580720592621c03d24892a1e2578a86981301dc6044c3f9dba40a2611c13d018127764ee89e6982b22f44c7807b131522f603b88bc982748bc5544c0980f22a22587c13b161d2fee35b9332932727b44c9817314052fe62cd8e9297eb328c65b84af197d2f3e2bd8068979b15f47ca4bcb8aee37fa5e4caf10d6e2bda5e3c5771bb92f161fb8f79227a247a5e1c2031ae926f66ee89bd1ae92f0667d8e2f04223b9a5dfc6290c5e2dc2406c80d13d51b862be91e08ad31b842b44bbd8c5218bc4f74b358c5218bc59a490d977a0d744864bbd9b8e0d8476f4bbb80f201dc53a4bb59d4a080c7174bad89ca138c96746f18d9e0b0c378482198ae032469c46478b9206ac410864697431ba47594b9b9b0e06f46b9467d858619f23fcc6cf05861fe20c7c18f0f490fbe12b83ee973316ac0cf43ef859a45941f746ef8d9e0b0c8b286ee854b04441524b8d86a63d848004b8580f23392368c3170da124264848dd48c9317243244b7791ea48a2424c3471091007e006801e8fd3167c3f44b6f8dbe4aea033c4e500cd274e11991f68e2b0dd44e946ad8e2a1ab22b8c6870ae1183e00a860e895b0ec425644158a8e10525b6c1cb24a5111e281844696d716848864b6588d241d25a5cc09235e033c5fc464d8dc2193236dcc1707cd193627386db0c992cc6861830896371b14904431d82160c72530ca6105d5274e2bf859113a520761ba837710392c3e18b878e960f01dc60f45e385820c642f148258c72209256bc341205647a44ab4ad59fda2b164ab89fe956f12048084a9180ee0b2c098430982920ce4184915c95033d548694a4d8dae0b6c3824a45894a20347bf446588ca396a4fcc197033208ea4f5c7730c6d274e3278377237601ba4dec211196926be24390b8934716b480a497d84b60954555497b8dbe0d0c96148e7868a05fe0bf811900de239a0bfc34502460314275817e92f335546eb84af1bc125b64b68fe892eb0d141214971868a09024b6c33d09d641524b5cd831b6a072c60e4965883610a429d495b9e9a476a4abc66500de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ea1aac54309660944264835489e7241c372448f91e611f636f819703360d0c08f82ba88bf1c4c98b437782aa0dd60cc819523dd0dce0c28fad1e4201be2a78185240d008e295920e8043004c0cc91bc8037491c3ad91830345004e010859506ee4b9428388710036004c22f84f30a86008c49b88930efe236a011c01306ee21c422f801b09e64c54419877103164b94283802100ae3094441402186ee21c4009876a80370ddc7d28871002601bc1ba934d0e91004e01083771f4a004c2c685870afe006c97288711f3611f4453850709e6258c7c980830c6e17ec61680791919008622f837706e63e6c0108883113213ec4bb92fb0d5e112c448402186ee4b947cd848f10561fec22f84fb06e6004c0118021003625dc3578f33089616444598c111175164622f84fb06ee3e6c247837312ee1abc225882b0b22213444c92fb11ad16461bb92e50a0e117c27d8373118222644bb92fb0d5e112c48a448fa62a117e7d2837706e64b942a98871116213bc283898712d2150c08489770d5e117c4a891db105220cc64587711f9a24c484392fb0146062c1d9859504b6262222fc37306ee25dc35781091f4a21c44c392e509de154c0098021267a234c2258931210e4bec01480ae88970c3c251437786ee01bc247857f0026163422583770b1a15fc31b87b0889718d483b881c86ef3e9403783770896117c2f3870912a2250c49c86b70d0a24dc5ae85908ed73e943a447098bce117c2c8859502ce3e944b991511185179e7c985919f4a112c3a4445f9f4a112c3a48f930bcd112e225847d1f4a261c22f85910afe1b1c037858d0b0e1c247c98637118a121479147098896179e23e8fa5130e117c2c8857f0d8e004c2c6802112de02bc31e80a91a3911f6314862f130a3e4c4b7444b8b1a15fc39f86371f4a01bc47a88c508961174242847d0c5226244bf8929234a1c341878945105111f62a18fa50e1226244bf892908fa469438685e68e133e9438489811dea24c2384c54309f615844148c8b0e121dac48a4ed38dd23b4a47ac73f0b1a15fc31b8021002602bc40e448f891e23d27d7cf9511dd0b6616c82769f5b04f40c291269f3704f47cd806e89e73e942798986984b01bc1bb8375270a02c42ae80130036020c1b9818b118201e423f8f932026037c61288c30d26102c6154fa58e6e16342bf8637002615fc7d2881d834620727d2d0770e76004c2bf81a30f6201bc1b98fa5031602cc0604fa58b1a15fc31b881d20ee443c00980230042006c22592a49f37060c84e4f9586d2443a40ec19d103a21ea7c9c06f091223d632c88f49f230fdc3b984348f7313ec3dc93148db30c5436c4f87a3964894895433386663f3a7c2cfbb23b53dc60b280ad230d3c8602088e68cc7198c4d74f1f90f21dea78ec30d0d953c6e1308f1a966306ec73048198a860c3440c46eb83ce2cc231fc63f02124b8c0ae84250dd53b460c28e8f867a1fba3ecc7d10fb204cc7ec92708ce3091c338867287a708240f98e891d1e1ba473f43c7878e0f4c2764ecf88de11a45954ecb9d963b1c766866b1d9d3b2e76586750cde3b42765cecb1d9119ce78e86730cf23c82338c6710cf63c7a655ccab041e083465e4cab9956084c6bf4cd986ca0d9c66c8f6d9eda08048854f6d9ae208246bf4f69996232d41008caa99b33364192491992323a9232ec8ef10f602540f593950cba40aa702d25d2496381240ec21f043a20722afc6290abd3cd679a8a049ec314a481b485f8e1e3e12427c85f109d2e3e03b8b8e909f213c5af847516e13d76168910720e11da618d91450ed21e2a7a8c6751d65096624082589e9b07246c14f45939a22644c64c2982120572486c31b1219304e27e91df10352c1e5838c29183207746be439d816e0e72507cc13141d3cfe03b80de9e7b1f3c54a4f358f9e27ba614cb0703a2073c61446c38d86130614a84c1052122b627e810f115a4862796c6bf1fd9130613f84c09e370b6414845698ad22e0278cc20b1d613c361b48ce684b309648d44f01a1e21cd23dfc47f0f7d3b2e3348eca9de7066c2c081950b261b1c1474ed580ee096444e4c91891a0f8a3cdc4a50f352eb619e8bac856b27fc10f91e284df09bc15a439f9ef60e7a192c36506491fbe09287ef23c514062a18500978b0fe45e245178592145a418c2cb106132162cd8c908e2b10c464245958b2a1c5244dd0351135237622e88dc9a4f0314037915a8e2f1c5c8c04bbba3de2a8443d49099b8e242414e8d8896f715dc6f34b6588da2cba28dc52d20910bae25f89cc84cf150c28d411385d6132408982670945298612a8a6095ab358c76284af1da51af63698ac50d7a2b5256bc4af1b61188e29f86290c463cc24adc54312b5128e2a184a290d3143c52682db068247a42fb8b7b05b621a233fd1a5246a19fa434cad70d7a4402251c4a32439201e27e82c1100322948ed416782ce1312373c47f08f22c8a235c5430e1211ac8ee41c183b607046c745018c464c521c6c551071913fe6938bbb1da9104e7d7841289af200443e431f863e22821cec39d09fe156c08b86cf09ae201a268c0790a020b3c2684559873a11a42ac8503021e02dc8968b65100e1b9c26b44d1890220bc43485dd09a21f52776d11321e53bae02f8f5a9aa34c1c93c8d509dc712447ea4edfa5c63b64889431f863e) (ReplayFast.packedGroup 6 0x27bc2aa832313961c4c3a486d30f8a3fa482a8f3909ca04740a68945056a02b42ce8f7086470bbc1448995030a05c44ec816713de155412788a906460c54202815e8647059c4f7824f0a860bbc969890b0d5e13c427c89fd09762792190c2cd13b20bbc14489951152403c3f7831b02be272c31d8bbd062a3bea166c289132a22a41a387410662060c166831b827a1c2481042ef85122654187831113960c8c4ec42cd8e763cd2144c28902e21d0416642d3838e393a166c9d9051205c416982ef13960c3409d8739140a0b3430c86af0d6e4bc44fe42cd859a26a2177c2d313b20a240b88739208e0cec8e68a0502be1bcc130811705861b3c83642d393b20c5c18c8ca713950a2614482d313960cbc177873b14090bbe386830f02764c5444c850118d2209c6ea85770d5e1adc3e4831b03c227f40af82ef02123c6a169c3470aba1cec5028f35262a22642aa882925f640d42f7930913f90a262a1855d02d227640c591510f1a1b4c25f89fd0512272c389807515b627da144cf311052322c41387c91ee604ec18b830d0fda204438686d11032298497341878a121b0a0b8c1710512061c527815f068e260c195873b17061f3c5b8919b163a1c34187832112922df4084885f05a60e341b489430a723d8a190ca01021e21f41f49071154d0b4e084885f071a250c4ab89b50e2206cc1514289954e0c845008a4f05a605c412582c5065a15541b18b1d051248aa1b1c30f12190a260b8824b14020b14196855505a61474144836911da3a9410681fb0f0646d4736428985a605c41b18325061e2c7416e908706e22e0c142828916fa1adc47e451d82e20d9c50082c502e2092c1698f0c865b0b4c0b88b710c762efc0548d01197a0d8c679432185a605c44c18183065a05fc0828e7085a705c44c186ef06420b4c0c1851d1fe605fc3848a0109be13a401c80450932163455383e1171d0b4e527811714021da45c18aa702e20d1c3e78b7105921b3c03b90910d722d7c1698b7c8ed31cec0b846ef82e20cbc0b88b1d061e2b74527831b1baa05541b38a010ed21bba56ec171130604f40c1909d0e122de43168b708ddf1cec5c146a39e5a0e347f385d389ba2b12151d01f047909268b9921282e32d1412482a3149e05c42e98b1d062e0c2c12f83411d59174e8238170880b04f484981150ffe041468680ad0932163412f8eb085470a8c58e8171027a424c5bc89830c5a2dc42aa81150ffe04140568d0c854741740b8cb4506222d140b88a4f080a2c7419c8a01049e057c160813d13060d643e987f70182478c3f18b7903ce09841518b830da60ad43e2832912e62dc4056855502ca167601d8d4c8547044416083590faa3ff481187fb0fa21ef436785030dde1a8c83885d30b3a0a8a202c15f168a0c2c18a8171149e093c1a2825f1d5905c60af8117168a05c45bc8add19522c3c2028b1d0fa23dcc3c7921295bb05c45bc815f022e2d145b88b0f163a05cc56e8b82961f093c1858b0e9953093c5a2417182be045c5a28319049e02dc0b88f730fa210165a283190809170e12785c2994f411c0af41ed834a329c0f781ed1761329e5e981f5175d325e453842b24ad32361f184930e91311e1878b1e85b3050c09f82d8985b01040a98fb721f930961298aaa934f269c52f82c91551304644c8a10858f0b1c1628a04974332c41048cbc97033d144e444cf9a6e133a5bfcee70dd23c3a5aecb5d16fe3b325aec1ef04123a6a41ccb5d1072081c1048d131a3a12bc654483995aa084c41c48c5918a2e040fe877517423a925c0ce7b1cda1ba473a4b7f83fa39d25b3c0ab13092d769828ca7041635ac78184af1e292cc60ad91be95033c2471b82051d61292609381d3252201fa4decf6d1bba35d41028dac8dd7186c2cb401380261baa05ac013016902ee00980ba8ad3004c2b449b580262e02434c01310d126260098d50930f004c77149858026325a4c0c013199525fe00990c082f3004c0bc49738026365a4b7c01315011936009864c8613004c1844631802618c236ac0130da91ffe00987fe92d3004c8ae49638026430a4a8c01322f5251600990fe8c0f004c303494380264c921c7c013071d24e600989b4926f004c80b4471802611c242dc01310b5052e009814a828f004c0a349318026455a494c0131fa124560098ff8920f004c7f148ff80263fba47ac0131f0523ce0098f5291b7004c7aa48d780263d5a2cbc0130b2d0096009802491a707bc98848c59d9a3b4c75548c38b0240ca460c20f118231c40dd8c469183074c0de8e5a9177215c7af48b3916639140fa8e9a9167083c0fe8e18916322c40ea88fe916338240e48e2e8d0b3b945988e3884230844342820f04263322453c8a71c72337475948a7914e08041078ecc914f39141048e2691233aac4488ecc91273b34759821319e122460e48e54910729240b98b7e90e338fc72482091c5921362bc857b03d600540db481d841e084c66247b1833a087c43d406180261394030814b1eca00923bfc6d30e911dae2718fb68e1302ac05686e58026430c797409d813a4082342ce43041a345a2fdc0470082179e65589bc8b2b37641098cb88b2318a40af458d8b221634231846d16e11646237847b09062d9a2c6cb7908f22da22c3ce7519c2081c744457f828a349a264c5771be505ee7bc8233272a)) (q (ReplayFast.packedGroup 6 0x15494d8dcd0cd22fe2001c003010a0a7414d8dbf1bce0a0438c8de8810b362c6c68d91053215dc1098d85195a1d3c902827f0af610a4035d03500d1000e371834705aa1f0c41d8f8f000636441098cad0f521c646ca4003834e1de400180550ae61724035887503ca0b945bd406b843e08746964027812e0d7c1b48365068e3e5410f821d004e1b8c315806b010a03b46bb8d811a3e35b414e839124f503b61a3820f1bce08946c84085812e0d7c1b48365048e0d1c6c48909035235d2035c36506d218ac04b806b06ca025c1b488c7196e1e9a013c369004e179a035cc7911821832013cf95004e1d0410e821f012e09741b480ad056a01ac076808503261e9a076c3b10f4e10949aa80ed1afe34ac6ff8def1b2237e42cf8cbe81db03b46c08d1f1ada35f493d926b190903b61078ddb1b12377c692866916d501ae7ca821d06d2009c3a0821f012e0974076860300d61e9c212934703251e9e6bd8df3041e3762301c0971f2a066410e8095004e02b43d38369056a03b42aa821f04ba23cc3018685272d1e9e27284e10956220a301c41f0836001c1f190e9110d01ae26d84df00d503b60568555012a08740cc809704ba0da4301937b00d240d43d38685083e2f1420d80ed004a305c90593028f4f1394255930300491a160a187130a7518ae6b98dcf041e371a15ac09704ba0da41b2862b056a22c434293551c510ad61b2836904ba025c31582b51ae6083c7788e5b26aa06fc73442b586ca0da412e80970c560ad446393551af50ad610781d5037639a49aa8e66804f3e5415a80268c5731e44608d730c1b35b40e38c18856b025c12e836906ca231c2f3860326fe472c0209148804f1d0412e8347004e3cf4555402786d20d941af8f950e82179c10e8f81141e4dfc0228027043e025c123860d09f618a46bf8d911a5637fc6f782b50b3e4422306ca970bce18ac9bf939d1b9e010467c89aa844b0a740d4c1a905a905b6705816d03fa083c70b416d9d3207d472140978c1a1d040b68223044a086412e836910ca32947538caf0aee34ac0688043099202bc04b89228c1b10040b68223044a08641af836910ca3dec6528bc717962dec43a8ea7195e15dc6958def05ca4a6c6fc860d0f4e323a432c16d04323e523cecc2f03fa30ea0d8c15d0f3a40820b6c369043205b40d892511c091e7601d88f283630da40d8816d044621920b6d24f0362089412e836906ca371c6ef8ba71aea268c2008433085610c46ec8dd702da376c3ce86f91fbe1844616829482db00dc0ea816c9347097431d41b184ba18ec1b28369151e493c4d18197086602b44989035002e06c445a49a386d20864547924f236227bc112825d156e18ec2158431154e18e43ae89a314c22b740a68077110d2b7656e81f51b0219bc6bd4add9b4a19bc6cf4ab784322a3c927825d06be0d940848aa7179a3c5c5f29246954f2a3c020819704ba2d9c31d4a8f84320da4702815d150f16e47af4a61a47a368465d81f5249e35f240ec81d1781293e68d8f13041a391a502c47100dd22ce4598e10940307bc678481d903a34041068e3293fb007400780ae93ef07f470149ef983607d460c49e590b6420401249d9849e0eca3c6c0590f1906be0b0936b02c5063e0c781ae82db19bc0b648bb850a22ea009c19900250e76234839c930b154c4c24325864a371a361c1970d85172e0cc85ca9397066c35485969353010c21880ae8c2f056430b4995859e2e32259c311096526169648de09307065c4c249579d0207f477849498b0206542c7863d11dd20c609e81851ec51f1e754884910621f1a486c1a5121a07bc0fe8bda921b2f4c0f98bee9217440c92248e1854a0d5a418c83113b522a68f786950339221608a80248b27164c8cf488380d6009243bc0691ef215ec95c41f983f221dc709820f1d0521de0fa81fd1c651fbe188830f15de2bdc50f8aeb0ab226fa3f6c0891dc231ac7748a871ac91f3e3598baf0ecf2ecc1048bb08d671acc100820f17b51ace5f7820517a512ee7bc8ccc86e30dc425d8c9301b2348225dc0d321cd0c86190843f0d6612ec60546198642001c25d86191815109e3b38ec886430c84213478da1ee31140414783820a0404012477f84d60b7a3b4cc3304023152384c7690efe1c24618477f840a082461a476998c230ec1008c7a8ecf083c7124709841e315a377c6ef1ed2081c5e146ef9ed236b41068d708043040408280208dd7345c1048cee8c1b183404681e48d87024403180248d671864470843e8ce7208c3d2881f0b8e167c1dd83cf213e17a2338cbd90a7518664708bf68b97172c375459d86222ba22b3caf715e6226450f451d9bb232e41068d7a8a1315341d883f5090e2adc2808eed0105140602c8eea84db2e243b38f73026609b227cc03b10b512ee06980cd17f90c860688320884f1acc06d8c98871b22141c681d71c3d10162138876847f08fc120438d83ba22121b8cdb31972032c6944363920e27fa198cd1f183203446bd423f855208fa197c88301350cb63b985b70c790cae3bf916c820f13f45474065820e129448a817900ca25fa191c23922210c8647086b3019233ba177c1eb029225ca166c5b91f510ad634192350acd0a2676586710cee19ca0b6c59f076e17140b6414d851226541a282cd13b20a244ca813d05de0c840c2817102ce) (ReplayFast.packedGroup 6 0x4e543d146e983f21d3c04b41ff843a088c45981ff039627da348c21b043a3a4233dc21d033918ae0c5862a8c1b11e4072876d105a1312301c08909fe001a2fdc7bf21e917267328a7c8aef15dc56341ff9c1e39140e58c3a812f172404b81ff042639fa04bccdb03fa025a2e4ce831a0207ec77345a7907e1f840548c8e8b473c3c1e78f028b23285c55f45738ae633da169cc5705a63a921ccceaf18ae3acc1e78e4e841b0e646ce8207041a2eba2b9cb85198d14f650680b71509149e5028fac899b0164012440b8a661c0c479435b821e12ca15bc36d006a1fa494087de810b3dec042429b8a66149c0b141c9894a069448686530ae502162c8827f05160a1427084d905360f94928853d09b21644142828b04fe0a6c271870506b61724042821303fe2fa45f88be317da069420586e904322a5c0e48bb6810b1644142828b04fe14f414d84cd17de02142d3821903490a6e2d9875a810b16441428be704fe2f845dc829b09c6139415b828b09b21c142d18bf3010a298a2e4c591051613345cb8b930e322e5229ec4cd0b222a1c29e8b93172a08245c8453d8b9214f45e945c9840e084c5ed45a783fa07ec5ca4591844e1336021835b09c2136494d8ca307c90d6e29985270b4e059494d84cd0856010c2d38491092614cc29884a50956138c272852709b21644486809502c21d3c2bd85bd00d20c240c5913d060609e413587050bf617245ce8bd317c62fb41ad81db154917ee27184d90e0a2f6c5f385a317e6076c61245c984122f7a2d3c52f0a4e2a1c21e929b09b2133424982850a5e149c543843d02aa02ac13f828b0b4e164402384910956138427184e507ca1c144c482991dee41322d3c4cd092624342c8c00304bd161e0d285738ae62e4c0f78b908ae707ec0f88bd2899b138426c83e1252a0f7a25ec9ab15520294509439987323672232c58703f607c475943eb8e7e18ea1cfcce1140234221cccb9104022e2a1c8c8fd24ae1ba41b3836986d22ed410682071c3d0da66738cfb040233121b2ceb1041a3892192ce871cfa3ac217ac1a503de2f5a16ec1df0999085639f8214856b18f42a98772842b000c8f78faf05ea18ec215816f086243543089063056a15c40f68c2d05ba3c5c95e9225097a3cdc26d84dd24b2085439a82ab06c20d740b88f6f24e50b767d782f5000647bc86a861103da0ad4616863b0b6a0d7c16e8151015a0dac193889a855719ec33782aa85eb000c17a8faf23de1cfc15a81ed064a0dac14a872918590c9600182f5254647ba155c2ab064a3ada1afc2b513d50c960fa8e2a85eb0d9c179c003244d0b5617a82f31f6d0ad6219863a852302b4055802483cb1a5488741d397562e7c1078ba68377213c871858c834f19d43378a4e812f3b9c0ff8cfa80070d7c1b4825d000611743a081d3043e087414881a7012e3dec21c80230e9e15542bd843500d214dc9559034834f11742c68f47109d025e12e81a70376057c04b836503a60a441b485e7012a0664056885b16dd06ee1b28369052218ac04b825d00061d040d381e503760d7c1238909041e35dc14e8d6c8523074c12e80030e82069c0f2809706d20d9430a8fdf05a9074e12e80030e82069c0f2809706be0da41b2857703760b5415a8e0503a6205c2d3824483a731e44f78b9b03a618320f2c1711cd606a20d3c6290e82000c04b825d06d20d940f2846f090612040d38a8907d62a6a0d3c36506d2097404b80030e82079422e835f0376418c46181a705220e642d38fdf0df2185412282b51c0a205c21880910eba0a541d48782856b0da415a41a7812e0da41b281a705ab0ad44634291918e3dec92883e283cb06a431d81bb9b9e364414881e503764a546bf41a98d2205c423d8a9280070da400181a9056b16e415941a98352000c04b825d06d20d9446382d5056a16dc2cc821f043a0c948c5863b068f1554810922b02822a82192cdf51a5235ec6c68cbf1bd50b56001825d1f1a0da4001825d056906a6001825d06d216b40d482b3056b38148c5804e856703b40d141a98006097466141a784ba418c7f5404f9b3e37640fa8d7a804f34f41224003804e000c04b835f06d20d94027418f8e060202042cbe703922ee2027cf7b032a09740d480430e9e1ea494d857b0b320a442bb821f26fe02540348555056640d413f8783009e02146c38dc91b9637346e98dbb1ba2171c1b6829f0d4218240c740859ef602146ed8d8f1bda37ec6e18dfd034e0db430485c90d42063a042c1c91b1202146c9866902bd06a67bd815d23da17ec13f81a3056216cc11281a9177a0b142c84225844a373a14cc1eb0af6162c00d42918352373a112cdc7042632ca0f2cdcf1b22071c61541a99b2207246fc40ed808e010c0ae4003804e0da4001828b0f520572001c36506d2009c001809704ba0d7c12380ed0bf609fc0d182b10b6606a448481a708ca1c646e941a7834e02120d4ca6302be18a48ac41a7853a2342076cf7b052203b46e78de71bba37bc6c88e011aae0a742578f7b061e25dc52e82b314d903b67bd86290c5e2a540768aa31ed625e46fb8213061e2fd45388429206901ae2bd855500d503b62a8839e80071b8c013809706be0da41b28247068e000c5e383251b12242410f821d05aa377c69292870f85000e371800311d2373c6c3821f043a084c6e88d231966))) (q (q (ReplayFast.packedGroup 6 0x1554001874d04e6213c16c8326909f0d9c95142c58f3a207430a83eb0aaa000c106841d1f8609ac42780030f3a20741f5902106ce0da42aa921f0e820e4444080290e762aa450182c515cd22063ce83eb0e821cec25e8997058a2872438c74d05fa3eda193c36b05e20c9c923484f95a23f7a40ec5390a6614b417d8fc28f531ea495942d984f640d40b080690b160b623f7cf2f1f023a3c27589d28f3b33643ce47ed8e264e523d4c871041e081475c479d800623bc43d879d05e24ada3cec00311de21ec04a87cf1ef201a49ca858b248e0c9c666836a8ae3167c2b8477989fa2a623b3ce8b16651a66294855512451a5682f8fcc8d23335c6898673180d1a360a1855512dd18ae2aa932d08790b5e4c989f11132264207fceaf005e357c982812701fe454c16b4349869e0d2475f8ceb1d763af46b0924318b1181e6b38c731dfa3bec77c92431a0517de04b821f0a2a1d22009c1490672225c00983048be744ec4278332871b0b741c645e784962a8a2d4c2470b5223bc43d85eb236606240c1825302e2092c2f38029142117ae04a8f79272a33322f3c24b0bce46cc5558189030630440b845e7848e21ec477939d0e12036c19985e726fe01142b690728bcf091c43d88ef273a1c2412785e70b520f3c2f5824f049646cc55581891e7917ae04a85f30bee2604666861f0c0e3de22f3d03900f205322d3c5a7040a082471e44bb82a20c0c25d45c192c625a22d4c6b30ecd169e78982011c8d15de96a9398874313741d045718776171c2d385ea83ef026404881f68acf16d448390d51f860cec7ac453d8b6a1d342b88362892b016402e823b207e090a15dc85b0575109e04b825e879f06540cc88ee86672a0421382090402390a198c36519dd0a0e7678b3d09022c9212ec0ab204108962aa904280c301840758ff280c31c4c19e8ff300c23e020f2d28b0101025e34a809682b7153c84340978e7a025c10c821b02da09740ad81e50316089419882b104fe0a0a198c28505070acc5e7815c844b09ac440903d050a40d20adc25d0c5615ec141818b02b6226c39b87c70449056e04b821b02da3dec034869d02b50a0e0b6862b0b6615ec04b8219043a087c7bd825d11621cdc4b687c700d207ac76e83ce83f3062c39b82df0f8e371a0f2c11f0d21025e346809683af0b6c47140978e7a079404b8e0d02da025c3d4804303ca1cdc0b68f7b12ee1a6434e819504ba2f1c0c5828307c6075c08a824483af05b47bd825d11621f1c3f6409783ca097439b81d704ba040408280971b31079634c869d02da3dec0f283e3092a07e40b68f7b0d321a741f1803d04ba0654141c18b1dba491409e81ff868a25ca0fcc16d1ef61a6434e83e30e6e05b47bd825d03f2008c0ff9199050a1f1c47441f9987e15da0f2c25d02da1a7439b81f5032a0794080810503f21fbc04bc16d032a0974122809702aa239a0fcc0b516ed079612e873703ca07e419981150e7a023c29c816d032a010c122825d0e7a023c295856702c1091609e87fe83f31cdc34e825d0e7a07e486687c705be1de44ab41f983ea05b40f280430e6e097434e8f7b032a07e40ff89fd12362ddc3f741ff8aaa4d8c21a41f983ea1cf412e87370acd07d619d8be483cb097439b81d783ae025e3e382df012d075e9af919883a705643b98fb707fd05b639e85e704ba0a0c0b6804503a6075c0c581f9214e079423e8d2683cb074c08a81f883af07940e9c5e702da011412e873d0506066410d821d012a4dfc4b985550316074a0b6c28303ea01b434c86950d3a1cf42f3825d0cce05b40eb81990436087410c809526fe43444b9818b0661075e0b6825d0d3a179c39e86950506443c0c581f9214e44ac011919882db07d4036869d0d320f8c2f3873d0d2a002c05680410a7a091410e822302da22cc1de85c103ae07fc2d445c1951211e454141f98d2a0974458873703f1091639e825d0316179c3468283214e18ac2bc8345036e2304122453d8d2a0a0c0b08529221e087410c868d0d3a1a5434c81f500da199c22b8331068a3e02198c3e30f4e0cc42e0853d1a49170640e820f11bd0a0e2f385390d2a05440a1910f00d215ec8cc862a83eb09742f3873d0d2a1a340fa90a1187e00e404480170032016c2aa85c103a6062c1a2896883a71a5488781d30505170639b86950d3a097429b8539086a023c1c3862a8507086c34c86950d1a179c0b093990e260c0c3d18fb5050617020fac1f5043608743ce88c1812a05440c5914712da4e5240ec20f1a5636445b58df88f3b3064610820f185507d670e879d041e07d462945e78e7a179c12e813d0d2a22a410e90a711621cdc3e3881c9163097444dc73705bd221e32c80c508b1125601e8089010212542858e8c910703240688d0690eb139c0c741af8c5e176a0adc15b206a1554902902482b7050c13f815b25560bfc01181ae90cb4d7c7cc45e784ba1a540c585e683f31f1c0fc483f82b24bba3e1c19903d20d8a2b3c311061e159a3d1c33b02861c5c1b1453d8b5231d429e4779862217ea374c4251929164e0cd85928c571cdc12e87c705be1a5434c86e9043a0864315881d1ef64a4c1e7c7a30ef2395c77292dd18d60f3c77047a39a0234fc0648c708ef3084c5ff8cd319fe182c67e462b8dd2087410d821f04ba1ba43a780950e7a18ac748896d09d6) (ReplayFast.packedGroup 6 0x10042d14145830e3ad40de81450ace31ea0a2c031037a3ad46528e63038a05120dec1bd1a8e3ad40658d0a837b00c40de8c7b0386071c75a846110fd071e01881bd18f6070c1118e63038e3b9c0188e1b084d070e2f3804303ba070c7878e6300c64a3408a86c2837b310c0184145a5363c3a018ce3b006216840a281bd18f601640ea867b10f507565f78c9f1e1e06fc0ea83cb1cc506f60e781bd0be505165f780310b4217fc477887b03ee377417b8c7b079e133401c8155273a05440ac85eb107e0bf40a29269090a1e3217bc63d1cc600c42ff887b1d6a168471d802d05ee479232ecccd05fa17aa31ec0310bfe18d611788ee85ef1e7c3ca82f70c631094303c045225517fe00186bb0b43061c01885a118f6205c43d45f39d6a088c73145a18b42179e0c38eb48b43036c78440319a8e061c75a8031019e31ea17bcb991e05020e0938d6b02aa3772018c187006219042f3808300ba00e4477809517de02bc214841b04860bdc0a881528107179c2d080310072061c477808309264e721e5c3cb1dcd179e0c3889f1d6916860c38eb50b523772018cd470be621ec01880030d3500c60ce887b1c763c3c01881bf0bcd00c60ce887b043238ec78785a11a1600c48848e628be7351c68580cd1e11179e10c8e62895f12bc15b45898b5e272a2b3c1dd039e3c3c94d8e3a88c3070c230453d807a4a242bc81a288c308bc73144438e6e413202ac5c700aa0a7c3da81aa84bb097492441b5851606d48f7861521aa08341ba87370c2a16d431e8555218a1a9c2b3425d866208041038cc8836b06d4145825d0c7643540f684210c222cc213dc4a903da066430a8596836b0a2c12e81ed088606d413d44438c22184c598427b85161a4c12e816f03da1a3c2da863d0862108439e8b310d4e165c00c90a111b906d60208589194209ec37a8155036909ee2c285b5218909760cc86150a7906d62c2825d036a09ea21fcccd11ed10562c6825f02dd0d9e50c841514790d3672c8d38853316bc4c089cb060505b604b8737069a05b41b3833b05320a543bf91cc86cf23bc0b680950fda1f3c1e785eb1ef219745988293235a005c007893113f90d361a6800310f50d361a492a305ad0d261b382d685a717ac4de42b9999a26f214cc155137905b60b6887a80fb01f40c3c003084d01f60c38f7b10fe20e47bc807d0bf21df407fc09b1c0e02a484f85e719e501f62d981a3001a21fc14c81eb0b0617fc3a187450dae0a5c81f8f791ef620e44768187252a1b8c34b8ad108860c8411782b909d2114c07f8461164e275453d807d087d03fe1a48607069a0b4c07f8c568ba70c441aa45cb8d223462230cb3f1672118404d44cd80720244266458f97fa33b4678867319a115462c0858f0c6a0f3a267c4dd22d511962da8f8c85f31ab42cb42d9833225220a9d39d0aaa054c0b0814305ae0b6410d80690af61d3494989bc85b300e404a939d0aaa05840a181991262109c24a415385ae109c23282f902a64e7416c8555012a0bdc19d8f7885f34e74210874d05f2493c5988b9f174608045d34465812a06643c1805900ba02549ce849508ca090a16cc2d9174512f604a87ed25dd1196232827f25a911962aa82d7137a108434391b317461a12107c20f1c3d0f4e1038c06877f08241098bfc875f077c94d8ecc873f39cc0fe8eb0872708240fe8d58872323bc43f874f253616f4193438d83de314a1bdc0911a790d766ae81ef1ac50d1e1a386791ea10d1e78386771d610c9e462832707a6234c5bf43278eea08240f78e9c85e739cc0fd8cee85bb11941cf406b8e9e01ac90242d9975608245d342d785e60b5c00182d904e226f43a692b523990b6617982d700060b641ae874f04f20a142bd937900d10b6604a836b253e44f216bc00323f6000c162834707d50b161628ddd1b6e081c65e42c5858a084c5d042c59b5a082c65a425d91e609743c1427b8d1e1a1c1d7863081e303c4927827081e309c47bd827104fe0fac2aa815d210e4d7c292816506c21a4c07882cd179a3d0413b4271800609ec13891ef10f6185440e83eb0b6a43544e5874511aa15441c9427184f60854162815104e20fac2da84210c2a1d3431b89cb05fa1d1442e88d484e30b140ac818306ce0d840a88215012a09ec00187cf0bd60bf416b80ad20a225941388333128a0b64934805d04860b740c4873f198249cc237817085bb1e841df42d985ae000c16282150f9e17ac0ac809505fa09ec0aa827102a225947da836703361c2416c82dd0e763d9c1c688a685bb1c2419980ad02aa060c0c480db26160ee416e8c170eba45241f142dd982a00a454442d98d52066c96386c50ba50b5e00187cf058a05640a882150bd60bf47da853b03d205540c1818906c209ec354939d0e120b7419385af1396172c2e68243089a0ccc1c887ab05b201dc1bd82d687233d9c13d432784f60b140c480030f9e05640a882150bd60bf47da939d05ba1c240f483ff0a760d840c18367114e0e3416c83e31922113483c84dd26b90b7600186f90e8a1bec83985f285b3133c507889918290b16001827b042a26f4354800307d616d4219881d256a058437e90c484f708543ce83eb0aaa1d040018615103a0b14298853505fa4e54438860f0e761cfc13d9021243e04dc7ef8369192e0e4476e82dd09790b16162879d07d6)) (q (ReplayFast.packedGroup 6 0x75452f87c705be29540fb815f04b6085452981430e26097c5e8931908f611bc52c88e514b5085600181d514be266452a81f702be096c3e382df14c60c3441b8dc7030a281a0fbc1d50e7a297a0eac00314aa0754503915114c61cdc0fb421389fa043c2ab41f78006057c52a81d5140e157418882510c520d540188313233a18ec0fa832b0052087c6d641d5800629540fb81d514a60ce425f8a5d0aba1cdc195815f0c82096c241867e83fb000c16f41f780062954424800314c64c5441987db114229520eac00314aa0754531931510661f6c3e385c283ab12fc52e84f10e6e17640af41c383860a520e3d1f1248a047474841c39ef64c12093c1271b5a05546af41bb9abe4c1407482811d3d06d6477887f18ae01440588ce502aa357c9828da7050e3a920c9c28704620a1413c8eb91cde3a7c6af80e9095d0626087902281e303c42de818900061d2443f8fa30e220b3428a81a3068a062c076418981e23dec14591b50aaa0594059862a81e347bc232887a801b14ac29c81628007003413882d70692000c07841838c66431414740f1851a0a3c0aa81b510f5003639d800c80fb338c0e38b5d03be07e2006c2d703121cfc7bd800d030603c40c991b50006070c81e891f0e2610f444b807d032a19943e19359034202d20c9c00d03860bfa0c1c3490e9e16f42be929b0086493c006873f05ae3dec0c1815512ee1e440dd81d5000607f40fb8327134e4dfc44c8193131507f65528c250c522b520fbc2530c523aaa0eaca1102e2226455541bb8e9e15f47bd85bd12ee003416b81550f2205640a1818306924a6c021924f0e7e000c0e1871317ca4dfc0ea81f702e200a40dd41f7849a3bbc5e892ee83ab003439f80030e9e15f47bd85bd12ee0b5c0aa8791069215e494d924f0496075431482c702bd075644883af251231820ddc15f029a29448d58a4a8327269c01482c9140d03fe20c8f7910fd03c639f80ff0e56000c078887f046e003400180f110fe0bec0e1827f02ca1554294935d093206ea07fc00d000603c443f82fd05f6070c140827904fe065439a84dd03d20d8c2df84c101fd01f624c807c81ff20e40b2855501fd02763a6809d1541030e43d88ef0f9e0b4a034cfa3236a184430985870a75003600680690b720fac2aa924f150e3dec292834901e21a4c0ea875a80d30854001800d07d62a8430781b5069203c4147400d8006003439f82d702b201a42f58095207e12ac25287cf010a010c902887711d6126c061819280d3003416b815500d202960fb80311ab607cc6af406986920b5c0c1873f00d207f401886290c5e029439d839114a102960a68899014a1cec5ba41fd83860d240e3800d03fa049c187834906d61cec5c041fd91de07e4652823d04760244332926883f307e41c68c6083f307f41048c4883ef0e4c1ae400d8692003200dc3bf18c1003639d800310f6070c16b887f03ee3dec0c183cf001a01a439f81f9003619046cd8665088a2a742248a1080370a8c2bd85830b16187400d41f990fe3de4118822f03f206ea0fbc03d010206b676e8494801b000c0068015001621fc43d929d03d501f62c680d2801b199c0348003079e21fc43d8f791ef6070c0fb92930346003402381eb207e4e542c1858b00fa0a2400d90730aaa012a00dc9b50e6a006c26e81ac80fb4dec37c807c83ef21ec7bd887f1ef2199c2bd85b3034207ac0408099037611740fc823103ee00c4410867703b907e634c8e3083ef090c222864103ee081c10485ca83ef224c2c7821318c230f472a85711d8906ee069843b0375034e06981f71e32341a0fbc2130dd5034e0188ec9040e345a034c0690e7e05c439d8c4703ed01a6034800306920e42034c73f02e201a406981f78c5200c2069c349000643e4476406983860b5c7bc80690c36187406941c7838e07f40f78eaa83bb3424105889283ab3e8c30882cd03861cec39a83a11e2d071e73682091d05070e1b082d6837b0fe49d44147a3de10ac47740a18282028208cc119032e1b0c0a3416d92f622d2094c81d10e1020e04b887b11de025432b873d0fda1cfc815808302520d140fc41298cae02543f6902b0e7e1cf439a84eb1d2207e2041c657012e23bc43d80950fda1cdc3e7816d0e7a08cc35287350dba04a434f86e90cae02543f682330e6a1374352902b045e1cfc39b8097035a15ec151814312ca113404181f8835b1b1c86292c6825316bc95886c702123e1a092c0950fda034e6a7873481071c4c7f48d4f024900c606981871d6a00c4789868b010646ca069c0311e26061c75a8f0901a6351c06d8c7b00b206b4065c23711dd020e0c38eb5079e00c47898253019608dc477887f012237740c1815102aa020c784834906c2036c7738efb18f6329426692691cc6196414e90bd02bd020e0188f13089e02440c192690d160d2463d814d01063b9a065c1871d6a094c0188f1317de351c06780d3019631ec6ee8f091a1600e40c4815102aa20fc6b587070d160d240a681711dce04a43254145827e0092018c14518f6061c75a80cf1a8e035468580310386398c7bd929b037a246a0e1c14518f6061c75a80d51a16033c6a380910062010c0d18579130642ea000c59f000105160c38031252a3c3c01e8eb5028a068c2cc92451a8e070c73183d10f4a207c04483b124fd070e6528030837b) (q (ReplayFast.packedGroup 6 0xc44111808b00e60b3c19b8257208e244c07c8afc866f20bc039425780e6454405d87d30faa322c7fe868101ea3fec357932884470cdc12b81850445095e4c7808b00e60b3c12b882f0faa1fec7fe894b14190cde039808b02b61b8c333900f131e0b3c08980bb04ae0cdc510870d0c7e28f43028bfa84af01cc18690471441044e001855d0e91022e0458113044602ec2a1807323a220a4645825714420c343b742578116044c0398223066e0e32089c739203a290a045c07301161ce44f390471606094478e408b8dbe0a5c03980bb075e044c12b865b0c8201cc56d808b064d095e4e08073017627cc4138f73026612fc57e848308061c1c1f541138da20c5c09d830d0e1a206412b8ad91fc23dcc3e4811310210ebe00186670e91041e18b8106844742a405880730cce0f2c05d9093064e1f6424d813d1086096c11183af07a1088e1ac8eb1057a088c4bd4403a056446c3208403064d0fce08b831909650fbe1888dac87d70c4431143d1938202ec84990a7064e02c42b9846d01c6493485f43cb817611b48498326875f0c3403943a393ce01cc1658a8c860707cc0184073860604f4060800300e60e8c05d87af0936180a1d1c303027a03041d180730a8602ea1d1c003060613fc53a807301761efc39b8b2d139e42b432f882b10662aec7fe87712152472405880f501be0e468cc80a326bd0c0e00180730316000c03980bb07220e8c18186e713d220a45918737165a4bec99d8b268607000c03980bb07220e8c2a18713028628bc2aa8029204226dc0b083270f7e1c4c57c80750626138c3b5830312ca09fc3d343a380060e4403980bb16561ebc4f4882d10aa1c8c3a4864115c50e460018a2f15d601cc05d83910e6e2cb44289315104e3dcc8a28abb233214ac29c81611ec603d45728b268723000c03980bb15d62cac3d78466866320144144073800601cc5918331145e273c39c8009165901ce00189cf066228bc03983f5090e43b40588665135e139c56d8aeb0e722cb44a08a7484c3151c376407380060c9c39e8b2b066228bc4e78739165a131c32286430c8218a405b8283080224cc49a8391075e2bac3d189ff0cb60cec2cc8b1b0d922aec8e68b2705923ccc87582610e42218403983a307e644fa1d7c30f0f96470c38e439390be4d7c4a1439180061abc35b92f1164d0cc639c833086d70c3c01843318006061431f8b27165a01bc07a89cf201e2aec16491f885430c44279426f8542070c13742a180061b8c0e180bb02b64134273934d02ce28e20e1d1510177000c59482a1147e0cc4567831913c6070c5b080bb054a2692198c0bb208e2bfa150c00301762bfc0b481c316c22ca4137c14303af03040ad41c380062ca405d8aff02861c4c369833b03ea1cdc4ff8237239a17dc0b8831104a218a45e98d39006218ec8da8129080a0cc40668ce8831b155482883268177000c05d8a3f16520c3418b89e303161eb46ea82c106822b3a05dc00316521c3409e816912be063408a90a913c6070c5b082a1059e02ec082836a8387000c594818d2152257c1a1811f022a0c3409e84bf05b6075c5ad873704de05c412d87ff0ad2088c08286c103850636567800313c6044459482c1191206343ea8b611ffa12fc5ad91e715222a221c6c15b14860e3439c8a3e871b0c9c1c88a4102b6290c1c68a19097e411c51e8a2109e211aa1c8c0030aba263c0c58097141a022445e886c871b056c52183270e7228fc2a1846d131e197c506415b82b60a8451f8c39131d0dae112831f16990a860ad82a106d60e44371830d027a42a41c6852b0f1a0e841a1847d0726278c04b8a891812095462b43a180061d221c9c003061a1c3463486b70d5e04f408a839313c204244bb8d0d003e01142e04393a62a20cc3ed82cf0b850e4619390a901621b8c1c6871315fe270423682cf0fb222821c6c003208a44421b5cacf187226c21b0c8a513e50a861ae89e3031a2bfc00187e3067a257c4ae813d0dc609cc38b8661209a03e42cb84dd27562d6a0c6c00313c60444281896112ba1b3c161830d25fe0c547e28995129e2d6c3e887d50d5e1ad435880f50aa61ef43fd8ffd1a1a145c15086f109423f9403985c701d200c407e862503190d7616188a52629056e0ad835d00c228f445f80f880c301bc07a8fad008206142a7900f06c22b3447d92f700c2204c78f8aae86c301bc07a8fad0082061416791ff0a9e47e44ac8a0500c20c4c57e830d129d0d768ff89e1131e1adc037818501ea4bdc2f7900f10c63fdc4d8415b86ba050c389885d0212050c2a5815b257a058420f8d6e86bb20c4510883102123fec357830d0e7a29041f78a0c869318bc018432780062c941938b5513be0d245ac82cf06ba28ec037818501ea403c56591f902122d4a1aec003164a0d245ac832716aa277c2a7895527362bec0a1873d16ae0c4407c862916a60d56018850510190d26193873916a90c9e0018b2513be27cc41987db0b3a2a1217bc13d2222114485442d7821e11b47e4917e85a736e456b8d52858f3ac462b83b91d5d0ad66328c56854700e401e887a81f30c4407c429d82864d2a147c6e10b6a0ad49bb428d8aaa0592140c00314f2282c206899c84e304f44b9425f8286235a11dc0030ece11e45b241f79ffa1f542ce41d583aa297c39c81f6842b0eac33141f78006) (ReplayFast.packedGroup 6 0xace0a0814303d615ec15945fb8cda19a475945f798fa3c141dd8f108be7310472e83bb1cc1179e1f18e790021178e1dd801089a7308c5d684d28bc321ec7c591ee8bb30c34328435386220d4a2eac0f502c9172e082803902b9172635788688b87117c8f1833d027a089430787c505dd16f609e871323c6217430f852909ba4eac48345b59f7e42fa2d1c3a50021056e314815a86a71edc2f083528a17142c008406580de06147d6854f094a1414394872d0126019220ac50b07bd101e04b84068007000c20a44438006110a2d0c0030bed167e00186028507000c1414599800617ea2c9c0030b91164600185908b1f000c8db458b80061f1a2c0c0030efd15f60018c8c8657000c1954573800646ca2b8c003179115a60018d2e8acf000c59a45578006413a2a5c0031ee914b60018786811f000c047400980060022294c0032099145e001894c89ff000c49e44f3800629f2263c00311b1130600189468317000c0c544b3800629da257c003165d12560018a30890b000c59b446b80062af2233c003166511860018b3888a3000c59e444f800629e2226c00315dd11260018a32888b000c55f442780062cea211c00315e1107600189d48833000c560440d80062cfa201c00316850fae0018a7e87a3000c50543cb800629ea1d1c00313a10e3600189da86fb000c4eb4367800626721adc00315ed0d660018a6486ab000c556435180062bb21a4c003137d0cde0018af2864f000c4874315800628d216fc003146d0b0e0018a1e84df000c5a4426780062d1a0e1c003168106ce0018af48307000c561401d803a14b42998539012e060c2188f7b23de050c7e14183812e3dec00e81430185007600181c31ef60074211842710f500760e18f7b003a025c43d820d0839007604b81c31ef639042db801d0e262eea00ec73723de079c00e83751c8214c429587730d0e23fc3878729203e06cc35580030c1e0b7c0c141c39ef6070c218809711de095e04a87ec8387000c21881c303ae109c3e741d7894a02147c441c3883e10bc29d4123824612620adc3110061041e4948a4c81830f8c00840bb8b0206542c9408b8006287c167898c810705241be4073a44a0042030c3f522d20042014c6931cf100460458083027a0044030802900e61cdc060815b1605022e039801101061cf405d813d0116457c4f988330ee2041c39b80c115a60c9c854846d01620c045464107810601cc09e806103ad022e041813d0022018403987370182056c4f3408380c2263c0148a21002201cc186873d017613f4251873714861adc51e855300c2263c0398011071a1cf405d8029144213f418684a30d5e194431081091efa136c9a6933901050046045801100e60184520813d03ae2d8a045c01100e60184520813d00522c0439c808b062a057c0a680c10796126c5c78a8a811701cc39c80bb002200a4580814d09fa3e141658a8a80c300a4008807300c22c0404580bb0da20954545408b80c20044039802916021ce45b1939b0299018603980610e7a26cc05d406180522704087873d017613f4014807313e620ac7fe8a9114cd00a603080290e6e1c4c0398311028609bc05d824f02ce2d442aa89b7064e22bc41987db07460d62014c07300c202ec008808b1482070c0149327020d070e0088b4f00e6063631d816986220d22083c011011629040838b630da601cc0a1871300c202ec0b38543169e01d40c6408b802201cc03080bb20ba093c0af808b0299041e0b48073020e056a0b4c0110286041c0608a40820f01cc0e180618006004439e87130e723b440a1854f029a2d8c5208061064e00245a7905109c62b6a030c0730e7a00440a68ed114821ce45b182cf049e02dc030903114ad018639e801100e63b445208319194d004603080110e7202ec369807304a205a40838257058227047f484bf0c82120c33f89e084af018439c80bb00e6150c1888c82802301cc39c80bb04a2041c008898f01170b044f9831120c901860088061148601cc00881691442050c389808b0cce0e34314831106ce00c43cd863a80c3000c3338061030a1d22030c00302d2199c7478b0313821d2409e866700e6153c030862906220d520b4c16904ae02ec7d6806f030a0104473816904ae02ec0c2873900e622544b3863f00c1095e0398107062a099a0b4c073020e0c540b48267017505a6039801104b6041c18a8739131e290c28186d90ff21f4c3578c8b25e21dec51e4107811605a45578107017626c43ac8f2882d3000c08380bb0116004450c833d13623ca441688550906199c1a8832a820f022c0088a1911f60dca008c16900e6096c0088107022e0c6412b80bb0e72279c44582c313ba1f4498e8f730ea62704909878f064d095e03981070632174a083c011011626c2008c00300e6096c0458667002202ec2418f29020e20b442a85e3155e0cec447832a802301cc12d808b0e72095c0088b0315a604ec16087c0802301cc12d808b106e00445574257821e01cc259807304b6095c28182cf0aba05cc22f810f0116199c189831917ca2b2447c83110c5203e48358031159a03d423286a284af1ce4039808b15a6088e18c835a811701cc045822304ae17549cd899e84af01cc045822300ae454405d8257064e0cdc823846f0ada2e3c5334337a08e270212bc6df04ae2b6c4e0425780e6))))) (q (q (q (ReplayFast.packedGroup 6 0x357c05a84b907021ea49748a490f261e6448c883b0f661d9413e807f1d3e03dc06182e104d215d40d540b5806238842d2802d2031029e01f802b11de02543e7841b016900ae01f8c0d014e03540aa8031024e1c2447780db046e357c7108eb7045e00ac2d281b91c9e3ef49414127807e4a6c7bd85e681ab308406d8dac814f029c1d8803f181a00c47588c770666092c0f98e87046e3c2c1178e5f23ca1e9440f8c8525363c1a053c03f181a00c4008812703e603545f58c7706663764743891b02aa08dc2008d691e1608bc1198e5f23ca1e7c3f08f7b00463bfc25d842d014d0356018812703e6092c06a803f181a036c2348b870e12040c6258c21046e31f411782330c1231046398649108e1d44110829f18ce4a6c32e841f0bcd049e06a8c0d007e0b1c62b860700f200740a640d584a6120475840b58fda0ae2048c1271d49018e3898143080900fe05a8063007e1a4c0488d4d01aa47bc2dc91fb06ea0b341d0906311fe15a428a40d58c2a026411b81eb04660caa048c45d0ada4c6c06a8cb480c7353443f8233007e0b142b68d4d10fe08dc04c87ed0a2a08bc1d08091006202d401f869700c6072c0ee40b5807e315c60080b5040607c40188c3518961a4c8da405b80b615ca0a9c0951f4217ac159410380621c240f992051895016e12585e702062e1c02d869300621c240f98043189602541178ce502a21fb441f41038496179c067805b0d2600c410281f302a6040c48d86348207124c11781030021054e6a08d45069a34c41dd920501db124c00840718bf63adc33b8f1080b7018c02d86930d3a01c44de80ed0836030c3e781238e263332076c05b0d3a01c40318693137a23bc01888a70e12030c3e786e903d2073c64880110c4a0eec1028eae80e31cf4031805b00e203b42128493002230846ed83bb1bad01c6031805b0d3a03b42128493002201c407dcc570c363aca038c05b0d16018c0768425092600442fb85f3083610a4349866701f601c45c38c4b0cba05442bb407180621824038864682073a241dd8e8481f7016c349830281db018c021805b0d2600c4345869d0cce481407683b1019603ec72781f31c9503ee07d8eb31d6e166c5b640fb83e6033c8958d3481db00447cb84970be617dc22086091156032e62b81f31895018e02d86930d3a00c40658011016a1a74349803103ba0eec07680d500c63412076c0631d5d032e01881dd0b36199c1d880910b8e17a441e883b104602d662b820b180102466208e4f01aa3352031cf7b10f5016e04b85e7181a00fc022809100b626a40ca85bf0d3e018c7cb914d0a0e0f9c36d84e9075204fc08180f312a21aa43274063803a179a02dc097181a00fc00180cb0d3d00fe01f8ccf1ced00fe62b8c7701b23002019c15d007e00ec922815d00b600fc01d803306ea3d84044837107b60f6403182c50d2612641d090210da6102a031cf4b224a0e8436987050d820a2c2f0403f807e016e0ae82850ddd00fe01f8b4b046647ea01fc15d007e21fc54391ee807f05740828b4b06ea026401086e5007e09fc377403f9fba002c14d8b4b00c6005c00a803306ea0ac448880b50b161b4c69e850f0b321cdc24d859e8067449c0a1814102ba2eec0768a870346219c43f4029830e15cc5e94019800600640c3857325361acc71040198032061c2b98dac803305540018031030e15cc94d83cf1c42357c47780c30b4a00cc04a82e1003215e42d785b1130a1ea498593051c0e18bc2ed80ad085a1f7c3f287e70f661ddc3cc80fb01fa067c74f80e700ee0bc40128c5700b6017c02e805901120f74276872b048500660c380032536030c1e7801900521c0414a40298cc217f200cc7a10f45000e0a980030d1e16b40a8818700322f4c1af401980061a3c2b940038006054c0a88187003200a4091803f035202ac2b98bd31cde1fb47db41a9830e493c9ce8e871cde3a2470a81d1035100fe215849d07b24e740d281e4805300640a9815902aa05440c3806f0ad615b401f8029181a133c7d381d306f500fe85080890752074c20a893f08623dfa00cc03f0e7a006201fc693030e18143158c0c8033054c00c803f0111006600c90a083a71384252865307bd00fe0e980390d26054440b90a11dba062c1d4805b12e60f7c218803f0e5a0f1a0e9c0390d0e1a4c0a884d9102e428476e808903163d1c00c81d312e5000e0a98151024600e400184d90ad6205c8508edd0112062c00c850f07b225cc1d086871e8e074e39481d28007048c0448123030e493c0f0815300061a4c2b681ed03cb00e40c786d30741000e0a9815902a2079400183a5127e0f7c21883fe8007061c927812300720784001843107be07b443a400383ca048c0a9815902a2000c85083a9082a24fc1ffc03f1efd000e92781e10005079634381230072061c0f081e48247054c0148187024600a41ff8c0d0bce18ae0488431008a02ba1ffc15902a210ac349856d22762914329412389ba15ac283818b0ca6179c2158693024500a600887150052179c215884a82a7061c6d68153184234cc0ecc6930ae5054e0c381531eed073e38983fe839b073c0e6895318ad07360ec81cd1869073e6358e2f039e3a92312c709114e0eec71a461b87763aba302c0290181180e6ec8dd7076e376a2ffceb11d660edc75740298d1e00a2035c06b02b9) (ReplayFast.packedGroup 6 0xbba04cc09902f503ce0798dda81b7036c6ec42158ed2001202dc4f100b50636200818c81ff106c07f41f983f200120dec5550379083e17a8bea814302ac050420b8762126a102c3b10a21080e1d8839680230f9c00841f187be00420f5c3e1002107961c5801083c3123400841dd870a00420ebc3890021074e2fc8010839f17c400841cd870e00420e5c5f5002106ee283801083730ea400841b7874e00420c7c50f0021033e4298348804f009c8238027011a057c18c833b0622093c0c38eac804f1ce4046802702be063c7d58319029a2c84152888b037243ac79980cf0491009e046814d0e7206dc18b8b21124e249400480571616009c07c8b18804f1294282810925c64eac18e81bb0c1e260c20f8026836f02340a6810f0e7206dc59082cf03720d4a0ddc10916360e4a0dcc6af0d6e4bc458c41b7811a0c349cd897d0d95023616f81b902e21ce4528814d036e063c0af81af011a22820dcc14d036e057c40382de836f05340dc88cf036e004436f81bb1496261c523818d05bd06ee16f81b90e72294446680f8837306dc00881bb02e20e8427e90471456172425141b78dbe06dc52584bf03720e820ddc2df061a411c51541b985be0ec476f81ae836f01e41d882df208e28ac26a830d14a21ce40c585ec836b01b40d7c311000906ae1d58a9e835314d429b809f0609046e08d8274834b13849c840d189220042066c0d11806033460740d181a2035c64e40c99a96343c0648c8083470d1c018419f802617aa0c9c0350705064619282f3040e07bc66f418f82be053416082c904dd05461298802810b4a542708085034a129c22a801102a2093c0f7828317d50546299853117aa2f5c1db8670824f3de47d081d70869040e62783b7077a313207dce971d2a0ee4628405187c6004407d810300a23172081c3b7077a316a07dc3e300223b1c62f83b91d85006e00d800481ef08046bc40f39afa08046da40e7846a3e6206dcd7b040236ca06ac16f24b20edc2ff89011c45032e18580048037006c1df83d2816b34446028d15014f0f8c2f140a5873e4b6a048c48b002102360368ed681130c44187833680ff24a436a82f880fb4a2c479407b91de184430985830af609ec29d407191de47bc30886130b0615ec13d843e807f030c1e7887b11de00fc038801306721fbc0ac84d2802704f404a80ad12c60ce4009896908e20bf40794071831626f201fc9bd00e21ce401f800511de21ec3e785eb02a21cf483e92d50b5209f42c5820f082d01c639c88ef10f61f3c2f5815500f500fe477887b0f9e17ac0f483cf054601c4286803f0d821b540c7403fa73a05440aa829505260f3432e803f083e3a4a038c8ef10f61f3c2f5815500e201ee14a8581052501c6477887b05461f3c1e780950a9e17ac0f481510ada1fb419d86611f6a225c14c802500be1054044406782860c1a02dc53f2191014e3c188f480a33b041dd8ec6807f10a420d865d02c100be2d58fbc805731dc4418d42804f15ac055810900de33343f6872711fe1c943948215004d00160c38005007e00ac32984a50e2a10c4022863b05b200bc028868f072901463498004805f16dc29083a911e60cb2016c3e5002100ae01585e7000a16b40168005007e014c0288bd3005e36b2029c005007e2e1c0178c2080a3036c6998beb005f05441af402d8d1e0012015c0050d2600fc8c58005807e00ac002804300a600b4672802f02b2054425e402d80b600fc002802d2536019c07d80111d5e00c4759859b18ae00ac48d82390802124475b8071191e15f42e287e70dc61792017c05b1cde064462b80671d5e00bc1b6803f000a4a6c07d80111d66010c01583cf069a0144046807b0802124464787df0e96039c055857d182e1c7a03dc05b1cde0d340468c5700a233940c880671d5e00fc002802d25363acc9578155014a01ec03f807d0e9e064c2bc823f036d01fe01f805b18ae014473780671d5e00bc002929b01f63acc0da807f056e024407482791d3d01ee62b8eaf005e0db475987610ec61d2c3f081bb0fd1019e7bd800480b700fc002929b0056016c31884250dd20d34067810280a7001401f8bd303ae014a016c02d000a019c03d8f7b1d66393c01880cb0c163aba03dc005253600fa033c03101960014015803f019e0d343188053a536016a016c03f000a00ac374920508024a6c01f805b07310016018870911de0014129824b040a033c69882370b4e18241178e0900a6191a002c7090f9e00ac05380b50b9a00b400281cd00f6019c00891eb0dee0abc0fe402d91de029c0938d5f016a00fc01586e91d5e1c2401883d7002201e401681af0f5100b62e685af0dfe1802002c7cf11de029c0938d5f016a1c24710802d007e00ac37480d50f2e1e643bb87e7033e03dc74f907f00f200441e4800481ef173401f85890c3e197407b419f9abe3abc01887a90c5e10b2093c03f02aa03de1178ce4800b00c471085a5005a3abc3e78d5f01aa1e5c3cc87770fce0dfc0028401255e03da002c0311c42169401689190122001452440f7855a4a3206ac03125a2388205ac03111de00fc05382311d6e00ac3748e210b4a1c2401680fb114e21ac90b8c84814f00fc01588ef0dd2029c00880fb0d2e0062053c7091c9e014c0dc80311c421694016803f005623bc3748eaf012a0ec405380af0082)) (q (ReplayFast.packedGroup 6 0x12a4298893882431b7c4f240bf839a1b7c09081b921e213b425489388177155408986df0c1e05ac05d817b02ca089c292813f03ae009442d80be82f70c4431480030061044e03a809906b60b0c0878113001605cc1a8813902f602642ac8509089905ee285816b0ae21d541ac416b83ba4b1a09cc0f502120264087835b0a06108c2b8854725ee04e440780791ee605ac2918629226105ae04c810f272605ac22680b10b463d6a089c667022505e607a92f70212108a03ac667052e123c1a1807482e32be42368dd9069636ca046c3f50119057e1f487f50785042e35b849f0d9e3ccc875872110c201b41da8379088e0e6c0f5404da442042c437923703ca01320a6c7fb1ffa252a067c02703a6045a04cc099139a0d240678065135a04540a689c30aaa002c446815f22a2263409e90a902ca05b626681ae81330264083415f819e002c07a810915ca271a0a6c0cf0016059c1a440cf813202de39e802681330d243338099031a270a04cc14d131a0d2433386290622057c4d686df022a02dc00585d322a20c4c4e684bf138e3cc48638099105902de1a48311006206bc4c68555111a1ce406780b702da129458d850510de3b6447989ea82db27341a48311138e1adc38e856d10fa1f7411740b7939a0d2418881af111a1334218829125c614044e38f17138a1adc05b8d4882bf0d241f9898c829b22341a4814d00161ce4293805b139a0c4c1a189c70d6e19f418892f2829b0d2412d813d0aaa22342ae848300ca26b485480b10a8604542b280a302ca0414122413b827a062a098c5a308b2037632c8026818b150c2af40bf837213b2032c311017e0194175835d001502fe00584fd02220b0405f80650aa604f41b781bb097e04244dd8165258e1abc051837903ba0314586854313e6256c23c840e818b1ee400540bf801602fc403898c817f02fc00583f11e92273205fc4bf00c9026642a80be80cb026403240bf8c4644d438386410a29026616082bf133501960058065100e271a032c00b049e4a62005c00b14dd005604b802680170054032800b03fa42a4058813d066e2724165807704aa308c588808902762ba2005c015018a02fc005401580ca2c7c19b8a290316015a005c0150016019458f833713920954490827121520c4c04c8ab4818b0314040800f020a172c01c803d26be062c45a816d064642a2062c065066e2724165807704aa315404b83a080cb0cdc4e482cb00ee0194514810f097e2c5c27b81f70261019609e86d3066e2724165807704aa019455a811f0e6e42a401380b1029a1f543eb813b1ffa1db4588812b04b203742d180f5031e028c50d816480cb04f419b89c9059601dc12a8c230e6e2c44013806508de15542ce87d50fae3ff43b6812b018a03920a6c3370b3a272209dc7d50fae3ff43b6812b01c6037407a846301460a34584411783c2168c0f841078e6e009a032c065031a2c2204cc2c111c101fe0c68a2280cb13f416082a1004d00a603b82cb01ba0d5c05883131d21009e0138345004e0264854807f00ca05c40a684fd0052041c22e847908da045c5898b690bb206bc310890a822f308c0134107804e026485480b100ca05c40a690bf10661dc4014824f036a038a04cc06502e20534014880702bd01fe0328027027a117c8f187130132308c330871703ce0cac5d682370e560e840c0817b023a1e0c03f85c30342185c31d87b081333a3c0134065804e06140378fad00823b44473802703360664493834505d1016e03285268053016c08381b3061e00a202dc05b0131031605185d48133041c0d9863b0ace0daa02dc027027a041c0d9805b061e001403681170aaa009c09e8517013202840ff4099804e145c0588d27017202fc062810100a6114403780a3029a05c427e91db08da1e2202dc555004e04f408381b30a2e02647d68165029a05c407a810909fa070c02d8379061e3e848a786508133155409e819f015602b404c8178820f041c82e8026822f0414112410782be009c6118451029a041c39c81710a8611b432f83ea820f009c19e851700eb149c1d04027804e01d41d0408d8b46115203ac6d3022e009c0b8808d00ea06cc083815f0d120532083c1170da601d40d9818908a21994046813b004e05c42a18517223614d4388814d09fa043c90c882710563dcc3f8816b0162116c22b81ab07d6136c1cd85a308ba43842eb81068313023409d802702e2150c16b814c80eb009c0b881170a8602343898adb00ea114208bc14d004e05c44f98117031620cc3ed871303ea088445091c70de5045e046802702e2045c18b814d09fa043c4f9882b1ffa2a445384117804e05c404682130299009e01382490e7209bc11c815f011a090c08b81b30a9605342a686cf21161e2c3fd8ffd0312142c7eb89050385045e121854d0a2e1ce4137808d0472057c08b8713067619845f291cd029a07a444b82730b2e2c6c0e186b70a8e321c07a9087052245dc228839d0a1603440e681b903e216cc0fe914884871ce4121826e84931ce42ae858e84731ce4013826f0472090e0a682d107d508e60138239208e06ca11cc08d0e72009c137814d0a0604ec11c8451016e4034036823f861e001211cc7390aba163c046813b04de140c24383f50cca43b422980b1125e168a119c549205908be27a82608443086c2d0417b8332) (ReplayFast.packedGroup 6 0x3a414b82630f763dec14387571b620b4c01a80fc805301cc0cb8dad00de2c1c02e807f054e0aa46d4805b00520b8c00481e70dde00e40a5811b004901fe02e8ba32512161403f809904ee003c07785d1010e07f204ccba3244e0bec17e86ef137a3edc650407fa512160c2bc805d0b9e065c1b180759b5236b4004922705c608b46d7407380de0a14583805d23e101be03a806f1b6a36ac0ef8073183901be7b7806f249e00ca03ac075038237340e28d8680eb36d47a68daa80e732947b7406f80de08246e781db1bf10196144806480df371c0ed8dda80cb1a7c013405b85d20bfc00440299bca35dc0e88dae8017074c0134009801206d4037400980b6002408380990016019401481d500de096c44e80b1215201bc12d80990016120c79488330ee20394051882b1ffa13f4014818b14120574087905880530024039807510661dc4014407593e60262014c09900de01d403f847908da04f427e8255059601943ed875f152204ac08680f50052028c0b285551562424c582407f89fa095416590bf0b6a20ac41983131ffa1dc45488301021a1faa03ac55d001212fc04c806f0596062c03f82db00ea29ac114818e80ff019404c8ab30f0a285203ac2cb0dae0b6c5358ba500e901be03783510132016c005835900ee01fc03780a906a101fe125860c80eb1c0c2e5808080df01bc02d800a80df02641ac807709fa061c12591db10661dc40378229018a11fc1d98c5d004e028c349801a80df026427e855d23b620b442a88330ee20d64125818700ee00240328355031e01bc0138483078a03942eb80a301e22932037c06f016200240c7809909fa476c419877106b2092c0c3807703a603b400e90d103e2030422681b908da0204072803d06c901be004818f013213f48ed88330ee20d6412580771daa038c013846d03a6007408b844c80cb019439e800b00ea026427e806f23b501d6089806480e71ce4005406f90563ff440d835880cb009c04c805b001601942a181e306b1016e39c80098132016c037800900fe088c013400980de02ec02d800922a21cf4005400980ea23c4037809900b602ec01380e100122ac43f980bd00e603e455940e180b601bc05d9151001501be037807f8132016c05d82cf0a061cf4400800a80df02ec02d8099059e140c03a802700fe285405e806f024102f604c805b00ea02ec16780f5204e0424559407f804e02ec02d809900ca096c916850b01c2053c04c805b01760194013825b245a142c070807f017a11ec2378a23144a0fd42d19140817b02ec02d809900ca096c916850b01c222dc2a780f9144e24ac0398f7d258e1ff443c80bd144501fe013809900b602ec916806504b6142c07080d100fd03862a782cf1f5a061403780a30ade03d422e812f0f023ff43b687d501c214641ab40bb80ea016c4968ab900ca02ec1b98a2c8177016c03a8ab90176016c03a8ab902271cf403240bb804e088c04c40758176044c586805b013204b40058f271052322c03a8217233102ee02d812d0016454404c805b017604b400585030226288c8ed88291916085c04741358b4607848d141138226002c096c73d00eb01d401341138aba016c05d818b022601d401380ed026a04b45168b15012e05c2096c05b18720262089c55d0132062c02d84fd00f247d44158ffd0226057407a812b025a0b3c0878a2c822747d441987710146276205dc05b013211f41a18527001613f48ed88330fb622842ce82cf14e5016e1ad805b00ea009c39e800b01760b0c09e900f022603d40aa8ae5017e108a089c05b01760b0c85480b1027a0d6c03a80270e7a002c98a88330ee204e41a8839106b6016c03a80270e7a002c05d82c308f242a4058931510661dc408941398aaa0594051811308fe11b422681358b464d32089c0991e7e0d6205dc35b00b601d4013873d00164c5441485ef113205e404c80bb0c821954176844c8177026405d880b02c102ee09a853915be0c4c7a0405b8176002c1ad835500b60b0c0b983510e7a009c2ad8099059204e428580d1022504e639e8027245a026205dc09906b602ec1aa4113821604e4039842280b7026416486cf064e01bc02d80f523b2108a05fc5530212059205dc50323b620ac3fd8543200e48e479d84230d5e022e0dd89ba80eb199c089808b00ea02ec0059151031a2c3205dc0750116044c04c80bb161a18a402b87f3029a02fc2378b04817f168c0488c1e8177044c333818c80eb044c333808b00ea01fa045c11300ea1b7c04c8555017622e4516808b0c52096c0c4816b029e183c0b28537027e02fc2ee807909021a0c0af8858817f155428580d1086e02fc0eb8024829f0264045814e82d722dc45c809901560c440d780f909a2289c285816b1db224520c4c099145a140c04581218542002a05dc1130cce02ec02b83a104b6155404c810f02f601e4090417b8a1603442b7414f81ea409c0848a26829b044c04c8075029a29a405d8a08829b096c0a685df0e1502ee03a818b0132043c089825b017601e43f9812184da142458a40bb8a16034405d80f502aa053c0908189021205ea0c4c555086e14bc86f81890dbe07ac27c84ec8313437c0dc8782824302ec07a81dd0092073405f817b024213840db88ff037a1e0a0bdc099123a3bcc49682bd204d04862aa866702420fe421d89eb09ca))) (q (q (ReplayFast.packedGroup 6 0x230a0bfd2d5001105f656d800882f3225c00441758cce418a0b8c667179905ae333856682c719340134161861200220afc6671fbd04de333813682af4344013414f85c22a820a6c6672369052e2ab800882932b4401341478cce41ba0a1c2e1116905068f1800882774aac0044139804e0e3c004412f87f6009a096d199004d04ae296800882430b849cc411d8a52002208cd2fb0011044e8238008821f41f4004410da0ae0022082c2e10e9904061708f7881ff236c00440fd8e260022076c697004d0386349802681a31a2c01340b38d0e009a050c657004d02763198026810f1a3c0134069860a0022031c1430011012e19a8008808f061c059855500c6012c034902102ca011c00e843d01fe062c19c8006808f02740c380b300c621ec2aa806902ca011c025820b07ea308c21e80a1010d02760c380b300c621ec2aa806902ca012c07683a1031e1b4c45d40698166061c031887b1ef6146a025c1870166018c43d855501a201a429b851b009616fc101856d185101a6059856d2041018e3498555030e02cc1ba80630ada449c91580e1028202740d88bbb059a4a2a031c69307421a4c2aa80b3030e01a40a3820d00c62eec04e8fc30c1e062c394800680d31b4c0138253179a418c1ba85b900d246d44da8ac5027a0a74004818b242102ce0c3842b01fa030c95080fd0856061c08680c3084a02cc08283cf08362434666872702021ca4148823d022a14f2086c0fd030e10ac01f92a1232d041607e80e08203061c0d6842912ca4e64399928a81fb03f4080822901a104060808143030e10ac1e7841b08521c4c289810503d204340a1866106764734294893704f2215a086c4e312c904160a187130856061c4868964820701649194101830e10ac01f40fd828610ac0c380fd0f9e1c4c4b240fd828602b4055818708560f3c20d80fd01e20ce400385c102fe15fc255865d03e903f607e856d031503f694d84290286058407a8187084a03f424480ed096200a4127828081fb009c12981430856061c8cb8ba304ae2592070c0e1000903ee314836a81ef3f7c84c80c08043001402881ef004103ce12e91b5032103c619c814913f225ca066c4391ef60332075c1cf004d036e7d8800881b330a409d80be8143154c0c58162812f0784013407f867a002203ac7e30011016e15a8c608083061c02040498d3a009a020cc55009231b406c804117fd008601080c0809331540ec8c5518e20824635404198d6315410a8209249e31c2015c25f0011008608180fa801b39cc7588ea104be01d2003cc230082025c024805b1f5a12642c680410042036c08e813d23e2001c006817d005601fc444815705ca002489b81a9020a3d3c029400d9f5a05d4115800d01cd016e010815508e2066c02d4041804201240508155008211c408c823d0cae1542050c02123de21fc2dc804901b6139409e803302ae3e7a010c0db023a00840c3819908e2149c02480db09d2137c050803b038d028630c8c6f09321a4c34b887b1ef600b2024c0db023a047c07584e50092066c18d81750f0606f435580a081df079c00440e1861e0022024c0db09d613a427284df027a03840be8155030a061c1bb80ef009225fc0de80a10c3a00741d09099117621ea077c13d01c205f40c381550aaa036c08f84e501de06f4050917521be187434980630e4e25d4426863681df04f4070817d030e0ddc06d811d0f0503a60ca88c30339038606d81750636066402d40db9e5e3a44082810101c204040828f2f02aa3a4406d8e91043a03a4748819d1186349a074c1951a4d039e28a83a0800f163424c800681c712040f540e1812e036e1bb8d26819b084448187b1034d03265eb8bdb0cd62f72062c0c10022453441240bd8676002205dc4130e35029e2b780010902142a04cc6bd0011021e2df820280ff0334064405580723e74919404f89be13a40f8403588ea11fc2334001800200d40274001806a367c6ec8001099207ec9288cb925360154218923e80ab37c461380a71bd500d601a8055004e025c0004035806a147202ac667006a16548da8df2806b000410e8d290002086410f8df51752363401a86150e9a025c10d82e10c763e8c7ef84651bc604a46f8914b1bee37043508054806b37cc3d3929b1be219a400a40019b6600a4000803511ee26f406d847f010e01fc7c640878002036c4de80350b5a16dc0798603076e03da01ac001005201cc01988f7137a094c06d824f03321d34013859309e6050c00e843308da0e3c2274001805200cc9278035000200c46f98dcf069e021c03984f3249e120c236929b004e101c2274087a49e4a6c7bd88de800300cc000929b1ef60824301407f849e019e39e84f2800300cc000806680e7153c285856e80cf4a6c1048dda800300a4019924f0bae19dc03292271ef608c41048dd71bb236242048000806b09e4019924f00e6019401a8285274a019c07392a080cf37140188da300ce01d61738008806b08240398ddb1b7a37642cd8287050a35540748f7b1aaa375c4bc8409032500a69138035005201ce94d803280df09ac0044035805226f430a868f1fbd00a61258db5005225ac6c181bf1ae2494403780291b6a360c0df8d71050e36e46d687191b6d00a6037802904f201d4039802900de00d431c853d1ef612c4016818f03f900d61708d531b52) (ReplayFast.packedGroup 6 0x26e4367938f006e0df497f89fb008a26ea020c00d016e27b42a48a0313721b3c9c7803706fa00a4003804125fe27ec7be80458d5e1a546444041801a00a405b8a0313721b3c9c789ed06fa228c0e989fb0d6e01044824037816e280c1be84dd006e06ec4fd804513724e3c36792ff02390116014813d008e001c022816509be060405b837d114604540b64045816e00dc0dd89fb09de280c295812d001a02dc35b89ed06fa01144dc4047808e0cfc0144047862602dc01b81bb13f613bc50189b9016e0df412786b70ff100de014813d016e08142a9804702ca00dc1be404f89ba02dc08e4047816e042410240459fee010649d8862807b135c9b7403b822e025c2d181cb01d604bc0b1803a805302dc0c5803d002a00a201ec0b70316005412783ee805300a41b3403ba2aa165a01bc1af004f003402a402180420c52012c28504f206c2010c00d0042119a011c18f019d00860b98266801f003c01e803b26be04b40fe8142803b00340c8825d231e034a00bc00d002a00a425983310989004e1148081037207c2006c187008e005c00e90df0026003404e814f037e005c059800d808e005c00680208027011c00b800d0026008605080648027005c00e800d008e004c0289251002e07b40d38003061e018c07e8fb68027005c05b8047049e004c0ca8199079e13040b780b308fe11b403084fe8027093c2aa8017003a02dc0068047004603042f38021040e0c3c0318139004a004c23f8469084d004e023800d002602d2012c017003a1554023800d0046179c187806302720304127824b089e009c1e884690081008e127824b002e02dc2798023008e005c00e90df006e0164063813d004a491401bc047002e007486f8555016e011421b852519363d8401d830f006d0116011824f0496011c00b801d21be02b4227846d009e03c4022404f808e005c00e90df0aaa0c3c0018e4d066600c409381f31d0d01161e880418a3e000201bc0f1031500be01e803904b9009601d82248047011c00b801d0aaa0fd40118437015a040c0ab4023808e005c06e8060802f011c129802f002e12043148ec8802f011c0178023002e3dec1994017801a00bc00b80230cea3dec4534017804a011c006802f00ca005c04a8197004601140318237011a08d4118841f085e0f3c0d182531d922f6c72a8ebd039a14ec2378ea30e620a7c15d83110889009601780231ef623ba011c047001a00bc03280231c9a009407d872f00d10096017804704a600340289103004601941e78017012a065c11a803702f2009201bc047001a014402f804e805f005c129800d008e10c4028805300be013c0238253001a005c218805100a6017402c8041029a12040a88e251d8234ec2658e51006e00bc93a4053802e011c129800d0862014401c8041012a0624012801709560104082812902fd010600b804704a600342188051007210cc0c4804101aa07b40b792590556013c0dc8727012605147db404f801a011c09181f1031e0eba020c017008e094c006843100a200e42108433031206740cf808500fa3e4200bc253001a011c02080f3002e47bc16e819f0b7219bc67a929301ae318a00bc0470aaa01040798481001a070430a85b701ee04dc86f89170a4a013c01d8f610202014c00b805f02c2048c0c540538aaa0dd40294041801a011c066402b80ee0102006c187001900660bb818a801b021c03d81df001a161c94d81ec801b021c03d85ad03aa077c0af8555008e003400c848102f601c47bd8fc08033057c1fb8555008e03cc66680a6801b01ec0438555028e04fc0ef85ad03aa05d40b88189031a094c015804701ce006400683411081006604380a50056011c24180890032326a052c08700f6077c0c480a5008e136427081c90b0e083c25380e2814b01ec04385ad03aa06240c685550056011c0a381bd027e04f40528061217212041d6829101e502960638059047d01ee015804700f621fc080843a80f7021c12985550056011c055807b032e03240a9803e805700ac043c015010e00fc00e929b029100ae052802b01d2061c0ef929b007d03a601581df0902011c21c81dd07aa061c129804710f6006c19080d7046e33cc3358cf4805700ac07480ff0b5a05c40ba81870b0e073a07fc18710fd00ae015818700f74a6c477402b830e16b40c4817501fe057c21084330862120402380630056066c03d8513038e4a5427081ea814b011c129818717ae076c0b780a5032a16cc0b88175039d076e0c3804703be076c06941df8b5a07020edc047030e4a6c199417782ee001a091c50b03e10026091800881ef199c07b40f38cce03ca078c0f1001107663338e52824f0b8409340858cce0212074c66701d1019e3338498804f019c0134135826a009a073c66701cd06a60d4800882a70b840a941cb8396009a08bc117004d0066333801881130b8404441d7880e009a0eac6671069074e2de800883a3134c00441cf8d1a00220e6cae10011004e0098008803b007401341c785aa0022041c083001107165d6800883870024221802681870b8406141c18cce3e320dfc7c3001106de17085ea836b3a3c00441b3910e009a0d8c865001106b67cc8008835707d4004411b823600220d3c8a9004d067e33382cc833b199c7d1419b919600220cbc2e1207d064e22f8008831b199c7d441898cce)) (q (ReplayFast.packedGroup 6 0x1ce407d83a3030a121403180fd092a043c2ad846b0592042c04d804d10ba02fc1fe80ae800b0034001874702b5000e00f80070d5e001427e844b000602dc004818b0231000e0068005003e13f48ed88290012001c357800300163cac24a400b800a007c27e80070d5e112c0068005003e13f48ed88271ee6000c007831315f2295c058800b095e0054012400f801a001400f84fd23b620a400386af001e0034002801f09fa476c4158ffd016e00240c580070d5e000c42280f5274a06b4037800b0075003e795809a8013041c004400b803e001427e85430ac620a400386af1e55002600280091e62001c357800b001e3c92005c00500123cc44158ffd0ff6002a007c009000a3cc44158ffd0ff611e4005c00d003e001c357800300161212004c00d003e001400180b7001208ec85f88290fee003c23083290135003e05b8007094a0364362800d027a001c0c3828f0e9e00fa004c00d003e001427e80070d5e000c00484850a86158c41587fb1ffa002e7ae84b28013007c00280070d5e000c05b84c510561fec00480d908063ccc8498418801300340038003003e0024036807900ee025c2d1812f001616ec25b86bf0022131c01b400b800607ac0dd83ca8013028c00284c510661dc423c80df01ca02c40058247000a0024012400b800a028c26288330ee211e406f80b1004e0092002c00d000602dc23380070d5e007c05485490c5e041c1338021000a002c11d842724360fb4316886301763ccc3838083030500160068003016e119c31780a9000a001c3578027102a0364206400b800602dc0838021012e00a2002c107000602dc133801f000a4e3c27981fd0055001605b811301120012003c003003e02dc0038017081a13cc03b800b0026044c0838267001e1adc0448c7e80270034005801f000e000c05b84f300ee005c20684670316008401c82290959002e05b80070006060c00f84f300ee005c206800b0d72099a005c00d003a061c05b8007000613cc00b818f0016004c22e823b018a008c13281d6802700340038003016e13cc125818708ce02a43178017003600b401780131d9100b60068187187e0384679401b800e000c05b84f30496061c00f8077003500760068007000602dc279824b030e007c03b80350452006e62e80e100b5005e00f801b002e01e4045401b801a154c15e90a4802f04240068553000602dc0038467003e130c7be8379037600d41e087fd2015001e003801584520054004c00d003e01e405b8003006a13f42a1856310661dc4004801b1e86005c62e401b801a02dc0018035003e01e400480050402081c61b80df002f31bc05880b70316034407081a5003607e43848095036e010c0784009800a000460e80e1041230aa003c00d000602dc0838007047611e409a85350012023c2354009801a041c001800708f2121400f84fd0a86158c41587fb200e022c04d4007801a007c27e80030a86158c41487f70012005c611800708d60ca42224007801a005c1a28007020e007c27e80030a86158c41987711052322c05b814b2152023c058935f01463cfc9b784b2802f02dc0c58001012e00240838003003a164400b812a803b003405b818b00020384024801d0066246c4de401d9a5634941048d208013003401e8c23068a028400a802d00020074004809f02490026006801d02de25c40218008805b00f41a28007020e028400a8297005a0114020823d0a7a08fa022c0e10185010611f800d26fa45348c7801f09fa000c2a1856310563ff4036939d094220e4201402d801a0d140038c23020e04f400a801f09fa000c2a1856310563ff405b80fd036a06ac0e180750352071407680e10cba1374273885d10f64534016883900da1284201403d801a005400f84fd0a86158c4138f73016e062c0008097007a451407e81ab0386038404f84e3006626f4598806a807b003400f84fd0006150c2b188290fee12541948448807711ac40d84b28073063c0058a4c806f072c0758596804b025c0984003800602dc00a824f004a062c08c830b1b59009600680b70006036400a8553094a04f40e880a1068a048406582410072002605c80ae80070c440068009003e041c01b89f310661f6c0128003152d00de00680b700062dca012cae9003d000e127818702d202a40018ce8801306bc006802500da007c16780090e1a135418f809a801f42a440b800f2489009600f82cf06c2003400f80b70316015c37188c901f20cba004c01f059e1b8c0048037028201fc00a802503fa0da2012c00d004a463c476403781b601bc086804b02ee06c2004cc230282003404f81b5038a0022009d321002500a62d181b2803f041c00680370052007c1d1847900761abc4bb89bb06f200f4027403b801a00a41c6801f26920e8a01bc00d003e00a41d1854108f20e3427d856110524cec20e40298052007c0b3800d134100a60148107001a007c4f887cd262900a60b3801f820e00ec0208037016e228c014800d0aa6129436f834305ee42a47dc800726be007c9108884807700340148041023e00dc05b8a0313da0df445189fb0d6e01143bd887310fa1b7c1a190a902661f74058854510120de401d89f508c63b6c900839b0c823c02022c029027a010402580070236043405b837d1146020c0b6935e808300a4020807f001a02dc4f685491406) (q (ReplayFast.packedGroup 4 0x5640518005258a006400d80370056061c56a401b80020014369802f02fa118200cc0010146131441480130d5e011a002c0010016008c0168004802f05f401e400580020044015800880030014000400f81fa08840d54003805a000a000c007000200b401580250013061c8b34001802e002c2a180210002003c00d8c130011003e0148017001e12fc00f91a510661dc4004803b00ee02c407290a90146062c0ae4001802e003c00584bf003e469441485ef09e2150c07a84b5002e003c00586d3097e007c8d2882b1ffa1abc2a180f5001200d4000818f149a1c1400d82bd0091000600b800901ea003c03c800d201222b40008111003a0064854801a806b12fc00f800f234a20b442a85d7006901260888778808f008c11940458da605f2021c03d0001000e07d8002801b00340ec800280830034057403d80060034033403b9daa000a01cc6cd000500de001800d02d500d61e28002806700348a6402fa0c2000a016c00d0e8e000a015c253000500a61268002804f094400140258c52000a011c6270005008600684b2803f003404d401d801a125200dc00d08d5005e0068466802b11cc001401388ee000a008c47b0005003e241800280170ebc0014009801a0e8a003c003001a11ec2418747090211bc22e800508ce12bc2a780730a16) (ReplayFast.packedGroup 3 0x2d004a00ac002800300020022002c003001a0012001c003001600b40158025000e00f40c38ec88017061c003802d004a00ac8b34001802a0002001c00100060014048802d004600c4005830b00890016016818700060004008802700463b22001c003002600b400287390326003c0d58099007e03bc0d08040802700b40098005097e1ce42068193002e003c04c803f0d8200cc41c4017800a1ce401680fd00c6003c05e813b007d004e0168013008a0012009c001002e15740098042802f000400c8039000a157436980168033000426288290fee004c051801906f200dc208401982aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31622 : (runProg 6 (evenMask 217) (s31622,get4 s31622 0) p31622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h76 h78 h84 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1106 22),(R Z5047 u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1943,(R Z6722 u94 94),Z1943,Z1943⟩,⟨(R Z2678 u84 84),(R Z7393 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3881,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1342 90),(R Z5379 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2068 8),Z6857,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2865 u64 64),Z7591,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4488,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1514 u94 94),Z5721,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),Z6997,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3096 128),(R Z7777 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z776 u111 111),Z4684,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1755,Z5857,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z7304 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1179 87),Z5259,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1979,(R (R Z6770 u16 16) u94 94),Z1979,Z1979⟩,⟨Z2734,(R Z7425 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z244,(R Z4101 u76 76),Z244,Z244⟩,⟨Z1383,(R Z5403 u84 84),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6897,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),Z7637,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4534,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1600 87),Z5747,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2310 45),(R Z7056 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7843,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z4944 u76 76) u84 84),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u43 Z1802 43),(R Z6242 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),(R Z7327 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1198 87),Z5281,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,(R Z6797 u94 94),Z1996,Z1996⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨Z1419,Z5666,Z1419,Z1419⟩,⟨Z2205,Z6933,Z2205,Z2205⟩,⟨(R u90 Z2987 90),Z7667,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4564,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5775,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 Z2331 45),(R Z7138 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z994,(R Z5003 u76 76),Z994,Z994⟩,⟨Z1859,(R Z6414 u94 94),Z1859,Z1859⟩,⟨Z2574,(R Z7347 u16 16),Z2574,Z2574⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5359 u84 84),Z1254,Z1254⟩,⟨Z2051,Z6825,Z2051,Z2051⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7534 u94 94),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4288 u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1466,Z5694,Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7734 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4603,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u128 Z1661 128),Z5808,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2457 u16 16),Z7230,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3351⟩,⟨⟨Z1042,(R Z5023 u76 76),Z1042,Z1042⟩,⟨Z1885,Z6518,Z1885,Z1885⟩,⟨Z2647,(R (R Z7368 u16 16) u94 94),Z2647,Z2647⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1110 22),(R Z5197 u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1955,(R Z6732 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z7402 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4076 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1349 90),(R Z5385 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2078,Z6871,Z2078,Z2078⟩,⟨(R u128 Z2871 128),(R Z7600 u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4498,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1518,Z5727,Z1518,Z1518⟩,⟨(R u107 Z2271 107),(R Z7004 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7783 u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u78 Z819 78),Z4712,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1183 87),Z5263,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1984,(R Z6774 u16 16),Z1984,Z1984⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7430,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z4106 u76 76),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1391,(R Z5409 u84 84),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6913,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7647,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z581,Z4540,Z581,Z581⟩,⟨Z1604,Z5756,Z1604,Z1604⟩,⟨(R u109 Z2315 109),(R Z7062 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z958 u23 23),(R (R Z4948 u76 76) u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),(R Z6270 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z7332 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1212 22),Z5298,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2020,Z6806,Z2020,Z2020⟩,⟨(R Z2810 u23 23),Z7484,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z354 8),Z4233,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1423,Z5672,Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z6940,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,Z7674,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),Z4571,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1626,Z5783,Z1626,Z1626⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7143 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z998,(R Z5007 u76 76),Z998,Z998⟩,⟨Z1869,Z6430,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z7354 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),(R Z5365 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2056 8),Z6833,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,Z7557,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),(R Z4298 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1477,Z5702,Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6973 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R Z7739 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨(R u128 Z1671 128),Z5819,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2477 128),(R Z7259 u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3393⟩,⟨⟨(R u87 Z1083 87),(R Z5029 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R Z6574 u94 94),Z1889,Z1889⟩,⟨Z2651,(R Z7375 u16 16),Z2651,Z2651⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1114 22),(R Z5204 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7411,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4080 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5391 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2086,Z6876,Z2086,Z2086⟩,⟨Z2879,Z7608,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),Z4516,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5733,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R Z2294 u76 76),Z7016,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7788 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4929 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z6054,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z7316 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1187 87),Z5269,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1988,Z6781,Z1988,Z1988⟩,⟨Z2763,Z7448,Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4112 u76 76),Z300,Z300⟩,⟨Z1407,Z5655,Z1407,Z1407⟩,⟨Z2176,(R Z6920 u16 16),Z2176,Z2176⟩,⟨(R u62 Z2947 62),(R Z7654 u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4544,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 Z1608 127),Z5762,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2323 109),(R Z7073 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u87 Z979 87),(R Z4993 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,(R Z6314 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z7336 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1216 22),Z5307,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2038,Z6813,Z2038,Z2038⟩,⟨Z2819,Z7506,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z360 8),Z4240,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1433,Z5676,Z1433,Z1433⟩,⟨(R u43 Z2222 43),Z6947,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),Z7682,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4580,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1647 u64 64),Z5793,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2360 109),Z7165,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3322⟩,⟨⟨Z1002,(R Z5013 u76 76),Z1002,Z1002⟩,⟨Z1876,Z6454,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z7359 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3868,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1286 90),(R Z5369 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,Z6844,Z2060,Z2060⟩,⟨Z2847,Z7571,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z4469,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z5711,Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z6977,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),Z7755,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4636,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5828,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2490 49),(R Z7295 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩,⟨⟨(R u22 Z1098 22),(R Z5033 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u45 Z1904 45),(R Z6594 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R Z7383 u16 16),Z2660,Z2660⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1175 87),Z5249,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,(R Z6764 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7418,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4090 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,(R Z5397 u84 84),Z1361,Z1361⟩,⟨(R Z2099 u72 72),Z6889,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2884 128),Z7619,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4528,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,Z5739,Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z7027,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3176 62),Z7821,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4940 u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,⟨Z2522,(R Z7321 u16 16),Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1193 87),Z5277,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1992,Z6788,Z1992,Z1992⟩,⟨(R Z2783 u86 86),(R Z7456 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z340 87),Z4210,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,Z5660,Z1411,Z1411⟩,⟨Z2201,(R Z6926 u16 16),Z2201,Z2201⟩,⟨(R u62 Z2963 62),(R Z7658 u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4560,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1612 87),Z5768,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),(R Z7109 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z990,(R Z4997 u76 76),Z990,Z990⟩,⟨Z1850,Z6386,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7341 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1220 8),(R Z5355 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2047 u111 111),Z6821,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u87 Z2823 87),Z7526,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4274 u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1440 90),Z5683,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2226 107),Z6959,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7701 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4598,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5799,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7215,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3327⟩,⟨⟨Z1006,(R Z5017 u76 76),Z1006,Z1006⟩,⟨Z1881,Z6474,Z1881,Z1881⟩,⟨Z2633,(R (R Z7364 u16 16) u94 94),Z2633,Z2633⟩,Z3618⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3876,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1335 90),(R Z5375 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2064 8),(R Z6851 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,Z7575,Z2856,Z2856⟩⟩,⟨⟨Z474,Z4477,Z474,Z474⟩,⟨Z1507,Z5717,Z1507,Z1507⟩,⟨(R u43 Z2247 43),Z6986,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3089 128),(R Z7769 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z772 u111 111),Z4660,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1731,Z5843,Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z7300 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3418⟩,⟨⟨(R u22 Z1102 22),(R Z5039 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1925 109),(R Z6715 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,(R Z7388 u16 16),Z2671,Z2671⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1107 22),(R Z5048 u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1944,Z6723,Z1944,Z1944⟩,⟨(R Z2679 u84 84),Z7398,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4056 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1343 90),(R Z5382 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2069 8),Z6863,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2866 u64 64),Z7593,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4492,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1515 u94 94),Z5722,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2252 43),(R Z7001 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3098,(R Z7778 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z806 78),Z4694,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1756,Z5863,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z7308 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1180 87),Z5260,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,(R Z6771 u16 16),Z1981,Z1981⟩,⟨(R u62 Z2736 62),Z7427,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z247,(R Z4102 u76 76),Z247,Z247⟩,⟨Z1384,(R Z5404 u84 84),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2916,Z7639,Z2916,Z2916⟩⟩,⟨⟨(R Z559 u76 76),Z4536,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1601,Z5753,Z1601,Z1601⟩,⟨(R u45 Z2311 45),(R Z7058 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7844,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z4945 u76 76) u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1807,(R Z6246 u16 16),Z1807,Z1807⟩,⟨(R u49 Z2528 49),(R Z7328 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1199 87),Z5282,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2006,Z6800,Z2006,Z2006⟩,⟨Z2790,Z7475,Z2790,Z2790⟩⟩,⟨⟨(R u87 Z345 87),Z4224,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,Z5667,Z1420,Z1420⟩,⟨Z2206,Z6934,Z2206,Z2206⟩,⟨(R u90 Z2988 90),Z7668,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4568,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 Z1617 127),Z5776,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7139 u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u128 Z3307 128)⟩,⟨⟨Z995,(R Z5004 u76 76),Z995,Z995⟩,⟨Z1862,Z6418,Z1862,Z1862⟩,⟨Z2575,(R Z7348 u16 16),Z2575,Z2575⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R Z5360 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2053 8),Z6826,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2832 87),(R Z7535 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4292 u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1467,Z5695,Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,(R Z7735 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4604,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1668,Z5811,Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),Z7234,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u22 Z1051 22),(R Z5024 u76 76),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1886,(R Z6534 u94 94),Z1886,Z1886⟩,⟨Z2648,(R Z7371 u16 16),Z2648,Z2648⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1111 22),(R Z5198 u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1962,Z6736,Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7405,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4077 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1353 90),(R Z5386 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2080,Z6872,Z2080,Z2080⟩,⟨(R u128 Z2874 128),(R Z7601 u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u90 Z505 90),Z4500,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u22 Z1521 22),Z5728,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2273 107),(R Z7005 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7784 u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4921 u76 76) u84 84),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1772,Z6042,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z7312 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1184 87),Z5264,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1985,(R Z6775 u16 16),Z1985,Z1985⟩,⟨(R u22 Z2750 22),Z7431,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4108 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1392,(R Z5412 u84 84),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7648,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4541,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u127 Z1605 127),Z5757,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2316 109),(R Z7064 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z959 u23 23),(R (R Z4949 u76 76) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R Z6278 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z7333 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5299,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2021,(R Z6809 u94 94),Z2021,Z2021⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7492 u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u8 Z356 8),Z4236,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1430,Z5673,Z1430,Z1430⟩,⟨(R u43 Z2216 43),Z6941,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3002 43),Z7675,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4572,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1627,Z5789,Z1627,Z1627⟩,⟨(R u109 Z2356 109),Z7146,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩,⟨⟨Z999,(R Z5008 u76 76),Z999,Z999⟩,⟨Z1870,Z6434,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z7355 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨(R u90 Z1281 90),(R Z5366 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2057,(R Z6839 u94 94),Z2057,Z2057⟩,⟨Z2843,Z7562,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R Z4300 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1489,Z5708,Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6974,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),Z7744,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4624,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1672 u94 94),Z5823,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u128 Z2480 128),(R Z7261 u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3394⟩,⟨⟨(R Z1093 u86 86),(R Z5030 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1890,(R Z6578 u94 94),Z1890,Z1890⟩,⟨Z2652,(R Z7377 u16 16),Z2652,Z2652⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1115 22),(R Z5205 u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1967,Z6744,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7413,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4084 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5392 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2087,(R Z6885 u16 16),Z2087,Z2087⟩,⟨(R u128 Z2880 128),Z7612,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4517,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5734,Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z7018,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7791 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z6066 u94 94),Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z7317 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1188 87),Z5270,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1989,Z6783,Z1989,Z1989⟩,⟨Z2772,Z7449,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z302 8),Z4206,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,Z5657,Z1408,Z1408⟩,⟨Z2177,(R Z6922 u16 16),Z2177,Z2177⟩,⟨(R u62 Z2952 62),(R Z7655 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4553,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1609 87),Z5763,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2324 109),Z7078,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u87 Z980 87),(R Z4994 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z7337 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5352 u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z2043 u111 111),Z6814,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u87 Z2820 87),Z7507,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z363 8),Z4244,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1434 u26 26),Z5677,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2223 43),Z6949,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7683,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4592,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5796,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7176 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3323⟩,⟨⟨Z1003,(R Z5014 u76 76),Z1003,Z1003⟩,⟨Z1878,(R Z6458 u94 94),Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7360 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3873,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1287 90),(R Z5370 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2061,(R Z6848 u94 94),Z2061,Z2061⟩,⟨Z2850,Z7572,Z2850,Z2850⟩⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨Z1504,Z5712,Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z6978,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3078 u64 64),Z7759,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,Z4640,Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5829,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7297 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩,⟨⟨(R u22 Z1099 22),(R Z5036 u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1913,Z6674,Z1913,Z1913⟩,⟨Z2662,(R Z7384 u16 16),Z2662,Z2662⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1176 87),Z5254,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1973,(R Z6766 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7419,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4092 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,(R Z5398 u84 84),Z1362,Z1362⟩,⟨(R Z2100 u72 72),(R Z6892 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,Z7623,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z554 107),Z4529,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1584,Z5740,Z1584,Z1584⟩,⟨(R u45 Z2307 45),Z7031,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7833,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4941 u76 76) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z6182,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1195 87),Z5278,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1993,Z6789,Z1993,Z1993⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7457 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨Z1412,Z5663,Z1412,Z1412⟩,⟨Z2202,(R Z6927 u16 16),Z2202,Z2202⟩,⟨(R Z2970 u26 26),Z7660,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4561,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5769,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7112,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z991,(R Z4998 u76 76),Z991,Z991⟩,⟨Z1853,Z6402,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7343 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1221 8),(R Z5356 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2048 u111 111),Z6822,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2827 127),Z7527,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4276 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1443 90),Z5687,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2228 107),Z6961,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7708,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z715 78),Z4600,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1657,Z5802,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7218 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩,⟨⟨Z1007,(R Z5018 u76 76),Z1007,Z1007⟩,⟨Z1882,Z6478,Z1882,Z1882⟩,⟨Z2639,(R (R Z7365 u16 16) u94 94),Z2639,Z2639⟩,Z3619⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3877,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1336 90),(R Z5376 u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2065 8),(R Z6852 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2859,Z7576,Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4478,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1509,Z5718,Z1509,Z1509⟩,⟨(R u43 Z2248 43),(R Z6992 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 Z3090 128),(R Z7772 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z773 u111 111),Z4664,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1742,Z5847,Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩,⟨⟨(R u22 Z1103 22),(R Z5042 u76 76),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1930 109),Z6718,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R Z7389 u16 16),Z2675,Z2675⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1108 22),(R Z5051 u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,⟨(R Z2680 u84 84),Z7399,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4060 u76 76) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),(R Z5383 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2076,Z6869,Z2076,Z2076⟩,⟨Z2867,(R Z7598 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4494,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1516 u94 94),Z5725,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2269 107),(R Z7002 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3102,(R Z7779 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z807 78),Z4696,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1768,Z5978,Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z7309 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1181 87),Z5261,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,(R Z6772 u16 16),Z1982,Z1982⟩,⟨(R u62 (R u22 Z2743 22) 62),Z7428,(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4103 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1385,(R Z5405 u84 84),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6905,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7643 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z4537,Z573,Z573⟩,⟨(R u127 Z1602 127),Z5754,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2312 45),(R (R Z7059 u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨Z936,(R (R Z4946 u76 76) u84 84),Z936,Z936⟩,⟨(R u107 Z1815 107),(R Z6254 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z7329 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1200 87),Z5286,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,Z6801,Z2017,Z2017⟩,⟨Z2793,Z7479,Z2793,Z2793⟩⟩,⟨⟨(R u87 Z346 87),Z4228,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1421,Z5668,Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z6936,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2992 90),Z7669,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4569,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5779,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u45 Z2334 45),(R Z7140 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3308 128)⟩,⟨⟨Z996,(R Z5005 u76 76),Z996,Z996⟩,⟨Z1863,Z6422,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7349 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),(R Z5363 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,Z6827,Z2054,Z2054⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7552,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4294 u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1468,Z5698,Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z6971,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3056,(R Z7736 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4608,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u128 Z1669 128),Z5817,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7248 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R Z1068 u23 23),(R Z5025 u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,Z6553,Z1887,Z1887⟩,⟨Z2649,(R Z7372 u16 16),Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1112 22),(R Z5199 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1964,(R Z6739 u94 94),Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4078 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5387 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2081,Z6874,Z2081,Z2081⟩,⟨(R u128 Z2875 128),(R Z7602 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨(R u62 Z1523 62),Z5729,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2274 107),(R Z7007 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7785 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4926 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z6050,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z7314 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1185 87),Z5265,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,Z6779,Z1986,Z1986⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7432,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4109 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨Z2155,(R Z6918 u16 16),Z2155,Z2155⟩,⟨Z2942,(R Z7652 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),Z4542,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1606 87),Z5758,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2317 109),(R Z7065 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z960,(R Z4991 u76 76),Z960,Z960⟩,⟨(R u107 Z1828 107),Z6298,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3522⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R u22 Z1214 22),Z5300,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2026,Z6811,Z2026,Z2026⟩,⟨Z2816,Z7502,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z357 8),Z4237,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1431,Z5674,Z1431,Z1431⟩,⟨(R u43 Z2217 43),Z6942,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3007 43),Z7678,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4574,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1630,Z5791,Z1630,Z1630⟩,⟨(R u109 Z2357 109),Z7159,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩,⟨⟨Z1000,(R Z5009 u76 76),Z1000,Z1000⟩,⟨Z1873,Z6438,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z7357 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R u90 Z1283 90),(R Z5367 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2058 8),Z6842,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2844,Z7568,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R Z4301 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,Z5709,Z1490,Z1490⟩,⟨(R (R u107 Z2241 107) u111 111),Z6975,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3074 u64 64),Z7750,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4628,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5824,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2481 128),(R Z7293 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3395⟩,⟨⟨(R u22 Z1096 22),(R Z5031 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u45 Z1892 45),(R Z6582 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2653,(R Z7378 u16 16),Z2653,Z2653⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1118 22),Z5247,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1968,Z6746,Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z7414 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4086 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5393 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2092,Z6886,Z2092,Z2092⟩,⟨(R u128 Z2881 128),Z7613,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4520,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1573,Z5735,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z7022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),(R Z7792 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4933 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z6086,Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z7318 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1189 87),Z5272,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1990,(R Z6784 u94 94),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R Z7454 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z305 8),Z4208,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1409,Z5658,Z1409,Z1409⟩,⟨Z2178,(R (R Z6923 u16 16) u94 94),Z2178,Z2178⟩,⟨(R u62 Z2957 62),(R Z7656 u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨Z1610,Z5764,Z1610,Z1610⟩,⟨(R u109 Z2325 109),(R Z7098 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u87 Z981 87),(R Z4995 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1841,Z6350,Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z7338 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1218 8),(R Z5353 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2044 u111 111),Z6819,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2821 127),Z7508,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4268 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1435 u26 26),Z5681,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2224 43),(R Z6950 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z7693,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4593,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5797,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7179 u16 16) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3325⟩,⟨⟨Z1004,(R Z5015 u76 76),Z1004,Z1004⟩,⟨Z1879,Z6466,Z1879,Z1879⟩,⟨Z2626,(R (R Z7362 u16 16) u94 94),Z2626,Z2626⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3874,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1292,(R Z5373 u84 84),Z1292,Z1292⟩,⟨(R u8 Z2062 8),(R Z6849 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,Z7573,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨Z1505,Z5713,Z1505,Z1505⟩,⟨(R u43 Z2245 43),Z6979,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z3079 128),Z7763,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z755,Z4652,Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5832,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩,⟨⟨(R u22 Z1100 22),(R Z5037 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1918 109),Z6694,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R Z7385 u16 16),Z2666,Z2666⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1177 87),Z5255,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1975,(R Z6767 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7420,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4096 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1365,(R Z5399 u84 84),Z1365,Z1365⟩,⟨(R Z2101 u72 72),Z6893,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2886 128),Z7628,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4530,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1594 u23 23) u63 63),Z5743,(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u45 Z2308 45),Z7032,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7834,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4942 u76 76) u84 84),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z6198 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R Z7324 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1196 87),Z5279,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1994,Z6794,Z1994,Z1994⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7458 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z4216,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,Z5664,Z1413,Z1413⟩,⟨Z2203,(R Z6928 u16 16),Z2203,Z2203⟩,⟨(R u90 Z2976 90),Z7663,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4562,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u127 Z1614 127),Z5770,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2329,Z7114,Z2329,Z2329⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z992,(R Z4999 u76 76),Z992,Z992⟩,⟨Z1856,Z6406,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1236 87),(R Z5357 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2049,Z6823,Z2049,Z2049⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7532 u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4278 u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1452 90),Z5689,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2229 107),(R Z6962 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7719,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4601,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u128 Z1658 128),Z5803,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2435,Z7223,Z2435,Z2435⟩,Z3337⟩,⟨⟨Z1008,(R Z5021 u76 76),Z1008,Z1008⟩,⟨Z1883,Z6482,Z1883,Z1883⟩,⟨Z2645,(R (R Z7366 u16 16) u94 94),Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u90 Z1337 90),(R Z5377 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,(R Z6853 u94 94),Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z7584,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4480,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1510,Z5719,Z1510,Z1510⟩,⟨(R u43 Z2249 43),Z6994,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3091 128),(R Z7774 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z774 u111 111),Z4676,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1748,Z5853,Z1748,Z1748⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩,⟨⟨(R u22 Z1104 22),(R Z5043 u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1931 109),Z6719,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u84 84),(R Z7390 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z1109 22),(R Z5196 u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1950,Z6727,Z1950,Z1950⟩,⟨Z2681,Z7401,Z2681,Z2681⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4073 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1348 90),(R Z5384 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2077,Z6870,Z2077,Z2077⟩,⟨(R u128 Z2868 128),(R Z7599 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1517 u94 94),Z5726,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2270 107),(R Z7003 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R Z7782 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z813,Z4700,Z813,Z813⟩,⟨Z1769,(R Z5994 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z7310 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u87 Z1182 87),Z5262,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1983,(R Z6773 u16 16),Z1983,Z1983⟩,⟨(R u62 Z2748 62),Z7429,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4104 u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1388,(R Z5408 u84 84),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6908 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7646,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨(R u87 Z1603 87),Z5755,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2314 109),(R Z7060 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z957 u23 23),(R (R Z4947 u76 76) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z6258 u16 16) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z7330 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,Z5288,Z1201,Z1201⟩,⟨Z2018,Z6802,Z2018,Z2018⟩,⟨(R (R Z2809 u23 23) u63 63),Z7483,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z348 u72 72),Z4232,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1422,Z5669,Z1422,Z1422⟩,⟨(R u43 Z2213 43),(R Z6937 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u126 126),Z7673,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4570,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z5780,Z1625,Z1625⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7141 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u128 Z3310 128)⟩,⟨⟨Z997,(R Z5006 u76 76),Z997,Z997⟩,⟨Z1867,Z6426,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),(R Z5364 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,(R Z6830 u94 94),Z2055,Z2055⟩,⟨Z2840,Z7553,Z2840,Z2840⟩⟩,⟨⟨Z406,(R Z4296 u84 84),Z406,Z406⟩,⟨Z1471,Z5699,Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z6972,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3061,(R Z7737 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4610,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u128 Z1670 128),Z5818,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7257 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R u87 Z1082 87),(R Z5026 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,Z6554,Z1888,Z1888⟩,⟨Z2650,(R Z7373 u16 16),Z2650,Z2650⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1113 22),(R Z5203 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1965,Z6740,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7407,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4079 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5390 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2083,Z6875,Z2083,Z2083⟩,⟨(R u128 Z2877 128),(R Z7603 u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4514,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5732,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u107 Z2276 107),Z7010,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7787 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4928 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z6053,Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R Z7315 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1186 87),Z5268,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1987,Z6780,Z1987,Z1987⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7444 u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4111 u76 76),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1395,Z5654,Z1395,Z1395⟩,⟨Z2175,(R Z6919 u16 16),Z2175,Z2175⟩,⟨Z2946,(R Z7653 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),Z4543,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5761,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2322 109),Z7070,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z962 u23 23),(R Z4992 u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1830 107),Z6302,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R Z7335 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5303,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2032,Z6812,Z2032,Z2032⟩,⟨(R u87 Z2817 87),(R Z7503 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z359 8),Z4238,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1432,Z5675,Z1432,Z1432⟩,⟨(R u43 Z2218 43),Z6944,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),Z7679,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z698 78),Z4576,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1636,Z5792,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7161,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3320⟩,⟨⟨Z1001,(R Z5012 u76 76),Z1001,Z1001⟩,⟨Z1875,Z6442,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z7358 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3866,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1284 90),(R Z5368 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2059 8),Z6843,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,(R Z7569 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),(R Z4304 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,Z5710,Z1491,Z1491⟩,⟨Z2242,Z6976,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7754,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4632,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5825,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2483 u111 111),(R Z7294 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3397⟩,⟨⟨(R u22 Z1097 22),(R Z5032 u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u45 Z1898 45),(R Z6586 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2654,(R Z7379 u16 16),Z2654,Z2654⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1119 22),Z5248,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1969,Z6758,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z7417,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4088 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R Z5394 u84 84),Z1360,Z1360⟩,⟨(R Z2097 u72 72),Z6888,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2883 128),Z7618,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4524,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,Z5738,Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z7023,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),Z7804,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4934 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z6094,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z7320 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),Z5273,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1991,Z6787,Z1991,Z1991⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7455 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z309 8),Z4209,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,Z5659,Z1410,Z1410⟩,⟨Z2195,(R Z6925 u16 16),Z2195,Z2195⟩,⟨(R u62 Z2958 62),(R Z7657 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4556,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u127 Z1611 127),Z5765,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2326 109),Z7101,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z986 u84 84),(R Z4996 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1849,(R Z6366 u94 94),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7339 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1219,(R Z5354 u84 84),Z1219,Z1219⟩,⟨(R Z2046 u111 111),(R Z6820 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7522 u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4272 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1437 u26 26),Z5682,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2225 43),Z6955,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),(R Z7699 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z710 78),Z4596,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5798,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3326⟩,⟨⟨Z1005,(R Z5016 u76 76),Z1005,Z1005⟩,⟨Z1880,Z6470,Z1880,Z1880⟩,⟨Z2628,(R (R Z7363 u16 16) u94 94),Z2628,Z2628⟩,Z3617⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3875,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1306,(R Z5374 u84 84),Z1306,Z1306⟩,⟨Z2063,(R Z6850 u94 94),Z2063,Z2063⟩,⟨Z2853,Z7574,Z2853,Z2853⟩⟩,⟨⟨Z463,Z4476,Z463,Z463⟩,⟨Z1506,Z5714,Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z6980,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3087,Z7764,Z3087,Z3087⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5840,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7299 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨(R u22 Z1101 22),(R Z5038 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1924 109),Z6713,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2668,(R Z7386 u16 16),Z2668,Z2668⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1178 87),Z5258,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1976,(R Z6769 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z7424,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4100 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z5400 u84 84),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6895,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z7634 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z557 107),Z4532,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,Z5744,Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R Z7053 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7837,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4943 u76 76) u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1801 43),(R Z6234 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R Z7326 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1197 87),Z5280,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1995,Z6796,Z1995,Z1995⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7459 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4217,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,Z5665,Z1418,Z1418⟩,⟨Z2204,(R Z6930 u16 16),Z2204,Z2204⟩,⟨(R u90 Z2982 90),Z7665,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4563,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1615 87),Z5774,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),Z7133,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z993,(R Z5002 u76 76),Z993,Z993⟩,⟨Z1858,Z6410,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7345 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5358 u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2050,Z6824,Z2050,Z2050⟩,⟨(R u127 Z2830 127),(R Z7533 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4280 u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5693,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2230 107),Z6965,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7733 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4602,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u128 Z1660 128),Z5807,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2456 u64 64),(R Z7229 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3339⟩,⟨⟨Z1009,(R Z5022 u76 76),Z1009,Z1009⟩,⟨Z1884,Z6486,Z1884,Z1884⟩,⟨Z2646,(R (R Z7367 u16 16) u94 94),Z2646,Z2646⟩,Z3632⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,⟨(R u90 Z1341 90),(R Z5378 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2067 8),(R Z6854 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2864 u64 64),(R Z7588 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4484,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1513 u94 94),Z5720,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2250 43),Z6996,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3092,(R Z7776 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R Z775 u111 111),Z4680,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1754,Z5854,Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩,⟨⟨(R u22 Z1105 22),(R Z5044 u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1939,Z6721,Z1939,Z1939⟩,⟨(R Z2677 u84 84),(R Z7392 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31622 ok31622)
