import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 101166076067876) (lf 57349)) (node (lf 1279038238836817932) (lf 927820693310488592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 12885426234) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 828750301762093068) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209030) (lf 3424565) (lf 7010564485504485965872) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1008889885857628184) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 8265069198701746569292) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 130851279847436) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3195245) (lf 8707908152260916215888) (lf 1171471)) (node (lf 130303739125901) (lf 12885426204) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 950360687451242532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 9002812830075578630164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 116558836432926) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 8559955857719852957704) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 1044932980823097394) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335443) (lf 3195149) (lf 8707628905994274553894) (lf 1335443)) (node (lf 87421577519247) (lf 109960827043856) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926223028280) (lf 1008922871206674490) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980386013) (lf 6272640659568023879692) (lf 16980386013) (lf 16980386013))) (node (node (lf 6198790635083801870468) (lf 3440961) (lf 8781587024572645507120) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 116558433779736) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3473789) (lf 10671480967) (lf 10671480967)) (node (lf 12819194023) (lf 1135020364117164060) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 14161362986) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 130851816718356) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 116558434312324) (lf 16107724912) (lf 116558434312324) (lf 116558434312324)) (node (lf 3825508373) (lf 7822284270745919422504) (lf 3825508373) (lf 3825508373)) (node (lf 581655) (lf 6125057697579801018376) (lf 581655) (lf 581655)) (node (lf 7852564565) (lf 936856485370658884) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 134151559610406) (lf 13221568645)) (node (lf 123708011454609) (lf 139647641436176) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 7600977398250670227520) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 93467883945996) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3359055) (lf 8707718984583891894322) (lf 11476787339)) (node (lf 101716705222793) (lf 10603446300) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827939109294114897932) (lf 828737103797354504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 1071944682177413140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389073414974177288) (lf 107212584730648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1450033) (lf 9371702681051725103134) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1044957721445335096) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 792724804620124198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560988168) (lf 756683904920027152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532537) (lf 131952670539816) (lf 532537) (lf 532537)) (node (lf 9076798002143725928598) (lf 96766150443016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 6494001601647080685604) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8707691958588081111082) (lf 11208351879)) (node (lf 95119098552453) (lf 8855148807692109463576) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 8560117989505461846028) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 8781695115361749106744) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 11543085084) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 116009483894820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 6567806583544469602324) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773257) (lf 13087522846) (lf 97317584773257) (lf 97317584773257)) (node (lf 91882494649641645356941328) (lf 8855301933377975222302) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8855446076609906966672) (lf 5460866824533992112136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017742) (lf 1062942981286101034) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6789122479188201341064) (lf 8855148803294062952464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565532782744) (lf 112161729380396) (lf 105565532782744) (lf 105565532782744)) (node (lf 761883) (lf 720657313635139596) (lf 761883) (lf 761883)) (node (lf 16980549869) (lf 8707655926492527198244) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 104464611000356) (lf 1106053)) (node (lf 10478164980977407000588) (lf 1143993478645497872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341791) (lf 13422362682) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 1044923083876270092) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325703) (lf 3408183) (lf 97868346441776) (lf 92919001325703)) (node (lf 31338833174537) (lf 1143997876692008984) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 8855446073854818779212) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 81373390077966) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794823) (lf 3162479) (lf 129756331606096) (lf 43432789794823)) (node (lf 11611185293) (lf 1008916274136809500) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 950373881590972452) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 7674674278363839266836) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5704425491) (lf 13423108168) (lf 5704425491) (lf 5704425491)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 747685508200841224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 855785095008075832) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 872488965) (lf 3293455) (lf 96768163708966) (lf 872488965)) (node (lf 8191210140627843104910) (lf 112159850332176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575609) (lf 1144037459110920250) (lf 12953575609) (lf 12953575609)) (node (lf 1135030266232471756) (lf 7674593209172499939340) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 127555160834096) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 9371954879332323426328) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583339) (lf 15033171996) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 1044957720908464176) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 792723705108496420) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 204823) (lf 17046986878) (lf 204823) (lf 204823)) (node (lf 1387139474911428628) (lf 109962437656616) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827033) (lf 8707601867903835865096) (lf 1827033) (lf 1827033)) (node (lf 138554908754132) (lf 1098986071956291652) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 7231916403891613597738) (lf 11074183301)) (node (lf 1008911880453079184) (lf 864774695634042904) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 9371864829330008408128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 7231916387398939181068) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 114361155321906) (lf 7453250302387237781643)) (node (lf 6789194545579406164104) (lf 900812289282998300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 122606285062156) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 6272631656766815633428) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417992845) (lf 1144021517937393688) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416605713) (lf 9371720695450234617886) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178579145) (lf 14161477688) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 882796797167697958) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094462613) (lf 918813493921284112) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 918828887084318764) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 8707691939896383438856) (lf 5973385241) (lf 5973385241)) (node (lf 16980599019) (lf 6494019616045590200356) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 9002866885365735079978) (lf 7305658333200028598407)) (node (lf 1026915284316102818) (lf 756688304174596120) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 8265060189303468556360) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 7231979437793722482700) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3473761) (lf 134152767569976) (lf 112709673787531)) (node (lf 59926403964965) (lf 112155286781980) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 116011228725310) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 93468420816916) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638247921714299016) (lf 107213926907948) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686381) (lf 8265042151815214858270) (lf 16174686381) (lf 16174686381)) (node (lf 942163) (lf 6272523563778688778248) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 828759099197292592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822190145161576584) (lf 8855193839290336739344) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751532957909018) (lf 113261241024556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 6567707499954620760076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 7010564478907416199204) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 114360215797796) (lf 1597573)) (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 13690830906) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 6272631652368769122316) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454789) (lf 3359035) (lf 8707691961886615994416) (lf 92918464454789)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 139651667968076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 792721504877281294) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3252619) (lf 129757942218856) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 954875276826345500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523155985) (lf 1062972118612672548) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824868412175078228012) (lf 8707718968091217477652) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1946329093) (lf 13691805772) (lf 1946329093) (lf 1946329093)) (node (lf 133052920774802) (lf 138549069316126) (lf 133052920774802) (lf 133052920774802)) (node (lf 729171) (lf 855771899257929736) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 1062950677867495480) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 8707691956389057855526) (lf 1409392645)) (node (lf 106113677910169) (lf 113259361976336) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526433) (lf 16912449594) (lf 12953526433) (lf 12953526433)) (node (lf 778271) (lf 6494019602851450667020) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3342661) (lf 130853695766576) (lf 2885787659)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 139653010145376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 765699907515662356) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3506559) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040386703) (lf 1135039055815114780) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 950360688390766642) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 882795697656070180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 5829855753602429288464) (lf 10268893319) (lf 10268893319)) (node (lf 3825623063) (lf 8855364989270316662824) (lf 3825623063) (lf 3825623063)) (node (lf 1728711) (lf 6789149491433807593480) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 1062977066146562152) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 96768432144426) (lf 1006706695)) (node (lf 352291) (lf 1008889885857382424) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 9298086860234290741312) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976446263456) (lf 96766418878476) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 15944059559941) (lf 3473749) (lf 130853829984306) (lf 15944059559941)) (node (lf 8560118009301034107016) (lf 1080956277062172700) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121510062301325) (lf 936825693877698572) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 7010501419716539875348) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 286748) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446953) (lf 954849988058759198) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 14966882372) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735759) (lf 1098969579281874982) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 119307817394325) (lf 9663905808) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825541145) (lf 11543199788) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 107761266884616) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 8560054952304818077732) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271621) (lf 3244331) (lf 114360618450986) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 9371702677753190219800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 8707745985290935238668) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3309923) (lf 130854635290686) (lf 112711552868493)) (node (lf 59926672416781) (lf 131948912001052) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 129757338665068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 7231916391796985692180) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 13087637548) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 8855355976573503766558) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 8707493781512778776584) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1044931881311469616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378259) (lf 7527046280379342618640) (lf 1946378259) (lf 1946378259)) (node (lf 1573036) (lf 131952938975276) (lf 1573036) (lf 1573036)) (node (lf 2056413) (lf 8707529812508821061644) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 9002812838871671652388) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 134151425392676) (lf 1597575)) (node (lf 88521357615247) (lf 7527172381168909221904) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650863194270) (lf 1080977167783411770) (lf 139650863194270) (lf 139650863194270)) (node (lf 6241755165) (lf 7010501415318493364236) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001391241) (lf 3522875) (lf 8707746005082144538672) (lf 92919001391241)) (node (lf 57727112224777) (lf 8855355973274968883224) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 123159127523406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 10738581518) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 3375485) (lf 134156257230956) (lf 113810124972175)) (node (lf 11879637135) (lf 1144026463994478620) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 14966620196) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 114359142055956) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83572884127876) (lf 15033720928) (lf 83572884127876) (lf 83572884127876)) (node (lf 7852204083) (lf 1008898681950650408) (lf 7852204083) (lf 7852204083)) (node (lf 729111) (lf 1062937482117349384) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 1044939577892864062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 107763280150566) (lf 4630814725)) (node (lf 123708011454623) (lf 9371954874934276915216) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 7231889365801174908940) (lf 1826975) (lf 1826975))) (node (node (lf 10403029131) (lf 3391821) (lf 8707691962986127622194) (lf 10403029131)) (node (lf 128104984289445) (lf 86865311154204) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 630578720192692232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 882793497827508244) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071953479747289230) (lf 756691602709479454) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 1098994319501459506) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368015970476) (lf 1071946882005975076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759285257) (lf 8855121781696298680336) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437260579666500304918) (lf 8855446054063609479208) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1826967) (lf 6789167505832317108232) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 1071986464424575084) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 1466531) (lf 1143997876691763224) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9002812825677532119052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3359067) (lf 104465953177656) (lf 42334217805837)) (node (lf 10994736881380117200906) (lf 94561892663324) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629901) (lf 14966423564) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 90169885884436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316510998665) (lf 139651063988252) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333661736) (lf 1144001175226892318) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353681) (lf 15839518828) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718443) (lf 828755800662409258) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715631349897) (lf 7379409277394614468624) (lf 101715631349897) (lf 101715631349897)) (node (lf 12886417576) (lf 8265042159511796252716) (lf 12886417576) (lf 12886417576)) (node (lf 15101272217) (lf 134149546344456) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347548) (lf 6567833613938326896676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 129753781469226) (lf 40134926082057)) (node (lf 1384489) (lf 94568200896536) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 8707908114877520871436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 127556503011396) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 918839882200645660) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 950356289404665892) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 6789203541226405904404) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 548922) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8855364983772758523934) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 720657313366704136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 11812470832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3959676955) (lf 9297933711458680799248) (lf 3959676955) (lf 3959676955)) (node (lf 16913006764) (lf 918839882200645690) (lf 16913006764) (lf 16913006764)) (node (lf 1728715) (lf 747685508469276684) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 8560118002699601379364) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 7674701308757696561188) (lf 90117)) (node (lf 10478164980977407000588) (lf 1008885487811117072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 1144019866924613690) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 855771899526365196) (lf 2056347) (lf 2056347))) (node (node (lf 79791760605869320014209028) (lf 3506485) (lf 7231925414389403238448) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 1080947480969297944) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 8855365009061525962828) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149))) (node (node (lf 43431850270731) (lf 3244397) (lf 8781695128555888640080) (lf 43431850270731)) (node (lf 11879686309) (lf 1144019866924613660) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 1004403882979688484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 97866467393556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944596496403) (lf 1080973872671359048) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030800529) (lf 9298113863140357341214) (lf 132503030800529) (lf 132503030800529)) (node (lf 134704738771093) (lf 9002677715489687502856) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 1062947379332612146) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597587) (lf 3244301) (lf 93469628776486) (lf 1597587)) (node (lf 105014032031887) (lf 7600977371862391160848) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223028272) (lf 14227767354) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 6494001588452941152268) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 114361021104176) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 9371900836136794882072) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 9371954912317672259668) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 97866064740366) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 11476983951) (lf 1144027563506122780) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 14966669354) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 134150351650836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 7852204069) (lf 8265006128515753967656) (lf 7852204069) (lf 7852204069)) (node (lf 974871) (lf 6493992579054663139336) (lf 974871) (lf 974871)) (node (lf 139104664576213) (lf 1044942876427747396) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 6567833617236861780010) (lf 10000375941)) (node (lf 864779649745617040) (lf 756688302966538264) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 6567833600744187363340) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 3408207) (lf 104465550524466) (lf 13624270987)) (node (lf 128105521225897) (lf 1144001175226662940) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912724082885) (lf 1004403881100640264) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 1098966279941685268) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10035389090457605750796) (lf 1008913529116033048) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605737) (lf 774706001218994206) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 1062972119954849848) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438324303) (lf 801732003874881574) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560971784) (lf 79168729743376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 466985) (lf 9372026945722454507560) (lf 466985) (lf 466985)) (node (lf 1777753) (lf 7010564463514253410312) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 6789149506826970382372) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 125905692598437) (lf 86871619387416) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 138551351017536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 127555697705016) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 1135001672419213340) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 122606553661476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 6789167512429386874900) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817673) (lf 1008898686447255592) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879686313) (lf 105563719991326) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906933904) (lf 720652915320127496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974385) (lf 1098971778305130538) (lf 1974385) (lf 1974385))) (node (node (lf 7969714099905612644488) (lf 86871082516496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 9298077842039919706156) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 6051198665889813790732) (lf 1007691) (lf 1007691)) (node (lf 16980549853) (lf 9002803831672416895012) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7674728330355460833316) (lf 1138821)) (node (lf 1279072873654419468) (lf 7379562399781945344016) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523341883) (lf 1135017065582231610) (lf 8523341883) (lf 8523341883)) (node (lf 6510321741) (lf 1062937482385784844) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3424567) (lf 7010591507102250238000) (lf 110511187370119)) (node (lf 57728185999399) (lf 7379562404179991855128) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668971721) (lf 123158993305676) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 738678309348737038) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961376916589078724614) (lf 3342703) (lf 130855843250256) (lf 9961376916589078724614)) (node (lf 15906218149) (lf 13422362652) (lf 15906218149) (lf 15906218149)) (node (lf 44535523156041) (lf 1004417077119418404) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630956) (lf 8707691946493453205524) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946361877) (lf 13422362691) (lf 1946361877) (lf 1946361877)) (node (lf 483379) (lf 131951999451166) (lf 483379) (lf 483379)) (node (lf 9003002018649834406036) (lf 765699906710355976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 882806692772347960) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 6789203551122010554406) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575601) (lf 16107044922) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 8560036924712169029644) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 8781713125362212110384) (lf 7379454317793767399556)) (node (lf 101716705222823) (lf 131951596797976) (lf 101716705222823) (lf 101716705222823)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 129751902421006) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 16040419471) (lf 1135030259721961500) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 1098994319367241776) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 801730904363253796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253975) (lf 17047249022) (lf 253975) (lf 253975)) (node (lf 1387172460663029780) (lf 9371846801737359360040) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1777863) (lf 9002749773083725561864) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 13154648132) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 8560081977201117233194) (lf 13221666949)) (node (lf 1008911880453030032) (lf 918817891967795224) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 8560081960708442816524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 3375445) (lf 127555295051826) (lf 1155085)) (node (lf 8560118009301034123428) (lf 918826688060915740) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 950349690724188172) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 6493992585651732906004) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015053) (lf 92369915805724) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446957) (lf 864777994169171998) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724066449) (lf 14966784056) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194347) (lf 936839992696242214) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462601) (lf 927820693310242832) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 954857684640153644) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 101164197019656) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 6567806592340562624548) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1122313) (lf 3326247) (lf 104465013653546) (lf 1122313)) (node (lf 8412490009117514285188) (lf 8264898033328603856920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 8855355999663247949896) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 8707718963693170966540) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3490145) (lf 9002947961154144174142) (lf 112711552835723)) (node (lf 59926403964941) (lf 113254932627484) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 122608298491966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 6567833605142233874452) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850316) (lf 1008900885470511148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953460905) (lf 8855337962174994251806) (lf 12953460905) (lf 12953460905)) (node (lf 679955) (lf 6493884492663606050824) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 855780696961564720) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822190145161560200) (lf 92368640737296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11585104751532957843482) (lf 116559775957036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 6789068428839538032652) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 7674647265562168016932) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 127554355527716) (lf 1138823)) (node (lf 10551960982613777399822) (lf 8855301925681393827856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 1144026463994478650) (lf 17114341567) (lf 17114341567)) (node (lf 8389369941) (lf 6493992581253686394892) (lf 8389369941) (lf 8389369941))) (node (node (lf 110510650499205) (lf 3391803) (lf 9002839867066505691184) (lf 110510650499205)) (node (lf 57727649128485) (lf 9371810764144247308312) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 116562057658446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 801728704132038670) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3449251) (lf 130857453863016) (lf 87420906365063)) (node (lf 11879669927) (lf 1008918473160097820) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412361) (lf 1098994318561935396) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623227781164) (lf 9002866873271107174420) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5704491029) (lf 13826023502) (lf 5704491029) (lf 5704491029)) (node (lf 133052920774802) (lf 139648580960286) (lf 133052920774802) (lf 133052920774802)) (node (lf 778329) (lf 882793497022201864) (lf 778329) (lf 778329)) (node (lf 16577880243) (lf 1098979474886524984) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 9002839861568947552294) (lf 2483134469)) (node (lf 123705863954585) (lf 116557896908816) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953460897) (lf 17046683706) (lf 12953460897) (lf 12953460897)) (node (lf 1843423) (lf 6567806579146423091212) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3408201) (lf 134152230699056) (lf 2885804043)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 138554572243056) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 792721505279934484) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583311) (lf 16912449564) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 1004403883919212594) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 936838893184614436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 684626312090026000) (lf 10671546515) (lf 10671546515)) (node (lf 4228325415) (lf 113260972589096) (lf 4228325415) (lf 4228325415)) (node (lf 2023635) (lf 8560036922513145774088) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 1071984265401319528) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 6789203553321033809962) (lf 2617319431)) (node (lf 1351843) (lf 1080947480969052184) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 6789203536828359393292) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3490133) (lf 134152364916786) (lf 24740957921293)) (node (lf 1400875) (lf 11274616860) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1062926485121818636) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789159081) (lf 7674584206371291693076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 1335324) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695639569) (lf 1008893184392511518) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353737) (lf 1098994321514725456) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 11141382182) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715094446217) (lf 1143993478645252112) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 1144008871808286764) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 114358336749576) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 8707628904894762926116) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 8707908131370195288106) (lf 22541666230281)) (node (lf 11342766215) (lf 774702702684110872) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 113263120072776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3342691) (lf 134153170223166) (lf 112711552835717)) (node (lf 59926403915789) (lf 475164) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 1826976) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 8707655917696434176020) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 123156241842234) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686353) (lf 112160789856286) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 76974940848136) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1062946279820984368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3959660571) (lf 8264916043329066860560) (lf 3959660571) (lf 3959660571)) (node (lf 2064576) (lf 138550008840236) (lf 2064576) (lf 2064576)) (node (lf 1810587) (lf 9002677717688710758412) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 97867541135396) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 6494019617145101828134) (lf 1204363)) (node (lf 105014166282395) (lf 7600959357463881646096) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 13825065018) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 8707601870102859120652) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187435657) (lf 3350935) (lf 107763951239216) (lf 110511187435657)) (node (lf 31339370061833) (lf 112160387203096) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 131955220676686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 16040468647) (lf 1008919572671741980) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412305) (lf 1004399485067329574) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639725) (lf 127553281785876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954846693886673028) (lf 15033172035) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3422855189) (lf 1080956277062320168) (lf 3422855189) (lf 3422855189)) (node (lf 680007) (lf 1071944681372106760) (lf 680007) (lf 680007)) (node (lf 8389566579) (lf 1062953976402378814) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 114360350015526) (lf 9463472261)) (node (lf 106113677861009) (lf 131951059927056) (lf 106113677861009) (lf 106113677861009)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8560054939110678544396) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3457357) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 101716168319113) (lf 918821190502694940) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 1004392885984198664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040712) (lf 936836693356052500) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 13087408144) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176731369614) (lf 7084306415907579953182) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 1099000916571226162) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298226494919463764140) (lf 1098968479770247204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437512784544570687526) (lf 123156577386536) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2023623) (lf 8707628889501600137224) (lf 2023623) (lf 2023623)) (node (lf 139654554599654) (lf 15839002732) (lf 139654554599654) (lf 139654554599654)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 97867943788586) (lf 10134560903)) (node (lf 1351717) (lf 711652307900809240) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9298167925027583557696) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 97865930522636) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 8707746009480191049784) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 900814488306286620) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 950349691261059092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 6567788569145960087572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697043081) (lf 10603487262) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124826914660876304) (lf 7527136360068471586846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 15973736558) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452495) (lf 855777398426681386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307817394313) (lf 7526983229984559317008) (lf 119307817394313) (lf 119307817394313)) (node (lf 12886417560) (lf 109962706092076) (lf 12886417560) (lf 12886417560)) (node (lf 14564270233) (lf 720654015100207116) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585663037532) (lf 6789194542823244169252) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 130853293113386) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 9371720692151699734552) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3309929) (lf 129755526299716) (lf 918828891648401546)) (node (lf 130303739125925) (lf 927847081589604380) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 1004399484933111844) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 7010564470111323176980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 1597498) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 113260301500446) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762089264516544363790356) (lf 6051198663690790535176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 828760198708920370) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579283) (lf 9371720687753653223440) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 927847081589604410) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 765699906978791436) (lf 2056403) (lf 2056403)) (node (lf 1148555360443547838) (lf 8707691955289546227748) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 8560145024297365651492) (lf 90119)) (node (lf 1279072873654468628) (lf 1080943082922786832) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523358271) (lf 954873077803057210) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 882793497290637324) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432583) (lf 3522869) (lf 8707664940288851722288) (lf 84122371432583)) (node (lf 26940786663433) (lf 10201022488) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 113263388508236) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 720657313769357326) (lf 7852630117) (lf 7852630117))) (node (node (lf 43431850270727) (lf 3309933) (lf 127557308317776) (lf 43431850270727)) (node (lf 11879686285) (lf 918844280247222300) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 950363985986175012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722466349) (lf 7010591491709087449108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946329107) (lf 1080973874818842696) (lf 1946329107) (lf 1946329107)) (node (lf 132504104607889) (lf 9371900839435329765406) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 1098976176351641650) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 6789194543922755797030) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 8265060158517142978576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 1144030862041055290) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 6567788564747913576460) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 8707908134668730171440) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 8855446045267516456984) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 131955623329876) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7674674275065304383502) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3539325) (lf 13892706439) (lf 13892706439)) (node (lf 16040419495) (lf 14227767324) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 1004400585250062384) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 747687708834709540) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910035) (lf 16913031292) (lf 1677910035) (lf 1677910035)) (node (lf 7852204053) (lf 8855301938875533361192) (lf 7852204053) (lf 7852204053)) (node (lf 103367511432038938879508502) (lf 7010501413119470108680) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 1062957274937262148) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 6789194546121779052586) (lf 11074117765)) (node (lf 1008894837821472912) (lf 774702701744455704) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 8855355995265201438784) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 6789194529629104635916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476885643) (lf 3440975) (lf 8707800049377184710706) (lf 11476885643)) (node (lf 128104984289417) (lf 92362869375004) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323595) (lf 87970326142988) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960214593576) (lf 10738630676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389090457605750792) (lf 10939990040) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941055115281) (lf 8264916051025648255006) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595473) (lf 1098994319904112696) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438291535) (lf 828753601639153702) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520954929301) (lf 864770297587531792) (lf 88520954929301) (lf 88520954929301)) (node (lf 466969) (lf 138549740404776) (lf 466969) (lf 466969)) (node (lf 6510288981) (lf 97865662087176) (lf 6510288981) (lf 6510288981)) (node (lf 17114833147) (lf 8560036937906308562980) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 101166478721066) (lf 11208417415)) (node (lf 125905692565637) (lf 9297870665461944008728) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 9003074058645175894072) (lf 81000834017453136398098436)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 122606956314666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 8707628896098669903892) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 11275624488) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460909) (lf 9371810767442782191646) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609772716176) (lf 6051162634893771505672) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 11409817642) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161576596) (lf 756683906128085008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834533905444192282) (lf 9371864818334892130348) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 614427) (lf 6272559594774731063308) (lf 614427) (lf 614427)) (node (lf 16980484317) (lf 96768029491236) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 107763145932836) (lf 1204357)) (node (lf 1302559) (lf 7527136352371890192400) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1008918473160097850) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 1098966279404814348) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261111943) (lf 3506487) (lf 7674674293757002055728) (lf 110512261111943)) (node (lf 57727112241161) (lf 7822284261949826400280) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 131955086458956) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 747685508603494414) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 3482023) (lf 134154378182736) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 1135017065582231580) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1044957720103157796) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 9002839851673342902292) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013813906) (lf 9298239963929923944478) (lf 12013813906) (lf 12013813906)) (node (lf 9002984002601856041108) (lf 792721504474628104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 936849888300892216) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 9002812839971183280166) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575585) (lf 1135039055815114810) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 8707610877302113878028) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3227973) (lf 9003074054247129382960) (lf 1138699)) (node (lf 97318121824393) (lf 9298239960631389061144) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 131956428636256) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 738678309751390228) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3441023) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819161231) (lf 1144037459110920220) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 14161412144) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 828752502127525924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 1144052856904466556) (lf 10268893331) (lf 10268893331)) (node (lf 4228325427) (lf 8855355982071061905448) (lf 4228325427) (lf 4228325427)) (node (lf 2023641) (lf 90169080578056) (lf 2023641) (lf 2023641)) (node (lf 1135041812513980628) (lf 1062963872007028816) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 8707655929791062081578) (lf 13221798021)) (node (lf 303139) (lf 927825091356753944) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 8855365002464456196160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 8707655913298387664908) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 15944059559947) (lf 3391829) (lf 9003074055346641010738) (lf 15944059559947)) (node (lf 8560081976655523119240) (lf 954855485616750620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 1004392886252634124) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 6567779561946705330196) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059469) (lf 10939219996) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695672337) (lf 918821190502924318) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 13154017348) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1044926383753330726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954912905) (lf 1008885487810871312) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543145) (lf 1008900880973905964) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 8560145008904202862600) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 6789167521225479897124) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13745036271623) (lf 3162411) (lf 8707746001783609655338) (lf 13745036271623)) (node (lf 1026913085091496068) (lf 8855193843688383250456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503794375) (lf 112163608428616) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 104463000387596) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3514795) (lf 127556100358206) (lf 95117487743109)) (node (lf 26941055082509) (lf 116553870163996) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 116012436684880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 6789194534027151147028) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252850312) (lf 1008913530458210348) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 109961766567966) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 6789032397843495747592) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 882802294725836848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 9371702673355143708688) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 123156845821996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 7010429357724455305228) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 8560090981101837107236) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 9003074047650059616292) (lf 1204359)) (node (lf 10551960982613777367054) (lf 105562780467216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 954876376337989690) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 6567779557548658819084) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325701) (lf 3440955) (lf 101166881374256) (lf 92919001325701)) (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 9298113889528636407886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 855771899660582926) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3187075) (lf 134155988795496) (lf 9731956871)) (node (lf 11879669903) (lf 13690830876) (lf 11879669903) (lf 11879669903)) (node (lf 62127843434569) (lf 1099000915631702052) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 104463537258516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825623077) (lf 94569274638376) (lf 3825623077) (lf 3825623077)) (node (lf 729159) (lf 936836692550746120) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 12349341752) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 3358995) (lf 101166210285606) (lf 4630618117)) (node (lf 106113677910161) (lf 8855446040869469945872) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194036617376) (lf 1144052852273938490) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1827023) (lf 6789167508031340363788) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 3424585) (lf 7010591508201761865778) (lf 5033517067)) (node (lf 101716705222821) (lf 9372080980121890029592) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928820162573) (lf 139654083887216) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 801728704534691860) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 1597475) (lf 44531361898505) (lf 44531361898505)) (node (lf 855780697633505422) (lf 17046683676) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573325) (lf 950373882530496562) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 1044925284241702948) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546503) (lf 7526956208386795044880) (lf 10671546503) (lf 10671546503)) (node (lf 7986470969) (lf 116559507521576) (lf 7986470969) (lf 7986470969)) (node (lf 1728663) (lf 91268592222216) (lf 1728663) (lf 1728663)) (node (lf 1040503) (lf 1099005863165591656) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 7010564482205951082538) (lf 4764803079)) (node (lf 1368227) (lf 10200776728) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 7010564465713276665868) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 3539285) (lf 8707718987882426777656) (lf 42333143965709)) (node (lf 10994736873683535806474) (lf 1134999473395925020) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793800333) (lf 1098994316951322636) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 8707601874500905631764) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114910844559503) (lf 548892) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446929) (lf 1080950779504181278) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 14966980688) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 792727003643379754) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307280490633) (lf 711647909854298128) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288604825) (lf 105564659515436) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 129751499767816) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065756252) (lf 9002776810074652622884) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 40133852274697) (lf 3326251) (lf 127554758180906) (lf 40133852274697)) (node (lf 15503532199) (lf 7527046284777389129752) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8560226075896518934540) (lf 1990819) (lf 1990819))) (node (node (lf 774698310208405636) (lf 3178857) (lf 8707800059272789360708) (lf 774698310208405636)) (node (lf 11879686315) (lf 138546787074076) (lf 11879686315) (lf 11879686315)) (node (lf 114912858300559) (lf 1004393987374891044) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 9002803822876323872788) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 475171) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 9298077834343338311710) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 720654014831771656) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1071953479075741744) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080595987) (lf 8855211853688846254096) (lf 2080595987) (lf 2080595987)) (node (lf 16913006764) (lf 139649520484396) (lf 16913006764) (lf 16913006764)) (node (lf 2056415) (lf 81373255860236) (lf 2056415) (lf 2056415)) (node (lf 140204578889967) (lf 7010591500505180471332) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 6567806593440074252326) (lf 1335435)) (node (lf 88521357582479) (lf 8265042144118633463824) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 1135020364117164090) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 9002749775282748817420) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261177481) (lf 3375425) (lf 8560226095687728234544) (lf 110512261177481)) (node (lf 57728186064937) (lf 9298077831044803428376) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 93468018163726) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 16040583345) (lf 1080977167783411740) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434513) (lf 1004403883113906214) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307900154029) (lf 9003074038853966594068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558434312338) (lf 15033983072) (lf 116558434312338) (lf 116558434312338)) (node (lf 7852154917) (lf 11274764328) (lf 7852154917) (lf 7852154917)) (node (lf 679959) (lf 1098966279136378888) (lf 679959) (lf 679959)) (node (lf 8389566565) (lf 1098982773421408318) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 127554489745446) (lf 10000343173)) (node (lf 123705863905425) (lf 9372026932528314974224) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630403) (lf 8855337980866691924032) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8707628891700623392780) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3490125) (lf 101167015591986) (lf 13624254603)) (node (lf 128105521160357) (lf 927828389891653660) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 1004393985495842824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040680) (lf 1044923084413141012) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44533509398541) (lf 1144003925214478352) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176731336846) (lf 8264898036627138740254) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595529) (lf 14161428530) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007367613317292) (lf 11007164452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330573011789929414664) (lf 9371630615761105649680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544570687510) (lf 9298167911833444024360) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1630359) (lf 6789194527430081380360) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 15973220462) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7010591503803715354666) (lf 11208302727)) (node (lf 3020234789) (lf 7526983234382605828120) (lf 3020234789) (lf 3020234789)) (node (lf 8412670172896167502018) (lf 9371954901322555981888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 7010591487311040937996) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 107764488110136) (lf 81000833945388945089052676)) (node (lf 1053936882281627786) (lf 927836086473162780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 1004392886789505044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 6789149498030877360148) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 114909770817677) (lf 10940039198) (lf 114909770817677) (lf 114909770817677)) (node (lf 11216124835161333661712) (lf 7600923336363444011038) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8265082710607389065360) (lf 16376291444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 882798996190953514) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428072601) (lf 7600770206279531741200) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416516248) (lf 7600977387255553949740) (lf 12416516248) (lf 12416516248)) (node (lf 761931) (lf 6789041407241773760524) (lf 761931) (lf 761931)) (node (lf 16980599029) (lf 7010555471708161441828) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 134151828045866) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 864774695634288664) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 138551887888456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 9003074034455920082956) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3342697) (lf 130855037943876) (lf 918828891447050372)) (node (lf 11611234445) (lf 954868679756480540) (lf 11611234445) (lf 11611234445)) (node (lf 131405532717199) (lf 950357388916310052) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 7674647256766074994708) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 9298086841542593069086) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632852) (lf 6272559592575707807752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 855781796473192498) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 864770297587777552) (lf 10671579275) (lf 10671579275)) (node (lf 4362592315) (lf 1008911876090232890) (lf 4362592315) (lf 4362592315)) (node (lf 1728667) (lf 792721504743063564) (lf 1728667) (lf 1728667)) (node (lf 1148555359906676926) (lf 8781478931584518651940) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8707718976887310499876) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 9664151568) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823350956063) (lf 1008916274136809530) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 936836692819181580) (lf 1810525) (lf 1810525))) (node (node (lf 92918464454791) (lf 3359031) (lf 9002812845468741419056) (lf 92918464454791)) (node (lf 57727649128487) (lf 1134990677303050264) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 116561923440716) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 6272559595874242691086) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3342701) (lf 8781713142954398154832) (lf 43432789811215)) (node (lf 15906250925) (lf 927851479636181020) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092016033906830) (lf 1004407181514620964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 7231952420594004721684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509587) (lf 13422362659) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855301943827363070096) (lf 123155906297886) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002018649834406084) (lf 738678308946083848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 11946688562) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1089541) (lf 3326221) (lf 8560081975002093977638) (lf 1089541)) (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 15033172026) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 7010510422517748121612) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 8781695110963702595632) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 123155503644696) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 101164599672846) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892837519) (lf 3359103) (lf 13892837519) (lf 13892837519)) (node (lf 12819193999) (lf 1144030862041055260) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 1004403883784994864) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 765702107344224292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 17046683683) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 105564391079976) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 8560027915313891016712) (lf 1777875) (lf 1777875)) (node (lf 138554908754148) (lf 1071964474192019524) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 7010555475006696325162) (lf 13221601413)) (node (lf 1008911880453079192) (lf 83566776254488) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 42336097181701) (lf 112163071557696) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 7010555458514021908492) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624500363) (lf 3457359) (lf 9002947954557074407474) (lf 13624500363)) (node (lf 128105521160329) (lf 864783491727163420) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082829) (lf 116009215295500) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 6125057704176870785044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724190736521) (lf 13087473688) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695672361) (lf 94568603549726) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1099000916973879352) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995278) (lf 855775199403425830) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84122774184073) (lf 900799095143366672) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 139649252048936) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 8560117987306438590472) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 91270471270436) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 8707718980185845383210) (lf 13356032135)) (node (lf 774711505958748292) (lf 9371657641756916432920) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 7600977402648716738632) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 101164465455116) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3440993) (lf 129754720993336) (lf 95117487743115)) (node (lf 24741897609229) (lf 105557411708956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 122607358967856) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 9002776801278559600660) (lf 7449960491) (lf 7449960491))) (node (node (lf 6493974569610265067656) (lf 94568939208748) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686289) (lf 7600959365160463040542) (lf 11879686289) (lf 11879686289)) (node (lf 696403) (lf 6124949611188743929864) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 801737501433020464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822186296669536392) (lf 8264898028930557345808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751532957909034) (lf 8855364991469339918380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007643) (lf 6493920523659648335884) (lf 1007643) (lf 1007643)) (node (lf 1139548161054703836) (lf 6789203550022498926628) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 8707800041680603316260) (lf 1335429)) (node (lf 10551960965571011592206) (lf 7600923328666862616592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 1080976068271767610) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 10738565132) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3522871) (lf 8560118009296671146032) (lf 84122371432581)) (node (lf 31339370061861) (lf 8265006119719660945432) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906121) (lf 138552156323916) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 765699907113009166) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3506545) (lf 8781713156148537688168) (lf 87420906365067)) (node (lf 15906218125) (lf 927853678659469340) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434573) (lf 1062965521542905892) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630434348) (lf 101165002326036) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5704458261) (lf 13691543628) (lf 5704458261) (lf 5704458261)) (node (lf 16241811618) (lf 9372026940224896368670) (lf 16241811618) (lf 16241811618)) (node (lf 9003002017000365523092) (lf 828750301493657608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 1044936279357980728) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 3408145) (lf 8560118003799113007142) (lf 4630585349)) (node (lf 88521357598865) (lf 8855364976076177129488) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526449) (lf 1144046255204073530) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 91268860657676) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3293509) (lf 129754184122416) (lf 1006739467)) (node (lf 101716168335497) (lf 9372026936926361485336) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 138553498501216) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 747685509006147604) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3473791) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583335) (lf 16107044892) (lf 16040583335) (lf 16040583335)) (node (lf 62127843385361) (lf 14966718512) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 855774099891798052) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 684626310076760080) (lf 10671562903) (lf 10671562903)) (node (lf 3825623079) (lf 112161460944936) (lf 3825623079) (lf 3825623079)) (node (lf 1777815) (lf 6494001586253917896712) (lf 1777815) (lf 1777815)) (node (lf 138554908639444) (lf 13959954512) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 9002803834970951778346) (lf 7231862348606289805445)) (node (lf 319523) (lf 954846689523630104) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 113262583201856) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 9002803818478277361676) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42332338626571) (lf 3424597) (lf 129754318340146) (lf 42332338626571)) (node (lf 8560118009301034123400) (lf 1008898681950502940) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960662733) (lf 882782498349154316) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 6789140490831622602772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88520417992841) (lf 13086703644) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416572945) (lf 927828389891883038) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 14161576004) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1062940782262845478) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349909) (lf 1080943082922541072) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 1080958476085575724) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 104462731952136) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513322) (lf 7010528450110397169700) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 40133315338247) (lf 3195179) (lf 107763548586026) (lf 40133315338247)) (node (lf 1026915284114751620) (lf 92369177608216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 8265069196502723313736) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 7674728317161321299980) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3539297) (lf 129755123646526) (lf 112709673787525)) (node (lf 59926672416805) (lf 123151745237020) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 122609506451536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 7010555462912068419604) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252833928) (lf 11544059948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 8265060166213724373022) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 8559919828922833928200) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 936845490254381104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080612379) (lf 774698304637599760) (lf 2080612379) (lf 2080612379)) (node (lf 16980123821) (lf 9371954890327439704108) (lf 16980123821) (lf 16980123821)) (node (lf 1810635) (lf 7231790286609372577804) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 8707664933691781955620) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 129753378816036) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 9371810759746200797200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 1008919572671742010) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 6789140486433576091660) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3506491) (lf 104465416306736) (lf 110511187370117)) (node (lf 57728185999397) (lf 8265060162915189489688) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 8855446074954330406990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 936836692953399310) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3219847) (lf 130857722298476) (lf 10671497359)) (node (lf 16040468651) (lf 1135019264605519900) (lf 16040468651) (lf 16040468651)) (node (lf 44535523123217) (lf 14161313828) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873069) (lf 107762072190996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235077) (lf 15033172003) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623061) (lf 864783491727310888) (lf 3825623061) (lf 3825623061)) (node (lf 974937) (lf 1044923083607834632) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 936853186835775550) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 104464745218086) (lf 4630683653)) (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 1597507) (lf 7600959383852160712768) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 7010528436916257636364) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3375437) (lf 7674674294856513683506) (lf 9597722763)) (node (lf 97318121808009) (lf 756691601501437980) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 139654889193596) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 828750302298963988) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 89619861815312) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369638) (lf 1144052852273938460) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595533) (lf 1062972119552196658) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 1062939682751217700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 4228276263) (lf 9371900844932887904296) (lf 4228276263) (lf 4228276263)) (node (lf 1827015) (lf 6494019600652427411464) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 15570567272) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 1400995) (lf 1134990677302804504) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 8855446067257749012544) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 8707664920497642422284) (lf 876647) (lf 876647))) (node (node (lf 42334217707533) (lf 3359063) (lf 9002866893062316474424) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 1144006672784883740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 14161117196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461608) (lf 9002749779680795328532) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 88520417976457) (lf 1597468) (lf 88520417976457) (lf 88520417976457)) (node (lf 11215908654132547092496) (lf 10603675678) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178546321) (lf 15571083368) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 801734202898137130) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428007061) (lf 7084261372214724771856) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 7527172396562072010796) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272265) (lf 130851011411976) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065690716) (lf 93469494558756) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 40134926016521) (lf 3178801) (lf 9003074050948594499626) (lf 40134926016521)) (node (lf 1035920284480454790) (lf 8264916047727113371672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874309) (lf 8855446071655795523656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 114358605185036) (lf 1597603) (lf 1597603))) (node (node (lf 918813498284261508) (lf 3211625) (lf 114362363281476) (lf 918813498284261508)) (node (lf 11611234469) (lf 139646432919580) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967695) (lf 1004396186398179364) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 96766955749396) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 1335354) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 8265069173412979130398) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327135043605) (lf 78074452492296) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1098975076840013872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080595979) (lf 94567664025616) (lf 2080595979) (lf 2080595979)) (node (lf 2064556) (lf 900825483422728250) (lf 2064556) (lf 2064556)) (node (lf 1826971) (lf 738678309214519308) (lf 1826971) (lf 1826971)) (node (lf 140204578889919) (lf 7674674287159932289060) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 6789167522324991524902) (lf 1597579)) (node (lf 105014166282383) (lf 8855337954478412857360) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 1144027563506122810) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261243017) (lf 3408193) (lf 8707800048277673082928) (lf 110512261243017)) (node (lf 57727649128457) (lf 113259898847256) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 6789194530728616263694) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040468623) (lf 13825064988) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 1044957720237375526) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 129752305074196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116558232961156) (lf 16107462768) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852154901) (lf 1144006672785031208) (lf 7852154901) (lf 7852154901)) (node (lf 974919) (lf 10738532360) (lf 974919) (lf 974919)) (node (lf 8389566549) (lf 12751994942) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 129753513033766) (lf 11074084997)) (node (lf 123708011454617) (lf 138548129792016) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 9002776796880513089548) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3539277) (lf 7674701316454277955634) (lf 10403045515)) (node (lf 128104447385737) (lf 1008893184392282140) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 1004399483054063624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 1062937482922655764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44533509398537) (lf 1144021517400522768) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176328683662) (lf 92369580261406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858284177) (lf 14966734898) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 765703206855852070) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 711647907975233552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 9371954888128416448552) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 8560081958509419560968) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 16375873652) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 8560118005998136262698) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 7600770210677578252312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 7674674273965792755724) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 114361557975096) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1080958476085461020) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 14161182740) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992018976014504) (lf 6494019607249497178132) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114910844559501) (lf 10603749406) (lf 114910844559501) (lf 114910844559501)) (node (lf 11216124835161333628944) (lf 8265006123018195828766) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8855378520966094717072) (lf 16376389748) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718415) (lf 1044928582776586282) (lf 17114718415) (lf 17114718415))) (node (node (lf 119309428007049) (lf 8264852992934283558928) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532782744) (lf 8855355984270085161004) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007709) (lf 78074720927756) (lf 1007709) (lf 1007709)) (node (lf 16980599021) (lf 8560081973902582349860) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 6789203556619568693296) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 954846689523875864) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 139651399532616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 129751768203276) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3178861) (lf 134153572876356) (lf 918828891648401540)) (node (lf 15906218155) (lf 1008911876090232860) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297862) (lf 1004400584444756004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722662989) (lf 8707664924895688933396) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751733905) (lf 8855392005370522796062) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704738771141) (lf 7674512142180183867400) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 936846589766008882) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86871821664394) (lf 918813493921529872) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244511) (lf 1080969471201902650) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 801728703997820940) (lf 2056395) (lf 2056395)) (node (lf 1148553160883421374) (lf 9002839860469435924516) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p32666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183c93852878c6e105411386030ff5491e923884ca50b1f343e58678a507010c0cc801b01f94a062b887cb0f2d49fe494884d227d49f62b686230b1549ee2b6858aa4f3113c2c352778196081a93ac56d0b0d47de47688ea8ef71ba43bd91f6a4e705e41c652718b9a490c320526f835206fa936c1f3040949ae0df9269840a499e9098838a4cb07bc0d392050421498e8a981bea4c3069c917525f87f6108a055c637082e1d4c3ff40a981520024055525d8c6e105c3fd525b909a24a492cc89d08451b66354868f0db1495e45388eea4ab1d643ae8678a4a71d4c3fc5251831a48662b39218a49f1f043ea524d8e921d3433c524b8c5644c44718929109a44aa924c3c50779486e317921aa48f24a4471521b8c82238c494884d124e486a922c1fd021e08928a6c38b2299487e2e48567243d223e453888ea487108447588ed11454906471923f9252249a91ec7bf247718bc3da84050fd948e631787b5081e1fb291bc5cd0c8148d63f69233924e24a444e8420a46307e43e0863103560e2c20483e91126247442782109237247448d522f8c620ffc0fc8210a45b247c467857ca4572394898522991a623b449187d4919b03543808e0a9167233448e88b2a44f0e2c1f448cf9226233a912c5670b8a15f48ba9130a447246c910c91d1255487e2be81bf243b233448e8838a43708442d187eca43315f44678913108a081290bc7d50c8245a68b4891a90ab23b442a5215a2d60812909c91d10854846201913f241f1084906c84d241724a444e52098f7e1f52903c1ef227e48161029203909a24a4420473d8c661cf2900c1fd044d097e01c825e90c7188c22785888d6f01f4431891510291ad635b86b50b81019e12a86b700cd47fe02180fc907b23b441e51fd85620f628fdc6910dad47e63e883f2a3ef1a3c39b51f584ae02ec17e82dca3e7052c07a43018dde02ec18082dc920f241c42d40ff8fc21a5c39d40fb81f6002c07f51f18d3a1e9a8f7c6e723d547b63c8911e8c8f16ac2d68646a3d702cc16a51e98c3a162a8f3c439096e11328f2c4e510b1468612c91a0915f238445751e3a33621628f0c4c909b218121fcc7e107f1477e0bc91dd808606628edc6e50e2147662378024a3af02c407151d5887215dc22551d390b6241c1ac51d184b2006c1c6511f84b2447a8e7c0af025e036a8e6c5d30b81472e34786d6a393012c2c2819e8db31dec36c406780ce09da8bcc04b22f123e648888f8901721c440591949007200c00351c7825e0d5a403c807000d471637b8604a387244448151218fca1f7c891435fa3720d7a345c4390d1615dc226483f84a64482409c813107d119621d8464a383019c2e0486d8e160d64483890084cf094c022830904cd2016372825110092086436891511510d761ae8821120f245c43c4805816212dc38688ff100a21b416a48119022241a8cdc91510c50b5e05884b723360b5a8dfc253009a1a8413651bd8d0a10e401a84b7089a1e7c388486787820d62405c80b10cd23ce32c881111e546ee37586ed0c0946e6431891510ed0e4e17b82532372197432f839300360b728dcc25304de002c00683930cda0b728cfc253233d46de432886f922e21ba8dac4e5103d465e1299196a36710ec02686a108c146c621d804d0d42118a272c91510d9137e27285ef09bd46be388890581c6209648288e1104946b641191ab922222b28d4c25304cd469e129804d0d4209aa8d2c90310bb244442e51a38df2031c16e51a18f220e4a8cfc69f0f220e4c006826ea33b207c45480e3032611328cdc70d233321b448a88fea32f0e341c7800d0cbe09ba39ec61d0ba2192a39cc7390cba1cf28cac25100ae09c28c9c82d232324a4426518f8d521b528c5c6990fcd46263c887aa9437286c8c591890a42142c5174a1ba31e462450f850f1435463e8c78c6b0a2231c28c7c5290a3a319a8c6ca330f3e28fa8c5c52f0a46145c64151899446289c28a8a18a30f014c3528270a30b2e5435c8bdaa3070b3c16486950da936ae06386048c8f18cc32387f90bfe13fa36fc6330bae155432546dd8dbe196c36e4da7850e09ec6d34d83a306360c1cd8daaa3070e7c1ce8d7aa30318cc29a84a30a0145fe31a915ea2fb1bc43b0517ba28e08b424dc1fd0049125624d85ab092945e621d85850d3a1192378c6f30de218128bbc5db03d145d647286c5923a2332361c6c50ca61b0a064c1fd019145ce30a857b040645c6467916f922621128b6c60f040618fc8b5c84322d324744725167893e12ea8b2cf31056a3db28b1cdf7056a37f23fbc6370b821fdc30251618c6a11ac25185330a01457e2358504a2bb11ac319853b0a01456e31985470c3e19228acc4a309b5455e1ea8b3ea2ab36bc6de828b1b7d454e4268929106d45463f6914f90aa23b4498514d83e60fa20f5c6f90c0907860f585af03c1452e06282dca2931b9438547478d461b9c3a35147836607ec11651458d221b528a1c71922831cac33c513f8c6207bc89b513d87820ff41c583bca27716ec2d6809f092d44e61c583aaa26f100c895513583c60794899c09907b144c631585c50c121902897c3fd071642fa896c3c507822a42895c1ab042144a631585310b9a1912893c60b0c56149c892c5cd0c79448e05c80bd0c094486024826ea23f05e41c8511d849a097a88dc04301ed) (ReplayFast.packedGroup 6 0xf1c5ea8bd1069e15ec4218637172a249c1a88bed255608cc5a383ff24fd249e1a78bf090872e541e3860f0c562f444938bf125de109c4fb889d113e228c494891d11da213442188eb24da18f4320818117b616649aa922f168d249e1a88bf08af70d3c5ea8b950af6249a53bd28b0381249e5e8892717e925be0c0927a924f0f4c3e1840117e229e41a892350b46165c995457b8af6249c2ec8bec924f2f545ca83c717aa2f440f9857b069e2e544b78bf50c5e1f0c2008bed17e218cc3108351084e48d444e85a31252483c4938b470fde08cc3a0864b0a762fa24b7cbed0c422fd431986dd172a1f0c2008bdb17e21ae41a892350b46483c5a382330c963e647b88543070d22d63e487c70cf115ee5ea863b26962e52282c9131169107e2b3818d24da45c42bd434f97aa2e541a785a90b5a107c3e29252883f170c28285d7083d25b6477926d1097229c42545058a0a25b45e88bed0ba20f4c53c896b97b62fac03c8615031a06ec933926c8a0b170c2ec841fa6822fb21a7cbd5172a25ac1e98505269a25bc20f8bcd03e6464c1a7441f92de0f4c3158bd103e6464c5a383ff083d25be9a68bed17a229e45fa85cd247514165ca8bd512d60f4c4b792710a0a44ac5ec8bcd168a29dc2e78079034e07048a9922ea4e325b45f6912b8c424ca24b7d19312dd27ce31092ae92df2e545ea896b12da18e41e98bed0c421924957854d015203ec4fb8be114f201cc06a83df1ad925b61e98bd114f249c45fa496b97aa2e54895934f26ae25bc9a68bec869f4d345e68b4507fe18c44b6896b0f8a18dc3a987f90f6e1ee49ac913713e60d3c426496f8c562f445a381f307fe0f1c20fcb4712de25c43e286370ea61fe43db87b9226e4d6442689f7069f24a41a7841ea6b3155c1b987890f0e1b3438a8678a6af2f548959193269d4d560d7822f0136078a9a7d34f17294d4e0f79310a6a31d548af534fa6964d3631092c2a6972fb45e88bf50f86100491d8597079a48d2986c7c526194d263e29348a3271f1499a512b97aa44ac5ca8bd517a207cc5f686330c42192499685590a8215345a3863107fe464a9a3c9290c5e249c3f653458c664aaa895d3450a0b1f145ed8bd103e6183c31583fd266a2d1c895884d1252238c94c93470a0a27da99ac6370ea64cd29a4c63724a54d1e2e5860f0c5618fc2898be8a68b2f6c2e5934197a22fd491dc60f0c561f0c320923b11c548863e1862f08164d02449d22111254d0e30787c303e6103490dd21b0b32165c8a853418f6a1fb299fc841267b24a4448933b8f86102c8a6533981aa381a99bc22f035e18e41b9811702da0894042808f03f6126a957c633046e4aba282c6370ea21fe42dd811b0a094cd620b87fca66718e42f98417044d457e31c915ea66303bc012515f824e457a997c5670af54cb631c86210bb208cc32645878b0e49e42298736a657062c97f8426a65318cc3268649264f156412143d387a629e2992c6152647063490f527fa4fe107a990d213113d3e665ca8bf117d20d448c287411ee23e6418e8fb2a32727dc5f48be1069e041c109919325f54c7e30a92eaa63b08f436f531b8326081290cc1932431203600388e110194c6630781ef252f18c494b53178d1e19e298ac1a7037d162e2b686250b154c4e04d855702d92f9606a8be4a62318c4207912aa61f239448e8843040d4c361fd92f8a617176c04d816f02da02dc07e80470086124c984c5bd03c54c1e77b81cf21294bde30c92f691a723b44694833914e20ca460c92911814c1637886a90ec14c0e5ca834f2129070e1a8834f13e906ee0e1859903754be631b92f8a603179c2ef8204a5ff06fc97ed28b114149e62b69278a5f70354288814290c715b443152f98ea61ff297bc0d504154bd631387250fcd4bce31387e6a5e3114c2c352ef869e109c45188ed11d6190c89892990a1214c428d852717d62f6c5f88be917c21894227872522b14ace2e492b2a2ab409c1509154a5db23ac47688a3084d4bae0c68204a41f18c490752e987fe069c906c421241a48ba973c91b113d4b9630d818b24d54b8e93381bea2df10348a8c62f22a120ee30c80d5107645bc10152358c5e48d2970c1f325414b7e2518604a5bb1e8c33c52db9082081a96cc84911da248a8a8d15104214aee31b92baa417482c21152d7813645da96ac633255d4b4e047808500494b463e09228a59f0ef41f4888991124b3648e8892a597159c2218578910f24a444352c98eb24b1a46bc4690b4b24a446b85a4a58f1edc3dc8678a58b179c91c458b8baa162a961c6330aa6175c32452c1914e229295fc92f118f243446352bd8e4a154427052bb8f8a1fea95cc07503814ade06a80751ad94ad61aa8426a56706340df52898c62103c94452b181aa382a957c5590c9d4ab61fe8420a557188432652a9874a06f231ec5cb0a5618f2953d123004914162a28504a54b1efc91c52a38c3e153432452a18316081294fc07503794a7638a87c90fcd4a6e34a8268a5131efc944912aa533172c296863ea47724a4493923aa46f183c91b51e98ada47a294bd237034e23bc1088857914e215a94ac61f0a9e192a949c3bd1117244c44552918c1e173491b928f837e4a36473928b922620ea944d14f2471483e9078210a4671014919923aa417482c493441f913a107a938c4010c5e)) (q (ReplayFast.packedGroup 6 0x4f0608e81210049456629b9158a77f09cc03453bda48e18fa9ddc09903c14ee604c81e8a76f1b4c2ab8383092a0b4402593b58d4211929d9c5bf03d123a646388e8a763168427653af881207e496d53ad8bca083a9d5c46b0ac14e0e2e986250e4a1524431844f27054ea62dd8506a74f231c49787f0a74b103447553a3808e11820dec1a7020e06f49d0d28b10a14e7e2df8226a653063c994939aa73b141423f539b8c26063c3cf857ca73311040c08588a72f17fc27140418082028a9cac0cb09c54e4e25f93919176211a92ec7c524b9204e40992b2a71f028c9c6c01503314e2e4638852a71322d43024141820205029c3c2c10f154e162f284baa707136c26f84a72703010c07a521da43a06ea9bfd143094a136a988c5e30fd54b168c8923f22e74b14988516d8ba245ca462c01b0331204e409893290a32144462916ca6db103c9b69238a6fb168423f537b8026028a4b7c79912dd1bc637884fd09514de60d483c503814dde25384dca6eb11a427653738082117a9b8c33110014dbe05b80fca6db24c442a8214a6d7046c0b653698fbe18129b3c60f07a607bc9b2c8e32322083a9b1d203041d490692083d2a6c3110c99784b926bf22ec468535d91ca18fa320c61108861904997535b836600929acc7bf0fd94d5e3008506a6ab1a742305351894613fa3d7c10108d213c23d4c7af0cbe1ea28bac63f22ea15f29a7c1b302fd22ce459847ea6971f143fe4659901a19629a0c76509d54cae30d924ea65348740de53038dea0b72978c04d25df1a8413752998f8a1fe2948d1c30ff1499624f84eaa4a3484c480523b8c1e4aaa912c4b90bc61f5a90cc04b08c1202640480dea3d7128c28044c5898a18128f3c74109d54676349845c901320244115187830249f28bdc03d008216228b9c61d0c9145c621c919ca2db18b491d4da78baa45c22c3c56d0b0d24a61e7932a85af1a1c16b491d8c2a486248bc62b2521245631892649227185492849118c7245ea486c56722e5242e315916c9213182491249018c364a82402c2eb10090d0e1e0913883870d0c0e148fd8c564a6212fc68d04bd23c612791ea91db1a1c8f348e1850a369a453c28d230d084e31882128c8b18ac3224271849e09c216ac25105a90b6612882d8889310e4224444b8872112a226c439089913b631684ec8afb159c2be45798ace15e2321c62b0c851fb631787ec842f18c410b420f8c62083a10ac63104291fbe31787ee8fd718bc3f547f38c5e1fca278c62d09e113ae31684ea89df18b42774899914e2262442c8a71109236647688d8909323b442448099222202240cc9111031201e48b88069157245c455485b922e216a46fc917120122ee48688ba90632434418488192262202407c91d101d22e648e88b890ff247443f4835925220d20b9c92902e5224649488909137226c48548dd913623f2458c89b116120a647088289037238440d4803922a200a46dc9151211196647886588bd3237c2f448d991ba17a241ac8d90bd1203e46d85e882e720d40b94007901e001a404c809000d45be3e181f922dd18f6315863ca5b706ac108c63104214aae2e6863f8c5618fa951c01b072149e62e9862324f14a6e0d782268fe318bc3f851378c6244da90bc625242d4a563199294a503176c9aa453d8a7a4d42900c639240149fe12092d4a4e7096493952718c6e4aaa345c0370d1547be12891eea3131a7c8c4426f84a609ba136c25304d9117621d845c88c710ec23147978ae21e5a8a5c257229505fe2b9817e84d3094c134426b84a609aa13bc25504ed193e319864e8c9b18cc326464b8c66192a324c6330c91163e2b6858e8b1315b42c4458d8ada1632254c43f0951117e21d845e88c310ec23045018c6a1402328c6330ca111ce21e847285bb095c16e45038c6a140a27fc63509fd141e31a8506900318dc40047f98c6e1fe23fec6370ff90e4612c8390871b09641c6438f84b20e3a115c6390455089631c8224844f18e411342298c7208a23fdc6370ff51ffe31b87fe8a8f175c2a352578f6e4a02180c2570601468e12b91a2a2b7175c8ad51478c72451a929c1ad03c508b631c822ca48b14943809108a477083c2f284eca24b173431581c1251a449291bc4a309c148be01d80a0a45b199c36b52178ada1e9497851c38f4a1e8c92651858e2a4b1a8b8c1e503d2065496951538c7249123bcc79f0ef12136426892925b5151e319861f0a8e192a456d1c3115944ae30d926c87bf1e7c1ef4f9983de4a225ecc923117b23b445e47798ace186c3bc48d391a6248a5a2c633254525ae0f78204924f1efc30d87d4921f18ac90b47798faa064c9164641916611f22bdc62b246d043e087811300490f7e30d921887a718ac32043c7a4d206ea1a7c779078e2f545ca83d317a20d3c53c8bed0bae17444b5434f97aa2e541e383d30af61de45e881f314f20f7c31b8bed168e0d3c95543df834e0ffc907434f8ef22fb41a78237070e0f7a475c631034e08421efc77917da2e545ea83c707a608dc1ef89f6914b18540c6926c87bf0f7c9814779878e0d3c5ea8b9517e20f4c3158351084e29e44529257246d0f1e2bd834f17aa0f1c2d685c30bb2176c5f687c50c6e2e54315860f17e20d4432088eb11da228c487842307f620045ed91850e7e14ac3bc484384a64a6a1e3cbd5172a) (q (ReplayFast.packedGroup 6 0x3f2aa8cc5bf0b5a46a401f804903c5542e307818b078d53ee2d695032a164b1c00c94faaa2f448c94880f4aa2b49d40cf5513aa2654547f883a51d9954561d183a11e01544e85d8ef9074e3f9aa88c5ad29ba49d434c950aaa1b543470a82e11c85543ea708f86aa1b0b9c1718fd8aa17008401192c6aa1338cc82182ed1f95541e34d8268aa0b010c0cf5503801e004496355018c32036410454ff8c3a1744326420b979a034c50142018402178410554fd8d561eea4dcc9b90a4e14c454c49b9937214944da54fb8332009421d85888e3f189438f87a50fcd53e6305863ea9ef105408754f58c16149431f54f381f6383aa78c0490b1d53be024804d0b1119d6331800f0cea06643d3927aa9db507c1e95185a38646143c354eb8a921c943c55347a68e2392a74c60d0c7d539e2f184eaa9cb1e44a71c6970f4d537693a94dd24f551ee093947aa9c30e3c3ca87930ff5537e3d3869d0b1153760258198a827103ca099352a9b7158c2b088638ba6218aa6cc6650da94a4602180470b11043ea5e810ea30b1f148c29290a38b0b748d191c4821f043c24dd4bd045608a40da849aa9af4b1c3ff54d58222045401240878122021c012430d808a0c32a69d28525931fec96487fca8c714b4a3154d1a14604e473b54cf846a5282a0ac1ab03de103ca0a8210a99b1f0c94754cb8b5e16f424b54c989b617fc97a54c785de3f3aa62d4bd0719530e91f922114b1530633687aaa8e30274a3854bf865608b2a5ec1fb0366089aa5dc79f121152e61c58b56a8f3155c0b7534f83f64d3aa21c1a7288549ae2e6926aa2831ba48a0536188620f549b0947881a32ac43cf8f22800f034400354b78d7e01f440d88faa96b06a4a2152e38316183c97192e0a96713dc2b054b1807603daa57c49f09dd52b62ff87fca9571d043f85361a6c22c940c78a54a6c3062c0c98aa0a6b706d49ad51e78a42127c23491e6a683148424f934126c152a608b8228a90f187ca4354a783de23aaa52d33b259a24ac91054a38a86193aa50c411293f045c115549ba9361934a4ec5ad0b5e4a1aa4dc5f30be210549cf9499882a1feaa3cd4791d89525e39f87f8a92b104411548d78c5a235aa49c7530f0920f630f883ca923175ca47c5550ca1523624f880ea917063476253238c2a06a49915489909a083aa43c54f0c9d520e3809482a90b035430c8206a9071f043eb54818bae154c328547f88863eaa90fc18f243d51f63368736a8f712a43025425a84a085a2bcc611088615e2a3cc3d50339236646c8922837b11a40de5229a45215f2a3bd46d28eb393c173904ea8e7217441152d18b92184c3cf92d1273551c63698557092951be2d7864ca8db0b841768e3ea8d7199c3d554698092519e34f826ea4c710247be48eb834e498c475546580961192a31c075224906f603a81bca5271f0c9495461835606a4531448b891612042e0545f8d5a1aac2e0545d95421734650545b8d3e1eaa9a3c8b9097d4a3e9a3863e861b1a6c186826ea24f4a3c893545988864cbaa2bc91f0fb1487e309921ea8ab15043275293a5261fb2447c88f126520f62a6864e837f20f40df54538bae1932a28c7b525274a4c496544f835222261c5840b0f6a4cec44483bc90df21bc43c544d83e6186c103544b9bb635d409c8e90a89314c432154478c1e25aa972c3c525c951164269352a887062c48b544190221c32a1fc70d2333466416a5421831650828acc72522b14d1e9a388e2a457491ca0c4885a42648aa0d0c6270e4a136a0cec1a1001a06721d5c57d11aa22141d5543da3224d4aa1dc073078d2036406885f2239487e0d4879f243d50ce0d48916a84f1854a139130a8532fac5ea943328522b82a1cc5c726c150a653c818d0c2a08e45a3942917a150cea198beaa2e745cc420400781aa033422488b1000d50de02280f4a86750cc570543581820092a19cbed14f244c447292130c2a06349368bd0a863049c28348f391e601b4003542f8f7e1de2a16d12b285745ac2bd542988122452a13c8e5242625aa3c4c5410eaa1e22a12d38b09e1487e1e2921ea84717bc3245421878a06faa0fd2c511c548be02e922ea83b10fc302541b8ea61ffaa0cc6090c7d505e3a884fea82b491c8985413a29e1fc2a08c79f249d503e209875f0ffd45ce8c893ae911b10240fc88e323224b6a445c88d111621544969172a43707e420687c324355036022826ea8171b2c3688678a81309cc164540788261feaa02d1ad08914eb608393ad09dd500e083820ea74b07e49d25401852242529ffc8b110c11d6e84d85771ded1d5e3ad87570cf14ff693d92750fce065c230c69908c14fee221819312194fe60c98640a7db1fe43fd873f07f64fb427853f783fa047c11253f5918213b29f9c1ef04214fc623985c0a2df06ac8b7535f820e4dd22bcc57926be13029f7c7c110694fb6464885704254fae420919111824ec69d8820ea7d3448c07a52fba5f61da425f53e78d2245149f2c6670f4d4f8e34e845ca7c306ac107489987d2226449253df894e138a9eed16b07a54f6e8fb83d28f1f1e3c3d353d9816e03d29ebc46b09fd4f568a98da6a287450c45a87e6a7a7178c25f53d192464f3e8fb8642a30b1c7c8c253cd893e20d29e5c5ad0b7e078a9e4c7250aa21e2a47fc80311fd4f1e34e8462a78b11a493253c3845a) (ReplayFast.packedGroup 6 0x195c386544f81620b5294ac3c5289d3fde2088ff6922f062c1e88916a16f176411e92949fef08d4a544ed39da63c247fb839b216d3faea888c6b0a26320a77ec3a1072e3f62769ced31dfa0e847f54ed3872a0e5c7695529aa520e841cb8feeaa533fec1cd90b898cf1494633551f8a1e14546344c678a3214ac63355118a1a147c63854fb9d8a3cf41d08f94a9d3115c26d53898c4e4e222bcc5c70af152fe2e585130c7d52860bb80bf004923a62e594e889d714643a085950fd6165c2cf863f11d213aa2cac92f1262231c8fb84eb0b2a18fa9d3c74123ce1ed49d3545b8baa023c0cb81e2a51f183c92183d2a457172c295928e9f731bbc34d82fb0e6d3dd67dc8f750ee63eca8bac2f9008a03f28a0c3c3078a29ba834d06904fa0a546d950699b8e09fc8174daf801e007431380fc9b47368c1498287053e36826d1cda305320a046d74da3a942368a833c00d01ed41763a8855d0f1540ce1b780fa979327bc56c80d5179140ae0e680a0a03f17148ba501d906623ba7a3c231044d3b762e2922a9c4f14d43244e25847e4d126e1c69f04d127fe6e180d901a627fa6e1c9c301ae2ba24b3c04523511d669b083dc87670fbc1d9926b0eb20ebc1d6901f1e8e10c495d85b30b7e16b43e287fd0c6e259c1cc838b047625a48338e27064a40aa1d9c75907de370c1d983c514f10ece6e1901f0eb23d1c21994e107de4aec3dc87b70b6616fc3e287fd0c6e38941d98edd046a417480e906901f6189c8919033001e03d280ec7b90f6e16fc80e8255066208b40fe90331c660bb41788fcb28b6415a819c0fb01ea004402291412a3538962d987c50c6e389481990551cbb02ec9814e2585c20b947f4945b2181370e80f87591e8e10cc21894e107de4aec2d985bf0b5a1f143fe8637046208ec11f90671b8641a481983b31cba38cc1928e24a067395482a82f12a621f948604dc397a22b845a389f717da0f0c0f981ab0812183c5ca8e55027253ec6e185cb013e2f6a80fd5110eb13b761e28a850812298a72ec96908122b0406989e292d32bcc0698a0692cf0e2c1e28a848eb33d1c219843129c20fbc95d85bf0b5a1f143fe896912ce41fc8458f89076e409412a83311d3e3974a5c840912f61d7c3ac8c1b258e041c8c58a07184608ec0c995489cbb10c42198e9f20fe08e411a823120ba08b4a92954503da183c5428a070b9a062c1e380d3026a242a4b4cbd1071642d42048b47047208c4a8f49679e8e10c4a7083ef25761edc2d985bf0b5a1f143fe8637083625a472e83b712ce08d4118905d203e3b7407d86272a2e40ca80fc3e3203d3b7671a82ed05e23f34a2d8edca0bb1bd48a594be92cf4aec3e287fd07de3d1c2188e5d0c6e16cca708969083652e44b3823b047e54a272ed55520ba3974aa6c6f523e9259e2048966aa5316cc2df85ad0f8a18dc12290671cba10245038753069a30aa72ece5d05da0bc47fa945b21a9540e1c590bca9f704bc09e93bd041d41a617282e32a1a516c72b506781f6189c89180f50076010c0f3502ba0560b8417282e31c32516c735502ba0d238dc3f082f120cd3b768308325206125a6aa790530dea47d4a988e530fca40aa4b3cedd203e553c4b38968a03f0edc80f896905c20b9417195031ff61ba43f094fb1ffe06741cf8eceaa0754a40ce945b1cc63c2c022839f04de1a7c872545b8dd21a6ca81826ea03f0954129896705c23f0a76ecedd04aa095c80f83b720a53b763db8edd20a625a4819952929f63f3437482ef20c140ce0ce8ee3073e0e6c831945b1f993b762d987c50c6e1bd48fa953129f60c943f287e32852067476e83b72a9940ae17890b89dbb40ac819839f1db9555617082e505c6554e7fa90d5061a3972aa8c3e320c953ee2d687c50c4a462ca7d554f85c20b941718fe721720c34729554da1720bc472955119e8e10cca709097075a42224b4d42912d25442aa5d123270155260ce8eecaa8f422484a8399072e0e548598ef728d23f928c5c6250f4a462c93a5545a0fe422c1f19044aa1f20e49098200a9f7543c00f94fa923b07cc48e535da4264d72aa1c25304ae3f5aaa0d21507a540567ea901505ca3f8aa9fce1d202a0bc47f1553d873a3c8aa9dcfe51c3e0bc480b553987c63d92a9bcf952a6b0e5479e5533a0ca0e547eb5531a3461bd4a97d14b0c0954ae7eb839d05de41f43f09078aa5318942d6825329de09bc32e86612a1d41ae835909705c20b94171900921de0c347365527876e40d2a8cc09501120092a88c7592a1f18943e292c70f4a54443f354a1851a3f027a3d50f07de3d1c935c38b17a13d1e3e287fd257616fca878f47071608ac198831f0ea65284a948a07069a3dac1db8f409e8f543c95d85ad268a54941f787c50ffa52e47a395190ea654a27c4c38b15e53d1ea5c87fd1e8e10d41df81ab07162bcc542860f03de062c9354f47885e549c7c483af06363d1aa8cc5bf0b5a546421781e5030254aaa96c2b7235154ae1c5952a92d7183c8b9896aaa5706ac579860f03de25ac42091910422549e1d683b706363d12a8cc43507aa5464a935529871630aaa93c38b173a0d1c12e8f28aa4b0e2c6135523a1123fcc17790ceaa431024861551f94f22b845e88bed25c706a42e692e2aa37546ca8f908505c23fbaa8fc2e505d23f62a8ec01b033d546e82b904305de)))) (q (q (ReplayFast.packedGroup 6 0x1eecae356278cc219a436a5625a8be1b52b11c6630cd61b5ab10c6630cd6095412986d50595587e2f184baac3b0c841655479813651e29dac04d27694dae29f936aac370124af95619a8be472ab0bc5d123d24d5448956158e0a0d3406b8e4ca8fb197ca3e5613a3461812260c6ef05b912f625e85dd09815846204840f1851583e16882c90d5e4512b06c69b04d94f9634893e50dad582e332873288df11bc0468496ac1309cc16656078cba19b43d35605abee538ab01c05901413e467c88ebf0372366234ec69d008e1192b00c1a7280557fe1ca8efeabfb16a430255fb8f225772afcc6970d32163aafbc65f0cda1cca9f7c63127dd16562ca87f0abeb1434a7c53b7813a4edaaf9c69b04dd57c608d917eabdf1a7c13655eda1d210c47df55eb81820cf2af4c6a128194d062049340abcf45a492755e58f523c32af1c2e11e791c5e38b8678a0bb41743c2414180d6050260fc107183d57862868c4ca757125c9d58494abbf110c87b55dd8d3e1e9aaedc5030a0e11ac2b254c18cba530250fc51f143d161e2e98586abb345ec0f155d7880a0ff45ac54978f62525aaeac1c306922e52ae9c49f020e083c9c584ecaba30d441a58b94a7a71f5c2ef93d2ab9f1c043e955cd83f2572e1ff95a2a50b1b243679284ab930b7432e826eab8f10f42b785c0ab8b039c0768024a4a717540ca9252ab87437487384b71ccd57062d385b503c5405680a95c105de0b8483b55c1a15a0ba482755bf9c9e15dc6f35049a0920bc4171906ca09342641759048ab7b197433286daab7706b40bf55b98b4e16d40f255b7836201a2adac115277f11bc9df55b3aa0e09a434f87e6ab63373c8768299201156be6f88de305de379aacdd1a306761d543a584a8a61316ac98455958136566caca44998932124c3498464ab5b016401d80a4945b14a4292850f1459020e49592cd07d102062b38611101d0006040800101054fbe0fc93eeab5706c404581e2ab534d142d6925ca8df08a411585f328dd569e3e287fb259216b48c555a58bae14ec325552d8a86192c2d585af0a02180411254598c225162338c66b04aa095c3388761066d46e614391b89793183ca7649ff93fe2f22a41c61729054ca62e49328a84306a4a10536d83564db25a5c4051695513e171944e9fd7319c7f5551f8a32547a815c03d2055407e304901e82e715ac0b943e78d3a0f9a917c2ad245d389e30f8e269e8f06bc7a35175817645d29cdc03f2a59097e2e4939a849b093412f48ed806a23b2489c5d1122538962ec8e24a93708e4a4d52178ba6485aa73c74129ce1fbaa13c193284d568e92d8212ab4308fca7f51cd8f721edc942924d0ff91bc62b691cc8187181406186f0ab3f0f7c2f3877889d71f0c275559d88260ecaacdc6690cc21b6c6d186d6a4531e7c9145599893e13aaacbc5d10c3a49d2248c43b087a19a433085d70aaa1244249809d0dad560e2098434aafb10ec33986610baa1e9c93a51038b8e2652880d101213a1da48814ed7aa263c341ca8ed69b47155cac148e19b4655f44708fc5052236caacac43b087a176c24b5593881a1fb4ac8c5a30421563e008801f01ea03f4ac6c5510341562e1ca9589ab0e41841779044ab0f0b841749090ab0b14dc0d0c43b087e0682ac1c43b087a026c2ed8492ab0310ec21f86270e4a138aabfce451cc60b9471a5417887e10f4a0b557d9b4636fc7ef827f204d55ee304930f283155b615c956ca68307e476e52e1a47645ac9704edd9dba0842903c1930c2a481a76dceb5073a3ab2766ceeb1d9a09ec76d464188d218642e78443031a4cbc32088cb11824d02489c61d0b110f9e2c2846287cb0f9c2f383e48fb7172448947d38fa6177c3ed55798bb249c29f0c8e323224f82abbc643248e084aa0fd41f0c8555d62ef85e7252d229e3a7874b0cf1093e12788a6a45f0564917557382b603d2ab8c25705ba19bc012556f801e03f2672cce319ce0b84672556d8d2a0114135556ba5da44c2678cce319e20bbc6734cd99a460b9c66c55699a4e0bc46a155679a5e33641718d22aacb1a5415f803f04d5544615995649a3b02641234cc38cca1cda593c2e32a212bb6576840b164d32fe35982769977330c65d8cfb052a32fa65dc29b051e32ea661cd271a060a446614d1b8d5e09da601cb4b18062d9267accf51a4e33ec13e8d1a99eb559c67a828f1a39559e141827b1a0520163438804aacb1abcab1c05d04ed34a637282d4997b32f468d8cbf04fe33ea65eccbd04f60a1465d4cbd997a0a4467a4d1f89d21d1a686cd291a1a33d41498d1e9a1b0a1c13d8d0c9a5333ec69482811a35471e028807c920f241c8e3516f8f6a45ba90dc60d24352d2e207840b16951a9e02986a698071024601556181660b52aafc6e705a95576095835a80af015c13846a78d4e09c238ec71d0cf1080e0f7860f04052ec628d8531176150662e29418aab74c3c32155598c6618e412455578d7e52a646e886aa3cb02cc802d4a906ad36968f282d49a8336946a08d270526340a6e6c5d90c9936966d28d29052e33ea6d2c28f053a34321ddc3bb052e0a546e643bba00a0a846d243b98776168c1dc40dd806a11248d680dc805b00b488e5555a34a1c32a88c0b12a215526019911caa8b121c8d955118dce0d6ca54c86f05a946e602b86a506b646e413846538ca6) (ReplayFast.packedGroup 6 0x537e2ea862329be49f2b8ec2f72dfe0e4400d95c8ae3700fc34a826cae3302bc06f571780ba0a9c05357159fb63fe41438fc2ae273ca4796829d1e695c46767839f1ffd5c3eb878293051e3e3ab87cf71052e3da2b86c6b527e15c2e20d912cae13062c48a5707835e08c48bb53b1918246449d857058c16149c32157038c5a182c9e657018c4a1f143f3568b9e4643a41d09018a62305dc0cc52fb8ada15c43d644ef89e213bc2cf93108bdf0464a9682370bde17cc28085bd0449201e24f8511020e186406a81ef041e5a2c4278853117220c497d40cf8872219443488ab100e206c22480cf00f95bfe006800b05ee0b743368390a2e31a1c25b9170adfb00a433e84b72df711e4224406385f657ca02fc05f00c617040eb83daadf304acb678c3b0a5e315a91ec405241648f2b7bc40303565bd60f7925aade70d549769448ade3101c1e78420addf183c1e956ed831a2452109c1f907fe084ab75c3c10839168646091910b415ba63068642adcf4b1c9a456e591ca246c9dfc60d2d911d663ac83da811b02349df55b5813a56d2974c3cf25d1575e20195d6aa5b08dca9652f988264be2a2cc5c728b156b60a395acab57176cad555178ada545a9fec62527f945c601a9170a5cb06a497253f98b8e4fe29fdc5c727f50b5e12882d68c83143c3204c718a6214b463853a9a7521ffa3f9c59f0fe51bee25286faadc71834af3964eab2707e491f91910f86564ab70c79f18454f3e0d593cead17041cb4584eeadbf0f0421055d5abaa23ba390c7210f1556468c8923f0fde1fc42f39590adbb0f0491956678f3e599a914c60d0b8a48a2b6dc695107d5b6634b87acacdb519cb36826eadaf1e64b33567f887e10ec27152a98f7e1f5a0e0d2a903812ea64f58075175159762b98571072155d63af8538a9cf1fc42cf94e6987b458418f94be986f30dcb3f8c3c986f14ac61b54ed8c1a182465343cb80e60f2a8a8c5cd034e103c3da94ed2aea17848a853cf8f6a45429a8d3cf12610f2e1e581c0842b069c10a45378c6a128c29b965d26a11b1e36686c70cf150762b7941cadab14c432256cfad9e282c2988c3cada7138c26f84a30ac55b467eb901705d6387ab67c52d0a56284ab66c7250a92136a29cc11b0a72140e2518502ad9745a43eb56c98f825b1e38187d6ab6f09ccadb56c1894614dc27052df8c6a4b7a22cc4590b114eb645588f68b43041c9d685a109e152fe251853327ad4ec608393b0a57b189c95e539d8a264e74a5f567f8a565b021b6c36d2cfd4f7630793dd040530de28c8c36a54f16d40d892a6ad8b517c36b55e18a4a5782926c7c50e3e470c92b924ca76716b49d9537f831a15f28e6c00f00420662365c7c50e3e473224ac6270a96027493c844f0f461254365937f28155b0e93d858f0ba646ca8e6d1cd0ff55b062898c4cad7f1a6423256bd801a197c1c856bb9e7a09ec7a956b9a46a5adeb4d8420ad6b05e4024819ead6733cc30256b1ab8a059a1f3c04b07cd5abe1798f72ad5b14ac32256ab859e0b24367826ead531a8423153558b124d5493d53dba7b6228ab53c62701e21cc4b3556a5809246a2b51cd9f1e7a09fc7a956a18356100c10a569f8bb6065cb31569d8ebe156ab4dc89f24264c02b4cd2430c894b5631092d4a57749c42d692baad2f1e648f4569583de062c47556938c2a4acc0c69268acb7152cb2d56918f8a4bd2b47c06104ed5a3634c869724e95a2e4648857041d5a261b38166888f111c32c56878c361c1cb3892d90fad47ae29c91eaad0b0b7c1fa529788124a5ab41d42b28995a06377914aacff53540b3567d8dfa55fc17582f1208958c63099630acf702440b352978c1a4a5ab3cc557092559de2a8816eaceb153c39e56718c3259c2b39c5ef22b959c606c8206acdf1984012566d88ae163ab35c4a30a721382aead2c1084557461aa84228387070caea95d113d159a60698206ab9b041c1aa95ccab970d5408395caaccf1c0c3e95665a52203dab31c45522f64a44a77804ea4b7496c10846478c8e1d442a085ef0be213fc2dd87f8acc31c0430d80d50a52081c9e9c847109622ec49293d2a78b142c9e2565f893e4e4425d565d8b621812b2dc0f102dd568e1aa81072b45596629a864aacaf155439e56558576099a33ac0210ce9594e22b9596a73b4e744735651813a0f82b27c60d07a5593620d83f2a3e316248f8927aa44b185c912564ba5b2081ab24c5570f15591e7bc8d9f05223cf29f5c107093e4fac10356398c3203541aa82072642109ab0fc0d527265212468c49f2c711fb646588d1247e22ecb0f87ecac8b39446e0812d1d414e2e083849f2715590e1be947888d711ac29f8498ac8310647cf563fa1863c541cd9008ac7b15048b6563b8bae14ec324538b842a4e2cb1c51678a22459a2cec107093e185c31881f907fe1f04109859b109e167440756398a2213b29afc523093e4d7ab1bc7010e0a27e28f4c5d123d1574e2eb846b0a76124a8ecc43d23b151562e892912c2d109645084248c8f1d442a094550c8e19222cdc631093e041c28895d3041e166c407884eac6b11043cc9596ac67150c39e5631831e48a235bc24f00a61adab17c7a524f5220e29f917e837f06fc441562d893e230441a859b24c9226644c924eac57198433987a6ac531ad413b560b8cb6582aae3c6690ce6)) (q (ReplayFast.packedGroup 6 0x55da088c23b01360de48bb81b1035a030c007821702ce05bc0888555090209844ce8024842f08ec04d81e106f2596c22a93b722ee06c40d680c3001e5714248899c8187115411d809b01864d848bb81e1035a085c076819e842f030c11d809b06f211549b081e122ee06b40b3821709030b241968434842f09840cf40c3801e115411d809b06f2596caca80c3034606bc0d681b12b8a590c0b3816f0202142429f8465042e120424c8b8b16e62dec5c085c50c7e238c46094af0e8256745c9449982de14240b3810108cd120659785952b3a2cd2232c6090c16183c5884217834606bc10b84651721085ea76821688cf07bc9b28642842f04040d781a308ce085c2408b56842f126410b8ac089331f0431581f3042e2dcc5bd8b812906127c2b388d88903308c57985c526cd085e3e0862b03f2085c427919111c618fca0c8591190e52346494467994a30ac64d8c8d1716159ca0c849f27de238a232cc312682329a061c4550476026c1bc85db25ae078c06180090092012c2328429013608ec96b94cf08ce2b4c5608af3081240da233d6a30931119603382770d5e125a061c23b08aa026c1bc965b0bb6030c232846709025afcb068723092e16c4033961915a5120623384650186197411d809b06f2596c2ed845508d6078c0c0819f003615cc0bb94cf095259241bc965b165e12042cacb15163e2b0420787b50c16127c29287410b29120631d84810fa218a459a86370c0a1ef49148b2489032cd4ace8b3288cf533c061865b04764b5c04d85db03c611540cf801504ee11941bc965b0302119c080816d02ce1424065973b22ae0c2447044678c1e026c2ed846b0476078c0c092d708ce2c5c0f780cb02de14249f0864288cf176c5b98b7b22ae2e0424f850d11c250649f288e308ce4fd2232c23b25ae026c2ed81e30186197c88f865d0cb60de4b2d845508d60604aca800f0d2a1b34347819f002a006c2b9817704ee12a42db866b09020fbc0b780cb02da0404254863b0c5218143e794f708ca1bb43999253117d1cce39992450a323212399c60f0e66303c2868c188e6707cc10488412322085c5c546ed92422cbc9228519161d1196a7b8465165e2c545998f890e024312232c60f08ca329c6438c93268e3292335c5db03c605dc2b985c129fa0fbcb5185730c7618a456987f7297a12622dbc637197a1d846978d5b1ab21da45e040c384764b5c04d85db03c611541bc965b28ca09b4061846d092e1abc2db866b28be32f4569466b8ae6067a2dbc6af033e15cca2f8639197a12665da942722ad030e11d92d704da026c1bc965b0bb6078c22a846b030218ec0cf8015003615cc0bb817907de10a431494bd0cd6155cb2193130932032c18781010b7616dc3c3941b01861ef437683bf0e662c5c5c84733a45232a45c08c2303562222376c7a9162a2ccc7c48b1f164a14343cf90c68dd717143cf891c8cd708ec04d83792cb6115431d862904ee176c0f194650dae19ac47084970b7616dc569860f0dd6032c0b3831105b60cac25487ff0c0a1ef45e08baf176656645e346eb8c765cd2335c6d70e66125c37686eb0b6e1812232c60f0b8a50649ee88e516ae2e4448d9410801f115411d809b06f2596c2ed86630cd6003c010936b08ca25940cf81e292cb026c2ed85bd299659e436b4455a7220de411d896526260404b2180cb08aa5c844ae895303de06ac3079488a72308ec22a965713314dae129825507aa0b229b1c6d711c1259622a825304aa19ac331809b06f24d8c1ea8964a6c7094c12a866b0cc60b244b2c6d711c2259222ac09b08aa56541ea970707de25844bd9231134911561f78454a4a7248458bc1ab0405248658b850d1641080e0f79363040522fe5be850d16e9115604d823b24a61154ae295ab01da06c40c080cb06f2596ca67936b29aa05b498985090aaa4e445b98b9115822dec5c58617093e1c0425f88bf1176212c49082090bce1f5a9c8c0cb2e6632bc64c8b29191632b40f7861b093e1c0425f939104115cce065973d163e2cbc58a973316655cf6065973b8c1e080cb9cd21311ca190ab9bcc1b24623272b9acbc5175e2ecc5e08bbb2e67185c9a344558476026c92983792c86059cb99973507aa1154a6a53e5a37e09b434a849688ab026c2ed845528b6065c2c693e529955cd604d823b06f2059c92981e1032e5352abbd735184e2bcc3069576ae6b1f040fc8217109e484c96683e92a4a511c7c4557783de55dab99c09b04760de40b392530c4a5a7ca6a5619997a58644705347893e143438093470c855c4e11b86dea03b40740a1570fae1e5c4ab98c42f206d5cbe8b5912aae5b248c8fb9418a94307a40f28059007a5282b37c2532cde09b281bd097206e0a1c142827b21da373cb8d9008ae574eec04c883f05915ca62b9856d033d5c9e2088434a6d31f949b45725ae4a42a43b590a2ae4b1dbc3b69104ab775764a4a841124025c94add5495835e08c4a4a5725802a4f02aecc5d5032e5762addc5d5004a07ec0ca95bb24f65c8e3c8838eae4306bca67421783f206ac2048216a6bb185c06a935d28994b76312871f25ba1f9ab8fc67d0d4a11ec3b886beacc71a04127844911562192af5d5eb05b933be2e996628def1bdc16e4ced99da33bc3024c718a3631c2277c8c1247e13bab4bc841123244ac99581812d2d) (q (ReplayFast.packedGroup 6 0x12ac22448178fba1f8c9f4481585d23d92384c8ad0e11200e21783f080ff02dc8f9400180fe0004028812b27b23a3a0b8c2df1b8651a434f9467281a09e4013804d007e205cb708d9927ba0a8c15a96fd1ec23afc7d297411f223d3c12880b10872014c03f8815100605c48cf8f82adfb0bac7588f5d1ebe3d6479f84792dfa06e402988b1103a01fa40bc27905be3784b638e0b1c0a358c9ee82a3056a1a1c7048df91c0211e43528053037201fc40b881d2e9f22ac46e84490e0a1afaba6c5771f555d2e16081d307c136666cc82eb1b155d1616f883f0cf61a6cba25749a9521b02ba3d19b049d26d64da80d701b226ba4dac9b501a6292aba2c2df27ba00a402491a904f20a8c9c882eb1f623e94ba08f4f0d4a014c36088f711f622ac40d844901ae01f29c8cf611ebe3d7479f96fd08f21a949c85743ae86034c06b8b14ae833ec423c8fa4ae7b5ccc588973f2e7a00fcba082e31b1604e4ba1ca2901b22742ba0d7331c1d5cfeb9f8dfb05c237dab9fc2ed05c63c9ab9ec2df2be65c1a588d7332e0e3d5458882df0fca0fda9d6d3ad0d852c466fe82e71e521a6c16f8b112e771f843d397358cda1cea588c2df0d3620fc75995f31eee53c40268f6d0aee28cc06980d716215cce16f80faae0f0b7cb7080fb2d8d5bee3ca8390adc35b8417882eb1ea95b867b082e31ee55b1e6fe8e0b05ca37eab62c42111425afe9458b16ab234f0448848eb87fe07e4475555b880e5642a11c60f03e6034caad53d78bae14eca1193d6ad731a3422593ffa7fe0932479c07111e54f169e29458a9e30134a7849158c2a06341ff8914ab274d6c2e05259880e564c92c569986fe02640b3567988d2145c27844ef89de5062a66c7b5299952b60c6932ea78b232c46093c4a2f7045c087929122f6059a5eccbd90fad4dfea159446884f18549bf413f83160f3ca568201108a484c945889f037604fc21354ad827a04ec97ec42725fa06ea9d4d4ad2751597e01d80a32cb7004c07b56598822089ab2bc2392689459e30c80d522cd4b663128604924f4b644935643807e07823e7c1af045e454c3e792d2a03b4074321525f820204bc92f822ca57306bc11992b8a7d707bc06a851127d558663af87fc91d70f3c0c788ea8de71bcc2544425a5161092b0bc6952d89120e2e0848303d123c634096fa8caf466c27291950cae23c26ebcdd7222611e487e560d8c46113c26d560b882e049c40085ff0c06141c2de822cab83597488f87950c0956ae04f9176ab334f0419394bcaa5f468c377952eab2b17342bd88e72aef4a2ca1055618ac249e42b15539872a43326d2c6e5201e02c46d254f9adc230c2a76d1b505a952be0d78224a91f1e7c643548d97221e7c5c054899bfa04b46c654658d722882a16d42d1e5150d625b89f09f930bac7e4542d9eaa0b9c6fe542598c61e7c62a53f599661e7c65252a7835a4a9a9f7d35301a621329f2c0f527c303ec3139122a7bb0ae442153cb88d2145c0839424a76f0f0490853ab810a026c0e593f0a637185498d53a3846633aa9cec2b11a3519fe015867f08f215dc2259391a75a1b0287ac3032735403e34482f32a91402e87a900f0d0e402a87ac68d0d1243d29bbc8c1247e49942cf87eaa6cb187cb2c53478c365b1a9a0d223290545a68b494f8a667062ca1640838f86102c1c5808324414c4e989842b08524252989d0d9085e425a95cd3331b994a0609385350a0549be3da84052d71494e3e19232a48b0b4c1884bb38c1a17349ed8bb291331f0444c44ef89de238a919c3c9246548a61e785cd2d3148762e69420a3b3172c234939ca39745ec9aa51578c3a45ecb0b50c781d603cc01250c58a1a53e4b8188e29017202c4785037abf2163c93d84d70ba64e8a7cfc69308c53566372956099d717643284ce987360e7c79d4cbd99d633a42e040678e52137a032c06704ee01942e04c8d81ea02e41124c198026002c052448f826237f2138c1df091e02a2002c86b10ea09c400282d4981f10ac7bc4bb387924ab258bc3c924dd030e1c2823b01864c2a4b2c6930db515562aa85d70c91248611e8dcc8927173c95c408b8bb64764012808b092522fe20a83b28fef07e43e1838b259d1f3e0a9873383f60892376ceb724e63dea335c23f1b9918ae90e94588c5318648f4959703021104b2f82008bdf150c2f745b78136176c311844f10c6152cb4f8493032a476407493768b2b3e7ca9c8f868a7f0ba48ed449989320e841cd90bc89333c3c1ca8f0288db09fc148902888ab3b141cd8f8686474eac2b2421788da125a0bdc76d0ee6445a088c009002a067cad5400f8476003c08883d50136030c10b85db02f652441bc82672a4a371484482911fe5085e2ed823b07aa523c5dd400f87de003a0bdc38d24e605ec0f1400f813608ec1bc816f0a7e15540b3964302220f54aca80c3001e1154b2d85db042e4a04ad5930903c657049e586290b7206b45dd8323237e4f9413294cb001625940ff86650cce1aa425486050f9e104c3ff43238932238413b83232c160c4224cc4850932013ca1a8310842f04440e494cf0302026c11d837902de155428481670202030c10b448182ee07fa088c0c3001e08ec04d837922ee0784b8381ad0362060408895952b8a059c0b785090aaa120224cd60b2395120608083ef042f2e1c6578c270812) (ReplayFast.packedGroup 6 0x2f72086c1ab2715000640a80011e79028616f83f080ff18143e2917c8003028403f800105d60b9415c8f6d1c0a04347d08f8b05be0114a338fa902be04d41d28eb8826b0114a33881c821b0bac702826705be0bac70282e51eda55b47d18279056e0a8c6c98f49075e5c7a050c07f00020bac172881505be02840868e0522c6469a086d40d04ce1a848b240a182e23ca46fb8f310296028479984cd01f502860a5804719c633840868d870582028409a8f2500ba48bc16cc1df2c5104d6160842f0d860e1c02380a10ee219f4372813511ea0b6423a8c1885b31a9435d41359d1602cc27288db05b204d468f8f38826b1d4c18e8f2f04562d2c20483fd16c904363b8867d08f60434745813506323c9426a831f1e71135635186bf075f5d1c47a4135851a35d2086c06b020202cc02881350219052e33e812b02b2052c0af8d871d163ccc05980510ee204361d78f3909d21d1c26a810c875f361c745847b075e0c6c79243af8d4a0a3435f94a9232905c60b883ae89ab226c415417189aa3db4af48dfc80ff000417582e5102a0b7c03f8171075e13546fe91f31ee1135615a93dd04ce38221d7c8031e5105c640a8f3d00fe000417582e505be05c47b88e091f1e135441f865f04ce0a8c7a6911f075e3e0226ac2df008a519c7da8f8f074a3af20b8c00105d61bf416f817127ba5b1a0b8c2df23e501fe220800105d60b9440a82df00fe11d423c8477102e05c426a88a904ce46a401f8d6291530ad415d8d8c89ab3ca46fb8d8709aa0b0401d8c18902f22a46708ce31e5237dc6c38f3309aa010c07d80f509a2004c00d80a303aa545440b83f691530124a3488a91bfa36347b7815b01f603d426880130036028c0cf81d524e922a6a34804921ea358c6ca84d5103b03ec07a84d10036067c0cc82ad8baa49d20b8c07f08f20004172881502e23ab46bc90f51d6505c60b882ac8cff0e9479d417180fe11e400082e50dfa05c433f881d074a3da240ec67f21ea0e946c7467f9eee43d46ce44d582b2057c6ca407f80020bac172881500fe135479482671bf9135603f82ad04ce000403f82ad0d0e0bac37e82df02e246a487a82691c1a00240248d630cb637846cc88a92336093c13b8df8855b205479e40f9851a015a03fc68700020bac40a82df04f203e4013802f09aa0ab4352807f1bee361c0ac93d90cfe3a2a03fc4d5055a1a9413c868705d60b9415b867f00fd135613c868705d60b947948d8d054e13547a086a50cff5d248ca40f980020bac172881505be03e4352867f1e5237f47a08045054a519c7b48f77074a0e64a068eb3103a3d9a33fc0f90d4a000417582df0cfe0ad41518f451bf20114a338f51074a0e64a068eaf1e86207632f911e8cff205407c86a50d46362207cc2790d0e000417582e5102a0b7c58880f91e5237f426a804500fe519c7bb867f0d825aa475940f99622207413c868700020bac16f8d8b054637e474686c1008a02dc0a588f701f222ac4564d8b902a2c4440e8e8b1aeb0c647924b1184f235d4343800105d6205416f91951b1623dc47d88ab103611242558b11055a014403e812b1bf60a8c07d8df69bf703ec6fc4b1184f2000417288151e523d0458882a70256471c6c64d8b84f21a1c3604d899e4a0c6c79c42ad855a36241518d86855b0ab415b8f249aeb1a1c432974f10d5207613c805700020bac172881505be01fc26a82b71bee3a2c361c03b02b24f6226ac2df1e5237f4748803f1f4901fe16f8d871b1a358c6ba804500fd015e3528479005e1a1cb31824f0e0a555a000c0571eb213547ae8687102a3c9c37e82df02e21b0c15d82b5057a362cb708f551ebe0004b63881d1d1d1b0e7b191a904d20034024865f1eae3ac202bc8151e4e1bf416f805702e23d8c8d48049074a3ac202bc27909aa3d74343805708ea205479386fd05be1b0c0b893dd21ea0a8c7b18f5f1b163cfc35293910d8219fc6fd881d91ee3ac402293e88d87205479384d51eba1a1c02b847504f21bf416f96e11eaa5b1c02294671ec6503434a8f5f0ee61b0c47b88ab1b323ac440e8d8b013a027cb8392790339366601b91d489ab205415c8f2680af205479380571eba0ae602682df25dd015e26a88151e4e4eb415c8f5f05463cfc35280570cfa0ad413c86fd1b1611e422082df02e23d8c6cc80492e8a1b046fd96a991ee4fa6455881ca75b205479382df2d4a205479382df1d6246a40068dc304d23d8c32f8f57873e0e447ab539b8c4653c26ccceb1074a3d6226ac8151e4e1bf416f96e12d8e01148d482df102a3c9c37e96e12d8e01147aa94671ec61a1402b8d8b04f2135441f86950d423d7c7ae84790ee64eb440ec02f08f2112c47885750956067c00d91fe89ab0b7c40a8f270dfa5b84b63804500ae362c75880011eba46ccb5484d52cd90006015827905be205479386fd2dc25b1c0228f5528ce3d8c3428d99115e22c447d881d1d1e3d640dc800108f23d7c8f9c69528193a3e13c82a5057a3cfc7af86a508f21dcc35f4d9980560b7c40a8f270dfa5b84b63804528ce3d8c34291d508f23d7c34a826e80af205479386fd05be00fcab28f5f0cfa3664b708f552d8e1dcc7c88279054e3cfc35286bd11ea466c02b8e8f1f4b051c9ec4f9185be3d3e01f91a89b33205479382df2735306660c80f48143016c0e580a0915b))))) (q (q (q (ReplayFast.packedGroup 6 0x2042cd884f274a24fa3f9c799249d166e0d3859a89e3215c4998853118e1d0420687f309e13d263cc932a9e871f0430d944d22561f5c01880b101be3cfe8da8d28998b04ac31684ab093e1864a4280d501ee21046628834935b1f0c3e089ac9e77100476b4f278a1a5c0c47196e89daf1f0c3a087ee9d7322940c696bf10893ac60f7926926293a3e2e496309d1b15340d04e478c3a55f271bd5131dae0e5c1cd8ffe9c6b0afcb8d4e01830248126b1c5c707bd2fd6077809302dd1c2e37186890e1646940164bf197e20bb4173904697e3391c1708e3697d7385c71a82e91cc52fa6a428c9097cb2e4c64883af193d2f8612e8fda97b70c0c6e14bd78c4a49d2572c61f0c912b7e005800d03fd28ae06c80d314551c5e3918716913718843244875913621d256ec2f72b912b6e372944e948b1834b96941093ef14c4a1146df8c5a127c41a86de93e704bc6b1492d9c8a385c1708e34897722ec25d490d83e6173c22180d5031a2432447c3c503163ada41dc5c52999204ea948f0a900f1044032c639022e3fdca67836f0c9617f40fe85af0b7e019433286b305ba0cea325c1171fee0dbc19a833d03fa4c0a320c36f04ae095408b8411066913be147902889cf0dfc114822b093610d42f985af01224d84948816689ab189c96f44938a321d0427741c388161ed44479220826b2fcc09a849315c227cc2f78237268a17642e881c317e22fa45f58a790c82521c5f04493826a2fcc570849309aa139c1e08bd489cf070ca4d8e2529fe27dc5e88bf514f22fac91081a9031a24b49458ebc89ab124c26a949b1c4a53fc5e88bf514f22fac91081a9102513562498bd517a24ab444e923f244256a45fa4493847208cc5ea84d513ee2f440f992ad113e2284909928b290a29e45f081a909263a3a26ac3c914f111ee7939656826b2fcc26a8b47026a09044fb847b17e2389431082411d1a06ac23d864b269a106ca1485d1168a07bc273464b948a2b7c1e2934d0a822b6c7588adc88f7389420d9429048218847468ae103de06ac2e88e2508f614ec71384e794f22f6c5f083c5031620ec249447b8356389453c8be9078a3ac44038e00826b2d1c26a8bf317aa192c09582430356100c09a83552dea2b8209acbd50bb204d45a293b715bd04d65ea85d90c42192423d813509ce15044268ade89cf213456e447b8256139c572934d08f52b965728adb075e2f5a572c1072d42214c463935f17c1192e4fb84d50c9608f453c464b968e2f549db92e915b113565f984d5168e521c3258a7925aa2fc40e1862117c253fc3278beb1d722b82325d2d517e2070c3108e252af2176485b8bd517ea192c5f084030a864e9c5f444d597e613545a38e2517aa4edc57044d597e61354ace8bf5168e27dc0e18bf3268a170c962883722de29cc03a9378919b27ec5f28ae489ab070c5ea84d5168e2fd44fb8a79034e4b141e488cc89ab070c23a9271257616b41fd92990e7e1d7c26a4f3983164bf2792c46927f13a36327916d1e4918ae03a862a9c1309f48474e019d1a2f6a6fcc7c30555364e30084da97c7062ca23488f911e27e2571c5590e7927e60d4838b249127d637e939493e3364cb8248d981aa5c148b58200919b20dc24948b7a47e23043a0851d29cd070e0e18bdb07e22b842a3949101f63894a4089f513e122a606a8e0e8dff143c38087bf25521d049bb89188dbf22dc25f434f91b2520a161c1af022e08920e1cbdb038629e2155d20b0fdd070e79c854711523cec36f82ab03860aac57080fb13ee1d8c39c88cd17c10aae07d8be115c20d3c4fb8bd501aa0d546fe83c91c02458c16182ab0d0638220e1c0fb0ec62f5439c8be315c627e406a83552562070c37f82ab07923802155c2791bfa458c16182ab058238246fc8d63049e478c0164f3b9e7218845f987630a8e188439c8fbb0e022f820e1c387038637f279cd48117e122a65ed8ae10bae4d1420d88a90a8e04ac07d89f59c1e03545f048a98a8e22a4a4889f18e7227d44f896371f753c9e2d794ce916718542e788b3295918ae1e7862a9e4b090c20d94289d7b173c94f4eb9888617240f7818d0c8224345f480d50a8627da758c1070a2e11a40d393a109253a3e8ad8bda9d1b456c5f04e8b8c3e19aa734c0d51bb513565a381ab09a938362a186a29c0b53bca334dfb8f561f9a426c61901aa07bc42691369b3b4704b864d99888639a23edc1ef0fb508460f794472406084248ec5c51239364e8b5948491b74d4c46d884e9b1f189c8ac48eb8c2623aa6c5cf4d052e3c926c4c87f107135d61e287f698330dc4b934be7910e44f25efc3c525c52f761c2823508692d9601e938e969702dc88d4b1786e2560a464c8a524ce4aca109c8c910ae084a478c02f11e11c8611d93b88d9b1b343904b1183520f24212c425092523d68178293204923ae2e3857c91b7484ca4248ad8096117a315c18f0c5522a6a4092c30c3a50a23fbc40f0f6a06a43fb482b8b9a0f2e0d483ca8187155c061481d882a4be40558603273d205e42a93ae902b08ac11485bf0c065262401c01f004607fca0e474783de0f7a361c6670db51aee12094a28d4708f467544e98c2a5bb226acae113ee2f6c5f481ef279511ee56f89f517be2f9c1d7c61927d50c762e488ea856f53fc993916c82e3165c967414ba51a2c5a09acbdf0a82) (ReplayFast.packedGroup 6 0x102c2ed85d5131a2654208895708760fbc4b8958f2b02264406c8d98869f251c033818712ae22fc94a89aa830f2694033899312ae0d3c4d08803133a12444a388a524fe4b0c49d8187131a1bac4c8890d132922964a3895708760044011861d0c3e26540cd8991031a232478b8961088608e4a40898c8923019c31989571326004400f80190cd608fc2ec85f30c3e33ac24889910ab22584094893b01ee24ca401c9a50c3607cc3e0843b114a251c48a88f31f46264432188e311ca5c0c2c8880291e726944528947122a26945228994914b07cc452857b132a239490988f2926b173449f4931848253fa375c9a512622674a7f86eb04722582498c61b087610fc2e6851b1eba4aac9ae897111ca264439492130c463e2c27149158a36144c49d8da3131923262b3861b03e61f04316818d225621048c888351eb2127c49d899111530904a4346eb934a10eca7f8e47122609044a3818112762324895434f934a255c30d81f313261bac4548e471f4626744c89483069e248c2c891f729e922a63758957134a264c4a388a511522672452c1f30f8210ec2e6857b11ca200c4c88623114922a621d88a88dd726943e089950dd63a3c4a346eb932626944ab81f30c3626542b3834f1322019c3758e8b13391bae4d286eb132923fe2e2877891e7183c975459d8c6e1672452c57b114a2392464c84123223d62454c9132b2e1a160c087990d091116310863329361112452c61b087610fc909891b040e27d43eb4855a4461f5a401c91b2426183c0f987c1289a43143eb84b71a99167645f84448943189421d8011004606642c444918b3a111e20a8f4681030204519935f1301107e30e92c2819b08bc0d7885480df08bc0d792d680cf01bc4bf8993088e265420f899d0c12255c03389a10a320334321406783e6111c4ca843b092224ec28d957b01960354069899112e2152403344919b46251ca1588a4883f264c4bf806f0942251c20f84911341107e4ab81f30022007c6d1934d030e24ec4d28991083e1f041198cc48923255c0f98763092224ec40182332b962582401c763092224ec4ab8011003e151c4c880f711511286037899312fe111c4ca85c91d72255a223c4a1088e2672342c61b2256181e4258925249d111e39d861d1c8e4c74223934d127626ac4d083550f8610043a082aa8943174c250895703e6181c4d28fa30f822644793850d0b225ba49ae88e51276246c6d194831341181e21d89570c1e18942c4927503021e64936884511020d0a250c9470022008c0cc85d3087616242c689570c0e18943cc857b2bce2692037c99300de128434288030c4a26844ce898d0a3223244a389570c1e4b82464c5cb087617544ab85890c1e06044b696ac900725fc03784a11005215620b949e901f08bca4f4803932626844ce8519132a0334a0c4685894201bc4c98685134226744d289950a322912342c9a1132610ec21f899d131a269428c88e90f821834472891b29061f5cb6489910dfa25c4311967f09b603c42b144a180de25fc4c984a113421a14401473b88760044011873a900710ec008802312ae251c1e481a91192265439dc19912251a162238e4712ae26944ca81f30c2a0ff42b3834f1322187c85b893b0c8a568c4b04645846637321a7c7c10c5a127c1a744a180de26844bf8993131a255c4d581f30f863cec49788c723ce264425089610c8a48cc4a346458c663e82250cf3b1262215420093a52b4612822cec1af2b8d12864a390b712750fd680b8e7f05ce41e2037c97f132601bc4c683f512ad107e4c8893b134a16744b043f5883e0fd2222c7c51005107e2ac916d0d46107c4a38995122a26444b08437846e521a20fd16d0d4618648818947132a110c20f43f583e618b4008801f0032061c07b83f5132224ec24f8619086e0354a4289a527d621043e08961198a20d411980a3128e01d465c44378c663d8a1fac18707ea004400f80f703e611a4316843b086e006449a8991127626ac24f850b0c320354a4293eb0f8621044b08cc5118220d4b16823309da15a42b58cd3199e1d143a180a3128e040c34388f319710fd60c381f30dfa0fd428489911276127c30c961e87eb1bf40c381f30cde19841fa873b0fa204d44c8849f0a161864b3880d927250fd60c381f30e4e26b4008801f01ee264449d8619093e18b428b948501aa21046688834830f10ec008843f003e1112037c98d12fe264c4ce85cb00de57d4066c8ef25820ff4b6f406f9322264c4ce83f50a26172c3b1862d086e255c0f9860f0c8a2394909891b24da081c01880cb2b0224ec06980cd126a26944b887c10faa1f5c39486852cfe188c4ca85670aee061c40791d9094201bc47f870c87eb10ec4c8958d07ea3e962a880f100cd3e8e311957c9f4306bc2ec95c69f17032ca264f81846e59d27b6c559046e1cf226ec91328d2565a223c6370c421f149968802888b187c2a684db1eda1372082c103020a11142234f6d8e5203d27b1c7c50c42464c4014f5f8f8a18dc31388029ebb07cc307923b01a64c3a278c1070f8614742784f5983f258025eec41517b938de71b951307320e74b884bf197e23f747e782e31c312c9e09c8b269eaf4d449104f55a77a4fca7a8c3a11ef53d361b795829cd3180c3f3493f911a57d2499c1071cd1215e2088f468103127c0fc862d0c22)) (q (ReplayFast.packedGroup 6 0x2e6e31396cc8c27184ca084aed8b965ab2552c61d28a92a5e01c844c8fd71fac95f967894db0b2c0ec82cc949f183c7aa4a2f835e516c08749f5835608424f5c03b27b127a601d80bb2ae526e615e95ee936f1a2488e493582fa468247ac2ef05e237da452d0811fd20bb472a480f87360e7c80c44598c4611623adc75b216519be7fd864b85e2385a2bfc57f0c96455414e829b1b65192e2bf8db1204a0a7c817457f8afe192c14282871b8d192e2bf8dbd051a423a2bfc28305160a246df4297852e15fcb8a828305163f7a14bc64b11ea0a3c14b90268c973f0c7e0829d1f8915fe13d82811c1108866e5827f200107f640781fd04f2241c49a8221132215fc71b91a304ae0fdc45f87e109325c9c215831713020b743258c19062a19bc115849b292a51bc2d781a30b7a116428388a5007626dc7678ec7051235ea4dbc9b907a226da4dcc9b90326296452383c308163fd24dcca4f14fe2a8c1e188889323189c1fb457f83fa09e440782210852260416e866f04ae10bc37a833d2b3215fc33686650cba1eac8a183f68aff188c22c85d507b9088640781fd04f2241c8d182570c7226442b6857f085e10a44c086f705ba192c33786f5067a0fdcacc86250c0a33bcade822111c25764054457fae4e264440782570856260416e864b062a19bc114849b0be60fdc677857e9323203c49a81fd04f2241c8d189912e4e10ac18b89810dee192c60c83150ffa5254a3795db0ac23b4c4c683d109323b3c4dbcff50316063c57649a18dde03fa4c8c80f126a07f413c8907085e26444d089ad99d226524d0cecd13420e9c7f949a1a10e40b413d8ff0932b54f476c49938a1a28ba4c8c80f08522604a6082dc931b26e44db8aa50a522a5a4c0c2570016007c060849a926b474416e84110cda52f41c8490784d246a432e88f380160b722bfc1fd04f2203c8d1842b062e52f41c6831506e208a4a3785652bb617cc3018a1b2b663b4a0fec80f234610440fe8127022e0c5406086f7297a0484ab882dd0cda1bbc479866506561b841fb8935297a0e442bf47099bd637cc1cc8de88aff0ecc3e880270c72106c21a93610f7615d42b686250c0a1f9c677822108e617042bf89070ec61e143c382bd058e157425589810e12405c78f839b219d1c26387870912063744806885d005b1a24016498193021c2479882ef21060e6c77847098d0e1c2422649819d7e3e0c1cd8f36920f33bc8a294db09b603ec50d8907007e374c4c08fad131a0bc47b7498d9cea38a402b8e6e930343dca688e77286a4422483c0fb2016241c88590a322125c944364935886a53fc9b048f3901e07f406082dd0dde0c5419588f30cca197449a948112e356f43c249358dae2f04499cf7512661da43b68fb092673dcc3b28f7091e724cc40781fd01820b7437786650cba1044a5e81212ae2049c18a8117065624d45ca88f31ef20d344f548f393d22ee45d888f29267203c0fe80c105ba1bbc336865d082252f409095710dee06bc7a385f32bb224ca49fca1b1da524d621a878507ba06bc46486da926737ec1fb4907a14639dc17891089193176c04b81e283fb1044a5e880f234618e4114822b0be617f430181fd2d02452c2de81b52a62197433285072ae20cf41b7836b06e251bc46480fb008e00ec26d85630dae532a479cad1177229b47ae8b9a9193468c2de8507114a158440489e915a22ee45d68bb126712296270856308a2138a407cf53114a0bdc20894bd101d22967a988f3114a0cac17a82ff05ee0bf416f8411297a0e344648dff076e380a464d4bd071a106c464839b04f63e0c7498907201d24561cd8f5091e7229417a82ff05ee0bf416f8eaf06563acc20d8de11d7e3ab4742868904f6241caa448a585ea0bfc17b82fd05be3d4c20894bd1192203c20d827b11e637844528ec091e70e6c20894bd071a3e1a464ceb31e520e6c1d38f6723423dda452cebf201e1da48e9480f9e5e0edc1c68f2a90133ef47d787671f75200e32f922c8e771d7cb054721a9063d0a37fc4170ebe049c9d441098ebe06bc20b81272c1608b42dd9356815f02bc08488088dd708f40334669833e00940d88da682e30e2c20481f903560f14b8494a70bbe05c20dec5170379175e310864f1136176412144f18b5a4a620a1c0d302851246b1581990b1d11160d7880e876b0f54390434f848252420d0d353109e484c98d419b8c2e1bfa0c3d2472dd1052e1da85a4810317340a54019803225ea03fd25111c9019e2ac8cea8033264c03381870102268403f8961117e26ac00c899d0a32255c3078f568033264c04089a100ce061c03f8961117e26ac3a0866f0cd21d8471296570472175cb13898d29fe265421d801100323e9c7d9844308f226446cd9487014501fe4ab80811342264c03f899d0c1e1464446864280ff007c011820d03fe061c03380811342264c008843f0ade19a43198e250e7618842228947132a066c03f89ab031a1d049d28ec109e2090449d4081830e019c4c9834f0922251c4ab86eb13561f0c9d288532322231c47181a1133a1cec310934d1d1a49fc04089908343173491d95f50a1206844c846eb8922251c1068f5f088a264449a899c892338944ce89151c4a26740fc840903564ebc76e884f132a4b3431289570b3a4cec4d5434f80ce061c4b08639117e26ac1a781af2b8e) (q (ReplayFast.packedGroup 6 0xe54861404f83e6186cb25932a80231f64008949b082a1c8c3e587c50c060dc43a980ab1fee0e3c2df8491033a05fc1fb804f0ceb095412b8336809f1f343a986030dfe006433a80ab0f7216fc3e594d727861c5c40b87870d8e4a14349855d015203cc027467584a6205c34a94d689231f6400880ab0b5a1bfc00c83710e461f147e0443b9c6e1d642188f6280231c8c3ea81bf1eaa1f141fb8f7500220dee011818b02e22f7c5c34023a462298a008c5f10f8a1c8c00887d906f6174433a40118046004421d84909f9f032c9224fc18be219d633a8fc09eeb1c8c0df8f550faa0674766c7cb071e1f143d48ecd1eea3f160c581709eeb2a841c581930f3e3c02766c7a9291a298c0c594b91e013b06004938c92df062c1e8943a902f3dd4a6b4723837e3d5430d87d50fb2180c223896f1d82205c766895d12c21f343e2841306e21d4ca4994d70e460fda766c95d12c20e2c3e587cd0f8a17c4363928516da2cfc2e583c308260dc43a9941b29ae16b47af8b81291a064c1d54ec18fb23b042f8866b0c06111c5c34ec19eaa48c43ea496f9eaa1f543ec896f0be219ac30184471d8125be30187d9088e1f547aa923117163d540df87d50fb248c430184470f961f143de88ff03e617c45c085d51d9a06040ca819712de278c1c585d512c225740f9861b1f8a2db431e88e311ca2244909891b07da08249df924f0fae0b4c0658b470f321bf41bc927529aa0c446bd91be92df14c44b74fc5801e0fda7e1d001072e3fca7dac52522d2520a760d231170d25be30d864312de2392390d3bf0e412a360c9818b1519231600588c48fb31f141f946078c0e08123eacec118021f543ec8c2a9f631e7c3ed47d98fb23d540df8fb5036e3ec27e0c7cd0be2104c7e24fb58be23f0454247d9837e1f647e183710f961f343e285f11f6a25dc4bd8a8503de17547668181288e21048c892db07f63f163a98f5f29ad3f0eaca81be9f6b180c542844716ad1f660df8f550f7a186c2ff85f118461e7c0c985c50afa407c46a88cf0a12212c48f82010fb2032c37e84b509c230423eacec118023d540df85f10faa3ed47e0c66b184d3ed63ea8fb18bfe2a14613818b29362d5c0f781a71202210442291912516233c107825f0202308c4988a07020e3af460d915d18111f563ea959515091f563e587c50c0617c42238fb10fa93ece5ab942718451f5630d87bd0faa1f5c3cc94f90e022d5c2ea8c1103de25bc93c88e50c7a30227d8c92310922d5ca1394471846060476641bf837e2bca7d1d6cb0c7d06fe0df92311ea906fe3018fa3037e111c56041bf94aa06fc7d18fb129362ca27d8cf551f532bcc9188ac09f4f10c486c4fa39d822c027d0c18f15f906fe76081bf160137360fc9296837f0f147aa8af31b9a173430687cb0f8a180c2f881a924622b0420a8fa10f323e8c11385af037d3e8e9188ac103521734306823513a2518c58585d3037f47c40c081bf22713e862e681b70be23e2c11a89d128c62c2c2e9927923e22c540c091269f17180c2f88227297a16bca6e4f63882a52f4a4e94dc9b9b06dc3e587c50f520e3c3ac8f891b9a0f1485d4f5fad1a3e0c3c24f558f8a2ccc3018f5f1ec6111c7aa4f638f8a3d8c7608f5f18c61f142f8866b195d3d8e3e28f6317213e0e349869124e93d8e7af87c51ec62104909919111ca5bbc2cc93f3081230c27b1c7cb0f8a17c47b14f758e461e127b1c1ef288e4c6c0c08ecd194d3d7e7b18f5f0f8a062c618817117213d8e3e283f31ebe526c3e29595195d3d7e3e28ab0902f1ef4204881722993d7621890bc9eb30e847f44f559d821f1463145fb8cb617ec2f894dd24ea00540ba845327e13d46abb88449e77183c446863c9e63183c47e4f279652062c5534ef1994208cc5c04edda5a6078a358c5d123e111ce35884729d9b17548f8496f8c361ef42f89213123608144b787d49d8f227c21149f9a842165c4fc4ec18f8a593275cc8911139205e40b88969d5f121c9b9456f84ae15c42b78eae890b17e42b685ed276a46c424284e09d5f1bbc98b4e9385960a5c5ca4e8d95b646d406f416582ca056c1884e858efa52ca6d1c4791b45194e32986bc9cef010cb944dff8fc237fa73ac5a72bf939be16f82e5107e3792723d67d2afe0b8c8304e29acfa424270dce1b05da0bc41718fd29c37384470d82e11c79384617282ef1c21343e17682f11a1d38261d195389bff1a5c97d4c6b8a5a14c46354dfba08244541468dd89bef171c9654c6998d214a42928a1c98d328642988c689bd3148caef44b1896239cc87b84b521f513ee31a85b109f61812258c4b1221212cc73f44b1896212dc73b4dcd96661e7c5924dbf8bae0922373d6d30ac91a9e37386a7236e0b526ded5bf1c9124b64968dbd1fb60b8c7e64dbd85da0b9c8224db3ae7e50b20a1c34d0285112e23c844a8eff1dfca594db1846a53da6d1c02f2cc5119e30784669b37149c9ae4bf58a962fd20dec5cf0379205620a88149b330224adb403980725ae26bdc23b2d3135662e494ac952f17448ab453f8d1214fa16bc2eb05ad1a363468a969a9b0b946ac4addadfe2b72213c5c9084d09c6163827099df00fcb8b4ceb823254b2669c2ff2d013346a0b80188873561400c40078872001a667c62d2c5933162ea93fc9773188cb364bad8c2250e216bc6e505ad) (ReplayFast.packedGroup 6 0x10cc1f7952f1ffa411e70f8fe505c63f5a7fec7df07de411a325cfdb1ff63ff432551218fbe4482805c7c70fbe447c8055121886610c41f7952f125a411e89086bb210647826a4c43308620fbc6a49001212a352c170904720ca44de3f287df2a5d440e86f843308620fbc5ca9103226e57b48009095073a0a4485e8dcb02f2449a89bc7d522163f947f9829b02f236b4893c1cd223b00f40cc510b87460a3c8595103a1be47b4a528fdca1bf10b420590d79f4e3c541d090089fa759747e950d5ab5e4316a9d83a1208e39127ffc2d305c23ffa82ad04721293ff67ed8ffd1ff60b9482a50bb85e23fea847c3a3074a3b2c66e8de32a5e0b8c764508b87423bd417682ef05c237cc78e83011dcd4116b45904507460e9476c5055aa9a3f32822cf0f074e4002803c65d0cbe4a8c16e4ff587a240027f4cfdd071a003400d83ef0bea465c93997231fbe10cc218842d1fd20f145798ae114aa102c5f8823b01e93fa67f4840b081e2b6455c892d046a03d27f4d0d71e0a0e9c7fa4fdd9f122bcc2168fdf0816430a452cfe9114a0bbc17090c106024152768c42d21e63e9c1cc90c29c33231416e4d079da2422c7ee8d07200e0bc48228e19234602ec8418604a1170e5484082ef2181420eaa582350901419e1e88ecea08f439c1779000a08b0b94a6350418d3e50327acd08b21aa0bbc7fa4ed19da23d6477d4ed1872a0e5c768502daa8e419417082e505c64004873830d1ccd409e1548842a04b0b84172954f05c60f8caa945f5871e0e34336801b05b917ae2f585f50fcd402e70490b9073a43927ffcfe107423b7c7f8c2e91de53f86ac390449fbf1f2c59a4fd3926a18127e0cee51dbe0bbc7644f9f808e3e7a7c7cef72a8e0e841d28fe5233e42ca735c0fb1f1936a66d482ef05e235926d4cda905da35c270cce6b05de38627c6c3412a760bbc1768e7e9e8b3eec21990ae9b173e346c58f449f1b3e347c7827d1e693e36140828b1e5913c62789344830f14c40c34f8b8036419a7bac691092d3d8e7998f8d072a3dfa7aad313201212441d183a121e647b478a4f498f3e3efa7a1c23b011e0782793c7310c4e5b4a766d34124412ebe5d78b3e9c9b1834a41852527a12ed61fe914d1d725b7a5d7cb9d1776183420481f903562b4c10893af249606044279191176a484c48d88e3040e18343e0932b07a65ba43eb87990b8612d493e8bae9b2b1f040f78409227e213c96683eb1236484ca4196f706aa3d0a661c62327bd2f6611d809906fe5cac1648695059d05c6294870102e129be1c2967694370f54a8c81e0927f149ca0c819311ca484c97b48bd83ce07840d7824890df386c7f0904d05ce393240bc0d5109222f49c294848fff396c7f982e720b51fd620183fd16ad1fce30787d992da44c23eac395073240623e6c42b07651f2e21683b28f5b452cb094723adc25b1a38bc6d122751bfe5f582eb05e63f3235dd12323fd1ade35b86bb210e0e547f146bb87460e647ec46b7a1263f6c1ce907e8cc71894b1745ffab2e48648f445fb88623de22c0cf6f1b2a04e470344bf94de0f245d3445b8cb6330a229c28d08a509fe058827f05ce1a9a229c0290d6d10ee0008e0b1ec20b9c79b437b8c4648da1adc01929a61d82132c69b061620fa131c2e502663534437835a837f183cb9c820082e317942f38bd9097d008e0f996608023004437f8723037e3d543ea81712666008a0b8c0110dfe1c8c10781bf0faa2a9c7938171170d004610787230faa06fc7aa801106f50326a2e85c50b922a9a008c019019200443e5838f0f8a538c33187d908261c8c2f886c70ffe1a6c34c85ad087649d40ce40118192180c3ec8ff70032083c331841300221c8c0df8f550faa1f1436387ff0b5a16fc113826504c60fda132c1f30c3617c40c0819d040a212c492924f0f32558493a821d0d42114c50d843121be0e8c80842638f960e3c3ec84130cc61b1c39187c50c0617c48f8817f0f524f0c132843a843b17fc2f894e881930324195831f066204743e58663003249543ae87f50c061f647fb820f0826004439187d5037e3d543e285ff0be218dc1fb82630d760874218838f0b0247c4a6d95f902fe174c9e1845b04ca136c49f458183e6186c2ff87bd0be20604102884b124a3d242fd95610ba616045b291830fae1bf426d8a1b2282437a35dc6630fb2104c39187cb0f8a180c2f882271f1652749ad95dd0d2e47c4021831084c71f64209872304c6181e3ac843484c71f143d48723033a0fdc08e81210fb21f2c30185f1043a0e3c21d817f04ca098cb3740c98f96198c00c92550c061f6420987230faa06fc7aa87c50bfe17c41149147045a0e441fb84310c0e06743d48e3705ee0c2413280c926b5181e2d781f30c3647c4a6e81810f32181a107c7d92936104c39181bf1eaa1f540f9861b0be21eb435d875f27524f5c080871703020814420884523224a2c01181a9041e278c75e8b6c8f5b1f64331841300221c8c0df8f550faa07cc30d80190d8e1eb40c0819d126245b4102884b124a1fccacb965308a6157a3d6c7d929361c8c0df8f550faa1c5e3e587c50be21ac476646c78f961f3492a94d68cc71c8c0df8f550faa198c99989448cc71c8c8e686630f961f142f886b11331198e129866304b21f2c3e287ad0eb238da349c3e32a65124698980aba012)))) (q (q (ReplayFast.packedGroup 6 0x27bc540823b0baa280c105927b0b121f743f090d5221603eca8b91a110c6133431a8c071da6145c60b49ef8316060447988cd0c961894219843107de18cc712824123d226cc3ee87e101a63354862496991e623343e583ef12d227ec712824114b62a244d980d313dd27ee6148a8116a608ec10589ef922e08024b4c8f3119a192c3128c2716ae09040f781a712d2281c1008841108a464494594031d7a306cb1d8c0891e708e46138431046208d446683ef11e627bc0c08d49208a0e841cb8e1f1fe6442c8d049ef8402484c472857b150923ce11a8969119b0fbc5e8464b87de106c3e8864b026a50a45e68bcb284e08c45a1464b8f9623cc4668193184a29fc7128231047630845a8864b14652336466819d1c4a08c47d98c2692172d645048c2f03de034c298890a91e710cc21881b7031627ba466c431086623ca0bac4331a0e5c8c1ca9522803f1f2c1f7801f02ea2b145ca8b9f119a29a41e28d4893df0674479cef7208a3b643f082ef1e3d2336712823104762e6459c89e50c97183c0f793ee82eb007c219843107de192c0ba90df04ba23347ed41758c96007c0ba88cd87a22a120bac3ef085a007c0ba88f3048208d432589ef1a9223324f7c28f0522097456c8a73179a2d0c0f7950a937b451c68048f38c96007c21883ef11e60a3c13d829104ba2b64539818b206a372c787805d205523ce21883ef11e63fd453948f3868a26cc1e88d488c9705d400f8431085a0fbc71282310476440c32588f3119a0d144e189d5140607bc3079444922f50f442048f3851e09ec148825d15b22f345a189ef06a6509c73390351b962f3c5e580fb00ba00ec9c180a48c97440c11d823102ea007c21683ef0c960bb41478b43081e3e9a325c42d07de192c466cb43081e4022325c3ef13fe032c1a28347140a1c947c64175803e1f2c1f78bd302ea08ec5048345220505d63e5801f07de2f4c12e8433086241543258345068e06748058a09185e15b431281751a06448200fc8cd11e63f7c3e5843107de007c48b89bd14e2062c4fd8241046a2efc9bf8b4093f729c40c58b9513da35941a68bc3078a3b3c6f582ef01f61c9478549bd83e63894118823b177e2d046b2860f22e6081a48bc8cd11e6245c4de834504761f2c52049bd922e08c400f88f30f9610b41f78b490812435a4b7d45f0db5245e00f88cd11e63f7c0f987cb07de1f44325813517de29ec48b860f046a25bc520464b9fbe10cc3e5843107de0d1412e83470c9626f455789fb03262a8c2b686252016340c0ba87e10fbe40dca97892c93f7097476c464b8316419a0bacffb0c960bc439f8e1702ba1e1a00fc8cd11e63f7c21987cb086210b41f7801f003615cc0bc817717c205d4515819d0c4a27ec1208235122e09748128d03238a3f324fdc3ef08621f2c4798fdf119a007c5f0843302ea28ac00a910b20562eac6d4913b13f528ae11d81cd22162eac89d89fb04ba0d1c1788a2b1ff61c9451e417582ea15cc00a828f05060a6c80581cd03a232ecb148da0803f23344798fdf0f960fbc893801f0476090411a81990086245c5e38da9833a10c421987cb175632ec80586250ada10c412e82f122423fea00fd127119a23cc7ef87cb08620fbc00f80cb1aca44ec4fd8a2b04ba0d1c1788a3d0e4a36a414d8ffaa27704e46d6828f1b9535964f680d31729007e8938181119a23cc7ef87cb0862080490988e5003e2eac5e34be191e61f2c5e34bab9756385c1488d6c97570a3c14d8d64803f23344798fdf08661f2c21883ef01f639dc021899101ea067c0cc801d003e175471281cd038a2eac65d93e10fba49d422b88b5176f1ad4a2f8296975727b45ca8bbf069a183c47e8bc327062eaa466c8f31fbe10cc3e5843107de23344c88be121be440c4f680d31fba442c5db8181008608040cc8841046246449d78b40976f3bf41c891a10f2a1f9c81b8bb703263b2c77683a31de93bf677e913b1dda0e6c83f513b87420e547754efd9fb63bf4765510b8036003407a5103886610c41f790df086610c412e83c31fb5437e5ca8fe52a8e42547c791ed22152f8611d8241046a437c48bc91716912336466823b220608d45a48a6716820f445f05103919a090411d891721bf2f1c82ac25d1fb6402e1e88ab2922f2fbc53d8b95034e245a466c0fb1fba28ac4664fdd9c2639141ca83a30742390c72791ed1bcd3d6682882e71ca139ae8578d0585e6394266ad5170ba2175412248a5914a4202479c7c30866437c0c0910311e61f848f68fdd19aa341c1ca951b05a63412683c43308624152682c1f307da225c424820105da0bcc8424cd5a1be23cc8f687e10fba1f8c8818433086210b41f78cd52a76345c68c8ff322461a4c841961299ab3d646828d0691e710cc4798fe521be440c1f78cd50c4e1f94312819d047639aa6afc00b2a39335647990df22063524219913b0fce1f1c3e4911f19aa0e647f7951b05e247d470a4cd5a02a47d4a9f48f3a1be440c6a484330746357c80588f305de0bb48ab91551cee33528abc3ef0c4e1f9480a8e7d1a5702ec8ff48f3a01610cc21883ef0d6e34ac88f81790cda45543f28625202a23cc0cf5155a2aa1f9a805c43308621f1c805911f05de1ada8aac43307de1f7ca978ffd28ed44ee8818d49228e346489d51479a2659748a1c39919f944ee3ef910321be) (ReplayFast.packedGroup 6 0x174c2304ca3a50640da453c7550032229a646c01d2add293e28f8a4e985330a414382851add30a66b3829f1c5530866b58e23051a392a5dfc30d177e57ca60fc01b001a03f260bcfc11ffe009e0138eca980f1f841d84a2b833a47345154917814624b416f8e37180e59748478916980f0e8c8454be18ada4b625e9c39d073e3b625e7cb951ef23d4c5e5828710863eda5e5d6bb1ef12f0e13391a9177f00fc0b34b59a0a20bbc83c49719fae23347f2483992e247d4aa68301107125c656f816b1552155c00584c105ba1d2c4b84adf81820cac260883905b92aa60b581670aae029c009805d05ba1d2c19e44e78a8a1402032c117299e190403285af26c212842734aa3a5aa309a376d59d18322a8c5778a8103160f14a9286ec95472a8c5548b891f8a2cb2551d4a5157e35d45284a838aae4c2a48bc6931fc5192e3258916945722d496e49ff802a00240cf49eb876202ec12d49d5817655c24dbd07f1fce0bbc85c49b3a94a2d5a49fd3c10935245e7f08fda9217070c52848f580ca045cb3d48f38baa2eaa442c6051abe1202436d1a92d4a3d0a3e5ccf10c090ec600087cb07623dca41cc7870f0a155cade47cb80023d821d8c2e11e6d0c4e1f78bab0b5215b43ee946715be181212dc25b11ea3cdc1768e0a84b73ca4b578dfc84230c4c0fe420b807627ac6464203803e36ca051ce1b10d9007e47980a3046238947f483ef003e465c3e5842d040620e47d390c3294a0ec41cb8bcd04222d0a101c8f3014608ec1188e2504b63fa41f7801f25e21f2c4858203041622149a981ef109e484c98d82070c1e3082105c0d3041628cc4ea819313e9242e47983ef003e465c219842d071642047689041136e0bc472a48f3814608ec1188e2504b63fa41f7801f232e4bc43e5842d10fe23cc10184091725080e6128a0918522d640c980d3127e171448581ab0406304c6c78c1e91e70fbc21687cb003e465c05182311fd221fc11d8e2504b6102c207888596a22d4c0c98885122d21fe41c840b081e2d0a41cc8f317a5028e41c8fe9294a0fbc21684310866007c8cb8fe90836096ca14819d10fe29fc0c980a31e0a3bbc77d83991e2641044db82f11bd9028e7f4825b07de10c4219801f232e106ca14819d107221fc53f8193081e296c11a89b301a627fc515834d01462a0a43fc3c503163c3a41cc7cb18661f2c7f4825b07de2a8c0ce801f232e10c41c58ef9078a2aca12dcfe907de007c978825b0f9613745d585c30baa20e4619838b10fe2aa41e2818b284236241d4487f97be2aca41cc3ef003e2eac2e985d50b864bc426e8fe9294a21fc540818b284220dc41c919124264d4c1008b53046a082a43fc25b0c1e2a1460483c5031606a490e9463106e20e4503919110fe08d49a994b907512eae31292f11c0a2f5a5cfc6250b1d2a8e0c9818b15452e66178904296732ce47719063073e414a59ccb391dce0e5c82c4b39874a0e647704aaf9dbe0bc46f24a7ba09e38fc178907694e30e947334a2b803e10cc21883ef13fe0b945388f0b1dfe37c41cc9041145529c63f0830d0e1128e651c82e305d63bca51ccde705ca37c2515cef51be60b941868f1c9407391c71449ff9dda3bac6f3839920823bd2051c01f08660fbc6fa812b281a0114a1b80fb27b21a5400980bb29d63a1c05181331af926de00f842d07de1f847d394691e220e5c86048cd85c20b9480b48af85c20bb4720486f9eb23f92436c86f10da0bcc7e4486d9c260ba4718464bab12192a00fc01f24e6007c218972320891a4e70e82e31fa9192e7e682e51ff5009e7e082e51da9007e00f80270c9610cc218842d02ea1a4ca8d8d3d1a7e1ffc3f28ffc803f009c325801f04f210cc218842d07de106c3e8954702ea1a4c69f8ff31eba416c1d190d30fc228e469e87dd0dca1a2443687752192369472d804302ba4f92349c69320121a4c1ca8fa690bf27fc5018ccc804f0fbc21888cd0bea009c4628174804f0fbc21885f5004e05d224cc2ef2a5257fc409417589323f0c76c402787de0b7437a86e1086223342fa89fb0fc21f743f191a31fd2192c00f827908661f2c216841b0fa206742c285750ada28ac30293112106009c0ba954710be0e2c7f9485f94721a244db886d10be1da44578e8111da43f251cd0e7072a433a0bac3ef086223342fa89fb0fc205d451c4a6985de395c1ca8e6294731f84219953a945717d431c89691a32280e50182ef1a6e0e546a14a039a4e0e5469249ffaad227fc68882f119f527fe1ca82f31a6d27ee71b819d118a189426086f70fcd27be3e392a30ded23361f78fe90c961f2c2168231119a25a62fa94a511e72d241c59520919b08c43e588cd1726192c7f481f311e645cc98d48f38c9645cc466823b1c4a3fa432584330f9610c41f788f31472328c06986250baa08040c0927b0fba1f844f789fa91e708ec0f987cb0c1e081c0698a40919b192c219842d07de0e2c2fa840b1149192e7f487cb11e625a432588cd1865245ea23820101a62752466cb57122e511a325c18b0c9608ec542464b8c9606044b4863b11e62334312843308620fbc12285d524f61f743f089ef1a923e347c749fb886610c47ee97232a520bbc70b83971c2927be0c0927b2216545c94891a101ea3bf4a9480bb05ca0bbc67b4969919a192c312843308620fbc4b481810316)) (q (ReplayFast.packedGroup 6 0x5422101c2d700ca0e14101835f05ae1fdc07e821d0e4a1f949418ca326c238da10ec7f701fa0d7c16b8065070a4054a8d839d07320e7c325802726c24a0c021855125ea06642e9821d12d11fde16b801f00ca0e14603435f85ae01941c2835f0fc25c8c051951b0fee0f7448bc64b072e305a1afc35f05ae01941c28917033a189494e8a6f2b1e4a0c2a8872525ea174c10e8a2a94df49cca8683dd102724b440986b6922f0b5c0328385122e03f41ee8e3693f740545e9951a92d3563c0108c1f116a4bd207ec0fd071d245e05187e50fbe0f7448b435f85ae0e14032801f06be36ca409c39507321a4a1afc35f0e2a1c9407f80652506307c1c683dd167113fe7e59059074e3b821afc2d700ca0e14051835f2a360e3cb9180fd871a1f1c00d800d25ea03f21afc2d700ca0e1405184ff0fee3f041cb835e8fef1f8c3ee958f070a067494185850e3e154426d85d3094a28aa27fd01507320d7e1ee864a85af007c032838508361d8c09592f1232e1fdc16b8dc3108646a4a838bc32d4a00fc3c28331179e015e02b84ff14f6204c1af9043073e3b7a409cc291c61015e51c8813112a0b946b58e231c92392c6108056912b39f41cf8e5690270b8c1759085073e42b216bc7f7232e4bc400f8065070a1d8c40982bd26c210a49e488950b2a3eec7078f6505ae3eaa44ac6250e2a57cc07f94f089ff2254824803506be41348258db720361a1c23c84fe86bf0bc4839902106be36ea44ace3d1c7635a471080571c71204e97887f7003e01941c28435102600fc024816f14de059c44a8781065a0b3a44ac01f13f63b147dd8e0f1b3e3e547d584b7037229d2409d2f128e21fdc00f8065070a04ac13795f30d2a1e143c5881319de054c00f8763112a27ec4b48fb693f7007c39149699d3246e47a94895803e303c21a481382ce0cc4b5547f7a5e2007c1c2804504ce503418690410d2a1e143c593c902b64a0c5cf9361086a0cbcb55435f853e0d7c12747bd8012004c07e44ff80a61a94a5b44e7887e139a229c47908a50a6e14d84ff2a2213bc84a827b206913be13e84ee853740047f2829b050636b4376d5111f8d18fe27f90011fca0a6c6d644ff89fe372c1478dc089ff0a54a0043138d5e5444b47816c814f10f421f84ff0031019600f8065014e1d62032d2d500ca1bb2064d61116a6102c5c440a79262019400f86ed126201940538117154e10a41d983bf00ca0c4c06496110fed0c4e00f8aa2814f10a41c280a70fc21e8c3d28cf707ba1e14158833c814f10a41d983bf003e24c4312806507de20e41698385253a47d48a582dd02ce3fdc00d846100d653743f385c30f7a2a9c55180a701932afc94a8b88814f069c0fc961107d629dc44a406587de20e41c280a717c6007c2fa80650192189494e959d23ea452c16e8ff7118a1184b6189fb085225a2064c06507de17d400f8839070a03243ac8435064e27ec5df91750f0a38d40b340c9870a0ca4064406587de468c00f8839070a1f843ee87e31a0e155c03286f505ba0ca45a180c9886a4d845544065870a0fbc00f87e11a0e155c3f187dd234620e43c2869100ca1994a358b4305b901961f7801f0fc6468c064806510263064189406587de1f741c2801f0fc2341c2ab87850192567412b854500324b74ade8be3014e18fc21482b100ca0cf40a6896984b625a4539463f87de1f8c3ee883923460e1400f87e11a0e155c5a185f518322d24240817481930e141f7801f0fc2341c284879917c6029c41c819d19aa567431d80c90c1e18fc47191911a22333452d4d11a75e4d4c5444be3814e295241cc3850aa21c948d187871cba4af2053c3ef070a007c68880a7060213043c080c102d51f2612d8bce814f34441c283ef003e341c3be87c9102610a4053883905620cf40a68be29a231f24214801f07de095c1c28d110fc21f7468387850a8a1bd43a78aa900324b749b04d11870a4f243e4842907de007c688883895531bd4195954d05ba002c5544d118f92204c1f780a7003e0e149b08625253a47d416e846117c7096c570481388520fbc8d1801f070a241c15e806526c24f243128313253a3864b6147c9803e0fbc1c28435064e1f241948bbf0f0e1e142a8956522ea059a3e4c3c5070a0fbc00f80a70bea27ec3f08d070aa21f247b48be31ff6204c17692831cc52f8e1f7801f014e17d43e482ef1e591f2656c83c52a05029e1f783850f921c9438a801f134247d426084610026002c06095f302ce05ac2ab8781014e4d84b0e84348f931f2430785cd070a007c5f18d078f0e0cacaa6816a97c7142431f88e524262f8a3e4cd070c4a1f243f387a30e3e0e141f791a30c1e173412b88a70f0e142431f88e524262d240f692a09693189400f856d2d652d0e00580c5118a39d49aa47c9870a0fbc00f86252346180c3e287c90dee1f747fb91f5118a4af4b61825b169252945a14d07833a007c66a948b17be2d4266ac01f07de07f41908065183118463088df6999b119431f88e32322333466a901e99ef095c4534889914e1e123fbccf7111217343fb8af32d2a2d5a444ca8528c229544448ab299ef2a9c0d48c271652222465847f797be2cd45ef87f7158133569d78a63031a2b02666c4650c7e238c65dd191275e2e022e9c7870d521e2a273c43d09ce0062230c8c50036002c31294dd173e) (q (ReplayFast.packedGroup 6 0x8e1078c87042a28cc6118ca701aa008c385944c842b21fc120821491c307bc0f98b50914b32ac5c18647075e325243fc87f16492236aed8560837f03640df487f95425654650485583e659c23d9c10708d2145c9f6420f841e308a3bec78b09b63e7c270470b90824644385420f964a1df440a861f0f6619342d6820f280d1ece40a949b003e1eca3f5c7410fd5205640a8ca0907345bc5c048198c1a1f047d148158e2a2c923e4d6f3084217842ef87c88fab2234b6a47c99d720fa23dec13d0c851eee16d92c68f03183ca244715984607d438a8c548e43484c48d87208e2b1c5461185958f021eec0d78231082a111c40a9287297a180c3db83910ffa0cac2ca47bbab3a1ece5c09231194d1e6e00892f88f03308c3bed4a519511c566118bdf15411c2e9d78b7e8dff177c32146ed86aa5754a2446e3803e10d2366c551266d1b0e14d82968d6b0ba4857468da76e315232cc507003117fe07493308bcf59a42f3934683ef0f2420285cd084207dc91942158eb20674550888f164907de2ef93da83eb0f041fe928f255a16642cb8be7113907061aa92ec8057069c20387bf2de21e6c3ce83cf113a227c4509235241e4644aad891b2516165c3d981f503ee085495481c1262a1b8c028802b0cb1174e310864e8a8b367435a87ba89ff18742e893e71f0617fa277c7bf10aa48e2206c40d1dad139e2e896052d1a17fa0f1c5d9046606bc0f1435fa7fe1a3216bca8d1f422922147c16d007605aa043c4e70706021c0b6420385d637220e3ceed21260e7c83f40ff8dfe41845f582e71ff5023e60f950480f742cc80c82911bb101963c687ba80af080c1c2806500ae15449e487250ba601ec39283d505ad01ee1f78057070a4f243928065047615442e98787040610d404782d680af015c1f78203070a019411d87d101fe0d7c0e3807b076234ac12d428385060c4c1778e0885070e541cc953e838f0e14032823b06be10d407f805707de5b6c4368785011f0cbc5ec407b870a08ec21a81b708361d8c095808f04f202645ec82d10d9e48640e3900d202e3f946d6868706c200bc43d88791032237c03d914900a23f5c1938e9a838f071c1b0887b10ba09346e8802d21f5071e8578dc10d1200b4385886121622044192914920a1023e1c2823b086a0fec5ca863f011e02140e381d52e520a0c14793131a5e13bc5db8276851f0a0c31f828f04f60a4c81a951121c50a0e31f90011fca0a7414186ed20250d7e02b83ef00ca10a41ea81d307665a94939835f172a5c8443f8dcf1eaa0a44804435f870a019411d805707de0f54b5281d301fe0d7c8ff80bb07610d7e0b38adf014503fe02b83ef04060e14032871501fe1f7cb0d8cc51abe0b748ff927309fe0d7c10e44ff80ca08ec1c2805707de1c5407f82030fbe33146af91ff09fe074c0b7878124e610a41d983d52c362e544b295b089ff1c541f780ff00ae586c27dd27301fb1f5485e8ff30746434a02bc0570e4a1c541f780ff00ca0e241c2950709f647d407e84ff0a8a38da27fc3ef071208eca8389ad0712541c11d84ff0d860b8477583a7210d1b0ea838f2a89f7015c38a872507de03fc03283892a0e13ec3618e3708520ecc366838904760e14b9089ad114a2e74205926316811b361f780650712015ca8384fb0e2a1c9407f86c304ba1df43668cdb19fa0e7c689477d99fe33741cf8d148d9b13ec1f7806507120e1411d80572a0e1c543ef87e50f5a36ca361c4fb00ae0fbc0328389070a08eca8385f51b6513ee02b87e50fbe0fbc0328389070a541c38a872501fe080c5ca86c3208a1b34214965d071e1e4c1c68667002a006c0d6817d04ee238468681df0b824eac9b484fb2b351b3603283ef00ae0e24a8381750a8b10a41d997211071015e032838907de0e1411d86cd0f0a015caa68907064a1f22189ce151fb20bc47f74057870a1b343c283130aa201941c483ef0efa10a402b814d0f7a32fc19a4057870a019411d83ef06261b343c2877d08520ecc2a2838908361d8c095891702ce0cc44fd80a325e2370c8cb805693f70e145ca973111c2465c4b249178396023c0ef8153235208ac05188392cba0e3cb9187930cce17ac9d5477d871208ec436843503c20cbc0ad80a31d251b361c2806504760fbc1c4884306261df410186c30d9a245c4fd8a2b1c6e10a4ade8adf2bd654440b34a2b93f61b0c11d83ef0712210c3ee87e30d2228acadc885f2b7a1eb2515c4292b7a1b6c35795ea93f70e24ade91f4922f0e1403283ef0712210c10186c30d9a0c4c3be80a32a36053448b833b88520cea366c5f52e4603f405146c387de0e2442186cd08520eccb908839071e197c361483990fe58fa189c06507120fbc101838504761e2c2e98d0710861b6c32f8691107210a41d98313071e27ec5ca973112cb5c8443f483987de210c366838f122e546a366c29b17290e2611d83d527750b5e31386db12ca1a44a64420380ca0e1411d9479040603c42ab86cd281a20e439293c90da60c4c1d88bce8407019411d8385001e2a0a032c3ef00ca007c96a82d704060e244b4cf3d1f0e5c8c93987f79f7e0e9c7624389803e54dc1c4801f077e10a479e839b0b2a2f34539943315b11f563ea9001073a43a21afc35f0fee0b9c82347f7a08e0e741708e4e86bf411c1ce8e3f05da0e74827421daa1a) (ReplayFast.packedGroup 6 0x6048c984ba976b14b47ab44a78e4a1524253960c8f7b1b340fa8b570f7a281a3e7d34f182d1b365ec841b01021b342ea8be70302033425d46cd800e07d461142c3946e309c5768081000e32845da837303e617544cc899d035e4cdc366822f022e0b0c06685570f9e322ca2d85f319624d540b386190302032c104d33f0411309694894ef0621129e2538863089e15240ca808a9687127c5a14c17835e08bc8a98edc914f198433988a6982b2ac498c8b90979f2dec2348b6c95db2f3c5768bd3996a52946154aed97a62f3c5da860f180e10143768aed181f4edc4f14aed97a62f3c6038405176a183c57688d9283e1dbcb7b4aed8f6a183cb6f889d114648fc8fb94ab0fe2190c5768b7b0e7e1424af88b6c980f4edc5c94bd3979e001c15580810baa301420d84bb03022f9c5e944bb8976269c6194c05996252946134beb882e569a5f3c1af045e44d25e7cbcf185607d46564bcf979e2f645da4be385a60f925ecd3b703ea2d5a5e7c00705560204b268625019a105c0848bcf17a7183c0fa83c12de6281a5e7c007055602042ea8c27146e32644d3851d0302536c93d9723225d1b1e36392c8977f4edc5c54bb78b962db25dad3b7170d02065da808103ea2a12040c18b01012ed661389f9154d12e638088b9123612e45c4d6352b9d28f651e94a514092e16a528c2c97070ddcb584b81847a58ca588c35516212dfe7ce8f2f073a3df25a8c799230d1ef630781ef227e213c90982072322238c3de96f69687142c9ba4459832e1162314c7990c51269e1fe8bb52d365b7a494c79924f9249692b85988fb3490cb8247a181aa05c4b304721880a4e9a342d6b7246a10842d1859725fd18ae11782c287d72244472872107d5140628080188c27218c342927889db095412b8334810302042bd41a5a3761cd20d0cecd140d04fe0f781a0800f13b400340558f7e3a3a003c055000e481c5c9400780aa1f6430a8193000e17641198c3324da212c4928613268a32da003c19300aa269c3ec8575156606742e4959f196e0694520813f000e32d49a68f1918fe15343158c90834b015455983cf0aea06740c987d908362d0a003c3cf0b92064c30a8355256a3ce4494889f00ea01b40d292130d8a08042138d590f42001a5a1c23707b63ada5a0c62d27991f6627680550c2a32c43ec8c328a6f189c29b4ae5ab8e009253bc401080e2d5a4b6c1ef03e62d5a453c8a7087e50c400c48ef8f3253223ecc1930fb123663da941291371d046fc483383da0892414d6732c75179609385028a671ae4792410b9052042a276c19309770f04937405595ca01542ec84ed0ec61bac5a2964d11364cb428492070976278a276d20709da2b9402a964d265a2e2c4f1835516ae07cc3fa8a7689db0154572841b047a55e41f9405580aa13b40c986150aea44c44b68fb289db01549038b8683e306bc1179153044a17cc0fd87e725a60c1c0b3414594ea0fc202ac19315ca06bcb26861516862d445a085c52262242446c88e311ca23bc3cc87a11182484c36292c110664c6c9368201265e07b42f281f10196034c220925f182225d45e896910e623c9c61584df08ea0d542988533000e051460d805509d92d065a881932c9a18548c98cad06aa309c9369213113e2d042114b519686064c30a8a3722622394909926d140d2d26369964896870334572472f8f3e32ba38ecc1b075e304225dc61517162d5c5b98647269a07cc06a948516f62db4423849f088612ea1a5c72f0e39057e39c8b4717222e2c5b98b7b0e060d2c06c850f1ee6382c0af8fac96830ff46134ae58326106c1ed970b0aea06747874adf8aea1f443cf95e495b344fc427891b2d923652554c4170e7652f400c893e8e77105c39d81270b7e08aa551d2990e364b1a550cf411ee20a346c644d1898e1344302487d802a06b49f845998ebe006492a43ab813605a21a1c38b06860eac43e85990b2e2f9a546c5f304492a0e5d78bbc94ff064ca5d4a738356100c5394a77a6364c84b754a758e624bca537c11923d528ae2a78ae4902b0f24b624123a7ee048c012468d879e3ce2155cca5107220542ec863b004631543468b811de2308c0f98a6f19521f0c2008a7514660d5415584230e82227c649921326ca28aa53ac1af216e17bc08b8c87192608949d385f3263a31d2537c02310722054346863b1de217649388a6e94e70d5492d4a6f80460fca41cc839154128aea428c8693f7177cb3448399072308c4fcc3c907fa4ab444e88a1110e4a2c4fc49ad879248424b2c36307e1245e0f9963891c3049c8c048a5984621fe3e08bb490733154011c0231649019e11d806688d7176c04d846a8b2b06c40f4402398461654011470ba7a6082223dc4132c31008e0118b24841f0024b2d402380461c2c43f8239041e321c23d8a3301aa383c1f780fa8e17008c61188392b3a32a210ac511199d008e011870b042a21fc11c9481041e2384a528a7f114a3012470c239255e15642f986510b5e596210ac87f042a008a452cc871466035403a8e0f2cbe367a385c87f0046329c10a8c23041e321c7668ca4842b526c654402391c2008c653883925122d42011c20f190e21fc0118215146622941078c87042a28cc06a802310fe1c2c3238c25170a45cca26470b841e321c10a8a330e162d441d78c148e170354a268cbb1081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7bc0838143105a20bc9d892130bba59a209fc04f027e301243fd4a1045504fe43f8ab305be38941fb404f809e04fc461804f027e3f1461948c38316226a09fc13f1809226e0f7870b258a210498043bd873e0e941de413f827e1f4409a83ef11351c2e20793ce842b15b410a413f809e1c2c46188db009e568409f80228f7b1ef455848db9f322ac2461c04f196e48c461948b7875e313a3dec79f124e4c6a385c87f03de001c9448c62809f013c385888f07de1ef2447c7d107de04d2385c88f0e1522b66278741199d223e43f81c30f43001c60041a1a6fa3af2027c70b1136301402789b31725013e02781a1196d151e0db819d0eb2223a0d0d4a51861013e45682390a8e52043d087bf1d1e008c30e89312b4a013c51d81a11451013ea52804f18211e8630d88b7196a1e8464848b7948224c40118e8f0f8230ca456c8b704721efc74788ac916f08e463f85cf2b3e22b6a7f8022914f001c5b148a5800e28523decbef179a07cc3de470b914a30120b8c52902e21c2a452c89b02be229c45289b2914f2e4c452c8570be619aa44dc00710fe5294600487f800e3192426c0071521205e0038a7d294a2a4a3fad4e502e91fc6844839b1fc91ef60418bcc8eff17ccaec47518c2a186464345d78a82175a0f1d373115a078a3a6ca8d0c891d2606a8f5104011d165b28a968e87174430e929101ee2314552473d845e28ba390c629266d0e0e1c18b488e3b196ca3545fb885e17ea366c2e91b491a361788e1088971a04225415582aa1dfa342c76b1a3d18a621e88a68ad30bf469544ff85fe268226ec6151ab112ee0118afc88b3175422c44b98e9a1d243a880190cf1033e01480ce890709e4b9844238bb6120a20dc5b9254d1036668918487ff1a5cb9d42c384ae566211ed44b291204cc4f94215a24659920fac12f1aed04163b490ee81034bc426e4007800e020408288390bb2085465381f5268908560828007114907d60828007010207d464388390c763bc411e884d146507d641c85d9168a0aaa0ddd4a51481057e54294a51565051620b86c6820b0514b26815f025602042e881bb042a0b0c5e99345269a58f4119896d0d1a2f940fa88db02090b0e0dd84ff028a057c1aa8423113a227c91f9213058607cc9108be8858705140af80810c3a174425c8c10842b06ec0a2964d02be02042e8841b042a4d149a682b709fe04ac89683db21b20fc410f83691d4e4254099812f1b96597c73342158d0a05140af80810c3a174420d912d097632446089295153506ee0a2964d02be02040dd92b912da1fd434694852426227cb6f41bb8102174493887c50256106c2508243266a2fac4bb8945131e267c1e48916828b0204b2685d1168a057c0a28bd302be59340a2808109fe0d54b7b8423113a48fc0dd87b5116e48843f88c1b16ae1cfc94041bb82be59340a2808103765bdc30e8645172506ee0af964d028a085404085d1168a06ec1ff840c842b13fc04085d1168a057c095856928c225b410a835524b62d5a0a2c0810ba22d1420d87c505864ae40a297230c520d545df462988365bdca5c83c1217a42244b283d885871744713801922b62d1420d82c317d625dc4a2899f131215ae1fe8b1089730f0425d415f8ad6057c52094a5140d057e2b5893b127212e45f5815e8ad712e40af80810c3a174420d8f811eda33acb89823724e218a40d7913503022f4c27f89a70ad518a625c80810ba2057c11b92710c3a5c4c6758f6d1f0218a4342caab196a494c615462989fe15ac31487c324662a6c54f93a7152918a64fc8ab28ad7304460d8c09274e30ca27fc3fd080a30ca273d221247e5a5a25cc15f097228fc43f8a068973020411b94fe893f045c276917a82bf020420d815f056e303c11e8ae282bf1a140af849f0d1a4edc040861d0ba2278c5c58b81047a4c745bd927116da1c84603449f883644b4908862914c5057e342856b181e057c9db8b9082bf4edc30d8081047a1cf4284861d263a2e045b98b8b16f62f3c0af849f06ce12e446192650e7e139c27f89328d1b4edc5b9468581021a1434680810ba2106c16186cd13c628ec1218a4111b24d943a08a308d9b02042e88a2a8d1b02042b58685a16e303a2b5c5690ad6186c3428a8515b2298a342c9ad0c5327e45ab456b972226b45584569971626b4555440d81022aac5428355080237e439f874125022a7a1ffc0810ba22d141e7818b0d0a0ffc20083550d1a01d48ad8c08837702042e88b45196a06ec55943ff996a10046154215810217445a2896d0836090c9b2856907fe15ac20682151481103692c8355137628c4930914f081915ae9748aaa8ad3278c5c98b8b16f629dc1aa889a842b568c64f404f81aa18643d08c2b1936013c2888628820b2dcc4ad895f13c62e4c5b68b7b0c32521431787c3093e21044238215106a230445d87450e8615a42b58b43020a459a25dc0d50a52186495a889f1146484c40b939904010b0e9388a2b048506ee1e7818b256a228494581bb00ea456c63f41f58e3a2d5a040c1f5184e0204a528cb0810307d40038ca1010259342ea82c3133a2664576841b0f8a462c1f887272e02470c94c92c723260b6c5c386fb109a322a0fac0070e2a1b343078aed0f7a07d4503964d078212ec8c98c33080a1f64b6f8c111146218c8fb88fd181112eeb2687bd15da) (ReplayFast.packedGroup 6 0x80608f80071522047c0038a15023e001c00c83f312fa2d0c3e283c9225a08021e4cbeb00f108060d4800726462a343cc80d314ea2f5208fcb0114aa274408f820113e615ac5794271879206a41fe84248403456c585411f87e6187c8ad8b450e4a153441e85ab0ba236fc10084a31b1e5b048c0877d008e047c18280f484030fcc2a68b450ba2187c8ad827100f22c045488725031a23bc46a884b263e08040f980cb17ee2fec26f844113fa11a403a8517116523be39284dd084e11044774271a2b6001c58589d114aa2c7c28b83c9000e274452a915b161601d41f98b450ba22c942a68725033a063c7848d7f07c209c49c34b89831a285461f8c4f037a2d8a5c2caed1649234e3cf88d324110ee61dc8a5494170d5492c8af28e1731946008b6312da1f0c38549d793ae001c4df49c79416001c4e34b81809e2cd23f5c9d115e62c2c5608a990e822c7c0fc87eb2795247e30b9459175a233c2f1891f0fad2bb65768b3296930f0c5d34b438c76013a588c3c514912bf68b78af295db295402a8b3495332a6459a4ae39b8e4384730905f1ff209fc8174adf99d23e141d38f2a95b31974a6c42999b1a3dc414c8f2895933dac70181391b212ab60588f3e8fd7041c2d187ea80cf15b40334aa594922c0c0e18ae6954750943d4819d1e192a765998a55031e2b7a52bc1c314ad2a662078ac0927f52f449f4a97834e07bcb49434d95c20d344e84a9396da01d44f14a8d831a543c95944ed882e045c2cb84ed01da126a468cb1529062bca45cc00706a20d544e046a78e02246c5c486a6913f1104353c8b9123648922cfd5d10e02227c48d84e08b2f045cb4443cb824e2c7a1dccb3524a62bca081c1a907fa0e2c89e83b907ca165c2cf93790796234493281030d4d139e5808c6309ce300253ec04f16010d260038b3315c20d2491e48d391a61842101cd6d040636e203cc839097501de50a8c3f0a46311a039c07900e601dc54a4079944201e44dd4a0d8a4a283253bc5ad1ebd112e4af8a34805f00bc22549898d6609543af898893e7317c0038b2e91531d7c00c825713e5142e7f58c771912142c64b4733848e05aa280d10b03fd10fe63388a8836706cc399443d887a10fc2804a738e5a2a8a16cc05d03960b6243ac9c9000e2832342c8750d091c4e004801301e91c3e38786550e25293e022910b03322ee217cc0bb05f250da51dc5cb149d28be3fc86fb258d28a609991e4944f17cc6c949b380a626ca50fc5f1272d28660038c4493f706bc1164673974a001c56846598ce610fc2cc865893f314bc63449f386521b1a07bc4d101ed1af635286bc936b102c2078b5481cb18e4ac940e1975e2b52026c045009a138a001c0e1000603924d9c02900f91d36119874c8cb310f432c49ad8d12555401649a78e1a20944d3480b8dca0bac40549a781620bac07149a1934251ccaa449a18066475a26dc0b109b6038a4cfc12f2371264e372898fa88200124c4c32f06b526060ec824a927724ec4b2c52718d5257e4c98a2692b71a9435f88dd000912ce01a813d09665014072493b9276149450f40dd88ee12cc34080dc9277289c2958a1892730d4456549339382290c03a8ac8805700ac90492e72de1248e210955b1139230e46183fd080a2bda1c3c2df070d230e573840b16051d360d7874c9153547c63785211901226e2908a24909348c462d482da5d22bca3a0cb2f0e822c7a3f6c1f914e51ef60cd8b1e89c3185c95444dba36a557a231d1a309b6138402384630cba47d2383ceb31d5a0bbc75f47058cbe19b439a45dd93021302013c0271f820b847f841a580023afa0d0c0750b9e141494581a082e3186c38080d502e1020601d937b01e9019eb4681a4809f013c033882d010230122a3c2851f8d02060c581b70a8e1774011819d010217240db8759033a062c382942f11362e422eec5d1122e007c9a245478bba08e42a34705878a2b7c65b45dd847253fa277cdf505e23bda1ffc2ed21750d167a791a900920782033c0671809089e0c980228287197cb9a413f84ba0d147944067827e013c41680671c4a1c1c011819d0326020600f8ec480cf089c040823f03de050cad080230ea2064c1ff834f00ce1c142778c8f18fa0364290844328b2103c3da87ec89df064cb33942f1246171c424950118d90ffe16f80fb0f5217748c697431d05050e0a190b709de230c51f41438bb22d1485b88c3147502060408023033a1ea4068408182860b7c49880fb136a0b7c04094ff1c3e10c42198e671ca20e8c7c683ff1d05050e0f781430f7a008a0a1c5d112622d14555916d1c4e14244dd8143153d089e48b8e25044e1c1c011819d0326007c49c93450b5e533c531422792663894310863305be22a449d8023033a064c00f93450ba616bc4dd80d3069a37d477b84d3098e10bc2158a63044e4804301943725e63f4c0ba493b9c4a1744b2b8a62926738943108707004606740c9801f268a16bc4998939299e49fc530493985be26d407d8df49267389400f883d15551c1e00f94fe8e0b2e14a1785c718f51c0e3818aad0e0e2a62381c7030e0a2a72068c19301a1249e3cf8ab0922f0b7c1fb48fd872a390a46dc00718a9230e0f792c50e1621044fd482f82f25412277c61b0e0613ba416c0a1009d06c60748da7035a06c42ff45dd85be04ac06994f28287)) (q (ReplayFast.packedGroup 6 0x2a454543b9993a0ebc51f4349800e22dc50a427180f2001c0398c4682073a24751839b1d3501e601580792b3a01e4138802a80f32c04015807907e61884490807302062b044168a548207188449083db0782004431982370bde4d1427885a70b5e454c379860503f60e347c48f7a80f300ac03c8103111e09c6a4d82139f522cca081c9d100e600ac1f980790206084c5808ac1165e1fb45794213a69a0d244e88ac1162a2c2c0838b0115e6084c9af410393a2464c58a8b01265a18841e08b2f15e62954294835507fa1074138889d11422c2c443889111824a2cb1d8103163d01e616f80a107ee1f4400f94ff00f227421a4c647163d0b5e16f802b00224be41f841359ca204d4857425f8fc242ba11ccfab046712dc7dd4209a8b22eb446785e328ad07d63e086de83c707e491341a18f8207cc41a419b8f865b720a0c1f51ae504d625b909a821b1efc3e18af4805718ec027802a80ef15d400382d6805701cc03b89d1166a00ac310892114aa1554086916d29fe15642a182370e822b0409a8931160104d61e78407124504365858a55162a2c940ce818f08863c5c9f193b508ba117c7918ed90cbe00341ce83911e0500ae58a8b330c2e2cd4015834f12622c2c4698b2480572ccc30b8b3512aa2544580810d14aa2e1401594ff046e2b02086c6eb1c1a1ef44f940778c76013c03b810d29fe007c11c916d2b4201cc5998a55166a2c5456087bf0c2e2bcc09a81f9109e166c48d8b1f0a822344597410d8c76013c08687d100ee050411f80230f523d220c6cec52e9a3efa0a0c10d0fa201dc0118b3514aa06743d4879f031e097c465919115e63b0c09ac239274a2b02086c07700e601e43a88023021a389465b8c8f01aa064c61881f30411047e06a83af03de4fec64e853b18f9043603b8079004601cc095819d021a0fbc00f80fb026a5d0c0c98de0821b008c5588c8f031a17243a4407980f23894599407980e62c540958b3307de188400f85d301f62b840118a55033a514cba1818f161601d42218d611d5e37ba03bc63b14fa01dc0038b3500f2001c9968ac1080e01cc58a810d141627ca086cac102564d342eb8b0b163e11a4086407980ee01cc0038b15166a0be403c916d29fe14241198ac1080e047c4f983550d4e3b1a08fc5530a822c2c58f846926be4e2c46385a3125e4d6203cc2f900e6001c58a80791582101c1a4811f0b3e27ca08fc007164a01cc58a8369023e2c7c2a087550f124f5c8ce8de9161501e617c8073000e2c543a6807913e6066c1e5407984664e8c5928073162a154c58581e328fd01de1dc8c6518021f0c3178a9100e6311c0958b010c3203540f9948510822114423884b119e20c40a08077187e243403a807908021d143a1818b197206842f48441095e565c3f08d708803139c6324141960218643178a91028201e48b685090aa614ec45689f28283035430c856709ba17a45a08441095a313c41481412ba50ee600383b88793001c58a40738c3e01cc4908e8b0792001c50a83c9000e01cc2ec8e271d16313c1e480070c3e01cc2ec86490a121914745915b180230fc5b18107275e10244278853259a231c9ba85e322990f260398e8b160201cc30f892113a20f2403985d91c4e2d142008aeb0fda2c72200c3c908025734579440180e617645a28e8b13e50f26039861f0c8a2b0218ec7310f8a166494c87bb145d01ce039948704820c744268a54863b01cc51585c3290e08dc120854f22da0d3418e80070c2a06345b1912d1d610c76a43823704822c04560831d15e50d3641c8b2485f32ccc0038c628403001c1ab41bd9642001c62841a5816253b20a5d5d71805047e3df810726d902a661c81a9078a4c92040c4011bf101ce30f915b0c76047c03985351c4e193c8b685ad0b8608e400f8023281e020452a8a630e8e2ac2040c023009e2b045998b0b13a2069c03a932880e7047c30f915b015201cc54f8a9513762d0cace949b14c607bc558861b00221ecc6b187b7004606ac3588e01280501ce054811f22b60d34a4d8073146228844f185cf03de0204a7f801f25ca28fa040c1a703de288423485cf0c5a008c2b38a9709d24c7c0a5884080e7047c1a6949b0152187c8ad807322da53fc2848431003e10b4040861b00221fec3fe81a90f621edc39f86b103022d940d281ef040a210442285a125163af463941a583522db45bd8a93179e173c75e862d078a20dc66085a4810300648ad80811346060448984570d8d01ce08f834d293602a48ad80230b9201cc3e882010e8e2dea039c0a9023e008c0c6834d2936187c8ad808107de007c0ce813500e6193a040cc7d193a06f45c8407381a637842698081034a35e417c807317520dac383434d968602a2100c20111aa212c4b6931e84030634213825f291a06f463e40a994aa047c8ad8b0b13a22c7c2e780750a2e11a4054949b1582069c08381bd10a20604282847f0882244c0c78022815327448ad8b0b00ea047c1008b2f07920fbc00f834d29fe008c0ce818f01520f1421240a9965e2c2c05486dd15a61ae46c04425a6c20dac77643c9965e2cd459987bf15da008ca7f82390fd508068ad8b0b00ea20f45a28239003e17445608b330046069c994411f8c3e0fcc08f85351c4e193c6df85ab11c1047e08f80071522047c0038201048653fc03c915b1711) (q (ReplayFast.packedGroup 6 0xd945ca812701a631c480e41a38c1e48543c040a5882201e405283d506d606ea052c0790926128451e81af0c7214cc0d180a503be571c2088231035e18e47a394bd045648042fe838d00b2009416c80970dba5194241903d076e432a052c411034601e424984a1046206bc31c94bd0456480402c80a5012e176c57240a5834601e411881af0456145c24985330632016436e80a5007e362a105c80329fa108a0ddc2310869068e0dd842f037601e42498533147a08c40d781e922ee07842ea86dd24e6008c6af9465082252540938365063e0c6418a81010346082cb528ae320d23f447f683e3077506ee2088079092608c40d78f47297a08ac2f98101024e048400c86712b22576401181bb034514ce4f294a513d9145e03c82312e4d00560048015095d14063b290a0854335cc73382a11cf5128649e94a5126d124eb908078834728245028493140101e603c912d296a001c5488079ab2a01e20afc5ad0f6e47c203cca8502be004497c815f117e2ac40f981a302be22fc4dd89f10942183c3e08947128a2aac54d838b0f0201e431188e311ca2244909891b07da49b4103932b0fae0b4c0c080cb0f321bf41b283110b1e1a840a244a18046064c493890888bf064c3f941a3834644b4a5a884d034756540d182350e7600640d18415117e08d4a5e838d08be008c0ce87a90eb2064c4938f0d1e260eb4780445f88be08fa0d1d595102e068c11a8411299e0dbc2d78607094208fa0d1c2350c1e140420881170c82533c7fb836f086a0a3c0d181ed07ee0efc284923b224a2394035921324ee165a280c2350822045c320836f0a01142e2bd88e524262f7c4808c2c8a030a3c284850b156a2a244a485008a17529454389410f7e08fc47f80228a032914278c023047f08d420894cf047e3fda03cc07914f1068630d81a089d31d4c4c442d987aa0b6226dc0b90a01116617184da887310e422c449f85e2127a068c37101a110fe21f850a89cf04ac4fc44dd8cee18a2257c669033102be08380ae895b0b7c81644a7882223d2141c3410505116622c84a6894715cc43e449f9cde1a3223dcc29184111a6a368692887b049c00c93c0851f10f4147810e80f301e4558445f86f20dfc403445d8b8a183c21344438b96109e9209220884b06bc43f929a81530954054441f800e2bca20ecab922a2291a203c9f1188d100636195630c7d0fc616f8db30982096a1f5d53b1f1a34147a243df9f1a39aca9d43cf90de22bc823420b835e082c9c081e0879739041798fd687732d7c0038abe875f092c7bc434fae5e593a1a6caf31f322d5a1a4c02b16510b5e2e58b0a856f3bcc84c8577215909c60f987c107d6238a121c5cb0fa90906306890e847f17cc2d7849e846f00ac62c40798c3601e2104d2f901a217c4abe41f588663efa08cc11914de16f4115417183de1024925411f80023eea068c753082619d43a992f90826506c36385f114ed02a614b896280f31e0447292131236179a03bce67212a0bc48734073adca15ea015c0770056567403b807901a224c4011834f0056526c054807302e207d470686a3023e142411b820918fa32742998bc4846f00442b38b8b27ea31ec64d86310326171c30881ab08d24f1446594970b49082606881f50d461424015807700e601e40b8893100461d441a7949b0e0208245b68193123d0826380879f032608249188c0883eb01dc01580d1126209043ac8f4c82e3004449880230ace1d441a7949b191e2dcc636948f0326171c0d587db0afa2a6c4658e0d190a235c3d89406823f09041ea8f4c81a300ac03b80730c66034431087c507de007c3e6888f0c9a13c42d395312e7903460158077293602a403c807301a2568433585d9047e1d442f8865103ea047c4f18a3f2462281a08fc0232936047c0b88b8b246230aa0b8d49b0046047c3808170823f047c5c8417181aa526c4b685090046159c11b948d02e215e429d8b6c846f0ebc23d973683eb01dc015949b00e6323c5b99231182105c65c88b7b03ea2d5a068c02b00ee02a4039863301a245b4a7f85d10c3a10b400887fb0ffa16ec3db86b108f623142b6855f0de618140bb94dd224e47247ba87a681a300ac03b949b015201e40398023002208dc0b8847b01a105c61218a6514c226c40c981708487487c5c840d1833a1ea406881ef0b920f7c1dc423784e2323c7d88a9a80ef01dc03c83f30c42248403982b70692229a03bc3f300f200ac054800700e6090c03b94ff046e2d8c5488fc5180101de00880070556067403b82d70c4218cc11b85ef24e213c489683db0b4e16bc8a986f30c0a07ec1c6834c848702a403c83cb048653fc16b82aa879701e41f986210056004400380730c6644b41ed83cb0ba208541e78e6701aa28521e7c007188d0f2e03c80a905560674015841700ee0f6c003912d29c20d3677c838b18010d260f78007188e2854a42884123224ebc60040a98056004497c80a884e3297490f8b74815301e401580a9056e09c437586470692229a15bd32d07e502a605482b707960d3216bc00716c62a448968a96815309c403c800705ae2f54015801100e618cc54880a907b644b41a685d10c3a107c7b68215187e28543a292b6879701cc0158079000e0b5c5ea8271015315d40ce80770022001c1ed912d154618849a687270fce1e649f18f070886) (ReplayFast.packedGroup 6 0x5c456940d385320a4c1488d9680f701ec34a8dfa8187146429889ca815f006408d812480d701fc03c8b91006202bc03f806a806302bc0f9807f0062323c20493af035628ec4278c7d24262154a428bf3001e28fa057cc3100ff02bc03f8031020e05c42ea807916e61f040f98e4d13e25a1c5c589e3168e030c1c28b6d0b96034c28f834f2dc6238c472881903021e641cf889124261bf41c4858d07da51348df8fce820f02bc03f8406815f082c03fd23100fe00c40b881070baa30440578c2a820f07bc1dd40af8a4a1c04b7488e52426246ca2387d30f32060444f858c80e7529453340318306004497c8183002201cc057803102e2188c61585310f0206ac47284672426041c20994472e6e06043af815f1001060e0c8807303050646039834a830730d405780310c1e2f24a0f88d90b96146c39f8c0b297e3072039c0730f360642039c171030602bc018807310c606044b54191830602bc9a18cb6830b3cac1cb8f2c830748c4057c07916ae01e45c8840702e2175403c8613176e0fc203fc17100f225ec068831e80e732cc1218c7c80d701e4039403183461e6c0d184ab02e201e4307896d006217540358a07186230ac4bc897512ee2d5c2db8c090c7a14ac0d588e508ce484c48d95751836511c10381810322061493e96d7015d01ae0b8807900d628fc4d18b91196616dc79d8c7c80d748c43e081710c4601e43078b8b12ba278c11d85b716da172c31e852b11c6239447388c11236141499593bf0fae1e645a386fd055a03c41bc84412cd62dec5e7847f08fa01ac3b287af02cd00c60188c31150a01e44b6807e8063068c203818300622f7c558403182e2184c018860f0c7a10241384031806228820c1c07912da142c555407388123052018c4ab18f62a544c589872aea17340d380732d0631cc1a793670062060c057440780f22f7c53141e580f2565452d41a382e2068c2ea81e5148232dc4d48c330b6e31fc2e583f1adc62d441a741e580f252940f241a380f2068c65b8b931866373455941a380f225b40d18c31077701fc54241a380f2183c9a181a283cb0c7c61841a394c617340d1407f80fe15ea0d1c3d311c64b142138b5682e30d34ace8171186607940d1417182e2068e03c8b57069a56740d143b78a622dc21a6c02300f2064ca13948d12110d2e03c831f869a30ca0b8c171004504963308658824704940914241a2c211aa10bc3a31d59082e03c8b56834701e40d18b9283cb505401141a388ba008a091c4711b3101e603c80610f41034e28f88e880f30184003897d0346048c03c820b03ca07cc030800701a610e4203412382460184452420b80c2001c4be812303ca07cc03080790c1e001c0d185d5114a25fc61f820b0a5a3cc41c580112846238c47289f117aa22449098c4724da1ca40c0821724fa198c36591c307f62f8c5174217800e30fc50a82f90b961f046cd82411252311a105c60f000e285461f8bb518c908162988a0c83cb07cc0308079035e18e4307863b000e048c50a897d12fe317c4fb87810a622f5447292131236079422f926d13e231540c08c470ada175493e862310c61e642c4932b08ae0be4b1287310f465c8c1c590c9219e432c2b187650eae43420f2c061000e048c50a8c5f0a62183c7ab8c648377146c62641a388be1c5209fd4a5142d048e03c80cd00c2001ca528c6481a70fcc030c0d300f208c40d78061088e17cc45f8c3112ee25ec53f95bb0045034e03c823100c2111c0fd838d01a504061a985fa81a70e2c7c3406180c201e424980d30202048c1ea8231140e2e7442b85f30c060fbc1b895b3027e2f42091c079020208c40d78c3112ee25ec53f8023012e1dfc42b410180f2018411881af09ba215c2f9845f0046576404b94a51351034e030807904623062052d5351f0d025e208893e80c3104403c8f4703da08c40d7806107aa56ac0528097012a034c0c081e50baa089a069c07904623d1c0f681af045652f430782050346484c47286431e6231c44c289830245025e03c81af0c1e07a40f085c303025502030c411037610bc03c81bb00c208c4a5e81af045618e47a385fd05b20e34052812b0c76034c0938671176210f404b85631efe3d2c1db8f9681a701e40dd8061046252f40d792010456016408086391e8e17f416c8bca80c3104403c8231035e18e47a3822b0bfa018418c80d31ea65a8c6cf828d04163eda030c079046252f41c68f470c0618042fe85f3035e480411580a5025618e431d81270242006433880252bb2008c0308bb1063e085c02280490b0223242b1421797620064095863b1f5e158c2b085db1192114424b82170302010c2dd890907e2138c3cc8b950f2e0d2a18fc6dd100653f424588c900861602030c079046206bc7a3822b024e19c400c94bd2402048401280a5037601842fe86390c76591c095820b008a0124550847b119204e409e85631ba5082e36e85db2c2d018603c8f470bfa17cc11881af045652f409586390c760954030843d024e58a4aec85db03ae008c638856303263aea0ddc41100f208c40d786391e8e52f411592010bfa06ec02c820b086a0c640698d8b020300fcb3740d386820404052860f06ca2e5409380d317624072105c20b0db906ee03c8231035e08ac08094bd014a183c0f481e122ee175436e819f009210d41a083191b16)))) (q (q (ReplayFast.packedGroup 6 0x3c1fd844508162ae2007c061015208ec038809901c2003c1bc936b07120604560806d015e008a086cafd1669038600c8061047601c458b40a981c202a4080c073009d03860d080a8815f06bc9ea40a980c2006402b802b06f201c405484dd2e4208fc0ce8023024a0f0c54e40a980c2006402b802b00e60d2c1e1810080e71e6c00c406f80f207945ef807280330fbc00c405595e62b4c1e181828033015400c804f06920156054801900c201c42498055166e2bd459881a9021a102c04187b500de17849158b0c80ab0154057801900c202a424983791fee07b40418959063e13c202ac0af00320184054849306f22bdc4a78a4700aa13c2057c0612e4202a605480190056013c0704093881610245614019803200ac657801904610246540970916a50066008802b00c20de42098119046a533c320873b022e16fc55480af051e2004276875d01260244ab180190ab504660158187015301ac1094019882a018411a802b06f201c408c801906ca0dd412980a886cb1054030823502320064015837900e201ac1b283759b622fd436e8125075215fa1b2c2532c460a5c4a543538c460ab21a7caf10a4a2ba218fcaf725a22962148c2911276287444d8a34852b272403c8a248527274403c8a3680c30fbc030429192ca139c63b852319110506b228141026604e46ef4245a06a36d414a8fc684871cbc650406180560182118c06b166501860308b3300d632ba0d4c29115e9068e6ae8d4f0aee337a030c02b00c10426044859480eb06540bf406d8f6a2cd49ac892b16161b143cf88ea80c301d40d4801125f201d4035806104f20b7c0848aa7078a01b2084c01100c2042403a806b030f2e1c9188c2682430224a044075965201d4090806100e202d411881af166a1834ad58af308862c2a05ac0b515e5048618f80758f3604840c3841100c20dd4038807482e72cb44858aee80eb083421a83b7046201d459681c315dd0486030818700220424594807593a20d9447288e712364a2c5798a55041618349689379249e008c03a8b2f0f322c2ca41834e821310441ba8071046252540d78109297a0484ad580192c425644212809504c216b49b882c881c32afc596916f15dd018601580e1036e05cc0d18245048601845dd424382e62b4a070c02b02e6068c070824302e60d2a121c23100c229aa070c1730346290c11880e082e7068c038802b086610b4149817300d606a400894e10ff61ee420082f7184e0f147d395511eb905ce015829306a606dc0b9824315dd0d4e0d1829307a210b4a708f891eb90a4e0d1838506a60a4c0d483b7958208c452a429380224be40d18385085a10cc015829286a70d4c0d4820d00560c7a1a9c1a3005610cc216879b052606a4106831e85275384149806b076e0d4c65643b7aa4a42221c2c9d100560e121d4c03f052d0e160358a3684fb09f46d64365add2593c29885cd14a5061e59489d1165e2b040c38af28347068c03891411f290c7e5948b3315e62b0490d8b34834700ac0d1806b063e2e1c6578c270f8206bc4cc899d00e2525442b94a10b8617543bc80228153588c05441a3863e01c45608b2913a2255c4a994950822049c2128b1f0baa146c0d1434b950601ac070431f80560c7c0358c27246232ba18fcb3324622bca14cca5b081e2a220c3c187275d082629383b680e30fbc03840b582e62952038c0b500e24d844988279063e0824035829906f2267411f4299984e3f145c34209816a01c49b083790426255c11f40b580560fbc05a41839f122b0459a8a9903561ed494940b5816a060c0d4c06b009d060e05a806b03062ef40928bae830701c40c180cd07b9060e00880b500d601c497c83dd001e1b7400892f90826309c6568b8718f2102435c90ec816b0f7403883bf016a5c84080cb331f12060a05ac0712e422bcc05a8b2900e2003c1bc8b331f122c2c560860d0f8207e420483e9112e08248fb863d165d02d659480230c122ccc7c48ac10f3e07e4204889880e300ac05a8071020206a461392950f3632c20d4c10103430fbc035417383862cd2080c0b500e22bcc0e1879b166903460358298816b0fbc0388101053201ac05a936107aa250c068804e816b0a640358a8314d608c440e804e80e30fbc08082df069601ac18f83bf00db062c0d48997133628dc6138caf2a4a07cc30d87c122564b941e38841108a164c2c8807100da22440b9888103420fb489c83a9016a1e74406434b877e040418f834b15e6082c9b081a916662ca44e88b2f0c1a518cb718fb516161e641a7d27916290d2e0db89c1158a2b545678ad10f82173489496e31f6a3a3c47387991596008c945927912664de218fc299063e01ac553431f80d60f545dd429994aa0f54569410187de0402105c5cd1651057e03c804e820300ac1b2815f0416013c0af801125f228dc0808cac84172ca40afc27908520a64214806b077e0f741058b330716057a14cc01129c24be403589d105273e24597835321110a4652b8b3684e3070c4d74243948e270c57a85cd10564a34b27415f966a057c04181ed1e8d082e0358af2834701ac0118b33148a2bca069c29901a6361c14f8f348323068c0c8846d0a8d069e84b8dcf027239b20d1c1911b5a09ec6da41919b8211b47f24183966a057e56081ab081e51449524125977601e456941079776) (ReplayFast.packedGroup 6 0xfdc16e86f5003e468c015842f062a03661b795db111a0ea47b1406f833a27fc21a806f03ae07240e993612c524d8a049c00f0062004c71b842f0126097476c880f2a45024e00783f71c6e10bc00f8031012618943f380c993d61bda049c02b1c6e01be9b0810680ab003c4f58030802701fc10b802b001e1ce43ef87e50fc2007c00980550dde3ee466991a309821cdcace8e750016401c8c580971abe38dc21480c916fd015600780550062024c21783d52a0e0f3c02a8093001e0f54214842f28fa1ce40378013005603ec06c880701910366007906b0061024e007947d071e1ce402a801f0fc2024c07e406f803e003c3f087e50fbe18dc1d987cd071e10a4037809384ca590caf9406f801e00c471b821d1cee1aea02ac00f0e721f84a3e80932a0e01541d987cd071e10a40374055801e024ca83805500261ce400f87e128fa0e3c07e802b0192003ca83842916fd024e02a8013001e1ce43f087e5005600c4049842f08524d841d983b7194603245f84093801e1ce43f0947d01260e4488f800d2be64112049c055002607e400780310e721f843f2809301b203f41868265076e089c38440938056003c0188abf15de29441c58409078a42d4829842b2a9e41fa02ac013001e015439c406f801e00c471b92830439015645f802b009e05ca009c00f0e7207cc011801304ca4bc400f87e10319004e0f98023001e51f41c787390fc21f943ef845b00aa1bbc26087372b3a004c0608d5f0d3238dc217842926c209dc19e8761034618d4a97405580aa003ca3e838f0e721f840df405583e601bc007947d071e1ce400f87e101f6023c71b842926c20ecc02a88070532024c5bf4299883a2bda02ac00f0e7210a41d981f326c201bc1a5805483e701fc0078739003e1f843f287df042e07cc662969f0b0e1bbc374829901f64dbc20d92d7085e0cea14cc00f0e721f943f087df03e633142c386ef076e51f41c781be843b204c10e41f3801e1ce43f287e1076e51f41c78461194613040dfc00f006203f421783ce80df003c39c87e50fc205c41db807903f200c406c947d071e007c37e81f30a4a0eec1d9806f03de59c45bf8845108e102494588bb243a12f414c8441055901be00787390fc251f41c787e502e20edc1dd83b3037e06042c5806e837f003c39c87e103f251f41c787e502e20edc0f98525037e00c21ddc42901f907ce03c801f07760fec2148e37030207cc4fa8b5483e701e4007803103e65404420919111224ebc99d959d171d0eee03c8171001e00c41d983bd07162f7c1dd92630302162c53043bd80f230bc4da8b7e877701e40f9838b2a02498c420933d171d0ede13296c283f307e4007873928fa0e3c00f87e100560edc1c58c0d00f22d340d5959d18261ed4207888b13ea0ef47df43b7803e3e1a0fcc00f0e7251f4574838f0716567458c840b0106430c0fc841115750eb61b5890687530eb41d483b70a22146c64443b788960eb651683ad0a32147451243ad945a288c2988c808753325c4af852719050e1680d82f11c410de68248e3886eb11a4a3a8fe286c7047c018425f8e4e00c212ccf651e7a0b9c70742579e7a3e1c1ce8fbe83830704b6a4217842e00744be425586c600c2010c80f1329007612a8429085e0d9c007803104ae094c1e7906b1b5e323412c801d1fca41441ce82e904be42ca00ec25704a654ac01582530042007446682e107c61f7c2648d171a3225cc4a6860500f207fa12cc25704a609647f9905b05c2422212ac367001e00c412b825304b203f43f08375068210ac24882551fe6416c17490ce84ab09541d6952686eb0d9c007803104a6096407e87e104ae12b4aa3951b072a2334aa14367801e0fda00bd09520ca0b948734015802e021400a81e086cb135c1a9401580fe004c00a42cf859e5b6c164434b95e6003c0f68b35117e0fda0f6c08303da215a053caf324422cd200cc00f00620d2c219801880ff029c4d2895706ca00ac03f899c814f029c015899c814f0d9c312895706ca01e4307859d12c226aca0f88d90a121cfc053436586ca255a1b3c02b12ae001c4ce817112fd0d96003897e869b0d9c018434b801e0fac0184349886610ea18fc41902963daa145c3fd0716108444e88a3112247dc14583d2851f115479e403180562fb4570800717aa01e45a3828f14f200c4570800717aa05c403c8b47051e29e4479800717aa49ac00f8968851f0f14a21428b8bc2177c1f44119868204640c1423185161af210bc00712a5084e6218007162507960038b0e8353107c60041a19676001c55b4187830e42748528767214d061e0c387710ed642aa0c3c501213d060e880876f0eea443a08cc76d0eee441a086c10d025e04dc72f410d9d4a04f46ee4101879a2b4a070ccd91a3102d610b8eb681530d34599409187463efa039ca4f01f5018612d8061076101c6175905080db1a548c7406181764e0200ccf3d1f760bcc707400f801e00ac030801900ae01b40808b2a80db01cc00c806100e22f740364073801e00ac05480b500e60384064810d0c364a54048410d957e35d457740e180e6003c5c040b58152003c015810114a102a6070806d801e01ae015804f1651003e00c8061001e015c03580b500c2006402b806b00e22f74109400f80c2006402b806b1666018400c805700d6038459a8957021a)) (q (ReplayFast.packedGroup 6 0x5404c837f0712003c167936b076a06b419685ff1af5004e0098ad3003a01ec03a83cd00265674307807917822cfc5e388d90bf61dbca0f407b80ea007400981b701a101d601580131775007600e801306ce3894083401d80fe0d9c11d83cd003a003c4798317036201d400cc7e1003101d627d858a80270dbc00940278b4e16d40f44013801e00c41b3825d079a000403a87190fca1f7c00982792a0e08ec0428fe51a2e404c68c8287053e1eb47e38dad004e0f3a03ac00f006201d41ef823b079a004c03a80d3001e000404282790062469c6e18bc31e9e09a41a9865b2d1e01ec9fa83471b8240a414690a881a7000413c800f0c4e034c8d38a1f2b65034e007825b006101d603f801308520f34000821704f208ec007803104ce03a4069809b03a6077c0e5815b2b5a4b4c2b983670766189c1d884632a9a17d42c587a300ea0cf429c85f70a89034e11d8013079a000413c8267001e034c042c21704f2210c36e809b0b6e04449ce8190804f01fc10b83cd04f2003c04282d92ac615cc2ff845a802708ec1e68279001e21b40fc836703ea1f841e980270c4e1f7c018825d137a0f4439580150026199c13b86d7052d004e03f8217001e00c4009838f0bfe47840bb8e3687a709e42dc8d4125ae1b721e8d52f064233d20fac279001e21b40fc81f506421b0a0fac00f0062097413c886d12e103d60fa80f484fb003c13e43cd80ae0d9a1e3c199033a012c5eb43c5878612fa1decb5b000e2aea1ddcc371876312c28a8c56816b02d41dd83a10cfd0eee7c983a71e5906161dd891503090eee75a8eb7072a3ab205ac0b51d850a0e015800705062e8a1dbd11f01f90eb61b383f2869309241a48f9486eb5b3cb7c8a1086973f9484a839521110d2612480a48507001c38a9427167509161228d011a8a0e746984245848a450c6894245872a0e8c69c42439a9634641ca8d3e81233e540488f3c843b00ac1214013925a0dd410e83a50746447c12280131d9509961328e65073a394a132c395074639620b8c171009d07d6007803105a60f3c81b80230eb60b8480c900d0aee3b6207ad07d1dd215dc83740e19a4234b41718cd680cf003c033836b2a0d019e007870500ce5b6407e911f2089019e00787050002188c07a80672bf20a0c39a92f10dde0a22033c0f50002188c007803104ca0d24033858308663e540fa83a31e79019eb4680670e6a1bbc070434984ca03d466982898866003c12c80308507188ca71858e81eb000426b8623001e1c14a71858f06a6010c462836f01e909f66d98030848b447c1c88ee31dce00341d195f31d9108861109063072a4162110c3a3073a414a0dcc24504420a2413e418d8c6a15841d48d5480270b8c6f1400186ce004c007803103e6009c0c6828300925724000418d801e009c97881b90692008c0f9818c869306e4007802725e22e7c1fb433b867629ec1bc8577155d0cee17282eb1b790c5e00781f3004e46a400582690cba004c01882dd00010a6600783ac8373009c0078dc306d601fc0f98027001e51a4a33800b1b86085c0068a1b0062004c0dc87030fba1f8c01f904100560c5c8d182dd05321bd421a8411064e07fc0b3888d131a33b218bc1f3001e00c4000801286270c4c18b8397093e3b7a18bcb991c650c4e51c82e505d60e5c72141b983e6009c009800f1b864104a349467007e003c018831306d613bc0dc82f28627003c0188f95085e3de41788e0e85e735cc1788dc08533003c6e182a526c2519c006800b28d2468c16e86f703fa581c3f18bab03fe39d2141cd5f11e6231211fca03044e0e5c06c40c9819208fc85c839f21c908fe06483a5072e4332113d0851cae0b8c82b401383e6004c7dd41f3803e0d9a06cca391dc9032678e8eff07323c2a049c313210a0bb472b4055876200c2013c00f00620364064809300aa004c1fb8c1f072246843ca87e70c4a023c0f98027074e405206cc0c901260154009800f07ee307c1c891a10f2a1f9c312808f01b207ce217904481b3003c4b880308193024c02a800f23ea19b460f83908127004c00c406f801e024c01840558026003c018805500de024e1a480a280df004c02a800f00de40cc00780312a36562c4b8406f801e00c421784310761015602a806f0192024c0078431085e004c0188cf1001e0fdc03f80bb23ea003c21791a301f6307c06c81ff100e08fc9b040d997c25302049c06f085e024a064c06f086210bc009800f019200c2037c00f0062004c03781f3062e0c5421991a300560362060cd091a161812037c00f01820c5c18a843323460dbc03740c1818207e600786e307ed030602a800f2346004c0188429085610b41fb87e30fba07cc11380c103f2307c05d841103fe33843e541f9801e00c40d1c31303463b62060c00f006210a421581f3234615a442f80c103f1089e00791a319f233ec77e81f98c0a0314208848083e707cc2b481f9044e0bcc47e8e44844f42141ca909083f30bb453441f389323bf20d1c3970cdd030667c8d0f1995024e009800f006210c412d406f8056576c44683a91e65015600791a3002600ac1fb801f00de18943f386f701820154217831701b101be04985690026003c01883f70bd6007c0158d5f05ba1bdc32e86650fce17b40d1806f085206fe35b8283136e0ffc732839d1c2d068e00780931abe) (q (ReplayFast.packedGroup 6 0x139416a955f0dc2445c11a8760834b04ac3b486e50ee60a3474081a500050a360958117051a39ec7548003236a3532146c1170c7212141548e350d520cd420a821b22f901b6022905120f21dd43b9876920e241d483d854b00d9094e07886390956138c2fc860104d6094c82890790ee61da483a930520f5094e003812b0006207c27280b104a634a487d426b8c0217e47288e7f0ee61da473d93051d01094e30085f9025618e40018035103e209c4088225215e116488b917d046b1acc08b903f0cae3aaa112c68723b5061e02a80a08307060c02a8c588307015403c8b00812f015405082da80ab094c11a800f0822025c1b7805507ed05b60b68b1b0a2a2c220b6c52b0a322c1a08cc2df01d22b9c57f8b0315f61824275410f94f642b41758e4e81d312ec03c8c52810f061c08c87730305016e33284a5021d011602283c3237e011408b855104ee08a40788169057e1e2a00ac421002a2272022c04500ae0282022c373022e15441299685046a06cc0b5816d00b6154408b804504a6021c112831104d6289a02dc05b0519021e2a8816b01d2021a022c045007e05a2043c1b3010d09ae34d826b0451107672d8df5073e3a0a20dcef721120e7c859431782d634740b442df97a62cba0a1c2df028500c618b8030801f003c01842d985b200c220ac597006101ce16f807288270b7c26d440f85be1dea203c2df107d100616f938087ff309401842cf859e00c20f8c1f100610a7e14f803087f329d4018408f85be023a1fbc2df094d0fd616f89ee87e30b7cb6d43ef85be41021f6c2df286d0faeb53803087d30b7c5d543e385be442a1eec2df0be90f4e16f952e82cb059401843d185be13021e6c2df13d10f2e16f96a4878f0b7c42143c39f4a00c21dac2df1b850ec616f83f887130b7ca06437d85be1bda1bbc2df28cd0db616f95f286d30b7cb0d4111822200c21b1c2df2b910d1e16f9546868b0b7ca83433b85be51a218ac2df25050c4616f91a6861f0b7c8d1430b85be467a184c71b00610c1e185803084c30984018426f85be09ba182c30700610c0e181803085ff0c3c01842fd861200c217dc2fd00610bde182803081e703cc01842f585fe00c216ec2fb00610b6e17b8030856f0b6c01842a185ea00c2075c0eb006109a616f826884d70b7c135429985be46a213bc37d006109761b4803084531ca4018422785be0b72108c3110061063e3968030830b0ddc01840e781ce00c2076c0ed006103ee398803081e303c401840f58c0a46ec25440b5896243dc6e9903b1b464412023c01f003202d400c8047003e03d402b80fb173a0e2c4b440fb803e003c018825d1e520d1c1e18f2d08520ecc79789b5171e102461740f58032011c00f800f0062061407d8ce319c23cac07a825b226e36ca07ac01f19c2338c00780310096136c07a89911d5a33a43f087dd2c260ec20c2c00f006217d41c6910b1b6503ee00c801f01f63d9c1ce839b1eee3acc3f0806081f7003c0188019008e007c1768455003e003c01880610fbe1f9407a8db31992331ca9740f5803e01843ef800f0062012c26d8e77060233948f04061801e018401840d98716270a05ac00f0062541c4b389070e45006605a80f501b210bc00c80fc816b03d4217801f071e1e4493980b481eb0364007826923525af40c740d986de003c4b3842f003e442c06c8043016a46840c240d9801e011c26d87132216012c4c88967085e085c00f89d5004a02f41c680d9001e0d8a06cc7df0fc2135c73a8e3717ae541202ac0ef020d012e007800100ae03ea023c04b003e085c04b80430822003c4b38047085e53140c2404780aa007c02580d9001e201c07d8991042e025c021804712ce1f8481b80f50045015600f804b01b2003c4b3805481b3085c00791f50176025c40386652702002413b81fc8097007c06c8227062a012c108422184423f2c7ea83991f99089e06c842f003e10aca62818f044e1f8407e422781b2007c21594c5001e00c421d818f885e007c0078031234e2f6c14c950710863d3cb528345173e2ce4064802305d61c240c9818f0542290a06cc00f006208a48d3950704d246a4b528dc3120e2e7c32f800d00460e4419d82b7044e036444a839f05c629ea114c01f0452003c018825b001e10442ee4229803e09f2069c9e700f22702025c01f042e10aca5e822901a608ac2f98601009616bc0d783c70fc2138c1b88000865f02e4a5740af864a0ac43c2407f80fe02ba18ec07f0f9d0c5e03f90c6812f01fc04b42e980fe109216cc07f0639039603f80e4828b01fc0a242cf80fe2e0a161c07f17d507c603f81f0853f01fc539428d80fe17fa11dc07f0d8d07e603f873c83eb01fc25741df80fe4d6a0e5c07f058506de03f96e6811701fc04541b180fe4b720d6c07f2499064603f849482e301fc1b6411180fe5712087c07f2711041e03f810e81a701fc24d40d180fe502a053c07f1169021603f92d280f701fc963407580fe2442033c07f0cf1009603f8024804f10bc033401d87ea5b4417483ca802b48fc053401386ce004c1c4805700020dfc1ea86e3002a17546af85db0b5208ec007899100620264167802727660cbc93992990a725c84190832d090235ec0b684c709a6133430287dd003a409c80a864b0732546a00ec17116162cd43a08dd6802b01fc00983d50476) (ReplayFast.packedGroup 6 0x3ba41d3907c82e73f9477b83a7216505ae56f8edb1d8505a655b81ab158d0476b2e824481c700d4007868b0aee22c441380e3000e1c54629411b9ab61db46ab40fb9a320d7c6a840f5801e0f62074c00f07b5039626784c480670cd401940c18fe23bda04bcd9f1f7a3d945938e0e8067046c01983ac8107073c0b3402180423fcc04b90d28067020c0198307042e003c3f080c1029610648799009073a430a060c18f124a0a7a04dc6a90d5e0cda041c033060e085c007965d2e460e34939838f003605f4afb87950fca026c0a584190105026e31b829f0ebe03d2041d0f320120e9c78a40818fee3cf2035d0111e320e6c8644033875601ac019830705fe0c1410b800f0fc21f7c3f2818f0612051404080790c72085c01580830496026cb2e838d24e60e3c00d800d03f641143c9860503ba039425484f3202244341d38f18813700ac12580fd013626040e780d91b06107409c841a813703f48698ff3039e025e1d38f02810701e4461822f010a2a942109229113a530c5234081831e085c0a2836f0612097c3f287df0fc201ac03c8033060e0bfc182800f1186026c040811702ce07c455280fd24520f5c5258a4714b2027404b860b2999020604d80790056020409380fb0aca03044e989c304e2020c0d78832818301e4461802b047a121c2468bd708ca1bb45818ae7107603a2040c09b00f2230c01585610182020407dd0c901b2030e7b78e07025e3a5a040c639023a088c2548080818343ac801839d217d026e31c965d071a006c0fd947b036501ae1d5818f042e051403540818c0a030469a839d1aa500ce015800f02d2030c10980fb0186026c0d5808100661424015800f045232b4297851d02d60b5ca5f8b6882d7001c01585e5163503ee061809b000e020414640c382d2026c0d58081001e03ec0b580c3067a276c11489e082d7001c298851b02d608a458e416b8a360792061c169010200ac14a80fb0136001c04080c3010208a404d8007139d03ee04080330a1200ac007816b22be049c28180fb052105ae0b4809b03560204019811b06e652fc10489da82d3026c0d5808100661424007816902d6149c0b9915f13ad05ce0b5850d0a4e026c0038081139505ae04d800701020a340b4809b0356001c01585290a2232b458d853d157d05a604d8007010200ac0b4816b0a462c220b5c081013600ac0b48007139905a600785270a3e271a04dc00f005600cc040811b02d2026c1ba416982d228442948cac82d3149c2928a128137026c0b494bf040a31120b4c2f50376284a04dccad188652fc17a4081810205cc04080330056003c255809b000e06ac08d8cad0a1e14840b481171636220c58441698a1200ac10095f116d1046e00780fb84be0fca04dc081001e08da040c00f07e600cc2848217001e03ec14f836f0a4a14ac04d834f023645fc58240338a120bfc182800f0e7e00cc0de875502d60d441d580fb06de14c41a789c9023602040b4434f800e01e45fc8c4926860ef2040c52b069e2c1457c8b190102027449c43ab801e0fca1b9c3730a6214b45b5437393b214ac4f0435182d605ce00783f30056003c07d821282d706f43aa80330a1200ac1a88cad0a5200ac17f8305001e013c1468aff023606ac0b583b9045e05ca1a8c1bd0eaa00cc29282de837b00cc19a835106de1cfc37e802b001e0b7c0de8213009e2cb457f8b2b09c21efc48c923f080a1fba0dec00f037a14341e48c46837b003c0de837303ca31021b9c509042e149c1b9800703562c8c4e58abd0f7e1c849198a4c86e7003c627436f84be0b7a1a8c00f06a2026e3b185250a32079404d43518056084c027850f16350cf601582f503560b5c298851913b90cd607d83ac862300ac59e81ab17450bd617a8c4b0a3a284217ac5310a32283a16bc3110a3a0afa11dd4270e2905b61dd800702d9080616b850f0621026eaf08519188100ce10087530ebe085c015800f028a08ec19982f50066026c19a8bff2462318219ac02b066a21245fe43358a3231449188bfa81372d7c5ae851916c100ce007875f0ea6085c0a2833504760ccc17a850905fe0c1401581ab067a0d44188851d07820afc0198169013659421a8c5090a6214644ee8b7d169e05a404d8bb314bd0cf62848cad16f22e345aa851b176627841d58aaa866b00ac1dd81ab066a32b45b5851316f10cd60158335062214545b443358a5614645b342f58a120bfc182802b001e03ec21f83a902d2026c39940338dd20bd418382ff060a085c84a8e6720ca04f40198201831e0eb2019d0010066425411d84e90d860ccc81a8ea70cae207c43b8201239d0c460158b770356312a16bc02b16de06ac62142bf8056277c0d58a108203001c08042a999c6339c1768cc8851b00ac4e6426b856e019a129c195004906ae1e081ab0806001c9068af2846b106419e422587a20c84005836d0595069603d87fa830f1bd4113418397fa001c577409780f20b5a042d70b162101b6050834c80ab06cc0424045808a01541f94045886e011416f80970c4e1f4409586390956060c003818701f603c41f5830300da46fc271825304d60d440019051215e426c4138811044901b60c3809706060fac07880fb0306001c02282df0c4e1f4409584ab04f2094c03681a51ca242bc5568002834b09e4003812b034a39fc00180b1103e))))) (q (q (q (ReplayFast.packedGroup 6 0x59c11e81c3057d0416193832b26960b7c0a590f1020a425a030c1cb0365013e4ff80a105f6095410b8181001a013c03080fb022a00ac0d48f8916520a4c4f983fd0f91045601582fe81f700ac05ac00705fd01867bc8f871b3e383c09c89d7057e08ec06c404f81420bec1678415064e0cac04b87fd000e052c02789f516c5017e02d80a104aa47b41d687e30fc21f7402f819d03a6073c030804300920842030c19d0056067c0bb80610c56025c00382ab015b2d8ca138c58812f2b040d58b0080c3067c0bb972913fe357c050825504f200ac10b80610c722aa40af81b30c0a0b7c093849d012e046204dc13f13a5025e7bc8f8706aa0362030cf791f0e33cc7dd8f651b3e181437280611d3204cc514800701b1018609484d509ea13f488d8809012d017e02d80a1075a1f8c3f087dd0aea15b42c28061039e017c0568fab19e63eec7b291231a520534707408da35623b202fc05b0142160c1d687e104aa1f8c1ff8061032a073c3d187a50056085c012812304e6017c16c8599067204542b081b680bf016c0508583075a1f8412a87e307fe01840ca8217004a09cc09181cf0392074c3d187a50b0a15b42ba802b05be017c0b6808d059a0bf40b8856301690236b1286d50c72106404d405f842e009409181c904f2016c050802b2b6a11bc046808b0ac253f44dc805f095603ea030c3db00b70eb43f08217077e003c218842f2b3a0b5c02383df26c20f5473b8043062a4774462931107c601840c882df023e089c0c3805b15b2046c6974061885e10c40304235819e0eb43f08234847f09541d6959d0fc2085c9a494930d561edc34882bd00ce0adc11ac0650421018602b8060826f00ac10a8ac7158a2b343048136844b033c44441b787523eba0a6c82111d9019606787dd0fc201943c28787036e08d40a68224846b47f419c4225842e0f6406787850d920ac40d883390df62d2a0dbc7e1019e01943c286910f0e1f7473b8217033a357c4ff950529821c740bb81b7044a446c29b84d10a9218e436d8129056208d2112c62b029a4e7411a40658fc21f7410b874f0e9606c40ce8d5f13fe54140e981c903ae073c0bb83d90ea61d543a780cf0ec609e40328225047e106419994ae847f4a6c0a581291eb60c7c6c88f9b04c63a52112c7530eaa18ac1c1814b083211cc65e42159746001c5674203819e0e1a0c4c271174d042e12480ff847e2e8a06bd0cf073e3c7a067c25d06e20282029c13f142e001c4e9402f940603fc8308e6304a243d4085820321b611e434080d721ca2f6c19d827905463c2c8188053049e219406788ab031200ba06bc10b21b61a043cc80d7079609a406440d788f209e415190310d4a1b0423c88f711f622ac40d88f101ae26ca0f6c637002208520e1c909146504fe50382250fd20a2413e8079038626bc0f6819b027d0a268b78a0684fb52944df422580561fa402789cc82170ae418140519a9a04cc028810b10e5084e09c8452818f07cc0078917000209f43778305018e13fc02383d508c24d82063c27d0dde0c1406280c70016003c27f804700c60e04371822507ba1b242b7821304524da213ec27d066a0c4c144427d866a0c4c13e43358002003c1a283812e7a015c48b43138096245c01941438d2e538c3c791e1028501a62d585af00d109a614c96bd04d10c4600580628617045c0d94309889e49e45cd92170f461294033405b8cba016a183c2e713410c16113800e85e717ec7ca407f845e01fa16ec3b10065028e0518210835b1f1410b81ad0e3e1e4425c428785ca264a116c28712b507d610b81f4827b4c34461413787820d0a098c329045904360868e451d3e04c484640c3818604dc6ed813d1d2104de09b848e827f04fc4e2429f87a20b7211fc079158d01de48b829f00ee0efc1bb800b07de0cec3f0830b05e608fa14fc29f06090bce1798226860b1bf403b83ef06761a7c185831285ff2c0403c8c5885e71f8c1bb800b06fa01dc1df800d0df253041f48e75014207fc20886e2853f0ddc0058add00ee0fbc19d82f305e20a7a179c3bf068d0a7e72d83971be901f6127886b11ba21a440d86a500a61a0423c8da30d7e585403e4077853e0fbc1bb803f076a01dc15282bd05e642bc18283ef06ee00fc1da829f00ee0a9415e82f3057242a417f909a860b0fbc1bb803f076a0a7c03b82a5057a3704179c30505e63752182c2b9060a39fc09c903f2222114c87d430585e239ec73982f101f303e471742ff81f240a217ace4105ca39fa16bc07708620fbc14f8e0f1f760bc47bc407787de01dc14fc7e1122d0a56172838506f238ec07c8d68851b0aec7c84271800e2b4a132ca1100f227120f2c02b03c9097e1bf8046848b003c413881123f21c4211bc4b5027a08dc1b080070006208c41388f91022194a11bc87b10f223e446f8652811f1f9c9798625011d08a611483a3072a34ea114cd15073233fa110cd47073a340a109c0330d6e088405d8213018e09146698d0326d2245a110c6b70066091471b8221125a0b8405c80bd1a06357c46293692d0a004c1b2973284270bb413242098d2225ba102c7d1075505a60b48311000e2e5c48e8ba0815702ac86c420182c2055c10840a5814a3e520f8c1d9010107960e6824a837b0f641ed81d3059906ee42c9548831f11dc34084b282d709240b5417d9fae) (ReplayFast.packedGroup 6 0xaec1eb404380fa0b9459c403d905e0ab48ef4039808e0eb2005ca4900f22a3a004c2170056003c09e81a923da090c004814d007a0d240058039038a0744021856d0b0a06540cb945f041247ec2ab808a808700ac007813d035247b4004814d007207341a4803d0d221e643d58169030e18fa01cc13d007206a2005c3ad03521f74019813d23da090c3f1800b2e520d3402f403d801204f41d681a923da090c3ee87e30066003c01580390492061401e800b2e52017a01ec02b001e04f40d491ed0012053401c81cd0492061410b803d281205c201ec13d00120eb4240802b001e06a48f6814d007207341248185059207440e282430fba1f8c34880330f5653042b8878d0c0a170401e821100ca0c840a580aa807b06140e6804301e205240ae84a909f209043c3960e807347b40524009827a0eb40d491ed04861f743f1800f042e00ac05a800905ee010c73b91230696077c01e827900c2067404285750b0a160c0b6803928be11d48a24061807a04f41d681a923da002417b8e7704861f8c3ee9123042e0184090817080c300f409e80091cee0eb40d491ed04861f8c3ee912305ee1a443d595050cce1e340bb8061059204a40ea809f09aa128a030c13d001239dc1d681a90fc647b412187dd2a0a05dc01e827905ee0d2c89182fb0056003c05a86910066085c15981450c56043c08a911b00a6400487390651b960d5425586e5135900f610b813d001239dc1d681a923da090c3f187dd22460bdc015800f016a00f4030804303be160c0b8807f28be0824107830923f500f610b813d001239dc1d681a923da090c3f187dd2246010c0ef82f70056003c05a8ec1033a04fc2c2829b0365002609e81a923da00cc007810105420d2c0c8803d001206741e285750b0a400481a95c321ba09ec1af4009827a0eb40d491ed048600ac00780b502020a8401e80090fba1f8c019821700c215b402f817080c304f40d487990302003c14d813680131a4410b8009036a27fcb9487a30b06517c135403d82020644150813d075a06a48f682430fba1f8c019800f042e0b2401e972900be077c030802501120662030c03d2e5200ac05a8691030205dc0c68061021e230c0e6824b21b2067404e81630136160cb124191827a0eb40d491ed054200ac00780b504861f743f186910066085c357819104f209cc0db85750ada1e8c2c2805f00ce06cc0b88ad9010a11d401c41b78f561e3492e8321021e230c86c41b3827a0eb40d491ed0696090c3ee87e30066003c10b85750ada017c0b8808502d9064635787dd0066085c8fd8d1b13fe0adc0d84101835200cc10881010d5e0642080c02b001e0eb409e81a9016a1f4401981b3036e040417f41b7a002439c8328e670d1202c4372810521ba45e41f38489095606e418341b3806609e409e81a9001e043c80090e720ca399c3448307095645e4ae141a989f604f20d1c02b020203fa0c8c255019e47ea0c6c7dd0fc61a4410b80650b6607ac03d41878cce197c13b81850dad05c60cb825282db1d8c019900121ba0d7c12684ab2b86216c88d88792ab900e6800803921b9053612380a4827b04f4822413fa3f644b436e86ad0d56352c378413dae4605d2094c0992961049e41280028233224c1f2410d84b627ac20040ad960202b462a405fa246017c1084109842e05dc10d9311021200c206bc00701ad026e10b841902be0c9c087810d01361c8408c8aa48247275c08dc1ab1429046601581a914aa0ff41058814821f0f045804105806a1a1c25b91ae8153081417c4037819200dc178807d8152071a017c077140600bc03e409381263bf201bc0370e11034611480d0815b00ac00382ff015903e646d8b2481af06ac56040d1844234ca062c3411f1a035c17a8e7f00ee0ae474180d1018a39cc137865f0d2a5c7473d8e5b0732399c14682a501f235ca06bc34105e20b8c83c80772232041402496ff01ad041617882b921f60d0403b911905c641e413782990cbe1a54b8e9111219e0e64873828d054a3754109903e818b012406240d185320f2c062d6ff0839024e0d182ed05de398c1ca8092815302a41d28397210d02a677a83991dd501f608783a514723b7a011c023043a1e7c0544037806e39641cb8e64806f0e941cf8e52805f0ae403b802f018a28e417288951ce239f401b83a514060a346b880d11c5a0a1403e8e79057a0f1a068c2a504d1031603b802f057238f453d8de5073e0e947198a03051a09a415e82a5052900be17182f120ee034477284070cbe0f2c1f89073018a00bc1cc911f20ad031615c906d051a03146dd40d1857241b41d2839f20c2415c1468dbb04d2031601a8279057a0a9415a907300fa4082043c08705bd019645487f880bf03146d5404f875a1f843ee821700b60284027805f00ca1e943d182250d920af40d882b704690196027805b0142017c11f819d039e01940a5964080cb017c0e781d300ca013c02d80a1047e033c1d687e1082a057c09e809b047a2b2419983270f0a0af411a4065809e016c05083ad05f6019202fc05b07b1013e02d83d900b602848f683ad0fc61f843ee802b042e1e6412a805f05b60bec15b804f0b0a1e942c187a300ce09d42b6821707b606f40e981c9039e06540cb80d128be05c4b69818c809f028417d8255077e06040ce81d3039e013c0cf8061020a)) (q (ReplayFast.packedGroup 6 0x40a485786a50dca021433e8087131d02261b6806280731d8c15390f5010640a471a90a90d4a09e4015800f006642bc01c880b0ee23a84851815309ee158c04f83ae810743d406582bb00e209e471a82e3001e00cc04480830ec600e41e0808b0ee61ddc884809306ae21dc32b8eab02a62852049c033001e00ac095812f1f763aac27b8563013e092a045c76305c600cc00780b1005644443728adb0eea40142729105025604bc7db8ea903ca13dc78d856322e2121c080408381120b8c01980b121ea032c15d807104f238d4049911101160b5432a83c106b2020c43d409385c643d406582bb00e209e456d808b89ca21dc433408985c600cc05890f501960aec03882a71c6a40f481f87730cfa1b94042943f010f1b9417584ab096a46ccaa28475220a40ec11690a2810b38d41538805213643e481c867d15b621c4041c8f9046101ee01f912d2bde04fc0e68077006a12dc482870c80ef43fc1d28f1680e3006c84a906505c600cc10890e71c6a438c3b98071237e201486e4071a1ce19f43b986e504f20a9c81a86a5045a0a1c23a84ab2366570a033ca711be9019600d8971119a1ad2031c01b018a42bc0388e5080b71f846ff8142809f18948e5401b809e006c00783d9009e0194031801b05b60a840048297064a016a027c063009e006c16d82fb0542003c10b802b00ce01e403b8009058e020c045807b0479020e027801b05b601dc00482c700ce003c031802b00f20bec150822f00a6050403dc327034d01de02780630036019c0d782db0542016c03b832514d9019e06b806700c6006c007870a80cf006c0078b0080cb006c007818880c70eb403387c5266a006c16d808305420194027806300ce06bc03b8a6d001e08bc01583d9052e042c03d865f071e19cc45c834a80ef0cac194822a80cf020c032801b05b60a84007806700ee0f6414b4067810601ec32d80670cbe019400d83ad00c60cac02782db00660bec150800f005629b416682cb071e02540e98099013e048409193c70fc6030c3a986e681070c94031407b9152018a03bc01b001e06840d58ba680cb018c03b8065115101de00d82db01ea0022032c07700360b6c004806306560bec150800f058e1b3c36880f1003601dc1d687c500ca0fe4031832b05f60a84007802b04925a7418b407780360eb403280330192013c031832b035e04c2032c0630dea0eb43e282170d220192033c0630dea0eb400d8033042e019cb804063875a1f1400d87f90f6e0e3c3fe804f05b60bec150800f042e018c1ec8077058e0adc20b832700f6050434881230106008203bc3ad0f8a013c00d800f00c60f643fc87b7071e1ff416d82a1064206f4536828e80c7006c16d80330542003c0048785007227ca027c01b075a013c03b806305b6003c10b82c307b606740ba4077809e00ac0af8b29009e057c00d800f05a60274027815f14aa006c007808500ee022457b4077809e057c0fb8a5480b7006c01982a10f0a00e416f404f80360eb416d8033001e016c0ce862500ee013c3f387c7223e057203bc01b00b600ac007824705b60a84004970f01ae2e9c168911d02f20532032c07b00c9016e02d806380360b6c007972307b606a202dc01b001e00ac12382db051d013628485250a32311c1bd8c4e8073052488991110ed242a2017c03511da46b406d401b8142006c1b580388037028400d83010036013401783ad00b60c4414f405b80361f943f0811d07a60f74068402f803600bc02d8d5f07a1016e00d802f06d210c4154801b018e188c2b6804d07a500be01c9361005e006c06380772736018a026c7df0759012e10b8011034900be1ee8431051d006e1d68039003e006c1ea93610c4a00bc025804d0fce0df446296c304b5013601783ad0096007c03b825a805f0eb401c801b26c218941ee84290766007c187804d005e02ec8fa954d06fa1994979805b10c6021c26685891cea024c02b80af03fa104a049d145026e0b7a043c787228a021a017c3ad0c4a013412d401b875a007c01c8435005e189c02680a7021a006c04991a107ea1f9a049c1bf024e024a086c3ad005e189c1878039003e10d405384e3009a0df411392f307ba197433687ab0b0a024a053c3ad0c4e013418780bb23ea55341be865d0cca19b419092f305960b243d583cd0f0e58348a2404d861e0ae402684e301760d8a017c3ad003e10d41938039061e085c01580010096015c086841106520f743c287870d9e1b2436980a70aba18d428385b102d20fc40174169875a06fc04987e3110904361d686250002015c025801f086a00e410b832907ba1e1436786c9014e1f9c03b810d01250576015824704ad052e6e2839b1b0904de09b814921960e6c809414982f642bc3b28773216104fe0038b48826f3c7c79087651e3501b6215806c81ef084407b878a8253085c20c804f0639049e00d8d5f2392330a090c02b02d5046673f87731cf5040687d877321f101e6461800700f231742058182819317cc73440678f461e940334043918a0d4c6af403780860322017c077006e0e4c01740f182ce08f409140498092028a055d3af0812213c8c892cd11c61bfc0f1409d91862b9c581838b0232488204dc29705962b1c56b819b1589022e0298055835e045c117915300aa059a044c5cd051501f6093870e80c3064c155405f83b2) (q (ReplayFast.packedGroup 6 0x1400e8091000a007401f802f000600dc01a802b002e009c1a44017805e000c01b8035002e02dc1974017805e000c01b8035042e075400e82e9002e0014004803f05ee00ec015911b00be07ec084802500ba0a5c092405f805e000c01b8035042e075400e82e9002e001400482f7005652bc05a8417065a026a01fc02f000600dc01a8017000a00ec00e80e703ea05e40524037800a007409e4017805e0282002c003003a006c17e90f5061a005c00182fd061a43d41f780591c6a006c1d2803f006e00141729074806f000c18690f505fa0fbc017801d1dee00dc1a3403f80060bf418690f507de01641d28399005e3c7c8678037ad0a05e4b7d808e800b000c17e830d21ea0fbc02c83a507320e2432e865b005e006c10b82e50ee63ba482d968502f25becb5a970103620b7a001c02f003a000c00d8e411cce00dc87a803f1c6a39440448e7b006639fc08c80051c5e0a9caf78e8300ce44b40e68e0e800b19f4372829d0d4a001446e8230806f000c00e8e671c3e0e841ca8df51cb605e48938e0e805f0074001801b001e00bc73380371c3e01bc1d183951d061ffc3f094e4806f00bc00790f5007e0222017c00f003a006c01783ef21ea0c341c482b90cbe017c1f683e32e66010c1c8803680bf00bc007830d0036055c08f4059803641f488c82e5216500be017804f8036003c0208433023d00be00e80c709b2135c017803da08a00f407e402f8fc20d9a00ec01d2caa00bc007842f086200e2020c01b12e201945ac402f805e44cc020403980363d9401c8f3c80830074017815702b2051c0ad812b2caa006c7b28f3d1f5e3a647bc83e105c20abc1638f531f6e1ddc8dc403985c23de2017c01d009e00e4b2a802f2e460a3a01cc0390082013e0158980808300bc00e9655010100e600e9655005e055c040401d800600e400e83e103b2383a00cc01b003100e600d800f085e0a341e7402f83a600bc1ed403582ae0792017c3bf0036003c218828d1eca578c179401d80360b0415d8019879e0102001c01b0196006401980030422007416080f4803b0064007802f000600740ba81e501490076b91801c804f47b4a7d401d8036032c00c803300060844007801d05825d2c0f883e0803b0064007802f000641140f280908033032c001801b079e033c001801b019600741e7802f00320b0401382dd006a411417381e51e79009e065800300360f3c017801d00320b041b387e1035100661018019004d00be01c8033005e000c00d82011f7500e601c80030196006c10b83cf003a0544162868f0f0601b4a88833f0dd2103c35486d9187a0d6a01cc0390006032c00d804f079e0b9c0b08f3c809f00e401780030196006c019821102ca405c888815122121a0c755804f222e0c6c81f82810cae06ea027c68523dd01060198210807300bc00180cb003641e401983cf02c2096201ac01b1fae41f40be83a32e964192017c0030036032c37e80a3003a0d32001c0cb21ea00fc71a8089006600e413695ef237e19ec02080b1009e0164095805f0dca00bc00180350961017e09580b1222243ec06e9109006b058c01a402fa166426c082879f005d016602080b1007246fc01f95ef019643d4044800f1c6a00ac02c81e500fa017c03d8071225a076c04180770b1a1dcc25b90b301c63bda041d115074a3c6a03dc04100fa1b9402c80b1007e00e4136867b237e032c87a8089001e017c03d807080fb032c87a803f0112003c02c81e5007257bc01991191e3e0e9402f807080b3010487a8e35019600fc0448033007246fc136867b009e00d2001c6e50066000c411882723562044386807d020100d67bc8fbb1f6e3eac3728773006a12dc4d3404f807e032c87a80890756010487a80cb007e02240198039237e09b433d804f01063eec372800f00b202c43e891990e21020e0278039019643d401f8089001e00ac4c0813f00e10166003802b01aa09941248238809f010401f803904da19ec8df95ef019643d404480331c6a04ac0278059026a12c408081630465016600380b10066003c0158059020200d406f8823104e46ac4088449089a15d403e91110d7203fc141407d8dca1dcc8de911480b302c401990af21361b9401a824501bd013e06590f51c6a00fc044800f006600e48df800700b2058c7bc804f1f5501663c584df09623112027c12b000e010401f8039237e032c87a8089006600d402784b70962058c7dd404f81620d7406f4041807e00e48df95ef019643d40448033001e38d400d907520f24144041907d20de1dcc01a804100b2013c003807d02a63a741ae971880fb006c015826504923d9202cc01b007e00e4af7907d21ea41440658089001e04ac0978f651d3a580c0f281d91dd20e94038404f800601f4411879f0119010600d905120ea00cc83c877320de003c06590710f16137c50c818e8073032c87a803f011200cc0078e35003609e415d82a700e200e483a90791a4241448118d230ee619f44cf8e9d00b23d940a781e51dd20e941cb907d20b61e4449a804f008208dc838404f801e0794015824b03b6027c0429189009e57ea042c1db2312188c2c44041aa8a121c26584c3008246c430287dd29bd020e00d80cb21ea00fc044803320f212ac25a84b720e255148374039a1ea032c15d8071054e09e401f8089006638d404180392152) (ReplayFast.packedGroup 5 0xc0c50a800701b225a2010c11b00a1005e3e880031b3e0014707801706063de409c8053002200843fe8417024500860018d9f06063de409c80331f7600a400d8f650056008425584b7096a3eac7d793b5296606b4b80402181623a3200bc0331f76000c6cf801b1eca001470780191e7a005c7de8021095614fc481885d201e0cc4b5140218006367c0028e0f005605547d7813b096a21d200bc27f06323d4a002c003003600ac00b8021000a02841d682f700661f447b28d9f1e7a3de4b238fbb005a1a2442c886109ca20446a691490a7e3a643b987690eea12ac7db8fbd1d0a3eba010c0a105f9001600b802b0492085c0108025000a1a440a2400580460bdc00b802b049200141ec8003004e00bc01082172e464d3cb048030800b009c01182f7002e00ac1248005000622f4004863f006e0b44069402580460bdc00b802b049200140018025002e014c010802305ee00ac1248003006a087cb9180c1020604cc0a58dac806f008c01780f301d6008401982f7002e55640158249000a000c00d85a70b8617540ee87a902ea002431f87dd126a0b4407b80ff034608540e08672806b008400b802b049200d4b91934e806b005c010802b049200ac8d08036805f008400b802b04923e2c01391a102ea0efc017805302be2c041e48035006f01e4b1f403582be00ac1fd8034805f008c0198021000a00bc3d482f7002e1f740138f8b234205d40ee869d298200ac12483d9082e000c01587fb00961c5c348905d06460a44035402f8042005c00285d5005e00dc0f6402f800a005c0158249004e1754107802100460bdc029802f016e599401bc7e307e500be0af8003035e17540f383bf005600bc1fd8b15160200d63ec8b28805f175401981af0036085c03a89fb0be60ffa013c02305ee001400b802b0492000c012c1cf004d008601182f7000a005c01582490042073c0174021804200947c5838c804b005c01283f2805f000c0158027801218fc1688124804b008c00283f90f8e00940e783b6804b0e3c01040238142005e0f9800f2e660014001801707de099c15c83ed07aa010c0f04017801e5ccc1f18005000600942009505017a02e42ea8623002e07a42dc95c101fa016c0274017802e003a002c005001e0f8c8ee8025000a003c1f191dd086610c400f802707de0c34039802300b1009e02087f520890096007801b023e0c34a7d8017885e00e2002c01b0056092c002801705fa0076186811e802f0f6ca7d40058056092c00188c5033a477c200911b0aea0bdc17e84ab2c8e3cf412b835f0b0a3eaa001c01d005e000c0028037006a005c8ef80a4802f00bc0018037006a)))) (q (q (ReplayFast.packedGroup 4 0x400780fa80230024000800f000a003606683da8013000400780970002002418182fd000e00cc0078217005602b45b18c59015230049a18c652e0202ac284804d081a317a004c007000200cc007801b005600240568b6318b207bc30780a918024d0c63297012e464ebc1c5884f217a433c7f9905b24260f6410382790d990026000800f000a000c1df8009027e0614168400181420014001801b075a007c12f80570002004403180e12ace059c0b783cf0fbe03941b680bf001a07fc45f804480230eb400280570002189c023825f002603bc008804109921f8426b87df007a4d845eb858f262239d2008c3ad003e006c00e4005802e07cc00b802b049200140af810f002e00ac124800502be01e400a8114800b00840028017005609240508303000600440a082928023005c015824b04920084050821f29c2008c00887fb0b5a005c015824929c20084002824b01420c0c00188bd016a060408793071cce372c85e813901b1008e10c81af042e073c1ec817f04c210f2010c3f3002e00ac12480b500562ca400b802b0492001400c8341042e0b0c087802b05fe55ac07c401780363d940028e0f075a005c007811f04b20b8c3f0836905e63efc1d28ec4802f0eb40028e0f00363d9405880031b3e02840198fbb002e3a6409680211ef2) (ReplayFast.packedGroup 3 0x54003815f03160184008807f00150056004800500020d0400c821701da00340c0800f0006043c00b83db07b208bc9848015020d005e0048005041a006c83280010066439c0018dcb0027007c08b8ea6801b004c000800f021e003400e8009041a000401980050006006c00b90e71b9641941a68117212a3a9c00fc0b300a1005e93983ad0066003c10b83db07b2075c3158185019205dc09481f9002d00760098001001e043c00480051e1e0f6c1178ec4802b18ac0fd82231b320b3a006c001001e0024002800d0029005e00d95050092067a00ac3ad00260004007810f001200147878217058603340ce40138012)) (q (ReplayFast.packedGroup 2 0x85c9a781110016003c00a827307b100560068181002200140048001000e09dc00c8217269e0444089800b001e000c034831d07b50046002800900220c2c1c64011800a0004004800b001e08bc1ed400b801a060409e4007800e0004002834d001a0604060972302e5001e00680090002003c00282170056) (q (ReplayFast.packedGroup 1 0x152001c001000e0c0c004820d0066003c00280030036002c896909521ce372c0099064801700040744007801a060400880050012000400382770032) (ReplayFast.packedGroup 0 0x400380050012000c10b830305fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32666 : (runProg 6 (evenMask 217) (s32666,get4 s32666 0) p32666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  intro h16 h26 h27 h30 h60 h64 h78 h87 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R (R Z7452 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4852 u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1576,(R (R (R Z5714 u60 60) u93 93) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2326 109),(R Z6922 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z166,Z3566,Z7635,Z166⟩,⟨Z993,(R Z5007 u93 93),Z993,Z993⟩,⟨Z1869,Z5818,Z1869,Z1869⟩,⟨(R u49 Z2525 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3811,Z7833,Z300⟩,⟨Z1131,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1131,Z1131⟩,⟨Z2044,Z6310,Z2044,Z2044⟩,⟨Z2748,Z7246,Z2748,Z2748⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1245,(R (R Z5300 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2196,Z6759,Z2196,Z2196⟩,⟨Z2878,(R Z7348 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z7497,(R u65 Z31 65)⟩,⟨Z761,(R (R Z4873 u60 60) u124 124),Z761,Z761⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5738 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z6946,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z188,Z3616,Z7675,Z188⟩,⟨Z1009,(R (R Z5044 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u45 Z1904 45),(R (R Z5854 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3877,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1185 87),(R Z5176 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,(R (R Z6446 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2772,(R (R Z7291 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4712 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1321 26),Z5376,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2223 43),Z6779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2966 26),(R Z7377 u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R (R Z7566 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z823,(R (R Z4902 u60 60) u124 124),Z823,Z823⟩,⟨Z1731,Z5761,Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7708,(R u65 Z232 65)⟩,⟨Z1032,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1032,Z1032⟩,⟨Z1969,Z5989,Z1969,Z1969⟩,⟨(R Z2652 u60 60),(R Z7185 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4080 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1201,Z5207,Z1201,Z1201⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z2795,(R Z7308 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z590 u16 16),(R Z4752 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 (R u26 Z1414 26) 27),(R (R Z5412 u60 60) u124 124),(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u107 Z2241 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),Z7399,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7593,(R u65 Z126 65)⟩,⟨Z921,Z4933,Z921,Z921⟩,⟨Z1780,Z5784,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6996,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z271,Z3756,Z7760,Z271⟩,⟨Z1096,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1096,Z1096⟩,⟨Z1993,(R Z6234 u16 16),Z1993,Z1993⟩,⟨Z2681,Z7216,Z2681,Z2681⟩⟩,⟨⟨Z396,(R (R Z4244 u60 60) u124 124),Z396,Z396⟩,⟨Z1227,Z5273,Z1227,Z1227⟩,⟨Z2099,Z6714,Z2099,Z2099⟩,⟨Z2834,(R Z7328 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z612,Z4780,Z612,Z612⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5485 u60 60) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6901 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u94 Z3202 94),Z7430,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R (R Z7467 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),(R Z4858 u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u27 Z1584 27),(R (R (R Z5722 u60 60) u93 93) u124 124),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2330 45),(R Z6927 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z175,Z3574,(R (R Z7642 u64 64) u128 128),Z175⟩,⟨Z997,(R Z5011 u93 93),Z997,Z997⟩,⟨Z1879,Z5828,Z1879,Z1879⟩,⟨(R u49 Z2529 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z318,Z3818,(R (R Z7839 u64 64) u128 128),Z318⟩,⟨(R u94 Z1138 94),(R Z5160 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2049,Z6326,Z2049,Z2049⟩,⟨Z2755,Z7251,Z2755,Z2755⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4610 u60 60) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨Z2203,(R Z6765 u16 16),Z2203,Z2203⟩,⟨(R Z2891 u128 128),(R Z7354 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R (R Z7511 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z774,(R (R Z4880 u60 60) u124 124),Z774,Z774⟩,⟨(R u94 Z1652 94),(R Z5746 u93 93),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R Z2381 u78 78),Z6953,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z192,Z3632,(R (R Z7681 u64 64) u128 128),Z192⟩,⟨Z1019,Z5050,Z1019,Z1019⟩,⟨Z1939,(R (R Z5861 u60 60) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨(R u87 Z1189 87),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,Z6476,Z2065,Z2065⟩,⟨Z2776,(R Z7295 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4726 u60 60) u124 124),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5387 u60 60) u124 124),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2227 107),Z6789,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7381 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7571,(R u65 Z69 65)⟩,⟨(R Z827 u78 78),(R Z4911 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,Z5767,Z1754,Z1754⟩,⟨(R Z2482 u128 128),Z6975,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z244,Z3688,(R (R Z7722 u64 64) u128 128),Z244⟩,⟨Z1036,(R Z5079 u78 78),Z1036,Z1036⟩,⟨Z1979,(R Z6040 u16 16),Z1979,Z1979⟩,⟨Z2661,Z7189,Z2661,Z2661⟩⟩,⟨⟨Z381,Z4120,Z381,Z381⟩,⟨Z1215,Z5221,Z1215,Z1215⟩,⟨Z2087,(R (R Z6566 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2815,(R Z7313 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z594,(R Z4760 u78 78),Z594,Z594⟩,⟨(R u27 Z1419 27),(R Z5456 u93 93),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2246 43),Z6844,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3139 109),Z7411,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z139,Z3505,Z7610,Z139⟩,⟨(R Z931 u90 90),(R Z4941 u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),Z5791,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z7009,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3761,(R (R Z7768 u64 64) u128 128),Z277⟩,⟨Z1102,(R (R Z5140 u78 78) u93 93),Z1102,Z1102⟩,⟨Z2006,(R Z6262 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z402,(R Z4328 u93 93),Z402,Z402⟩,⟨(R u87 Z1231 87),Z5280,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6718,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,(R Z7333 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z616,Z4795,Z616,Z616⟩,⟨(R Z1489 u30 30),(R (R Z5491 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),Z6906,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7436,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7478 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1606 87),(R (R (R Z5729 u60 60) u93 93) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2334 45),Z6933,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z179,Z3589,Z7648,Z179⟩,⟨Z1001,(R (R Z5018 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1884,(R (R Z5836 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R Z7056 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3854,(R (R Z7845 u64 64) u128 128),(R u87 Z329 87)⟩,⟨Z1144,(R Z5166 u78 78),Z1144,Z1144⟩,⟨Z2053,Z6336,Z2053,Z2053⟩,⟨Z2759,Z7268,Z2759,Z2759⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4640 u60 60) u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5310 u60 60) u124 124),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2210 43),(R Z6771 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),(R Z7358 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z7527,(R u1 Z40 1)⟩,⟨Z809,(R (R Z4886 u60 60) u124 124),Z809,Z809⟩,⟨(R u94 Z1663 94),(R (R (R Z5750 u60 60) u93 93) u124 124),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6959,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R Z7686 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1024,(R (R Z5054 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1955,(R (R Z5867 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2613 113),(R Z7175 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3885,Z357,Z357⟩,⟨(R u87 Z1193 87),(R Z5188 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,Z6494,Z2069,Z2069⟩,⟨Z2780,(R Z7300 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z547 107),Z4734,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1363 27),Z5399,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2232 107),Z6796,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z7388 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7577 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5772,Z1770,Z1770⟩,⟨(R Z2486 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z258,Z3712,(R (R Z7731 u64 64) u128 128),Z258⟩,⟨Z1041,(R Z5084 u78 78),Z1041,Z1041⟩,⟨Z1984,Z6077,Z1984,Z1984⟩,⟨Z2670,Z7194,Z2670,Z2670⟩⟩,⟨⟨Z385,(R (R (R Z4177 u60 60) u78 78) u124 124),Z385,Z385⟩,⟨Z1219,(R Z5262 u93 93),Z1219,Z1219⟩,⟨Z2091,(R (R Z6652 u64 64) u128 128),Z2091,Z2091⟩,⟨Z2821,(R Z7318 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z604,(R (R (R Z4765 u60 60) u78 78) u124 124),Z604,Z604⟩,⟨(R u26 Z1427 26),(R (R (R Z5461 u60 60) u93 93) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2269 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3158,Z7418,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z152,Z3521,(R (R Z7622 u64 64) u128 128),Z152⟩,⟨(R Z959 u23 23),Z4951,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z7018,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3773,(R (R Z7816 u64 64) u128 128),Z289⟩,⟨Z1111,(R (R Z5144 u78 78) u93 93),Z1111,Z1111⟩,⟨Z2021,(R Z6280 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z7231,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4360 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1236 87),Z5288,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6727,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7338 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z625 45),Z4805,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R (R Z5503 u60 60) u124 124),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u109 Z2316 109),Z6913,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3236 u64 64),Z7442,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z7488 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z752,Z4868,Z752,Z752⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5734 u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u45 Z2338 45),Z6938,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z184,Z3596,Z7669,Z184⟩,⟨Z1005,Z5032,Z1005,Z1005⟩,⟨Z1888,(R (R Z5844 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,Z3873,(R (R Z7851 u64 64) u128 128),Z335⟩,⟨(R u87 Z1180 87),(R Z5171 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2057,(R (R Z6348 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2768,(R (R Z7282 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4698 u60 60) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1311 26),(R Z5368 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2214 43),(R Z6775 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z7372 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R (R Z7551 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z813,Z4897,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5755,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6964,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,Z7693,(R u65 Z225 65)⟩,⟨Z1028,(R (R Z5062 u78 78) u93 93),Z1028,Z1028⟩,⟨Z1964,Z5953,Z1964,Z1964⟩,⟨Z2647,(R Z7181 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z365,(R (R Z4038 u60 60) u124 124),Z365,Z365⟩,⟨(R u87 Z1197 87),(R Z5197 u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2079,Z6526,Z2079,Z2079⟩,⟨Z2784,(R Z7304 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z579,Z4747,Z579,Z579⟩,⟨(R u27 Z1381 27),Z5408,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2237 107),Z6808,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),(R Z7392 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z7586,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R Z5780 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6990,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3733,(R (R Z7747 u64 64) u128 128),Z267⟩,⟨(R Z1068 u23 23),(R (R Z5091 u78 78) u93 93),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1989,(R (R Z6100 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2677,(R (R Z7201 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z391,(R Z4188 u78 78),Z391,Z391⟩,⟨(R Z1223 u23 23),(R Z5267 u93 93),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2095,(R (R Z6700 u64 64) u128 128),Z2095,Z2095⟩,⟨(R u87 Z2828 87),(R Z7322 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z608,Z4775,Z608,Z608⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),Z5476,(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3183 u30 30),Z7423,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z161,Z3546,(R (R Z7629 u64 64) u128 128),Z161⟩,⟨Z989,(R (R Z4963 u60 60) u124 124),Z989,Z989⟩,⟨Z1853,(R (R Z5808 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2521 113),Z7027,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3795,(R (R Z7826 u64 64) u128 128),Z296⟩,⟨Z1127,(R Z5149 u78 78),Z1127,Z1127⟩,⟨Z2034,Z6302,Z2034,Z2034⟩,⟨(R u113 Z2726 113),Z7238,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4543 u60 60) u93 93) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,Z5294,Z1241,Z1241⟩,⟨Z2176,(R Z6748 u16 16),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4811,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R Z5709 u93 93),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2322 109),(R Z6918 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z7448,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7462,(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R Z4854 u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 Z1578 27),(R Z5716 u93 93),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2327 109),(R Z6924 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z167,Z3569,Z7636,Z167⟩,⟨Z994,(R Z5008 u93 93),Z994,Z994⟩,⟨Z1873,Z5819,Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z304,Z3813,Z7834,Z304⟩,⟨(R u94 Z1132 94),(R Z5156 u78 78),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2046,Z6312,Z2046,Z2046⟩,⟨Z2749,(R (R Z7247 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z460,Z4606,Z460,Z460⟩,⟨Z1246,Z5301,Z1246,Z1246⟩,⟨Z2197,Z6762,Z2197,Z2197⟩,⟨Z2879,(R Z7349 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R Z7500 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z764,Z4876,Z764,Z764⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5740 u60 60) u93 93) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z6947,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3618,(R (R Z7677 u64 64) u128 128),Z189⟩,⟨Z1016,Z5046,Z1016,Z1016⟩,⟨(R u109 Z1918 109),Z5856,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨(R u87 Z1186 87),(R Z5177 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R (R Z6448 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2773,(R (R Z7292 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z512,(R (R Z4722 u60 60) u124 124),Z512,Z512⟩,⟨(R u26 Z1322 26),Z5377,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2224 43),Z6781,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2978,(R Z7378 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7567,(R u65 Z66 65)⟩,⟨(R Z824 u78 78),(R Z4905 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z6971,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R (R Z7711 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1033,(R Z5072 u78 78),Z1033,Z1033⟩,⟨Z1970,Z5992,Z1970,Z1970⟩,⟨(R Z2653 u60 60),(R Z7186 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4104,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1212,(R Z5211 u93 93),Z1212,Z1212⟩,⟨Z2084,Z6556,Z2084,Z2084⟩,⟨Z2801,(R Z7309 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4757 u78 78) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5414,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨(R u45 Z3121 45),Z7401,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z7595,(R u65 Z127 65)⟩,⟨Z922,(R (R Z4934 u60 60) u124 124),Z922,Z922⟩,⟨Z1781,(R (R Z5786 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6997,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z272,Z3758,(R (R Z7762 u64 64) u128 128),Z272⟩,⟨Z1098,(R Z5100 u78 78),Z1098,Z1098⟩,⟨Z1994,(R Z6236 u16 16),Z1994,Z1994⟩,⟨(R u49 Z2682 49),Z7217,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z397,Z4294,Z397,Z397⟩,⟨(R u87 Z1228 87),(R (R Z5274 u60 60) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2100,(R Z6715 u16 16),Z2100,Z2100⟩,⟨Z2840,(R Z7330 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z613,(R (R Z4781 u60 60) u124 124),Z613,Z613⟩,⟨Z1477,Z5486,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6902,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u94 Z3203 94),Z7432,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7468,(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4859,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1585 27),(R Z5723 u93 93),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2331 45),(R Z6928 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3575,Z7644,Z176⟩,⟨Z998,Z5012,Z998,Z998⟩,⟨Z1880,(R (R Z5829 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2530 49),(R Z7053 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3825,(R (R Z7841 u64 64) u128 128),(R Z321 u23 23)⟩,⟨(R u94 Z1139 94),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2050,Z6328,Z2050,Z2050⟩,⟨Z2756,Z7253,Z2756,Z2756⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4611 u60 60) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u27 (R u26 Z1255 26) 27),(R (R Z5307 u60 60) u124 124),(R u27 (R u26 Z1255 26) 27),(R u27 (R u26 Z1255 26) 27)⟩,⟨Z2204,(R Z6766 u16 16),Z2204,Z2204⟩,⟨(R Z2892 u128 128),(R Z7355 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,Z7512,(R u1 Z37 1)⟩,⟨Z775,Z4882,Z775,Z775⟩,⟨(R u94 Z1653 94),(R (R (R Z5747 u60 60) u93 93) u124 124),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6954,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z193,Z3633,Z7682,Z193⟩,⟨Z1020,(R (R Z5051 u60 60) u124 124),Z1020,Z1020⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨(R u87 Z1190 87),(R Z5185 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,Z6486,Z2066,Z2066⟩,⟨Z2777,(R Z7296 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4728 u60 60) u124 124),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5389,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2228 107),Z6791,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7573,(R u65 Z70 65)⟩,⟨(R Z829 u78 78),(R Z4913 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨Z2483,Z6977,Z2483,Z2483⟩⟩,⟨⟨Z247,Z3707,(R (R Z7726 u64 64) u128 128),Z247⟩,⟨Z1037,(R Z5080 u78 78),Z1037,Z1037⟩,⟨Z1980,Z6042,Z1980,Z1980⟩,⟨Z2664,Z7190,Z2664,Z2664⟩⟩,⟨⟨Z382,(R Z4126 u78 78),Z382,Z382⟩,⟨Z1216,(R Z5258 u93 93),Z1216,Z1216⟩,⟨Z2088,(R (R Z6568 u64 64) u128 128),Z2088,Z2088⟩,⟨(R u87 Z2817 87),(R Z7314 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z599,(R Z4761 u78 78),Z599,Z599⟩,⟨(R u27 Z1421 27),(R Z5458 u93 93),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2247 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),Z7412,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R (R Z7611 u64 64) u128 128),Z141⟩,⟨Z932,Z4947,Z932,Z932⟩,⟨(R u107 Z1815 107),Z5792,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z7012,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3762,Z7806,Z283⟩,⟨Z1105,(R (R Z5141 u78 78) u93 93),Z1105,Z1105⟩,⟨Z2017,(R Z6264 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2712 113),Z7227,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z403,Z4350,Z403,Z403⟩,⟨(R u87 Z1232 87),Z5281,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6719,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R Z7335 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z617,(R (R Z4796 u60 60) u124 124),Z617,Z617⟩,⟨(R Z1490 u30 30),(R (R Z5496 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),Z6907,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7438,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7482 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4864,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5731 u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2335 45),Z6934,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z180,Z3591,Z7650,Z180⟩,⟨Z1002,Z5020,Z1002,Z1002⟩,⟨Z1885,(R (R Z5840 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R Z7057 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3861,(R (R Z7847 u64 64) u128 128),Z331⟩,⟨(R u87 Z1175 87),(R Z5167 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2054,Z6342,Z2054,Z2054⟩,⟨Z2760,Z7270,Z2760,Z2760⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4664 u60 60) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5311 u60 60) u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2211 43),(R Z6772 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2934 113),(R Z7360 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,Z7529,(R u1 Z41 1)⟩,⟨Z810,(R (R Z4891 u60 60) u124 124),Z810,Z810⟩,⟨(R u94 Z1665 94),(R (R (R Z5751 u60 60) u93 93) u124 124),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6960,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3653,(R (R Z7687 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1025,(R (R Z5055 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1956,(R (R Z5869 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R Z7176 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,⟨(R u87 Z1194 87),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,Z6496,Z2076,Z2076⟩,⟨Z2781,(R Z7301 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z551 107),(R Z4740 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1365 27),(R (R Z5400 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2233 107),Z6801,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),(R Z7389 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,Z7578,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4917 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z5774,Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z6982,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3713,(R (R Z7732 u64 64) u128 128),Z261⟩,⟨Z1042,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨Z1985,Z6085,Z1985,Z1985⟩,⟨Z2673,Z7196,Z2673,Z2673⟩⟩,⟨⟨Z386,(R (R (R Z4178 u60 60) u78 78) u124 124),Z386,Z386⟩,⟨Z1220,(R Z5263 u93 93),Z1220,Z1220⟩,⟨Z2092,Z6666,Z2092,Z2092⟩,⟨(R u87 Z2822 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z605,(R Z4767 u78 78),Z605,Z605⟩,⟨Z1430,(R Z5463 u93 93),Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7419,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3524,Z7623,Z158⟩,⟨(R u87 Z968 87),(R Z4955 u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1833,(R (R Z5799 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3774,(R (R Z7817 u64 64) u128 128),Z292⟩,⟨Z1114,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),Z1114,Z1114⟩,⟨Z2023,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2023,Z2023⟩,⟨(R u113 Z2719 113),Z7234,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,(R Z4534 u93 93),Z429,Z429⟩,⟨(R u87 Z1237 87),(R (R Z5289 u60 60) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R Z7339 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z628 45),Z4808,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R (R Z5506 u60 60) u124 124),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u109 Z2317 109),Z6915,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z7443 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,Z7489,(R u65 Z28 65)⟩,⟨Z753,Z4869,Z753,Z753⟩,⟨Z1625,(R (R (R Z5735 u60 60) u93 93) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2339 45),Z6942,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z185,Z3613,(R (R Z7672 u64 64) u128 128),Z185⟩,⟨Z1006,(R (R Z5033 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1889,(R (R Z5847 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2555 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3874,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1181 87),(R Z5173 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,Z6356,Z2058,Z2058⟩,⟨Z2769,(R (R Z7286 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4699 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1315 26),(R Z5369 u93 93),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2216 43),(R Z6776 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u26 Z2953 26),(R Z7373 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R (R Z7556 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z820,(R (R Z4898 u60 60) u124 124),Z820,Z820⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5756,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z6966,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7695,(R u65 Z226 65)⟩,⟨Z1029,(R Z5065 u78 78),Z1029,Z1029⟩,⟨Z1965,Z5972,Z1965,Z1965⟩,⟨(R Z2649 u60 60),(R Z7182 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z366,(R (R Z4040 u60 60) u124 124),Z366,Z366⟩,⟨(R u87 Z1198 87),Z5198,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2080,Z6528,Z2080,Z2080⟩,⟨Z2785,(R Z7305 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4748 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1382 27),(R (R Z5409 u60 60) u124 124),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R Z7587 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z883,(R Z4926 u93 93),Z883,Z883⟩,⟨Z1777,Z5781,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z3735,Z7750,Z268⟩,⟨(R u87 Z1072 87),(R Z5093 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1990,Z6174,Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z7204,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z392,(R (R Z4241 u60 60) u124 124),Z392,Z392⟩,⟨(R Z1224 u23 23),Z5269,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2096,(R (R Z6708 u64 64) u128 128),Z2096,Z2096⟩,⟨Z2830,(R Z7324 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z609,Z4776,Z609,Z609⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R Z5478 u60 60) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2277 107),(R Z6885 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7424,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3547,(R (R Z7631 u64 64) u128 128),Z162⟩,⟨Z990,Z4965,Z990,Z990⟩,⟨Z1856,(R (R Z5811 u60 60) u124 124),Z1856,Z1856⟩,⟨Z2522,(R (R Z7030 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R (R Z7829 u64 64) u128 128),(R Z297 u78 78)⟩,⟨Z1128,(R Z5150 u78 78),Z1128,Z1128⟩,⟨Z2035,Z6304,Z2035,Z2035⟩,⟨Z2731,Z7240,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4544 u60 60) u93 93) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1242,(R (R Z5295 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2177,Z6749,Z2177,Z2177⟩,⟨Z2867,(R Z7343 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z657 109),Z4812,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R Z5710 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z6919 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u128 128),Z7449,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7463,(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4855 u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1579 27),(R Z5719 u93 93),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2328 109),(R Z6925 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z172,Z3570,Z7639,Z172⟩,⟨Z995,(R (R (R Z5009 u60 60) u93 93) u124 124),Z995,Z995⟩,⟨Z1875,(R (R Z5820 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2527 49),(R Z7037 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z307,Z3816,(R (R Z7836 u64 64) u128 128),Z307⟩,⟨(R u94 Z1135 94),(R Z5157 u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2047,Z6318,Z2047,Z2047⟩,⟨Z2750,Z7249,Z2750,Z2750⟩⟩,⟨⟨(R u26 Z465 26),Z4608,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1247,Z5302,Z1247,Z1247⟩,⟨Z2201,(R (R Z6763 u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R Z7351 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7502,(R u65 Z34 65)⟩,⟨Z772,Z4878,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5742 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6948,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3619,Z7678,Z190⟩,⟨Z1017,Z5047,Z1017,Z1017⟩,⟨(R u109 Z1924 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z7131,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3879,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1187 87),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,Z6452,Z2063,Z2063⟩,⟨Z2774,(R Z7293 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4724 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1323 26),Z5378,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2225 43),Z6785,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R Z7379 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7568,(R u65 Z67 65)⟩,⟨(R Z825 u78 78),(R Z4906 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1743,Z5764,Z1743,Z1743⟩,⟨(R (R Z2460 u16 16) u64 64),Z6972,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z7719,(R u65 Z237 65)⟩,⟨Z1034,(R (R Z5077 u78 78) u93 93),Z1034,Z1034⟩,⟨Z1972,(R Z6037 u16 16),Z1972,Z1972⟩,⟨(R Z2654 u60 60),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4110 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1213,Z5217,Z1213,Z1213⟩,⟨Z2085,Z6562,Z2085,Z2085⟩,⟨Z2804,(R Z7310 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z592,(R Z4758 u78 78),Z592,Z592⟩,⟨(R u27 (R u26 Z1416 26) 27),(R (R Z5415 u60 60) u124 124),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u43 Z2243 43),(R (R Z6838 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3134 109),Z7406,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R (R Z7596 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z928,Z4935,Z928,Z928⟩,⟨Z1782,(R (R Z5787 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6999,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z273,Z3759,Z7764,Z273⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨Z1995,(R Z6244 u16 16),Z1995,Z1995⟩,⟨(R u49 Z2688 49),Z7223,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,(R (R Z4302 u60 60) u124 124),Z398,Z398⟩,⟨(R u87 Z1229 87),Z5276,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2101,Z6716,Z2101,Z2101⟩,⟨Z2841,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z614,(R Z4788 u93 93),Z614,Z614⟩,⟨(R Z1487 u30 30),Z5487,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2310 45),Z6904,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u94 Z3204 94),(R (R Z7433 u64 64) u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7473 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z724,Z4860,Z724,Z724⟩,⟨Z1588,(R Z5727 u93 93),Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R Z6930 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z177,Z3578,Z7646,Z177⟩,⟨Z999,Z5015,Z999,Z999⟩,⟨Z1881,(R (R Z5832 u60 60) u124 124),Z1881,Z1881⟩,⟨(R u49 Z2532 49),(R Z7054 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3830,(R (R Z7842 u64 64) u128 128),(R Z323 u23 23)⟩,⟨Z1140,(R Z5163 u78 78),Z1140,Z1140⟩,⟨Z2051,Z6332,Z2051,Z2051⟩,⟨Z2757,Z7255,Z2757,Z2757⟩⟩,⟨⟨Z472,(R (R Z4612 u60 60) u124 124),Z472,Z472⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z5308,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨Z2205,(R Z6767 u16 16),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z7356 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z7520,(R u1 Z38 1)⟩,⟨Z776,Z4884,Z776,Z776⟩,⟨(R u94 Z1654 94),(R Z5748 u93 93),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6955,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3635,Z7683,Z194⟩,⟨Z1021,Z5052,Z1021,Z1021⟩,⟨Z1944,(R (R Z5863 u60 60) u124 124),Z1944,Z1944⟩,⟨(R u113 Z2604 113),(R Z7173 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3883,Z354,Z354⟩,⟨(R u87 Z1191 87),(R Z5186 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R (R Z6490 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2778,(R Z7297 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z542 107),Z4732,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1361 27),Z5393,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2229 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2997 u90 90),(R Z7384 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,Z7574,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R Z2484 u128 128),Z6978,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z249,Z3708,Z7728,Z249⟩,⟨Z1038,(R Z5082 u78 78),Z1038,Z1038⟩,⟨Z1982,Z6044,Z1982,Z1982⟩,⟨Z2666,Z7191,Z2666,Z2666⟩⟩,⟨⟨Z383,(R (R Z4146 u78 78) u93 93),Z383,Z383⟩,⟨Z1217,(R Z5260 u93 93),Z1217,Z1217⟩,⟨Z2089,(R (R Z6649 u64 64) u128 128),Z2089,Z2089⟩,⟨Z2818,(R Z7315 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z602,(R Z4763 u78 78),Z602,Z602⟩,⟨(R u26 Z1424 26),(R Z5459 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2249 43),Z6858,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),Z7413,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z146,Z3517,Z7614,Z146⟩,⟨(R Z933 u90 90),Z4948,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z5793 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3763,(R (R Z7811 u64 64) u128 128),Z285⟩,⟨Z1107,(R (R Z5142 u78 78) u93 93),Z1107,Z1107⟩,⟨Z2018,(R Z6270 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z7228,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z404,Z4352,Z404,Z404⟩,⟨(R u87 Z1233 87),(R (R Z5282 u60 60) u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6721,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7336 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z618,Z4798,Z618,Z618⟩,⟨(R Z1491 u30 30),(R (R Z5500 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2314 109),Z6909,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),Z7439,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,Z7484,(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z4865 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R Z5732 u93 93),Z1608,Z1608⟩,⟨(R u45 Z2336 45),Z6935,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z181,Z3593,(R (R Z7651 u64 64) u128 128),Z181⟩,⟨Z1003,(R (R Z5026 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1886,Z5841,Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R Z7060 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3866,(R (R Z7848 u64 64) u128 128),(R u87 Z332 87)⟩,⟨(R u87 Z1177 87),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2055,Z6344,Z2055,Z2055⟩,⟨Z2762,(R (R Z7271 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z489,(R (R Z4684 u60 60) u124 124),Z489,Z489⟩,⟨(R u26 Z1309 26),(R (R Z5324 u60 60) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2212 43),(R Z6773 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3401,(R (R Z7530 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z811,Z4894,Z811,Z811⟩,⟨(R Z1676 u128 128),(R Z5752 u93 93),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6961,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3654,Z7689,(R u1 Z213 1)⟩,⟨Z1026,Z5056,Z1026,Z1026⟩,⟨Z1959,(R (R Z5870 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2616 113),(R Z7177 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,(R (R Z3962 u60 60) u124 124),Z360,Z360⟩,⟨(R u87 Z1195 87),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2077,Z6510,Z2077,Z2077⟩,⟨Z2782,(R Z7302 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z556 107),Z4743,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1367 27),(R (R Z5405 u60 60) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2234 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7390 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,Z7580,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R (R Z5776 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6984,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z262,Z3715,Z7744,Z262⟩,⟨(R Z1065 u23 23),(R Z5086 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1987,Z6094,Z1987,Z1987⟩,⟨(R Z2675 u124 124),Z7198,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z389,(R (R (R Z4179 u60 60) u78 78) u124 124),Z389,Z389⟩,⟨Z1221,(R Z5264 u93 93),Z1221,Z1221⟩,⟨Z2093,(R (R Z6672 u64 64) u128 128),Z2093,Z2093⟩,⟨(R u87 Z2823 87),(R Z7320 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z606,(R Z4773 u93 93),Z606,Z606⟩,⟨Z1456,(R (R Z5470 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7421,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3525,(R (R Z7626 u64 64) u128 128),Z159⟩,⟨(R u87 Z969 87),Z4958,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,(R (R Z5804 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7022,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3793,Z7819,(R Z294 u78 78)⟩,⟨(R u94 Z1123 94),(R (R Z5146 u78 78) u93 93),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2026,Z6296,Z2026,Z2026⟩,⟨(R u113 Z2720 113),Z7236,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4541 u60 60) u93 93) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,Z5290,Z1238,Z1238⟩,⟨Z2155,(R Z6732 u16 16),Z2155,Z2155⟩,⟨Z2856,(R Z7340 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z631 45),Z4809,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R Z5507 u60 60) u124 124),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u109 Z2320 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3248,Z7445,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,Z7490,(R u65 Z29 65)⟩,⟨Z755,Z4871,Z755,Z755⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5736 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2356 109),Z6944,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z186,Z3614,Z7673,Z186⟩,⟨Z1007,Z5034,Z1007,Z1007⟩,⟨Z1890,(R (R Z5850 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2556 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1183 87),(R Z5174 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2059,Z6364,Z2059,Z2059⟩,⟨Z2770,Z7288,Z2770,Z2770⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4700 u60 60) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1316 26),(R (R (R Z5370 u60 60) u93 93) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2218 43),(R Z6777 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2964 26),(R Z7375 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R (R Z7560 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z821,Z4900,Z821,Z821⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5757,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z6967,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R (R Z7696 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1030,(R Z5066 u78 78),Z1030,Z1030⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨(R Z2650 u60 60),(R Z7183 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z369,Z4046,Z369,Z369⟩,⟨(R u87 Z1199 87),Z5203,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2081,(R (R Z6530 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2786,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z587 u16 16),Z4750,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1383 27),Z5410,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2239 107),Z6819,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7589,(R u65 Z117 65)⟩,⟨(R u26 Z894 26),Z4929,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1778,Z5782,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6993,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z269,Z3739,(R (R Z7753 u64 64) u128 128),Z269⟩,⟨(R Z1093 u93 93),(R Z5095 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1991,Z6176,Z1991,Z1991⟩,⟨(R Z2679 u124 124),Z7205,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z394,(R (R Z4242 u60 60) u124 124),Z394,Z394⟩,⟨(R Z1225 u23 23),Z5270,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2097,(R (R Z6710 u64 64) u128 128),Z2097,Z2097⟩,⟨(R u87 Z2831 87),(R Z7325 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z610,Z4777,Z610,Z610⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5481,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2299 45),Z6891,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u94 Z3191 94),Z7426,(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨Z164,Z3563,(R (R Z7632 u64 64) u128 128),Z164⟩,⟨Z991,(R Z5002 u93 93),Z991,Z991⟩,⟨Z1858,(R (R Z5814 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z7032,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R (R Z7831 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R u94 Z1129 94),(R Z5151 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨Z2734,Z7242,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4578 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1243,Z5296,Z1243,Z1243⟩,⟨Z2178,Z6751,Z2178,Z2178⟩,⟨Z2872,(R Z7345 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),(R Z4849 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1573 27),(R Z5712 u93 93),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2324 109),(R Z6920 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u128 128),Z7450,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7464,(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4856 u60 60) u93 93) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1582,(R Z5720 u93 93),Z1582,Z1582⟩,⟨Z2329,(R Z6926 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z173,Z3572,Z7641,Z173⟩,⟨Z996,(R Z5010 u93 93),Z996,Z996⟩,⟨Z1876,(R (R Z5825 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2528 49),Z7040,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3817,Z7837,Z309⟩,⟨(R u94 Z1136 94),(R Z5158 u78 78),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2048,Z6320,Z2048,Z2048⟩,⟨Z2754,Z7250,Z2754,Z2754⟩⟩,⟨⟨Z466,(R (R Z4609 u60 60) u124 124),Z466,Z466⟩,⟨Z1253,(R (R Z5304 u60 60) u124 124),Z1253,Z1253⟩,⟨Z2202,(R Z6764 u16 16),Z2202,Z2202⟩,⟨(R Z2890 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z7507,Z35⟩,⟨Z773,Z4879,Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5744 u60 60) u93 93) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z6951,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z191,Z3620,Z7679,Z191⟩,⟨Z1018,(R (R Z5048 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R (R Z5860 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3880,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1188 87),(R Z5182 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,Z6456,Z2064,Z2064⟩,⟨Z2775,(R Z7294 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4725 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),(R (R Z5379 u60 60) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7380 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7570,(R u65 Z68 65)⟩,⟨(R Z826 u78 78),(R (R Z4910 u78 78) u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1744,(R (R Z5765 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2479,Z6974,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7721,(R u65 Z239 65)⟩,⟨Z1035,(R Z5078 u78 78),Z1035,Z1035⟩,⟨Z1973,(R Z6038 u16 16),Z1973,Z1973⟩,⟨Z2660,Z7188,Z2660,Z2660⟩⟩,⟨⟨Z380,(R (R Z4112 u60 60) u124 124),Z380,Z380⟩,⟨Z1214,(R (R Z5219 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2086,Z6564,Z2086,Z2086⟩,⟨(R Z2810 u23 23),(R Z7312 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z593,(R Z4759 u78 78),Z593,Z593⟩,⟨(R u27 Z1418 27),(R (R Z5416 u60 60) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2244 43),Z6843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z7608,(R u65 Z130 65)⟩,⟨(R Z930 u90 90),Z4936,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1784,Z5789,Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3760,(R (R Z7765 u64 64) u128 128),Z276⟩,⟨Z1101,(R (R Z5138 u78 78) u93 93),Z1101,Z1101⟩,⟨Z1996,(R Z6248 u16 16),Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z7225,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z400,(R Z4326 u93 93),Z400,Z400⟩,⟨(R u87 Z1230 87),Z5278,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6717,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,(R Z7332 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨(R Z1488 u30 30),Z5490,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2311 45),Z6905,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3205 u128 128),Z7434,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7475,(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4861,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1591 27),(R Z5728 u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2333 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3579,Z7647,Z178⟩,⟨Z1000,Z5016,Z1000,Z1000⟩,⟨Z1883,(R (R Z5835 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u113 Z2549 113),(R Z7055 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3831,Z7843,Z328⟩,⟨(R u94 Z1141 94),(R Z5165 u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2052,Z6334,Z2052,Z2052⟩,⟨Z2758,(R (R Z7256 u64 64) u128 128),Z2758,Z2758⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4638 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z5309,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨Z2206,(R Z6769 u16 16),Z2206,Z2206⟩,⟨(R u113 Z2924 113),(R Z7357 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3393,Z7526,(R u1 Z39 1)⟩,⟨Z808,Z4885,Z808,Z808⟩,⟨(R u94 Z1662 94),(R Z5749 u93 93),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6958 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R (R Z7684 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨Z1949,(R (R Z5866 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R Z7174 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3884,Z356,Z356⟩,⟨(R u87 Z1192 87),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2068,(R (R Z6492 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2779,(R Z7299 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z545 107),(R Z4733 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1362 27),(R (R Z5394 u60 60) u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2230 107),Z6794,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z7576,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R (R Z5771 u60 60) u124 124),Z1768,Z1768⟩,⟨(R Z2485 u128 128),Z6980,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z251,Z3710,(R (R Z7729 u64 64) u128 128),Z251⟩,⟨Z1040,(R Z5083 u78 78),Z1040,Z1040⟩,⟨Z1983,Z6073,Z1983,Z1983⟩,⟨Z2667,Z7192,Z2667,Z2667⟩⟩,⟨⟨Z384,(R (R Z4148 u78 78) u93 93),Z384,Z384⟩,⟨Z1218,(R Z5261 u93 93),Z1218,Z1218⟩,⟨Z2090,(R (R Z6650 u64 64) u128 128),Z2090,Z2090⟩,⟨(R u87 Z2820 87),(R Z7316 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z603,(R Z4764 u78 78),Z603,Z603⟩,⟨(R u26 Z1425 26),(R Z5460 u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2251 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3153 u93 93),Z7415,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z148,Z3519,(R (R Z7617 u64 64) u128 128),Z148⟩,⟨(R Z934 u90 90),(R (R Z4949 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1819 107),Z5797,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),Z7016,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3764,(R (R Z7814 u64 64) u128 128),Z286⟩,⟨Z1108,(R (R Z5143 u78 78) u93 93),Z1108,Z1108⟩,⟨Z2020,(R Z6272 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2714 113),Z7230,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z405,(R (R Z4358 u60 60) u124 124),Z405,Z405⟩,⟨(R u87 Z1235 87),Z5287,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6726,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7337 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z622 45),(R Z4802 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1560 94),Z5502,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2315 109),Z6910,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),Z7440,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7485 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z750,Z4867,Z750,Z750⟩,⟨(R u87 Z1618 87),(R Z5733 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),Z6936,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3595,(R (R Z7666 u64 64) u128 128),Z182⟩,⟨Z1004,Z5031,Z1004,Z1004⟩,⟨Z1887,Z5843,Z1887,Z1887⟩,⟨(R u113 Z2553 113),(R Z7062 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3868,(R (R Z7850 u64 64) u128 128),(R u87 Z334 87)⟩,⟨(R u87 Z1178 87),(R Z5170 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2056,(R (R Z6346 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2764,(R (R Z7277 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z500,(R (R Z4697 u60 60) u124 124),Z500,Z500⟩,⟨(R u26 Z1310 26),(R Z5363 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2213 43),(R Z6774 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z7371 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R (R Z7545 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z812,(R (R Z4895 u60 60) u124 124),Z812,Z812⟩,⟨Z1678,Z5754,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6963,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,Z7691,(R u65 Z221 65)⟩,⟨Z1027,(R Z5057 u78 78),Z1027,Z1027⟩,⟨Z1962,(R (R Z5872 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R Z7178 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,(R Z4006 u93 93),Z363,Z363⟩,⟨(R u87 Z1196 87),(R Z5192 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2078,Z6520,Z2078,Z2078⟩,⟨Z2783,(R Z7303 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨(R u27 Z1371 27),Z5407,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2235 107),Z6806,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,Z7584,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z5779,Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6988,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z263,Z3716,Z7746,Z263⟩,⟨Z1067,(R Z5087 u78 78),Z1067,Z1067⟩,⟨Z1988,(R (R Z6098 u64 64) u128 128),Z1988,Z1988⟩,⟨(R Z2676 u124 124),Z7200,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z390,(R (R (R Z4180 u60 60) u78 78) u124 124),Z390,Z390⟩,⟨(R Z1222 u23 23),(R (R (R Z5265 u60 60) u93 93) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2094,(R (R Z6688 u64 64) u128 128),Z2094,Z2094⟩,⟨Z2827,(R Z7321 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z607,Z4774,Z607,Z607⟩,⟨(R (R Z1460 u90 90) u91 91),Z5473,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u107 Z2273 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7422 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3545,Z7628,Z160⟩,⟨(R Z986 u91 91),Z4961,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1849,Z5807,Z1849,Z1849⟩,⟨(R u113 Z2520 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3794,(R (R Z7822 u64 64) u128 128),(R Z295 u78 78)⟩,⟨(R u94 Z1126 94),(R (R Z5147 u78 78) u93 93),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2032,Z6300,Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4542 u60 60) u93 93) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1239,Z5293,Z1239,Z1239⟩,⟨Z2175,(R (R Z6747 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2859,(R Z7341 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4810 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R Z5708 u93 93),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u109 Z2321 109),(R Z6917 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3250,Z7447,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,Z7491,(R u65 Z30 65)⟩,⟨Z758,Z4872,Z758,Z758⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5737 u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z187,Z3615,Z7674,Z187⟩,⟨Z1008,(R (R Z5039 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u45 Z1892 45),(R (R Z5851 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),Z7108,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨(R u87 Z1184 87),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,Z6384,Z2060,Z2060⟩,⟨Z2771,(R (R Z7289 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4710 u60 60) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1317 26),(R Z5372 u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2222 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2965 26),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R (R Z7563 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z822,(R (R Z4901 u60 60) u124 124),Z822,Z822⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5758 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z6969,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3679,Z7706,(R u65 Z231 65)⟩,⟨Z1031,(R Z5068 u78 78),Z1031,Z1031⟩,⟨Z1967,Z5984,Z1967,Z1967⟩,⟨Z2651,(R Z7184 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z372,Z4048,Z372,Z372⟩,⟨(R u87 Z1200 87),(R (R Z5205 u60 60) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2082,(R (R Z6532 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2787,(R Z7307 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),(R Z4751 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z5411,Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z6824,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z7592,(R u65 Z125 65)⟩,⟨Z906,Z4930,Z906,Z906⟩,⟨Z1779,(R (R Z5783 u60 60) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6995,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3741,(R (R Z7758 u64 64) u128 128),Z270⟩,⟨Z1095,(R Z5098 u78 78),Z1095,Z1095⟩,⟨Z1992,(R (R Z6230 u64 64) u128 128),Z1992,Z1992⟩,⟨(R Z2680 u124 124),Z7215,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z395,(R (R Z4243 u60 60) u124 124),Z395,Z395⟩,⟨(R Z1226 u23 23),Z5272,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2098,(R (R Z6712 u64 64) u128 128),Z2098,Z2098⟩,⟨(R u87 Z2833 87),(R Z7327 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z611,Z4779,Z611,Z611⟩,⟨(R (R Z1464 u91 91) u124 124),Z5484,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u94 Z3193 94),Z7429,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z165,Z3564,Z7633,Z165⟩,⟨Z992,(R Z5006 u93 93),Z992,Z992⟩,⟨Z1859,(R (R Z5815 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2524 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R (R Z7832 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R u94 Z1130 94),(R Z5152 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2043,Z6308,Z2043,Z2043⟩,⟨Z2746,Z7244,Z2746,Z2746⟩⟩,⟨⟨Z455,(R (R Z4580 u60 60) u124 124),Z455,Z455⟩,⟨Z1244,Z5299,Z1244,Z1244⟩,⟨Z2195,Z6758,Z2195,Z2195⟩,⟨Z2876,(R Z7347 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4851 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1575,(R Z5713 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R Z6921 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3262 u128 128),Z7451,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32666 ok32666)
