import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 14161510560) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 855787293226024980) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 3162479) (lf 110510650499205) (lf 110510650499205)) (node (lf 130854635782310) (lf 1134993975837704220) (lf 130854635782310) (lf 130854635782310)) (node (lf 62128917192783) (lf 1062965522482430002) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413930598604) (lf 1062977066146562152) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175854089) (lf 17047249022) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405158271937314856) (lf 9298113863140357341214) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 581655) (lf 1044938476770623496) (lf 581655) (lf 581655)) (node (lf 16980549813) (lf 1062942977795948586) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579283) (lf 837748699420655632) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 9371954901322555981888) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 936852085981970444) (lf 778271) (lf 778271)) (node (lf 2072817) (lf 9003074055346641010738) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 113262180548666) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344237589254090412032012) (lf 1004400584444756004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 936838893184614436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 11289668610479358230546) (lf 1144016568389681180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178595533) (lf 130856045215854) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 90163711967268) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 918841536971112478) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393259) (lf 7822347321140702724136) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272277) (lf 6567707499954620760076) (lf 15101272277) (lf 15101272277)) (node (lf 8389615723) (lf 1062952877561839658) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777367054) (lf 7527136352371890192400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125907840344261) (lf 9298167936022699835476) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 1062927584633159694) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1062963873886077008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 116561655005256) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 950357389050527782) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1098971778305130538) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 1008918473160097820) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 765699906710355976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510795824) (lf 936838887815708708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 105565801365684) (lf 8855392017465150701620) (lf 105565801365684) (lf 105565801365684)) (node (lf 2056413) (lf 1071944681640542220) (lf 2056413) (lf 2056413)) (node (lf 1711436586065756252) (lf 129749620293680) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 123156108132496) (lf 11274616860) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503794375) (lf 1062965519663857672) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1062937482922655764) (lf 1990819) (lf 1990819)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 7315267621) (lf 123159530176596) (lf 7315267621) (lf 7315267621)) (node (lf 131405666967695) (lf 1071972721200316458) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 12617777208) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956875) (lf 13087801408) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 1144052852273938460) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7674593206973476683784) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 9003074047650059616292) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 86871082516496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 8265042170506912530496) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 801717702841729036) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1099005860212703280) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 109961766567966) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 950349691261059092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 8707628896098669903892) (lf 15638241477) (lf 15638241477)) (lf 3490079)))) (node (node (node (node (lf 155655) (lf 3227961) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 105565196386356) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 127558315409512) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1062952876085444628) (lf 1908841) (lf 1908841))) (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477609) (lf 1008898681950502940) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418185) (lf 14966816824) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 747687701318516772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361882121) (lf 109964249595932) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 7084360464600666636328) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7674728314962298044424) (lf 1777863) (lf 1777863)) (node (lf 139104664461525) (lf 8560090984400371990570) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627467) (lf 1143993478645252112) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304800) (lf 8265060189303468556360) (lf 106115624304800) (lf 106115624304800)) (node (lf 1826975) (lf 1098981672567603212) (lf 1826975) (lf 1826975)) (node (lf 16980517057) (lf 129754989428792) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 138550948364346) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 122608164306980) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 765703206855852070) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 954868679756480540) (lf 12550840499) (lf 12550840499)) (node (lf 114912858284177) (lf 1099000917779185732) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946281) (lf 1071946878650023972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 1134996726899245086) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 8855446054063609479208) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 9002677717688710758412) (lf 1843417) (lf 1843417)) (node (lf 16980599027) (lf 8560172049193664806954) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014166282395) (lf 8265042144118633463824) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 9298240000213807661152) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 936852086116188174) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1071986466303623276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 139651399532616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 950367284655325222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 104464342564912) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 1597468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 1008919572671741980) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 936836692550746120) (lf 696403) (lf 696403)) (node (lf 16175194349) (lf 855787294299766820) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190509587) (lf 1135017070347386952) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551351550132) (lf 7600959380553625829434) (lf 138551351550132) (lf 138551351550132)) (node (lf 1826971) (lf 6567779557548658819084) (lf 1826971) (lf 1826971)) (node (lf 16980599021) (lf 114361826410544) (lf 16980599021) (lf 16980599021))) (node (node (lf 123158188531856) (lf 13422362652) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503777927) (lf 1004392886252634124) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 738671705970737172) (lf 7315726437) (lf 7315726437)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 1351139265060618252) (lf 131956428636256) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8191291231262545068174) (lf 14965735472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 104466222415934) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431687) (lf 14228414548) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098977826827436180) (lf 8264952079822667284510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 74770549178376) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 936839987327270950) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080563207) (lf 105562780467216) (lf 2080563207) (lf 2080563207)) (node (lf 17114325179) (lf 8265060184905422045248) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1098955282677366796) (lf 6241755165) (lf 6241755165)) (node (lf 14093884494345342271550) (lf 1062947375842525234) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1026913085091496068) (lf 123155906297886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 116008409235476) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 103364025516052) (lf 15906676901) (lf 15906676901)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 116560312827956) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 134155385176180) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 8781713109969049321492) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900812294115631236) (lf 3506545) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583834161) (lf 927840484519739420) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418129) (lf 116011631607876) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573198) (lf 8560036937906308562980) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10035389090457605750792) (lf 131954482479132) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 94905178124557991190806554) (lf 8855301938875533361192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827015) (lf 9002947931467330224136) (lf 1827015) (lf 1827015)) (node (lf 8523800679) (lf 882798990016839722) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873654468628) (lf 7527028265980833103888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 8855446071655795523656) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 765699907113009166) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16175079617) (lf 882809993186279486) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 113262583201856) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 1044957720103157796) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 801734202898137130) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 1144019866924613660) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178579145) (lf 846753704886501384) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 7010564478907416199204) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936836693155233928) (lf 864783498371137576) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150620029082) (lf 7600923348458071916596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 801728703997820940) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 103366038798384) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 950352988990685192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 738678309751390228) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 8781713142954398154832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 131955086458956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 950357389318963242) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 129753110380592) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 1008922871206674460) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 6567779555349635563528) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 1062952877159186468) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981059645083369476) (lf 1144026468625399884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823350956063) (lf 8855392020763685584954) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 9002749775282748817420) (lf 2056395) (lf 2056395)) (node (lf 16980549853) (lf 134153036005424) (lf 16980549853) (lf 16980549853))) (node (node (lf 417827) (lf 15033171996) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 122608164110348) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 7231862348601457147924) (lf 7852630117) (lf 7852630117)) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419495) (lf 139654083887216) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 122608700391472) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 129754989854828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 16107044899) (lf 10671480971) (lf 10671480971)) (node (lf 12819259543) (lf 7600923336363444011038) (lf 12819259543) (lf 12819259543)) (node (lf 9002984002601856041108) (lf 1044909887320358920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 1044926379994841126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302679) (lf 116557896908816) (lf 1302679) (lf 1302679)) (node (lf 1564831) (lf 8265069192104676802624) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 8560090967907697573900) (lf 16980386013) (lf 16980386013)) (node (lf 17114718399) (lf 1071960077353467954) (lf 17114718399) (lf 17114718399))) (node (node (lf 1324080283297005574) (lf 98967321215016) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107668971721) (lf 122606553661476) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 1098959680723877908) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 139650057355316) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 1004396186398179364) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 801730904363253796) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885804043) (lf 3309941) (lf 2885804043) (lf 2885804043)) (node (lf 62125695639569) (lf 1144013269854748700) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 127557510332520) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 846770199440212004) (lf 17114734831) (lf 17114734831))) (node (node (lf 114908697059469) (lf 837759151492251678) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399648939) (lf 9371846801737359360040) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 720657313635139596) (lf 1777753) (lf 1777753)) (node (lf 16376463576) (lf 855787294702420010) (lf 16376463576) (lf 16376463576))) (node (node (lf 1302559) (lf 7084360451406527102992) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9298167931624653324364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 6567779558648170446862) (lf 15101272225) (lf 15101272225)) (node (lf 3195139) (lf 1044942878306795588) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301325) (lf 1098994318561935396) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 936842191719497770) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946296333) (lf 3473791) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 1008916274136809500) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 7674485120582419595272) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722499121) (lf 8781451909986754379812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 954870335869190202) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187765) (lf 7822338320538517733428) (lf 106115557187765) (lf 106115557187765)) (node (lf 104576584825608356753915930) (lf 882793497290637324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372081034555501134010) (lf 1098976173398310960) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 106113677910161) (lf 8855446040869469945872) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630279) (lf 116011094310920) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 87970862792724) (lf 1990891) (lf 1990891)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 2885984269) (lf 123159127523406) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644900102929465358) (lf 950367284923760682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 103366039699506) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593089371192508422) (lf 12483584058) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573461) (lf 1135030259721961500) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 8707601867903835865096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 8560172045895129923620) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966046916740) (lf 1135030264486920288) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691405471) (lf 9371954898024021098554) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 765688906225369100) (lf 6510321749) (lf 6510321749)) (node (lf 16980353213) (lf 1062963868517138480) (lf 16980353213) (lf 16980353213))) (node (node (lf 1466531) (lf 92369580261406) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 950352989393338382) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 765693304271880212) (lf 7852564517) (lf 7852564517)) (lf 3522845))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583335) (lf 918821190502694940) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 127558314950704) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167116) (lf 1098982773421408318) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (node (lf 11946737814) (lf 9371864810638310735902) (lf 11946737814) (lf 11946737814)) (node (lf 974937) (lf 936823494652919816) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 1071960076548161574) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946378259) (lf 139647641436176) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 1062926485121597452) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089201) (lf 8707746006181656166450) (lf 2089201) (lf 2089201))) (node (node (lf 1384615) (lf 112161460944936) (lf 1384615) (lf 1384615)) (node (lf 8560226109437932765320) (lf 14966587440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 9002812830075578630164) (lf 7449927719) (lf 7449927719)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 155653) (lf 155653)) (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (node (lf 5302231115) (lf 14966816928) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 882808890990297108) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 3211631) (lf 110512261111941) (lf 110512261111941)) (node (lf 130853293572238) (lf 864783491727163420) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412305) (lf 1062972119552196658) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399366860) (lf 1071984265401319528) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 44531361898505) (lf 92369915805724) (lf 44531361898505) (lf 44531361898505)) (node (lf 171527639564328) (lf 9371900839435329765406) (lf 171527639564328) (lf 171527639564328)) (node (lf 974871) (lf 1062952875280138248) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 1098971775351783466) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 864770297587531792) (lf 10671579275) (lf 10671579275)) (node (lf 12953575613) (lf 9298239982621621616704) (lf 12953575613) (lf 12953575613)) (node (lf 1843423) (lf 1044938477039058956) (lf 1843423) (lf 1843423)) (node (lf 2072801) (lf 104466221613112) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 116560715481146) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 116009483042852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1044925284241702948) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357093109794) (lf 900825483422728220) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 114912858316945) (lf 130856850522222) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 103365099257892) (lf 17114718415) (lf 17114718415))) (node (node (lf 114908697043081) (lf 954870333990141982) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 8855364989270316662824) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 666609714423037964) (lf 14564368585) (lf 14564368585)) (node (lf 8389615675) (lf 1071960076816597034) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572064459407374) (lf 8265006115321614434320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 112713432342661) (lf 9371954912317672259668) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 8560090969007209201678) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1071971073140834384) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 123158724870216) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629901) (lf 116009617260582) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742795) (lf 97867272699952) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787531) (lf 1008895936393117712) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 1135019264605519900) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609906966672) (lf 87970057420808) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488242360368) (lf 1044925280483213348) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730676) (lf 9298167918430513791028) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1810587) (lf 1098966279404814348) (lf 1810587) (lf 1810587)) (node (lf 1711436586065690716) (lf 134148203675696) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 123158188531870) (lf 12080021532) (lf 123158188531870) (lf 123158188531870)) (node (lf 13490512007) (lf 950340894631034892) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 1071944682177413140) (lf 1597603) (lf 1597603)) (lf 3408145))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 7315267597) (lf 131955623329876) (lf 7315267597) (lf 7315267597)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 127554087092280) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431691) (lf 13423370312) (lf 113809185431691) (lf 113809185431691)) (node (lf 846776247694688404) (lf 7084306415907579953182) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206597) (lf 8560036922513145774088) (lf 134705007206597) (lf 134705007206597)) (node (lf 1126034063570387122) (lf 846770199574429734) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 116560313360516) (lf 92368640737296) (lf 116560313360516) (lf 116560313360516)) (node (lf 140200686117023) (lf 8855337980866691924032) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 76969572433932) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 1071986461069115440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229469349) (lf 112160789856286) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 1004392886789505044) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 9002776801278559600660) (lf 15638241445) (lf 15638241445)) (lf 3522847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 129756533358700) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 1098981673104474132) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7379454313395251101828) (lf 3408241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670225) (lf 1080956277062172700) (lf 3288670225) (lf 3288670225)) (node (lf 44535388905489) (lf 127557509644344) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 6567788577942053109796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398541) (lf 116559171977244) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 9371783751342576058408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777815) (lf 8560226073697495678984) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 8707664936990316838954) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 837756402512576650) (lf 7084261372214724771856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 565315) (lf 8855355999663247949896) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 9003074034455920082956) (lf 1843297) (lf 1843297)) (node (lf 1974497) (lf 130854501072952) (lf 1974497) (lf 1974497)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 139650460008506) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 950367284521107492) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 91270202916902) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 1008911876090232860) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 1099008065611399276) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 1098968476816900132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7674566190327676371080) (lf 1135014319085289502) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001260109995) (lf 9298167911833444024360) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 738678309214519308) (lf 1777865) (lf 1777865)) (node (lf 16980599019) (lf 9003056036550084984874) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 8855337954478412857360) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 9372081019704308629600) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1062952875682791438) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1099008064067895404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 12550758539) (lf 113263388508236) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1062965521677123622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 107762877497392) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159850864778) (lf 10603487262) (lf 112159850864778) (lf 112159850864778)) (node (lf 64325255864341) (lf 1080977167783411740) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 1062937482117349384) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 882808892064038948) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004465157) (lf 927853686511222860) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 8855337977568157040698) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 738667308461096972) (lf 1728715) (lf 1728715)) (node (lf 16980598973) (lf 127555966140464) (lf 16980598973) (lf 16980598973))) (node (node (lf 303139) (lf 13690830876) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 950352989259120652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 6567779561946705330196) (lf 7852597349) (lf 7852597349)) (lf 3293461))) (node (node (node (lf 40133315338247) (lf 3260771) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351139265060569100) (lf 138553498501216) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 8781650092566125297806) (lf 14161510448) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 107764757299268) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671497359) (lf 14228676692) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 9371756724247253647390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 103363220209672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300565) (lf 1044926379994775590) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 8855355995265201438784) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 801717703244398604) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 1098976173398360114) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526037914533249156) (lf 131951999451166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 116011094409236) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 882786895388868628) (lf 16443547845) (lf 16443547845)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 123157382692916) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 950350791846445092) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 9003074038853966594068) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 1008905279020367900) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192777) (lf 122608701374532) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541540430) (lf 765702099828031524) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10035389090457605734408) (lf 138549404860444) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105016045559987) (lf 7527172394363048755240) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826967) (lf 720654015100207116) (lf 1826967) (lf 1826967)) (node (lf 2007273) (lf 1044928579018096682) (lf 2007273) (lf 2007273))) (node (node (lf 1279072873654468620) (lf 8264898028930557345808) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 8265069198701746569292) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 87970460073998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1144052859925168320) (lf 1062953978281427006) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 116561118134336) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 1062965521542905892) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 93469226237994) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550824083) (lf 918844280247222300) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 7674476113383164837896) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 7231925407792333471780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936836693155217544) (lf 1135014319756378152) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150619963546) (lf 8265006135112823734324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 87970325921804) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 882803388063301680) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104910) (lf 9298077826646756917264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 122604673695752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 765699907515662356) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8781713156148537688168) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 3288686629) (lf 138552156323916) (lf 3288686629) (lf 3288686629)) (node (lf 61028331806735) (lf 116009885696042) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 130852622024752) (lf 16040943787) (lf 16040943787))) (node (node (lf 43431850270727) (lf 13087604776) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702859460787) (lf 1135023662652096540) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 846766899026231304) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1071960076413943844) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83418980840616371454885892) (lf 1008922877850550356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823216705567) (lf 9371900854828492554298) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 846767998806310924) (lf 1663131) (lf 1663131)) (node (lf 16980549821) (lf 936856480001851440) (lf 16980549821) (lf 16980549821))) (node (node (lf 1351843) (lf 16107044892) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 1098994316951322636) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 8707601874500905631764) (lf 7315693637) (lf 7315693637)) (lf 3440925))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819193999) (lf 139654889193596) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 116012436029488) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 130854501482606) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 16107462768) (lf 10671480967) (lf 10671480967)) (node (lf 12819161239) (lf 7822284265248361283614) (lf 12819161239) (lf 12819161239)) (node (lf 9003002017000365523092) (lf 7674647250169005228040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676543674628493180980) (lf 882808892198256678) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237127) (lf 123154966773776) (lf 1237127) (lf 1237127)) (node (lf 2089151) (lf 8855365002464456196160) (lf 2089151) (lf 2089151)) (node (lf 14832804045) (lf 8707664920497642422284) (lf 14832804045) (lf 14832804045)) (node (lf 1148555359906676926) (lf 1098981675117740082) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1324114368224616482) (lf 102265856147496) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035209) (lf 122606687879206) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 801722101290909716) (lf 1892455) (lf 1892455)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 105565599039546) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 116009482977316) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 90170691354660) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 954865381221548060) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 127558315638888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 8707628904894762926116) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992841) (lf 878304192522305566) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399648923) (lf 7822338313941447966760) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288981) (lf 6051198665889813790732) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 882808892466692138) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 8264952072126085890064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 8855446074954330406990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 846766899428884494) (lf 15101206689) (lf 15101206689)) (node (lf 3219847) (lf 1062957276816310340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 139650862661696) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 1099000915631702052) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638012073) (lf 1044928582776586282) (lf 15638012073) (lf 15638012073))) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 1135017065582231580) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178546321) (lf 666607514862911496) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129454063665) (lf 9002812838871671652388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 9298077846437966217268) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827037) (lf 936836692819181580) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 12616925232) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954577) (lf 9298167898639304491024) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302198343) (lf 950373879711924232) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 103364831641620) (lf 1925315) (lf 1925315)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 7315218469) (lf 131955220676686) (lf 7315218469) (lf 7315218469)) (node (lf 100949364644900102929432590) (lf 950373881993625642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 855781796473192498) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052682) (lf 12482797626) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 103915996881045) (lf 1144037459110920220) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 747672308155727880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 9002893903664964468772) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558232961156) (lf 1135039060579942512) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117051) (lf 7527172407557188288576) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 846770197829599244) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527037) (lf 1071971067906097200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 116011094360078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 846770198366470164) (lf 6778560549) (lf 6778560549)) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040386703) (lf 927828389891653660) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 130856849883184) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 936856485370658884) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 17046683683) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752044182) (lf 8265069173412979130398) (lf 12752044182) (lf 12752044182)) (node (lf 729111) (lf 1044909887320424456) (lf 729111) (lf 729111)) (node (lf 16443662517) (lf 801734195516145706) (lf 16443662517) (lf 16443662517))) (node (node (lf 3959660571) (lf 711647907975233552) (lf 3959660571) (lf 3959660571)) (node (lf 35738356228145) (lf 8855392024062220468288) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 1098955282677432332) (lf 794719) (lf 794719)) (node (lf 2089185) (lf 8560226096787239862322) (lf 2089185) (lf 2089185))) (node (node (lf 11342766215) (lf 113260972589096) (lf 11342766215) (lf 11342766215)) (node (lf 8560262138234951729288) (lf 116010423418930) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 103364025581588) (lf 16040927463) (lf 16040927463)) (lf 3244337))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 286725) (lf 286725)) (node (lf 1892519) (lf 139649252048936) (lf 1892519) (lf 1892519)) (node (lf 99740291179273090748661770) (lf 116011228725310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 936852086518841364) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782286) (lf 900812289282998300) (lf 130854635782286) (lf 130854635782286)) (node (lf 62127843434513) (lf 1098994319501459506) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1071986464424575084) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 98966985670684) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405158271937314856) (lf 9298167906335885885470) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1777875) (lf 1071960074534895624) (lf 1777875) (lf 1777875)) (node (lf 16443547829) (lf 846774597889441834) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550660251) (lf 1008885487810871312) (lf 12550660251) (lf 12550660251)) (node (lf 12953575585) (lf 9372081002112122585152) (lf 12953575585) (lf 12953575585)) (node (lf 1827023) (lf 1062952875548573708) (lf 1827023) (lf 1827023)) (node (lf 2072769) (lf 107764756545592) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 123157785346106) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 122606552809508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 1062939682751217700) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 918839882200645660) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085573321) (lf 134154580099188) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 1044925280483147812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114909770817677) (lf 1008895937332641822) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911211163) (lf 8265096200508301541416) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 846758103201513484) (lf 1777877) (lf 1777877)) (node (lf 8523833403) (lf 1098981674580869162) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 8855301925681393827856) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 8707664921597154050062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1062977068025610344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 10000375941) (lf 10000375941)) (node (lf 127554691563656) (lf 131954818023496) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854109071898132676) (lf 122606687027238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 10737877040) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 1144026463994478620) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855446076609906933904) (lf 87970057486344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 1062939679261130788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 138551351550138) (lf 8265006138411358617658) (lf 138551351550138) (lf 138551351550138)) (node (lf 1827019) (lf 6272631652368769122316) (lf 1827019) (lf 1827019)) (node (lf 1711436585663037532) (lf 104466221613104) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1008911880453079184) (lf 12482723868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 122606285062156) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1098966279941685268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 7315169293) (lf 138552693194836) (lf 7315169293) (lf 7315169293)) (node (lf 131405532684431) (lf 1099000916034355242) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 129753110380600) (lf 8389533805) (lf 8389533805))) (node (node (lf 87420906365063) (lf 13691805772) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574692) (lf 7084360459103108497438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510330671253) (lf 846770197561163784) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 91263223595046) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 9298059838636526469184) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 103363488645132) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 1099008059235991600) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810740302977712260) (lf 113260301500446) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035271) (lf 950350790772703252) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 801722100888240148) (lf 16443613413) (lf 16443613413)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 112162266251316) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 129757338665068) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 8707745989688981749780) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 864790088797028380) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 127558314950712) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573222) (lf 747687701855387684) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44533509398537) (lf 116561319460892) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 7379562412976084877352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728711) (lf 8707800026287440527368) (lf 1728711) (lf 1728711)) (node (lf 139104664330421) (lf 9002812842170206535722) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279038238836817932) (lf 9371657637358869921808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 8265069196502723313736) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 720657313769357326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1974465) (lf 134153036005432) (lf 1974465) (lf 1974465)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 109964048269376) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871749) (lf 950373881590972452) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 103365234393126) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1080969471201902620) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595473) (lf 1099008066416705644) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 801730897383931940) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936828446616682632) (lf 1144003926154002462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010609527555859234970) (lf 9371783757939645825076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 765699906978791436) (lf 761931) (lf 761931)) (node (lf 16980598971) (lf 9003074050948594499626) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 7600977371862391160848) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840311429) (lf 122606285029384) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 8707800029585975410702) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 8707908152260916215888) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 116561923440716) (lf 15772115115) (lf 15772115115)) (node (lf 8707854107422429315212) (lf 1098994318696153126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 114359947362352) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 10940039198) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987297813) (lf 1135020364117164060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 936852087592583204) (lf 16175194345) (lf 16175194345))) (node (node (lf 46731190509573) (lf 1080976073842098252) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244511) (lf 8855364999165921312826) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 846766899294666764) (lf 2056403) (lf 2056403)) (node (lf 139105067180221) (lf 129754989428784) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 319523) (lf 13825064988) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 116007872430092) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 738671706507608084) (lf 7047258181) (lf 7047258181)) (lf 3326229))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819194023) (lf 139653010145376) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 14966816816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 114361827065936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319459988) (lf 9371783745845017919518) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8117540287063797563540) (lf 882780298319101960) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1062940778772693030) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 112159850332176) (lf 1237139) (lf 1237139)) (node (lf 17114325179) (lf 9298077853035035983936) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 846774595876175884) (lf 15101305045) (lf 15101305045)) (node (lf 17114816751) (lf 855787295239290930) (lf 17114816751) (lf 17114816751))) (node (node (lf 1026919682161262724) (lf 138549069316126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 1062965520469164052) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1044916484390125588) (lf 16443547813) (lf 16443547813)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 131953475846196) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 1004393987374891044) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807456308923179341512744) (lf 765702107344224292) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 35737416572945) (lf 1080962874132037660) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 116012436914256) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 6567806592340562624548) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 138551552344092) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559979) (lf 8265042157312772997160) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 846754804666581004) (lf 1630359) (lf 1630359)) (node (lf 2007257) (lf 1062942977796014122) (lf 2007257) (lf 2007257))) (node (node (lf 10478164980977407000588) (lf 8855193839290336739344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 103364831592462) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 1098982775300456510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 123158187999296) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1062972118612672548) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 103365502828586) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167489035) (lf 3383707) (lf 5167489035) (lf 5167489035)) (node (lf 16308986035) (lf 927851479636181020) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556881) (lf 720654014831771656) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 7674647265562168016932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 1008905283517022260) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 7600959377255090946100) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 103364831576076) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 1044932977064558640) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627843072142) (lf 8265069165716397735952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 116007603994632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 87970862727188) (lf 1892547) (lf 1892547)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 3288686605) (lf 139651667968076) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465414) (lf 116011094589482) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 134151156957232) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 13087703092) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 1144030862041055260) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 7674584199774221926408) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175177937) (lf 1098981674178215972) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 1080987066810892384) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575611) (lf 8855446063959214129210) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 765688905688498188) (lf 2056347) (lf 2056347)) (node (lf 16980484317) (lf 1044942872669356080) (lf 16980484317) (lf 16980484317))) (node (node (lf 1368227) (lf 16912449564) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 122606285078542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 9002749779680795328532) (lf 7315693605) (lf 7315693605)) (lf 3473693))) (node (node (node (lf 9740205152083120300038) (lf 3228009) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040583339) (lf 756691601501437980) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 122609505796144) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 134153036365940) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892837519) (lf 16107044931) (lf 13892837519) (lf 13892837519)) (node (lf 12752142502) (lf 8265006123018195828766) (lf 12752142502) (lf 12752142502)) (node (lf 729171) (lf 8707664918298619166728) (lf 729171) (lf 729171)) (node (lf 13724936101521842143284) (lf 936852087726800934) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9298086860234290741312) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9002812825677532119052) (lf 16980353237) (lf 16980353237)) (node (lf 2089213) (lf 7674728338052042227762) (lf 2089213) (lf 2089213))) (node (node (lf 10847144904496058220550) (lf 105564391079976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 116009886548010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 846774596413046804) (lf 7449944167) (lf 7449944167)) (lf 3244331)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 109963645616186) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 122606552743972) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 103365100175396) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333628944) (lf 1008908577555300380) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 114912858317001) (lf 129756533588076) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 9002776810074652622884) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 878307491057238046) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393267) (lf 8265060171711282511912) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 6272559594774731063308) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 936852087995236394) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 7084387473004291375120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 9298167932724164952142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 846770197963816974) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3252619) (lf 1071964476071067716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 112163608428616) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960629957) (lf 950352991003951142) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1062942981286101034) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167521805) (lf 3539327) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579221) (lf 927853678659469340) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353681) (lf 7674512142180183867400) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 103365099323428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 1135014320964337722) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 8265069185507607035956) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810643) (lf 1044923083876270092) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 114354578456624) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454623) (lf 9371954874934276915216) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912811079) (lf 1004417075240370184) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 855771900063236116) (lf 1925283) (lf 1925283)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 7315218445) (lf 138552290541646) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644899552838074382) (lf 1044951123436044330) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 1062947379332612146) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593097067841052678) (lf 13087752250) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 134702859460773) (lf 1135039055815114780) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 747672308692598792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313360530) (lf 1144052856904466556) (lf 116560313360530) (lf 116560313360530)) (node (lf 1581247) (lf 7600959383852160712768) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 8707628891700623392780) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 1062977062656868400) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3557105701) (lf 102265185058846) (lf 3557105701) (lf 3557105701)) (node (lf 99135754527523827993837576) (lf 116009215361044) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 7231889370199221420052) (lf 15906709733) (lf 15906709733)) (lf 3408159))) (node (node (node (lf 110512261111943) (lf 3178861) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583311) (lf 954849988058529820) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 134154579509296) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 1062963872007028816) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 26939175854093) (lf 17046986878) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465551376534) (lf 8265096195010743402526) (lf 104465551376534) (lf 104465551376534)) (node (lf 778263) (lf 882808890184990728) (lf 778263) (lf 778263)) (node (lf 139104664576181) (lf 93462246850602) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080595987) (lf 756683904920027152) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 8855446067257749012544) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 855787292689154060) (lf 778319) (lf 778319)) (node (lf 2089153) (lf 8707908135768241799218) (lf 2089153) (lf 2089153))) (node (node (lf 15503532199) (lf 116559507521576) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769480) (lf 122607493185586) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 1062930883168108564) (lf 15638257863) (lf 15638257863)) (lf 3309873))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 90119) (lf 90119)) (node (lf 15503515783) (lf 102266661453876) (lf 15503515783) (lf 15503515783)) (node (lf 13893214411) (lf 122608298491966) (lf 13893214411) (lf 13893214411)) (node (lf 1071984270166769830) (lf 1044938477575929876) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130854635749518) (lf 954855485616750620) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750395977) (lf 1099000916571226162) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1099008062188847212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175837705) (lf 107214866432028) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 9372080983420424912926) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 7674701293364533772296) (lf 1827033) (lf 1827033)) (node (lf 16443416757) (lf 7231925411090868355114) (lf 16443416757) (lf 16443416757))) (node (node (lf 12550627475) (lf 1134986279256293392) (lf 12550627475) (lf 12550627475)) (node (lf 12953559201) (lf 7600977402648716738632) (lf 12953559201) (lf 12953559201)) (node (lf 2089183) (lf 1071960074803331084) (lf 2089183) (lf 2089183)) (node (lf 16980517089) (lf 127555966140472) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 131953878499386) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 116011094540324) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 1098968479770247204) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 927847081589604380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178595529) (lf 1062965523690389572) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 1062939679261065252) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817673) (lf 1080971123556745246) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001528610987) (lf 8855392010868080934952) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 8707529812508821061644) (lf 15101272265) (lf 15101272265)) (node (lf 17114833147) (lf 7674728333653995716650) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 7527172381168909221904) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 9372081013107238862932) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 882808890587643918) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1071984267280367720) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 116011094556710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 12617777200) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 1335324) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638464533) (lf 954876376337989660) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 103364831543304) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 1098968476816965668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004465171) (lf 927851487487967304) (lf 29139004465171) (lf 29139004465171)) (node (lf 138551150198964) (lf 9371810782835944980538) (lf 138551150198964) (lf 138551150198964)) (node (lf 2056415) (lf 738667307924226060) (lf 2056415) (lf 2056415)) (node (lf 16980599029) (lf 107764756545584) (lf 16980599029) (lf 16980599029))) (node (node (lf 1008911880453079184) (lf 12885426204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 950349690724188172) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 6272631656766815633428) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351139265060618276) (lf 139652204838996) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 8781650092566125297862) (lf 14160429104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 134151156957240) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956871) (lf 13826023502) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319574676) (lf 7527082316872943042590) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206549) (lf 7674611221371986198536) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415253) (lf 103365233475622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080563219) (lf 102264245534736) (lf 2080563219) (lf 2080563219)) (node (lf 12819325087) (lf 7600977398250670227520) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1062926485121531916) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 103366038847538) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026919682362613922) (lf 116558836432926) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128106595147913) (lf 950352989795991572) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 81367618945044) (lf 15906676933) (lf 15906676933)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 113261777895476) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 134154579869812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 8707908119275567382548) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631238) (lf 3482023) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362477585) (lf 918833285130780700) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 129756532932664) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995278) (lf 846768000416923684) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035389090457605750796) (lf 123158389325852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104749883086422042) (lf 8265006128515753967656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728663) (lf 8781587002582412951560) (lf 1728663) (lf 1728663)) (node (lf 9298262528114529304756) (lf 103365501976618) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 7084306408210998558736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 8855365006862502707272) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 8707529813608332689422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1843393) (lf 1099008059235991608) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 112163071557696) (lf 57728186064937) (lf 57728186064937)) (node (lf 112713566560397) (lf 1044951123033391140) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 93469226172458) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1135012667535654940) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556937) (lf 720652915320127496) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 846774597486788644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936836693155233932) (lf 1144021518340046878) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029098) (lf 7379562419573154644020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 87970325856268) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 97860293378096) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191075032088930599054) (lf 8265060158517142978576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 1004392885984198664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 8781587005880947834894) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 8781695128555888640080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 123158993305676) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 116009885630506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 127554087092272) (lf 16846282987) (lf 16846282987))) (node (node (lf 112159850864772) (lf 10603749406) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995749) (lf 1144027563506122780) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990867) (lf 738665108900970504) (lf 1990867) (lf 1990867)) (node (lf 16175194321) (lf 1044938478649671716) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801187861) (lf 1135019269370642508) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 8265096210403906191418) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 8707601870102859120652) (lf 1728667) (lf 1728667)) (node (lf 16980549869) (lf 130854501072944) (lf 16980549869) (lf 16980549869))) (node (node (lf 352291) (lf 14227767324) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 116011094343692) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 846766899831537684) (lf 7047258149) (lf 7047258149)) (lf 3375389))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11476983951) (lf 138554572243056) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 116011630624816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 127555966599272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (node (lf 12819259559) (lf 7527136360068471586846) (lf 12819259559) (lf 12819259559)) (node (lf 9003002018649834406036) (lf 936823494652854280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781798452) (lf 103365233541158) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546503) (lf 113259361976336) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866527) (lf 9371864829330008408128) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 7231925394598193938444) (lf 15101305037) (lf 15101305037)) (node (lf 17114816703) (lf 1062952878098710578) (lf 17114816703) (lf 17114816703))) (node (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 116009483894820) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 1062930883168043028) (lf 15369543845) (lf 15369543845)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 138550545711156) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 950352990869733412) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 90170691289124) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 1135006070465789980) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 122609506680912) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 765702100364902436) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417992845) (lf 139651063988252) (lf 88520417992845) (lf 88520417992845)) (node (lf 105016045559963) (lf 8855337967672552390696) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917878626533526) (lf 8707502790911056789516) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1908953) (lf 1098971775351849002) (lf 1908953) (lf 1908953))) (node (node (lf 1279072873654419468) (lf 9297915697060171284496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 936836692953399310) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 936856487249707076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960662733) (lf 1071972720797663268) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145129) (lf 882798996190953514) (lf 16175145129) (lf 16175145129))) (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 954873077803057180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132505178579089) (lf 846754804398145544) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 8707664933691781955620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 918841538850160698) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 8265042163909842763828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 855771899526365196) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 1062947375842476080) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 8855364976076177129488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 122604673761288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 801728704534691860) (lf 1892515) (lf 1892515)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 7315267627) (lf 116562057658446) (lf 7315267627) (lf 7315267627)) (node (lf 100948774286038799349235726) (lf 122608164356138) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 97867272749106) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961376916589078724614) (lf 12482723875) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 1080987063388209180) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 8560027915313891016712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 7674728330355460833316) (lf 16175145169) (lf 16175145169))) (node (node (lf 117110136283269) (lf 1135030262339436640) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575611) (lf 9298167921729048674362) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956932425629850) (lf 6567806579146423091212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980484285) (lf 1044949469739221040) (lf 16980484285) (lf 16980484285))) (node (node (lf 1400995) (lf 17046683676) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 950349690858405902) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 765693303735009300) (lf 7852564549) (lf 7852564549)) (lf 3490077))) (node (node (node (lf 9740205152083120300036) (lf 3260777) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040419471) (lf 810734797835190300) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 127557509644336) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 882809991307231294) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600770206283894702214) (lf 16107724912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12752142486) (lf 9298023791147809767454) (lf 12752142486) (lf 12752142486)) (node (lf 729159) (lf 103363220275208) (lf 729159) (lf 729159)) (node (lf 16980549875) (lf 1062952877293404198) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080612379) (lf 138548129792016) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 9371873836529263165504) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 103363488710668) (lf 16980353229) (lf 16980353229)) (node (lf 17114833089) (lf 8560172053591711318066) (lf 17114833089) (lf 17114833089))) (node (node (lf 10847144904496058220550) (lf 109962437656616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 122606956314666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 8707664924895688933396) (lf 7047274535) (lf 7047274535)) (lf 3457325)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 112162668904506) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 950357388916310052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 855774099891798052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1135009369000722460) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 129757338894444) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 801730896981262372) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817679) (lf 900827138461597726) (lf 114909770817679) (lf 114909770817679)) (node (lf 103916399583387) (lf 8855355982071061905448) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 666609713886167052) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 1044938479052324906) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960982613777399822) (lf 8264979093723850162192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 8855446078252865290324) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 103363622862862) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1044949475376562256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580068) (lf 113263120072776) (lf 127554691580068) (lf 127554691580068)) (node (lf 121509793800333) (lf 122606686961702) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1071950180540858410) (lf 1925227) (lf 1925227))) (node (node (lf 5167620109) (lf 10939924496) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864371) (lf 954875276826345500) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609906966728) (lf 8707529810309797806088) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 882795691481956388) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472885) (lf 8265096207105371308084) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810635) (lf 1062937482385784844) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756268) (lf 127550328602672) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105563922088080) (lf 10603446300) (lf 105563922088080) (lf 105563922088080)) (node (lf 13893181639) (lf 1044951121154342920) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 936836693356052500) (lf 1990851) (lf 1990851)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 3288637453) (lf 139651802185806) (lf 3288637453) (lf 3288637453)) (node (lf 131405666967755) (lf 1062965521945559082) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 1098976176351641650) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460757) (lf 1144046255204073500) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 846767998537875464) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 9663905808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 7822320312737077985344) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9002776796880513089548) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1071984262045827120) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 105563719991326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877768) (lf 122606285127700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 8560054943508725055508) (lf 16443580645) (lf 16443580645)) (lf 3473695))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 92918464454789) (lf 92918464454789)) (node (lf 104465014505614) (lf 1008893184392282140) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523123217) (lf 116011094655026) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399416012) (lf 1071971071261786192) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361898509) (lf 17046683715) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953542185) (lf 8855392005370522796062) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 936852085713534984) (lf 974919) (lf 974919)) (node (lf 16980549845) (lf 103365501911082) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959676955) (lf 810727101253779472) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 9298167925027583557696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 882808890453426188) (lf 1040479) (lf 1040479)) (node (lf 17114734785) (lf 8781713126461723738162) (lf 17114734785) (lf 17114734785))) (node (node (lf 11342766215) (lf 123156577386536) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443753096) (lf 14966587448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 1098959680723943444) (lf 15638257831) (lf 15638257831)) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p33337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a42ab40cb8196003c06750198eae0d12402c7ed1142201418142d983b204ec16c8ff2a02315b4277500f8a56401e31d8718a007155c7da842f019920ae42a882a9fd703347e1c4310886155a7dbc3c107f9343e3ad83489a1704ec684c04502b133e61e1802699730e2c26b839a9137148c28b489599de088467c4651809a19423d2c7a5113521d63fd889d10e921fe323867a90fb06240c380268f6b0d5c19647978f2e1fb23ccc8a30f691e5e3cb880506011e563ca800a83e707342fc81f28d0707e4121466b830e0cc2232c79900150a862f4867a800733e467780030bd2343467f825719ce16a40e982631966027c12883151a0e403c67983070bda3444814820b08ca0a841bd90028007000c67f42a183a21b6c1514005808e1104066400399de074c8188cbd0542000c0028029006600e40f68cb31a121a0c68682570cd6339a341c4410d0519ae16e8d11059e33cc36d90290416119467781d317762ef404f80c7019a03e42088441087e10bc3358d0c854340c465e8cef03a60a84686826304ae32cc6738047013e07b406380cd01f210441678cf3026a0b7468886db03a2343404f90290416119467781d317762ef443f84d71a1210fc217866b9f8618fc32a86530aae3edc18f902f0db607442e88379068a1cec335901910f921fe20886db1a1a174404f90290416119467781d317762ef480d879b1a1210fc2178fc30c7e195432985571f6e0c7c65c829d06f20d1439d86f30cd6225444e887e997304d436d81d120590a868188cbd08ca074c1508cb3008e07b416e82cf1a2233cc34184110882342480d879a8d0740c465e804703a607b416e8d1119722eec5de80cd0d061d743a68fb48d070b7468882cf19e61b6c814820b08ca33bc34186810c8e343c3688d0b0486172c3788feb1ff7224c451887299c3401c14e4cb989a6135c68483b7871e11041db479b8716175c26b839c854340c465e90290416119467781d304aa339c326902b1a220b743ad81ed202219ec7fd82510d4e33cc18381d1026a0a8407e8cb904ee09bc6878ce10bf21e6a150d031197a04d40e882dd2052082c2328cef06920de414e82a10ff140c60e9804b05b607b2815c6e519de095467381d30c9a0cbc2328bbb177a051481581ed059e33cc36d90231a1240dc21e842d20663f0c0528cb901fa04d48185037871e0edc3408fff0aea40d629184eea06710f42168556a0630744326902904161194677874d064219ec1a286a706f240be14e902da0321fe2811c1350db60e2c2eb84d720360e7420880bf0d021cec811502b99de0954673846503a6003c0278ffb04a2342467983070716175c26b81d10db604d415387ff0f2e1f1c4118153017e0e72814c46519de074c7f88d09071640ac0f481e7001e00a4023804b196632f412a826319ce343467f8ffb0c9a094416e8cf3067a344434085d709ae40a2815cff11a120e2c2328cef0b8e17a42f68d0d1a22098c12b8cb319ce33fc0239017013e0b6c1678cbd19e6033426b80392053104480d839ca04f22843ff50258aa2112a811c6f302a61e863d08898a0430e3c1db501f8bf618f280ec829112f221444b501b826a1b6c0e8882320331e5c3ff82a4a02f074c02381e490d3074c434501591421fb2400c1d3009e17bc0f54465900233cc2328cf8a0271fb43cb88710c2521be2d287a510dd404667781d3001e027c0f68cb30bd2098c68644658572074c15e82bf197a344402585ed03d901861c8806108ca18041e5500f84ae3fb67f68ce6a01b192432585569003200465e82b9201704ec804c04b02b1401e3f688a10ff108262e280270412009c802c17305f520064008ce70572074c80285a90b5633fc18c82b7003a0942802c2b903a607b400780111fda0adc2dc82509ff7011c659800f19de074c1318cff1a1a0c647fd480199f20b2c68882b919de074c2f681ed008e095465942a18f2e1ffc150479b854220043cd87ef03e5400e18090018ffe22844024fff871e013c2f783b29ffb0e3c02785ef07693fee32682509ff314942784ff7839a07ca3e5c1510f431e843e543ff91462002004c1d1043a0ffc00482a49feb1c64227c50b05f51126227853f0891209e205844a8f6f1edc44e88269fe71b7c15b4ff183a6013c2f781e89fdf195c05582509fdb0c6467f48698bda1b7c15b801103d91e763ce88690b493fae11b82dd1a16344435885cb0bea184a7f4c56d0a42167233fc67f0b521a0a0fac1cf00ae07d27f3c8b50fb53f9602a83fe9fc7160c24f840708d13f562c28fd487db0fb41f185169fc3193c3524fdf8e6e1cd42e24fdd9f8206dc425c183004d0ffe2fb81f687f30ffc28483f88ca30e3c27485eb076d193e328864f0aad186e42c86199152212a2cfc61b0b3e18627edc7d1108b22a442c4421880610823d3c7a7108913f628184fd0ec93f662c283bf080e12742344fd78b0612947eac3bf08d93f4e396875e9fa3161c399877304ee0cca7e7c7330dc20ada7e6ccdb19d208746784fcb8eca3f263f0886111753f1e0bd830a9f8b195c2ab4fc3865e09441908556865f0c7c0548250865b0cbc2aa832c8c8b17d4322868e9f8305ac0c081b69f7f19c433b85c49f7b06140d84fbb8af6146c2ac85909f73156c24784209f6f343c68686ad19dd3ed604e80a10aad336601d803119b1) (ReplayFast.packedGroup 6 0x11aa233c58508cd11b62c2846c88df161423747738b0e1dca15bc1d9056d06d62c481b4835f16240d741b18b1206c20d9c589036544962939124a1b70d9c86d502d83ae40b27f7c1d71fdd3f062c48fc0a27303bc7f151378a5618d438c41b78b1206da89ac3c10a2d44ce1df84a907f944c600c815ea25f101c2254709840a181a275c4cb0e1213aa896c585077e145a891c7610e3a1e4c3a08635224544ae16582cd1d7941be2c4906ea2530d9c0b882f6a24f135c63e484d8dda2132892c5830ade12bc2ce51238dca1c62890c56b01211f4e37687d2a23f22bc41ec86110792136264856b1099447626b83d8a23705dc0c851198bc618f288bc71d0ad61d0281fc57b207d21363a0814f1099037e06f80e5004d1f4e2b587d28b2315ec2c848a79152229c3a0504183a6410288ac145213d444e39587290b89227e2a185550ebd20be44f882ea223218c04887d990421f62873c37102e216242a190e720e5443e0758130916722d42bf88b30ec944362af872502f60d4c838d0711f9713ec27c8fcaa217049422251098b0e1a141b98772a12f1af422a865b212d441e2c4837703614416062802689b7132426d51039a2220621efc3bb07bd13be29284eea203074c17250ff8bfa145a87ec04b02b543ee0a78190a1e70b9487982e68fa7053c3e9479f801621543cf50f985fe0df287bc5dd0b8940a62c09028a1eb0d441be50298a0640a417b44dd8992051426e47d190b222a43e88192a1e7012c0f4483f916a20fa878c5fb0d4943be396833d20f143b601e80c6a1d714dc2978190a1d30b140c844ef899613ba84ec4cb21392eee2658bba911b223c44644eb874a13aa81ac4cb0aea1c3481a4fbd86ce05c47de44ef8dfe13ba7dec1850b123ef4873c85f036d3f3677582331f99439619990db02e209bc17d4d0d8b023432871d04f103143861b481851fa2436a7e5c57f1f95415e2bf9056a1bf09c417a50dd82ae055401350db8b1205c40c281b6a1b315d43af50d7880e155a833c57b0aba1c7483350d58fae21844574fcb9f960672869c5410a860cc2868c0e70261341e683837ea0e7150c29d9072a19f0da4830480f9152203a40fc821103d433645c8843911e210a865cfb9219314d40c950c785360e02833c76520ce164282fcfdf20bd163628f84930b1943160768fd8a187133c2ab505f86ca0cc419982b520bd43062ff863ca17f12b4236486b90161694442886aa083178c0f34cbd82ee1c741a98191197a410285ec191197a22ca85dc51f092a163a277c57509dd42e60778fd8a1130a7c17b485f81d607223edc817103a22d443087db10be42240ce50118a52132c80847e390421f8a85bc2a9216b0d9417b50b390ae22d4406830b053e4142858ce611cea0b2470e50af8ade12d42ce50ad9152229c3a150ab902e207445a88610fb6217c0ce85310b213436686819c9a0f341c4595077a0ee1f6a854c7310e5e1712853c04502b2007406650a5899e1cbc3714ff989963fe2851c4cb0ae613ba850c1990385427e26584eea13b0e7c275509b8946101c22350998bba19ea84bc4010899425626584eaa127218442f50918c8e1b1c817409182f60642047c08f001a0242847c7db116a423640b837ea1171a14361508989f61642843c6f90e06421634e869f0b89420e37d87050b891f4e26487d2a1030aa4196507f9cc241f61bd8e46a0f71c8c3a0507985520cc2838c57f20e141de45a8856a08315fc82050758b120d7c839c171036141c62c88857116a41063ed88b32081414e2bf9052a08715ac821506f8306037c0d7506d9f7641ae1be906990be218440e506790ae419645a88b2a0c70d9c0b8906185520bda82ec3670b12417282fc24d0b8941760b88fbca0870d44821505b840a0bf282cc5310e81415e3b288b3116a205c1be505586a21604829c55d19e6411445384f9115221642c8505186e20bda827c8a9114d22ae2c0834d02fe0672426c8ab109a1372826c741209721147dd484d913e2132824c2d305ed411e264851b09ba186e30d8fbaa08b15fc38e8cf30eca229c45488b6a08715fc38e8cf3114e22a43ee88b72083067428187648fa71374426889f0fa6064281fc7410b22211642288a6a073132c381864f0b891f8643087e0a0530d2c0ce4fe99fb60642688c8a90fa134361be87db1a0f22d440b4cf38e3a1d02673c19119ab1f6c65ec8b50f9d32ce2c18fe8977b060c0d84bbb8ae60e7c27647ed80e21fb445087a88c0b181428b48958b7216f40a082b68fff3fb4679800319aa072c5dd8bbd19de341c129826104be339c6868cb319fe075c326902d013e0cbc1908fc3207a32f401b82c1026a225481c81df0fca22843ff82a70db640a46885039977a2eec677800319aa0984686825319ce33fc0eb864d065e097c659902d06423f0c2e385d920721a0281ec045019940ee04f80c6a05f177433e502b86f20d12683d02b1a0e3fb4679830919ce075c1838cef000640bc66a480783ae201a81bc51505ed2256001889519a940ae81b902b19cd40e63ad8d10a06f000c66a81d719de097c1308cb319fe343418a902c9fdb33bc7f6800319aa07648158ce7205f40bc659902d04c23432817c00319aa097c677502d8c9a201e04f825086031f9c451880706013fb67f6902b99de000c1298cd4a0531d6c2f28680819f)) (q (ReplayFast.packedGroup 6 0x45e2928c1810aad43268648422a49f1a2c3b4516b82de45aa84bc48908060eec84b524b8cc6492a926c0bb0ad2064a925c7230e85492629c88aea48f094413b87310ee549163348742a48718e425d83f8a47b48f492292431dfd4916129825f1ab5490e12c8d64a47b3a8c91e8e98a483094c1308f20a47f096c7a6523d84aa3532898c00d226148ee02592398bda07b291bc04d204148d63458a2087e314bc2c843e587e20f9428b52338a36147452152318bd207b2917c17b0ad6064a916cd13196a041c6c9522b8932164a88dc55f223548a60bd8192a44f1f5c40841638aee19d4222415d82c600440ae522581ea3f62911c52b0c6a0fd2909c56524263eea910c4b7025902260078088a43f011c063521d814a009a202c79d0809486e1af833921b60aa417a826f0659486638e884ca42b0d5419c9214a42f19341505215a40e0aa438c82f505ce0b9402585e3046e07a2909c8591a22446a908c06d0221483e2ac858ea41b1824361520b83f2401417a82b3004d48261258203004d481e285835520c143be0c290eea1fb0aa487782e705ca04e487e520582fe0d4c3929070a40717a4900c04703d947fe0fc823e8c67189c31985c4a3fb191c2e251fb8ca617128e2c0d5238a077a8fcc24d066547de06a819aa3eb413c2b187408fd720b43f551f382ee06728f8c3cb0a2d47be3e78fe7107e472e8e5819a90270c2c40988b0a3db3f6c2c851eba12616428f4c0d51b2d479e04d80c6a3cb1ccc3b951e3877e119a8b2cd11209e45928f0c5330845477e45790930b250ec602483b0a3bb01242f583b4a3b70ed42f3844a81e706dc078c0f101e6009a8b8c4a1080e45c28ecc72d067a1d7a8ebc71d114d190e321881490c31a6c43051d583f6019a8e9c2b50dc5474631885c4a39f17bc81051cd908621728e5c50108ad472623a9146a38f1a2c22c81df0a02471629a819aa3870efc26151c1a0ca20fc38e868b0ec613fc22c51bf8c8e19f2346c87110a61a328dec049076546ee34d8466a373026c06451b78dfe42528dac551089946ce1008606874b148c38183a5212946c6057844ca35f0dd43b951ad884646ae41c87d4a35318ec31883b2a34f016404451a5803205628d1c8430fbd46868898556a33f10ec06444dd8dca13728cec71d0ec5466e30483faa33301140635197881217128cac371229d464e15686e2a32314cc3b1518f8a6e1d928c6c24b0665462e1958556a31306140db5187803a05628c2c01701114456372911488c7193c231840ea3070efc23451818816111a8bfc3bb08ad45f62f2867aa2f710242ab5179810a18e4099813107f201248bbc09b019922a60b988a8a2eb22ec3f081a0a2e703bc23551718d3611aa3a6c74d0aad45be2af859102ee215c7f3819aa2db33540cd5133810a14ac31d91328f4f1e9c448516b82d6009a8b4c71d0ec9459e31b8718a2cb43ac3a051638cc61b028b0c5eb0765457e2038466a2bb14d422b515b82d6050a428c79f10a145662f083b2a2af148c84f51558ad641ea8a9c307068945460fc8286a29f07e417d500583fe40128a6c09f0199452e3298250a293013c2f781eca28f100c22a514585aa08dc17c514385520bd28a0d095213e055c1d9513f883e14cc3a151238a4a1c6285fc0eb21b542ee0fc82f4a15710a42ab50978d161152826c0eb0259411e31d83f8a0730efc1fa5023828a428a80dc08d007e010c2784fe5807e010c276405d82e6017428b4fdd875242527e8c6e5197b051427848b5809613c2454c16d004d228e39d9122914315f484b489d857e408a449c6f92071223e2ae904c910f15ac65e48858af642aa3edc57b0fb5220615f901a90f716247ee486d8ab2411a433c3651fa121862c290be904315ec85d476b843e3f920cfc581033d07c60e681f08b2b15ec2ca42a583a20a92151c1d105450a9e0e882a68493073c124439987160e621cdc38b07350e761c5839c88af15f422b44d9899213622c9c57b0b251d962bf8764834716040d1419b8b02066a0d0c58103411d9e2bf87668ec715fc3b1445d8afe1daa22dc57d08b911662be845a88ab15f422a41df8afa11620e5c1cb03bd204e41088128a73218429c47d790c21f5a418c86110611eb644e87ac90132274404484f9146213a232c8a308c920ee4518892904b228c41247e791461f9a41cc88f10751fde44787f6906722a44194835915220e240ac8b51069203645a880c8f4720543d14865902a221a42ac81510f5212640a8848905b205441647bf90aa1efa3d8c8550f61202e442880a8f9322143e445a5914216923cac8a10f29214e45088808f7322843dc45a590ca1692428c86d0b49213e43385a48a73214c29c4835909e14e2419c8510a71101641984048f4720d4202400b8f46002a89ec5f703ef07340fb458d8af616320cec5810339163e2bd858ea277007415b509d8a4615cc84e47698afe1da2275c57509d542be2c190ae977b16245de479b80721e6a7f9c1d91fe521a616b88689f9f07647e741ed83a607b20f5c1d303d50ebe1c783ae876b0e3c1da46e3899e1b8a197c1d7065d050e268814283cf074c0f341e983a607a20f2c1d303c916762c1859c89e7132c27944ed899613b2278c4cb09e1103e1c9840e87630e3c1d843b3871e0eca234c58508d10f2e1c883ca84a3075c128446b8b0a) (q (ReplayFast.packedGroup 6 0x252e4a38f1504c23bf24a3c25304b63d024a2c4712446058c4a28475090e251a4a2c94b08f625120b1c38f0726058a992cd631af2095c6ac5223871e0e4491147d18ab21f4490753238a4a13b27b8c17105f53b4e6db82c31b6110367b88f8b05763b4a0ffc2f503fe080443e8fdf0661038e071840d08d1458e2489162a073129c81c53218ada13b298dc1f906ca0bea989c4e90769474631291d08e8b0a4c97d473f8e7e14bc3a252fb8cca1b0283bc59320ee067a972c3b5088941e697a930f17aa2fdc96f907920592fde6368bf718ad4b7e1ab902c876f01242f383b6a5571a5c34a85c4995310cc7ff4c3183f20be260ac513229d2eb632c85c48ed72eb428990b6839b07343b54c0d8246031a603c1d704a216ec0134bf784a630a25f9c01301992f5664f8c6d04c230a25d6cbad06f24bd25dbc047253d2ebe60a8bf0975b4c4c5db8379057214ec2838baf17ee0b3c16982d1213e4b7c60382ef17be2fc45f98037181a072c3f2901503e2015402b8bad25f62f52606c5c70bb617642ea8ca9195a01241db4bf7a6262edc1bc85830a2616240e18c31008e301c17c81f904da07a45fc8bf70bd2095c6064c3186f2160c2c481c3180e160c2c481c30a260be413692e5182b2fe41298bf6975f2edc1bc85470a8a14ec283820b26360b6c16f82d1008a1b8c1a28c15175e30c40ea8203040a4aac1f783f3212a056c00e8025207a3efc222531b84162edc1bc85830b120d140e1931b0a0e1c0438c82e9263f178c98ec04703d14c6e98982cf180e2fc45ff820f05de2fca98cc12103894c4e2c3931306a24c5e1a68a2aa62b0d4453653138b0e16244ee834f13dd0cd61398334a6231b6c153530f97a230a412f8c6ca61b0b7438c530b8b0e160c80cc6370f2531162f19018976f31145db5019847631a602081e8988b0de496f4c258b6219f25e2c2d105ed2ede5e28c0317f20de41318255181a2fdc5ff837b180e0c5480c4bb384fe180c35248bb88061c7445d4baf976e2ebc60e822717652ebe1168221175d2ede6348c2504462eda61fc05b00b20a0a60acc1518d230741078c3e982b4c2c60a822118894c2e10a820d18490f7e41783dea0f315242a39078a613014c03853078bba1c62982c1f904794c0e13882fca60307f411f4b5f8a3e2d7a151c7e5204e0a8a97ac5830b124bd297fc05525cd4bf602a81f6a5f716142c4809b022a323297cc6b125ef17d430a52f58386300a979c05725cd4bc60ff90dca5df015c0f852ed80ae07da975d01503e14ba62fd85850b0e191c36386a4a5cf17e40fb52e58b0616240e18bf0a27b015c89e52e382ee157c0c7520f8a36483a970c7d10b254b7e2c1858903851fee3d687faa5bb07dc30a92db90aa1fca646c05901ed30c66188c8d18d2089461252d9858e3b52618cc3118f208a460e4c31844208bc61852d78a56023296ac2e509d20b8a3dbc03507321edc06052d387d63ffa968c82d0f654b3e1dd847b08ad4b3607a90da971f2e3c5c5847b17294b2e2ef85fb0ca61be42e252c9858e0af474f52c7a58e0b1c15e8eb6a58f3b141608f68970f12345c352c588ee11f45c44b878902124c5c34b8f88ea121c5c751b78a4a15d48db51a18aee4682961c52b0e314b0628f847b0b1d4afe09c80a3004d4af628f8594a57728b484e8a2ea57313dc280858f20ee067245dc4810d1622ec3b184f909fe163c8e68454917722e445d88432126115427b858ea0d7157c8358590a56f359475182651e994ad63188718a56719342f4867c9d073a1472986b71d054ac602380cc9ed70484093844699af3dac7618e910436335a7b5cf6b041e089c6714f6b99f608447784cdb911a2172666ccdb044a08641188ccc99b73dac115821319b53dae7b58ccea55f3c7c76782531e954ab67678d8304be3d2a955c03f01194aa60db81c0a54f003c00e815aa54b003400c815aa547008400a80cca5433d1476482611f254a7e2f481e8a53b17b40f3529b9d9a360412f8f48a5333ed48cc52979a22063294ace9d1dc2095c75552939aa23b841318eaa9ed7087c7444df99bf23dac79b82531d6d3dae12b825b1d3d3a5600e81609bf33c2c77d82611d2937ce7da9269018d372e6f98df91d760b2c6e54df985920b1c6fc4df39ed637cc1668eaca5234a446a482531ac14a4612c82551d3d4a3e6ab8efb04be3a52946c5e903cd4a2e0228160a51315a405f8194832f02e44cf418d831a14c40cb5287a50e123c24c8a50a50f25d4246896c86c7156c2c740df86c6037a942c55b091a163a941c0492371432e42c88351a22157c865528184de090293fc04b09e549f6025804f09d92cee3328667167549ee2998454a4f314842b69273a12a49cc84f5277830a070293ad09f212a04ec939c04d02b149c62a08543066549be851867ea4db12ec31c83fc878f12ec7ff416f9f8205bc0db887b0aa60f1c234416f8a2a05bc234840d004d49ae236846b0a2a154c0db4bbb8a462eea934c045009213b2933c07901ce04a206fd25701bd49962ee824081bf037c425d257036a06cc0b7884aa4c703840738026a4c301fc03c8026a4bf4524120525d8aa2111292dc18503654966285851507f503a61e380e908d1490e0429242a4af06040b581b090db1bb443647eb8fd60e628adc18122b5495630a807124a71ec443c51798976) (ReplayFast.packedGroup 6 0x1276203849d23c5430e2e28fdf21850ace1598142a8c3124ca30508b911a422a8f6c55f23da4b8aa37c48116b951b61e28516a6eb12349ba518d90fa4634013546b8d162a9a82dc36520b551a6009802302b1519e93a90a4a1fb0cf487e54659f6a0332a31c493091a2d6aa30c47b16e5517e2f39020a8bb27d40ee8a088bab00bc2ea81caa8b704eca2cc04b02c14c4e0269312a8af0a441bf545584ca39428f0c2a923c1514e3ed837ea8a3124c2ca544f8bde0ed2432c8650fe547261dd92bd10ae20fc8e451eba3d62072a26d1931f7e1d7aa25c819070151260ec81d505f9442688491c899b7336c36154478fb60df273cc7531cf151163729010a887085c97f539f82e64e7aa20d09d143d242e03d8173121550fe0ec81d70659436638690d8a87b066c068938c90c303bc43051f58e4647d2a1dc145224150e6074887ca8671b94a1990a2a86f344488d54358bce179484a5433828a446aa18c04502b5211e42387e3033547868f0832ca85f179c33d51e1a1be47928d5d42d282a46ac8f0542d8ad619a4a0a8b4da1aa1d0a5a5c5b10cf52d265a4849308f62d325a4cb4909022d2aa15c64d065d50a62de867aa84f196c992825d04c63bf2a12c4b3073e111aa11d0930b19508602c8026a83f0dfc8818192a83b00bc0e551dba3b6111aa0dc29714050ec621a83b0a83300fc0ad5417896a32caa0ac569017e064a3f0c17f0fc1504e25b84488f9704d43e543a9875213caa08c4b7025d1c2638485c4902314e4408536985364da2a07c81f06fd5036144828f052226523e5c7cb1005502e147837ea81302e40c9540785220e029e2c6650e7d49a620f93c50e790e9e1d38fe524d249f4028508fa11e0672a02c6630ad602ec248819326cf1f543ec883911624d9aa01d085278d50060fc837305f54ffe1cf852319f201ec1fb53fd8e464da43a053fb893e16729fcc3a926614fde2e2866f0cb310241268658a7eb15742c853f38d324f1a3d3c6c30f4e11629f8d3f1090a125c51f53f192d611f44b753ef948a296c23f8974a7db0a4497d53eb882a1d0a9f4c669017a47849ee513f8ace44fa9f3d0d5032547be06a840323de064a9f2c34d06e639a29f1c297070146b605d91ad24994e6e1b4939aa79b100c9e653e186ca4542594c29516514f7e1b491e4875f179c1d753dd8ace4912385c70b0dfa17129edc29126ad4f663338d3ea7af0ccc207c657081d4f5623c8420a7a7091c18653d18d0a47929e7d11f08494f3623c8456a7974f1421244a58a4e0efc25283f699f30e4467c53c983f24d723d5c5e70bba0fd23ccc7990f554f1e1b98772a78b0e543729330968f1c743918b46a787100c03b53c1839a01543f653bf903214dc85653bd8e161bf4842479f8f3e1fc29ddc3c90c0d4ee61b28286a76f12a47ea52eba5d61ea29dac08507f9117e22f84be9bff3af47b382c11bf5204e409907a8b7f16fc2dd83931bfd4ece02791cea763012c0f54311839e074418853af809648c29d6c5dd04894eae2d485ab0e714ea609d82b6a74f199c14980bd1acd4e967f78556a747193412853a183ba0a34753515987d245629cfc20305f94e7609d8330a7371a8c8f253998a160bda9cbc6dd0e710f0e1e1807d07f54e5606a8456a7270bd417d816d056d4e462f5804920414e3e15d8df696b31c8c38e8b588a0f141c2ab538d83f209fa9c5c5e50bce13ca9c4c47506c5482604f80c8a25b44b44b7493383ae24cc90453878402090a9c2c5ed03d545ce256869b22e54e0e0528286a703121c247896aa6ff211483d537da3c628829bdc3c10c0d129e25386d8a6f30d741c453778cd202f4211537588ea2dca8e1c3fb23860fe291bc5e7246d4dce1df80e2a6e3121c4d5536f83c60bb29b6c5ed0ebd4dae285931aa6d3438c1bf4883852e0a6c4b1484f909e220a9b3d1e10e854d969af8e70a3c314bc8f053638cc61cfa9b0ce470b363d229afc59b1f414d761b29142a6b709442d481eca6b30e442668516a6af199c360490b81ce080c4855295a52a4d5c13082531e594d5e7b2825b1e054d561e191d4a6a707640ea82f8a6a3133c15b82f8a69f3d1c7a884d71bd1242e1e180668ac312442468477136901de2648561106501d6485890d004d000603a800100ed24a6494892b004d496e1b5925aa69b03bc8c1c4a923054d2e0b8837103694d2623b86c0a68f12ac2ce85090a1611a42a981aea497159c9255247814a491a9a2c6ed111d30561ae8c14971f2e1c5c752c589024b1296cc2cb25b148fe129923e8f470e343d1504382ee410a989c5eb26254ac604f92b0a20f05c488350ef86ce43ba990c521264148ee170923a89d7148c27553438562429293dc68b24f61d9a909c14f24254cbe38e835120e11f861858811101e1f8445b932ea683423c0cf533f8b1a124c42e888d0d8907fe15481e303c207fa44dc4cb1135118e23d83bb08a9029e2ab80a708c54cf63e9853710994cee0c285890e5a15dc2ab52cf88064b3a99ccf891f560b24768533786ae0e2299ad335129e199c4ad53358cd219944a6533386ba0a1a998c5210ada42527d7c393072212ac07784689f5b0e3c1c9856f096a11126ffc7390aad37567d68f570d5a3eba66bcdcb1bfe0aec6ea4ccd999a335a997c17f265b0d4c995c7652653140c0ce4163896e058a993c3250aad)))) (q (q (ReplayFast.packedGroup 6 0x3e02aaac1d903ae0cdaaa9c4cf056d107e20f86a907b12696a06898f934a2c44149898e934b0a2c14689a4aaa334bc07d8cc2aa9f553c70b4e9384ba3a4a5a5c5a71695553e71782591a5d50762ec941ca0af10ec33f4d0d86a205dc38e90570a063432920c725061548fe29283b49d333a64920923f1dfd3a667518ed104ae3a62895c183035d3e3606585771f693a3e113821b1d1d37ee7c68dfa9ecf3d9c15f82c91d5d3d9e75e82c31ecd3e368958f8ca1f7159487d5475890a51d2aa6c5c51fbe1becaa5c2b10dc5400618190012a31552601685cb07aa135c1cd94770c2d551e18c82b6a19315ac05d94ab115e1f5c41e90c8a28f20fc832914709fe1d8a9fdc56f27f555162b5947e86c721141b14fc78e463f1aa54c1f923fe52a412151eba3d60dfaaa1c6e5222d550642b8fe702fe0d344558165211154fe2aa93f2aa7b1a2ca99553ba2f61712a9cc49f291554de068934aa7c70bfc9f1553584f6436a409c7231025463ea7a885687e3205c1f887db20ca13e48c74fcb9f964cb442b553386a252ec846553185520cdaa97d17d260f4c1c33d552d8ce6171242fc171036306c442f81b6a0ff41fc734552b86ae09429c5d38b09e6427c220852323792eb626684cf0a9615345d655299b7639d41658e60aa4b175ca9254d9a9b21dcaa93c5e10769105e20b83d10731549626b8cb9203b407437a552389ae32e480e86f0aa430b041628e26aa3f16c431e4f739ee6373c76a82c51d5d3dce7b98df50586382a7b9c2cd05823dcaa8ec0ff1a5d546e09a8150aa331b6c1525517801e07a2a8ac5cf0395543e10781caa15b05c43b98555036d425e0c081ae908303d40e4934a8f43198c2b5871d212e42b442040ed895603b2379c13509ae1b6c0a887a10de5520e0a894830739131ea8791c3098d544e0108015019154462f591bcaa1f14ac29484c693571aec1eb89aaaa1b04e40c5550b8d1653d28f6c5590ab6157c55f516da3da13ec8b6550983a6075411e52e38ad215ac5cc516d82ee45b497154cb8abe4b8c68888590b2541de0bb9076a68f4d1ca6552fda02a409c97e85a30549541e2e683d52a0b00049688398aa073f6c890550189a2132c0b0474d8eba1d329d8c2e1276153fe029802b01f601c2a7ec5cd039a53ee1cc88250fdd52de24191a2a56f4adca5b5383a70609421d3c523074d07fe1aa81fea9f3195412854f79ee63b5415d8f8ca113215c4069089061522ce38e835102ee423c1bf8503116553d641f906503bd51162b58d11209e448483d8145288953ce3268649066553c6991870ea9df0b3c18c94e9056e00749ad54ed80b608d404654eb9d423b0c10c8e8ca997385c70d822f1c4537366e682c51d8d4adea6592b704be3612a65c26504c23592a5bced1296e4ada9a3d347044a088473153479c9e08a472251918c0a47c227bc55b091e164a22ac889112220fc84985930b2a14b427b8454a19b04e40ac48478996133c387445989620e8c22284470da200f41fc41df88b2077c27f919081db03b49a381bb0a7e150c2348515035d117634d948c88b7120ca3a88572996211a0d0c1a1033e140428185350a6e116c866845ca9d30044007831929cf09442dc82b6a9cb0f541cc54e382ee423a822c4f9208953862af8590a9bf032c69f54dd82fe0d340cf54c786a2531aa6dcfd9093a09ec13e82faa9b318bc31190a89f9705fc3928fcb0b29531e8328fe7298d51d641f8fe728e9484614a9210908f164c2ca852d108d468e2ae8592a2bb457442b91a2a9af1574a404fdd8e0614947ee535580fa4d529a3c1bb268d136628d84d8a4170d94905489d806a22720ffc1d303fd37ce2658df2a65f157499752cb83ae4b2aa17d42f088d4dfe2ae937f27e9535637f909ca9a718ec1fd54d185ae533e36f870ea99b1c4c34154c38aba5212996c17f20ca3f9c392932ca72b0d4434594baa347035424194c30b2a14c429684f7033e468c9ca4335866a0cc2423c4fb108d532e2988592908f035442381dea38b035424194c30b260d2c42b87731fce20fc34291c4a81f503c43154c989064572a63c19f034214dc27e54c585fe0e02a61c4830b26457442b54c18dae1b4422454bf8c4652f61e083f4a7db12049f648a7914e2062459c8b3102d52ee7f390650ece1da429b9328a9731a14a4648858bda1c3a1f8c351102e2074442906521260fc427e533f8c1e4cfaa5bc2631a9952d637693c4a967012c0f654b186260beaa57c5e50e1d0ea691c83a903d952b61c9838f089952ae38e8742a953010491c54a78d465232a52c77514c9528e2f1946f846e4302056c24b01595186a37946116c551be249946e914714ac45154a18c6e4dac38c549f8a4a428aa4ec63507f1526e3178718a2bb20fc7f380d50342067c280915ca6e7145417d44a989524dcaa4ac62b292952660239208a92f142c17e54958c3e1712a49c40b015952467d58f2504ae3d42a47c55d19e5523607784a32917101c23554898e46521e2ae93f5290b21143a154838f9220a226cc55909b15206391947f8cca1d0a86bc58521ad472e24180d5107e3f9c29b853323950eae1d584eca8fb03548e3547b809608f2a39c43b0862119a8e2d473238951e630a839928ef209443951c589064712a3ac0d528e94d5e1499356a8eb4714a39c50108b151c633282930d89) (ReplayFast.packedGroup 6 0x2dec70a804f0bde07b415c8ff104161e941e68055202636cc01680730f5249fc71882cf1c6949fe09a92fca0272dec70a85ef206238d26c8c82507351f3616d82dd1b6639043e68cb89a7315cc93f47cd85ba39041678e31110238ca3d2cd3919822dec70a865b2b3638bcacc87a5263e3fc471d8e3707aa08c44fb47a596f6385432d959b2b32011c7178e352b3e39042e88d391982082c3d2903105b6178c2f78e3b1c6e0f5435b9157073700c41ea839b29ca134c2088161003a40f23d2cb7b1c2a196cacd9599008e38d4acf8e410ba234e46608db3005a364471b8fff289e10fc26983a905720b3c71881350db605443e687a50de13646016820b16f6385432d959b2b32011c71a959f1c82364441687b31c66220455f8e3107aa0b3c71d8e3f8bc648026c8c02d16f6385432d959b2b32011c71a959f1c82174465c879b07aa19a471d85e303da0ae416786f31c6134e65bd8e150cb601046228e3b0b92566c71795990d6e38d469c820b046a38a42fb861310e240549768d911a8304548f34d398082567c720959b2b32311471d8ff103ca38dc15c82cf05b638c46d98e330db600e444095230f360f3c2088e3902465682696c2130bee015c96e4b7b84c2096c7174b418bee015c8094b39826a4c4255fc0730002014c07c91e71b2126d62f69201109f566cacc475d904a21541cc86670c2907460e88d348cdb21e43d880728c8b16e4387463fa5b6185a0e8ce7104ba38d20a9d5a101961f2426085a50bd2054c8188029009e01040e882551b6638dc66081070c7e390426b8ff912e118fe2f482dd0eb64a7433f868104161a9c2dc870f0c6e134ca3b8e3a83a3032c3e485a50982054c020804f005256842f48d39195e07446a182dd0eb64a7433f868104161a9c2dc870f0c6e134ca3b8d3c83a3032c3e485a50982054c0208caf009e34e4ad085e92062346469686e509ae074431f89710526043469d86d516820b2c699463fa51a1b942f49031009e49fc278875d26d60d1a2d2c5a51a5a094c69545a584be095470a44c19a6a095471a4153ab4217a40f4820b24620ae43e480cb2b3e40c416781531a8634c469686db03a23ffc8e783cd09a640d433f86a70c7234f42e58b390b3d07466a182cf1a621b6c0e885e9206234646998d390072175c440879b197213043ab868089830f346a18d390bae346426b838b0c7e191c3258d410b4a4c8427884f30a121d7433f84c108ce34ec2458473090e26d2260c6a709821b4c2288d3d0c8a17d442745a592e20a3c149848b1a76169436a867e8b4b0cfc3368b7a82a7568491882cf0bd240c4acf81e90f9209547208db31c6238cc2d286471c7e054c26984d72b3916966d992310bd21a0444e8e371ffe40d48e741538f92095471982cf1c6256842f490311b66390415c8757026a1b6c0e880330bd219fc340863f157e3ffc71b838b0bae22043cd80bf0832054c71c87c70da616942fa8e3a957f1a9c10583cd0c7238ec2e585f5167218523e4c0cb2b4238bc69782591c8e385c2f490311b6a00cc55f875d0cfe1a0435386471ca6568c72a87c91ffe3fc402791cf079a18e4105923109a6393c15c82cf0b9617d472186150db62ce6439883b0de11f2672382591c2e17a48188db500661d7433f86812b46395472584d72b4a25c405c80bd0f3620a43e495a716720b2c72255a785720b3c0a981351c85569612c8e171c8e17a48188ff8ab4716e435382dd253a567c387820b009e010431b84d31c96330c72794778b9a0f541cd9157a8ee167a55fcd2f04b2385c2f48e47157e1d6c26f90218b721a0255fc5e9206236d455f9231059e390c72295a32042455c7ff55a39caa36d472584f32b452afe72a927f009e392c26b8971017202f455f44dfa0620b74acf870f29e2137c93e55a389ae22044b880bd0f355686acd80cb2b31567e16e9238ab3b473c71b559bab36098c12e8e2eab3738f412a8e50ab3334bc69f82571a5946461019190ab2f1b9493a55958376562aac9c0f110f5514e0bb855f28a556467f884f0ab1f06ec82e558da88a2062a9cc35129754b862af817b01724b820efc7e3117a1f7c42180d50d16077a3b4d5390d0a1da227ec8b70fba1c9427e88aaa11305ec844506b869e41aa93fc04f24fd46be8838555235d562e075934aa11b0d44996908ca6ef100c9bb518fa31e483aac4c177211e0dfc28188171032419468890eb0ec9561e3949192a48b15ac9225585837255aaac1c0d122dd447e88f8742a7971f543ec883911621d0c39f853327955606a0a853727b9462e194918aaaff1c1ca4f53d58ad202ec9ea557da1ba427aabdc5750aad55e60bb932eaaef435488b4ce78ad60d440bb88b31a1a410cab880fd0596339c0cf557589f61642ab9c7cf1a22419442c876509f21642ab8c17706a2064c3e78fe720ca47cc2819168aadf4f9c679556da1aa06528f7c177017611e48f7556b81d6496a9ffd5690aa6150c2598bbb284a04e486680c327fe4372ab4c5530a8612cc1d180c5088d559e1d1808107ed4ec62f693b0aacb07640ea82f4a9cb1734a7243e787ce18f2809d01303ed558e2b9839f088955861bb80f50ee615442aa846f0a2a06da800c2bf2001406680c8718aabf03c41399256aabb3fbc32680cf04a1556e122824303c207ec8c655598986427426255578576)) (q (ReplayFast.packedGroup 6 0x243c2b5856512a5488e2ae92da9f9706ec85748d38b7e1e3c47045bf91a616fc3c188f88b7f234c7e588e70e76160c18384cd004a008491188e50ade062c2df52238ace1e2c47b88970ef62402469c8d311dd3f2e469924911dd16fe3bd85be928b0d3c4ac48d391a6239c468817f128a1c8c2ae932f12023f2c859d2c12446164a7e5c3732a81251646988d1069a23e44a28fcb0eea2402469c8e72166234c976c77511f1234e2c487230aba05c46ac8ec70a3214ac47588e325da0eec23d885910b63444827882f0e821de4a0088f711a6183c46483d909ae0242976d2c1241e488e47184710902488c47b50b3a5da2404464817b069e1c8c0b88d590a3242cc9fa52eda5da23e296dc55f0ab24b6a976c8e7071e46dc48088eb069e2514907885720ca25643c088f6928b239c24088f711ce11ec23889452446252296ec4bb24452566392868b0ecd254e1c78959236e254a96dc38f002a0094010801b00ea46dc48a52d3871e00540129321266249463838158a49314a46ac4ec78a4a4d6266bcdcb19ae0af41608ec6a3c3160c2949358a39f06e4ac54d598b1205c49ac4693818a020409946919a96356412d8d788b431a442d08692a36315d484a5195824a032a8c7d00d2131461602582db03c945c6164941ca2b317b4a6850f3859e0c649ad50e189324b821dec3bb077a1012815c0fd195d409e6b18d4b04a63562809d0932345400e42c8d11245d3fee9fa84f922d13f1688090f29c774b1c6fe4e3780820232719c4810d16463a1d1c3fd07f20e8c67c4e3180ba3f940434e2f81ea45c2715c20f1e7d38a637e95869c2b1c943f04db38e4a21c26c8d0db030a4f7c39990e104ee54c41a44d418aa61112683c65b23611e563ca84f699ab02ec27b8fdb03193306350889296f70a54a62435b86720d6c8f04b398b2213ec45541a1890a06824dac7072021226606890da83430d440d0489788ee198c38e94ab0d16451c4524881a492492a43cc0eb035d068634581df01aa068243bc66309224322439c4850d1653d440b48719a0e1d9a41dc339266d20a60b891948feb49f491c47cd83aa074c11f47c982ee446c66a819c8f4b134492847959fb649323aecfc5066d1bd616e929c8007311400146f3849a0cda378c03129c91bbe77882251dc91b1e7478cde8c2f12cc22543ff8bba1b1c33d41f580a60f5403892530b3d01ce2e683cf0d5e07d41cc400996f6002412b80731c2d0a9621a91588493012480141d18bc246f20a8c7f5049101ce0e8800904ae392c3d2800904ba095c2f7804f1fe240c40f6959f04160ae41678d2f1c8a39546da8e430ba21b6c09a86171c9a0a94727823b046e330c715802d24fe01543d487c700e605441e684d3289d0a9609a86db0ba2082c35a86ef198608d471585f70c260a941ff88728ddf1b6c1eb859f10e221cc43b90271076202c59c86ef060a0c1c31fc73b2055185e02785ef03da0ae47f8820b086a3ffc8e792d30f920f342698cc301f21bc400087b111311846016807283a3002412b8b7b03a2385a1cdc1cf0132014c3ca41d183a2002412b8e4f07361e94004825d04ae196cacc85e3206200c42e980472402567c15c82cf1b6a395472184d7026a1bcc33494828737074400482570736330c6228e4e87372dec00482571c2d0746004825d04ae2dec0e883cd07aa0f3c1cd8e17009634bc6618e4d02464614063439b8012095c6da800904ae2dec70b81d1079e0f542e9800904ba095c32d839b136a395426b8d2f19863934722901702460b2c10582352b4238ac20885f70f3620a4415889710f21bd4332861287371e94004825705ba395400482571c8a1e9416784d7007207441e783d50ba6002412e82570cb634bc6618e4d1c86048c44095a108220e720e8c7a50012097412b8b7b03a2385c6978047202e567c15c82db1caa18446da41f590560e6a0e8c00916f6074401881f48b47215430b41f58416174c12e82571c2e330c11a87cd1c5617dc31f81f483a31e94004825d04ae2dec3ae85a30bee385c6978e2b008e08d4acf8e45198639540e882b905960afc6da8e43197304ec0ac475d84161e942e9800904ba095c5bd875d1c2e34bc3e680471986567c72a95490c2e36d443982db1b211d76105875d0ba600240fa8cb910e621e441287b107321044105800904ae2dec70b8e2b0f9208d407c9309198532e610585d30c2d1d762e987ef0eba1fca3e6ce171a5e364c0208d408f4b002412b8e468c2300e42e98abf2a4a548c41586650b460e6e43c861083a3174c018823303a20e6433486670dde3fec2cf41d1905220ac44b88790dde19942cf40099c66002471b85d30f4a0f345bd8e150cb60e6c0e88e411c6a1f340f281e7009601042f18db3198238ec165823313e107464da85ed0f9a07a402381d0873738d45bd8e15001238dc2e987a5079a1f34105865b2b3638bcacc80472b3e390490085e31c761adc2cf8873104a2afc6d9839b19820214ad0909d02b92afe01c8cb88f9b1f3416d80391b6500263d283cd16f638542f7804f1fe207b410582b91c662afc6608c45046a38ec7178e290b921adc2fb86151c6a21c4acf82cf202a409c7208e310db6002255fcb7b1c2a013c2f78ff104161e941e6865b202638a411b959b1c5e38ecacc86b71c6a167c81888791b661ec40168abea027) (q (ReplayFast.packedGroup 6 0x9841318d2a875715cc1d5421d843a24a47e6822f045a338a494c21d19ba3b941188ef0843b08744948217043233ea494c21d19d2087c79f421d842a087410d8cf08ddf1bbc49494eb042a087475246ef92561bbc11082291dd524ae7468e89045e3a42494c20d042638aa322c5a90c89249e23a89b692474e044b9848b148524866918d29057e348248fc47926ed2476741891d0d5a1ac4740491d9ca21aa4727491b858224a247bc55f20ed239e3519560909b146c42648bd8d461dca0c7c565016e05340c747e38e3a50b23efc5bb0b5a1f7a087c0b9021d16d616a82d709e501d62da807511a11f7e33d8fac80eb01d43ef88e080eb1e3c03a47df8fbe246c48047df8fbe01d43c588f68fbf239c0d088c111ce0d4403a91e102ca1f7c1a891f311911f7e3458529071e0e4c1c887df0fc6210c45e924f0ece13fc38e927b08e211dc23e8783129e2524857856f1ed60fda48dc77b00e924360bb819e91cb070c73841df890a077a471c379121916fe0048e508b6b492403ac07511dd0db62b3889682c714a47e540758b7e23741b690bf00ea23942df88dd00ea0db447188f702c6239c3be877527be1a142da88e108ea242622a93ec8b6b4f7c342877d08ea250c22a93da82c723dc2dd85b50d4a239c468890902c6247423a855b0b26215c48d93951201246e23a91c9071e0e4449f852b0cce246a48ec5ad0b7619f20b1c16311cd24262dd85b50d4a2424480491b9f62115474286bd024e466a484c8e708ea156c2df88bb0d161e142c9845510ae53d4068893d002a00941ab8285050e4f844999335051a1b02471c36d00ea239c96e88e31242247c3bc851f125e4e2442c904f0f0224ac38e93dc91c7239c03a88e306d9241e1178229199d238e96e88e30a3e23949c488591a22232433cc17728290e5e95e953910ad0db603a88e70042006c460836d01ee0e5c33c89071256253c2ad91ef1229241e48389090aba120c8d18859106a4dda484c77912a1241e2ae8907090624248d18859106a4ddc241915d06a21e344a049098b7616b449095130d0219a405e8d16920f120c06a892112561de42ad892f0e3a4ddc41c88ad27b919e63c0839791ce2304241858b071e0e4426189090cf21cec48380d51242249c48e89230eea0a6c1cb920f125e247c42e868b0a560fd4446920c920f19e4484858b0986006c01080f711ce230424185bb0b6a246c3ba86a51b5e1a2c497890712a1246e2c58927129a241e0e291e88cf324242c584c30036008407b88e71182120c2df85bb0b5a19e4483890f0e66246c6d68937124e25342ad91c4926f120c49b915d08b60d2c9e849379242198c495491b890603544908927125624749ef829b0d0a11548b1490f8b161e4a484c58b0986006c01080f711ce23043c2877d121203544908927125e22ec49549098b5a16ec33c8483266a36b2483c5ad0b7619e449b893d123624ec06a86631b590db603a88c111ce0db44848907121e36344ad895d8e5a06141ac833b21c9256e241895d129e256c345845526ad36361b6878911f124e60e4925a921f243c4844907a5da0db647385bf11820db42ae84830b26215c41f8906922f14ac1fd490791ce356486d852b01a2239496788e286db157449b836d10b2344441a904f120e0e3c05d93d5249a063429b81450e821b9426b8ff91271243e2c5890d8392417245dc55b117501d64868075118124364848393099a494446488eb0a36243499d88f9267a418c46a490d91ce120c92888eb241e215c7f38015004a056c464890900ea162c010801b01ee23440e080d5299205dc6c6834b23ee053c0b2906111a924262df88dc86db120c1c794b706d901d62df807511b90db6907893d236e24e203ac90d0b1642fc1b6890f11ce16ec2da8075038642cc42b8fe7107e24243c686a511ee240400a85ad0d16471c06893e103d2245c09285bb0b5a0e1c3c2867b256d245e1c38fa29213120423d88f725ba238a03ac01506da0094928815b0b16243448788e70b7616d403a8471096e164c35288571192240447b868b272a370c47588e1029e20ec46a407586da243447385bb0b6a01d435288f7090239fc0b1c68b120101d600a802524a2056c2c5890f071e008400d816325fa242448b8075122a164c6df8e7b10b2135c8eb52fd920223e4abc878d11c1243685f88d086db42fc46887790eea162c487873311ce0db49ef925111f24c2448690b31fb64bf2984c8f91f762164688858b121e4bf44645251871e005401285250ae6425492892daa5fb05dc1c785bb0b5a446c0c98145015e4b6c97e82a9228619ec13894ad0a860cda97ec8eb0a364cf446a52db8ae64c8a911c4d71c1147d68d7827b036913b60a286e51b99107e2ba838f002a009420f84eca3d311e48f44dcd8ad644843ec88b120f521c6392834f0d1621c220fcdcd21290e5e240920f10b620bc42c88350ab2147c1dd8403072e107c8e450ada3ea21626e6c70d02b12206391857d080622026e5c1bb282d2446990923b2661234e1ba90ac8b7f234c47385bf09064b8446448d391a623ba2dfd22312021df42df490988f6120448492dd1221335e66b8dcb057e0b0c6e645bf8b7e2382911c5bf11c223048e788d111a623bc88688c89ecf3d9ca7b4929858e395a491c38f002a0094010801b124646dc494490fa446) (ReplayFast.packedGroup 6 0x3ac0db4b139e620c2477f4a8789a2554a44ec349216e0d123e3d19105f51e7e1a88709a65245a2339c6ad0d2506ae0d5811f0389133628782f684fb1d6c8be420d84fa09540148e0b182e08342ee864d0da21d5c33d420d84aa00a413e8e0b0c9a2f9c12f8be1041a075c26784cd0a1a1e7c33985c50f8e181a339c25f04fa09540148be7041a382c3cf8709185630dc61786b117c2132c2f28c3909ae2c9c3398b1b017e2a1a3e3c709185630dc61786b10c9a075c2a584cf099a132c286826f08de2f5c10285c50bca30e426b8b271642114c36a8c2c8e1319340eb84cf099a14342f387088f3f09f48ff42dd80ae1e7a13ecbe704aa00a4286827d05ba22743e38c58913b0b7413e820d17ce0954014850d18b23fc45f58ca1193217a46288c9100661ac40f48607008209bc5dc8bdb020e07d2412cbed1956135c65347c7a366314216ec505261a09f6106825500520ae4267827d104a53bc16e8c4504c602bc62984cb17da2f046538c81195600cc26b951b13fa1f1c11b927f1895209662c827d8bc6083412a802903ae02bc2a584cf099a14f43268c51188a09f431094950da63fc40f48447001e1a049d1833d1772324464a83d108322c4a13ec25500524acc208921718a217fc622820d17ce132c3ab874f188e2ee45f58ca1194a041c015944300aa1fbc3f888250f621e6c61e420d84fa083410a8c2304fa086410b8215176a3114645427d977e082c12a8029099e2f9460981db04c63fc4623827d18963124a77864d0bd2310444e8c4298272efc609822118852efe12a8029177e31542ff8e0b03ae133c2668c4e98b719348174c55977e3154617822f18453156110822519152efe12a8029177e31441368c5518b3098c64e4c55899e143ca7782f698a7152c265853d27663ff41f4844a98a3075c26784cd0c9a17a42e24bbf8bfe2efc116823119152efe2ff8c51177e08bc5da4c518b4e082c6344c4f8c9a43da626c219227930f60388c5b19212f9e12a8be70051305e12f8c2697cf143c138827505f52f2e3238bb18bca1d3c33d43af89961434282945f075e010c1fe4a0b8356070a1d8c50f05f109f66238c4d05ba304a014c029182e09f46228029182e315463084cf099617b416e87530e1d09f66298bb118aa00a460b8c5117ce30f462e8e9b04fa2f2c0238dc30762567c50582cb18c509f674d8029182e45246278bb1020e3a6c61e8c5d0052305c62a8c5117ce1414116850d18b20fec69083d5083a282c62f82cb04fa318a74dcc3d0052305c62a8505261930f65d88029182e31546288be7189e08b42658e9b179630f411b89fd1dca0b7463184d71fe23162772c0292082305a628c4cb09a2012c16d8160987b30f402a802b189e041c1168c5500de1ea47728eeb18a20af493f4eeb899e134428794b1056d3b96627822d18aa00a460b82b9059e49fc6284e9b8052305c2f18c550a1e011c98f81ed046e0b3c17c4e8da02a510a6e1c4cb0a1a14141fd83fd086a4eca691c4cb09a2516262dc3cd1ff92fd62f6871897b31fa4415879a811717ec04543b189960ec2014c02918a517e61ea8d2284730dac19b408b899e13342ee91fc80532fd462782210bf200a461e84cb1b862f6402d85d9007a04845f3803704c2032c62f841108760edc62d8c590bb6072c3f4882b07320f341e7808b047231725eccdc3189e08842fc8bd917610ec61e683d507ae31641d88c5a97b300bc265826118be0edc7468c5918b6176c1e881cb0fd220ac3d883991d2210445ec811701953a46029810100e13a3621d91949b87313c12f8bca98c3141438c45f985720b1c1648c5517ce318c4a885f91795254602295008bf309f41328c5e84fb1d6c6e1402983de3a3401482b90576254462a831318a100a601487e5202a3a341078ff703e217e402b8c6104fa2f622ecc4cb09a25062014c5d900513a360f7850f05f517662ec85cf18c61c4c62e4029aa1e00a401b886517cd3a2601e84cd09a2026ca104865899613440ad45078a0a141a347c5f925e621943474e8387a210644c88639134d3a0612b8d5b2062347273dcf4d1aca097477f4e2ba84e4c9412a8f149abb509c7a04d4f9a9e097c13182551d35353e6a28d4f04a635726a2c25704c23512705c25f04c630ca6fdc2c92aad370e2f288469717125424c8b8a97132e24248848d13512e264d38499171136fe0368fec9b5f37ec96c8dcf0592382a193c327264d36b63c987130ebd363609d815a8b2b530c2ca4d2ba04e34ac75082551d2d34ae12f82591df916962d2954e821f0a4c08743f186a20fc2694c0392a4926ae08689aa81bf06e406f4d23806253f2690c0312a0d247e2b3891e8d2715aca5545d389661a4a20bc5d3082d25462688950927f176c49f4d17844e45c267dcce321e50ffe32383fe957f175c55f4ce9808253b2671c2cf29d133762af92e2999f3ebc03a440f8156103a606c5731fb9228e3c688a2969b15dca264209aaca08224dbc48528f90ea62b983a892b74fc49f749518a1e4d424a7c51f28a12536042926c929301e486849438ae650924a0c2db201124fe01d839c907315a441c85350a662d3492648398ad202ec21191ad107214dc4568742927b05dca04493b840a0bea49bc03d23cd24ce39a91d2925f00f404f8c0c92571bd4ac842d385a60c6c0a08ff29253))))) (q (q (q (ReplayFast.packedGroup 6 0x5c066513d80aa17dc92a4ce199c244f28f0c5090c0d07d601881f492970e4c4a551df84aa3c7a8ebc3d51895474e78e82531e91472670e8e3504a6391a233c3910726119c03a51c79e7635dc1318f88a3770abc33551ad87220e4c03a84ad237538f604f8e3ca34b1cb415886fd0dc5466e75e8f0f04a63cea4a5c391129601d20f9cce103e5461e34d8075255545c608f828697e7007c5f9457d8afa4f0a73dcf511b1209547924c579e7637a415e8f3097a331b462b825517a1356e73d8d5b22e209546c251719e42356e13182571ab545a600e8011019943de87b8dc8a2cb0b2c7135163899655ea4a5c4ad08d1251e4a58946a2bb027c603513b9e5e3ab41308f68a23f42744f0484b80123992078c0f110953e36004884f1a7e302c7c6921e928f251c7505115808a011c66b511183ba0a347504f03a02a4bfa69fc0091aaa34fc7284e3d807a03326aac0091c7934fe1298e24925335544948e2504be34fa6aace1728aa34ba6a7cd4f1aa913ce2ba84f29df7098c77d4d5f9e06357c1318f2c9c5738ac12a825d1bdd38ae68f82571a4d338e8188ce303d935767158d5ca20f1fd484a4e9383f23a4a74bc14103153a4e11e8e970242359e01e903a9aab359c6a3cd4704ca3a4a6a3cd4704b6355274bc23d04fe048449b494b92963a5a74ecd5104aa3a727f5c01102823faa74bce9704ae3b1287bcdc704ae374a71dc261258e4e3c71d4d7984c235cc15d8d78a1e743cc87b8de705823cba87bc2c705763792879cea125923722872c01d0022031a74ac00f1d29434604f903ca1670afc60f50b1807e0562633c26318cd41de1318ec49bb30b346f382531bb140c62d485ab22760942817c5e32061409e2f69200a01308dc8204ff783f201040f24efd84b637ba4a3c9471df9371e6f08dd704c2371a7f6d03708dd04f600c813d23e13f761c38e509f9f1a7c9ef4fcd82e247d417d41eb9f9a07ac85882d918bd07ae0f58fcd9cc2396415d82bf057a39d470e93b11b75317e7308e1d058e36ea58fc8af0fae06324cacb1f132a12344c84b1f8932123c58f41eb83d654a47f9801118bd07ae02593a90b5607aa79fc2a9273d3b0e2b9852521293a967618227045a3a92761cf3f04463b0a7e5c5290b391e7e2b588b30f3e55c43ee8fafa09e098c349479f82ee1e7a7d6c55d249612348ef4f95876613c27b6c4910cc6108a390c55d28fd190e39086430e853c0639983369de30bfc4ed4d679a9e3a9c78082591acd3bae1bf8817103a3b9683290931ff53b262b584910176198c211924c9d37157c8888fba9c031aac3598e509b8705746c682e4865f0cbc9d24cb58d2209741328e96994f3ed481e4c8b9916329c79c82bb1d55329e16482bf1d3d322e7a18ea105863cba0bfc17f069a511a640c17106e203ca631c56b22c9318682788330e821004372844d1ffa0bb262fc2d72709317662e8105021a32d262eccc30206364a612c5a71849312e10f8c4a98ab1bdc3714c4f8aee112a625c02b278131260048d3f1c7a096471241cd8a4a145a016c055039a0f5c01687ec884714d429b911f0845310e939815c8d1b1df43464c4190b2413ca6b4c3d82f615ac9f39154986f36bc9d48f66985f14849394c2d83aa075c1404be7801a46925e0c4a308cd1f2e24c87ca86c712341b1924a8f9715ac2c98bd710b11dbe372851f26fd1a363468a0917821f2c5f3817b0d1a1dec51a87d3146614942b587310e4e15443bc8bd7146e21642c9858d08e21234516876f145d1f4e28d87d29847053c5194c13801e461a5f3c68d0efa1ccc50d4bc18efa1a344e34b2b8bc2177c84a47cb8e4e1a343be8a3884030804854476faac645f484e472f8bc21112019c13500661f2ca8c468d8d1a1cbc3998c23140e0d344ed468d8e4e1ccc1bc83430ede39a43bd876f06f2155442f81c28c271724320868d0c251cbe393873306f20d0c595872f182607647e793a9004a04fc39787310e6615342c3876f17824e4c70082cb058e3e5476487150bda2f9a609c7270e660de41a18b2b0ede2f047b682bd05763804764804b02b204dc17b4be78c0a17125f2d121244e3f1a595cb2b0e4e1ccc1bc83430e5e155438d854117ca441c6178c37028a4ea43bd8c131cb230b42b58be713ba448468887d91032216445889e9187a164c3bc8e750e8627ac15f86b907012f9e2b585250ef605143998551069a05dc0c88d1110b228943bc8be70b26289c50e847109021db49be4c37985e15545f2910706961cbc39887330a821494609909f0e0630f41a688d9186d30f6381834b0e5e1cc439988cd186f17141029392985f15545f2910716561c9c399837906861c6c0ae8c2f0ef636ec9a2814f13a130be4f3834d144530b64e2834d137d308e3bd834b0aaa0de442f4be586960de42aa8be50ef6217a5f2c37917c9305e2b5817b2ada4552609c025002a0e3c0ac9322914f229c8634bd78ad61c6c2a08d11209e2f5c0c84be78ad61c6c2a0851f27ea2164688904f22362f5e88a874096572cac399872706f20d0c5eb837306f239a45f2c77b03852f5e399872717ae0d345144bd78e4e2cac4f64bc18ede3e0a5dfc5e924c92cae1bc8b2b0b1605c41ba855503612cae2aa87270e660de41a1837502e22c6ca00877b13762cac17f82951e752ed6a17867e9643203440b4b1b82e2) (ReplayFast.packedGroup 6 0x146c2b2859110ba223446e837502e2512407594a710524bf446989f3143a2d243428595852e183c36144db8eea42fc03b816906ea05c417d88ef14d21dd4a24858706f2529c58d882925fa153c4ff8a4323220a5c3078717068a3d2a0b4c565149e294c50f8a510a3631042c84077a17e1dd42b287d30af6146c2c888591a22413c0b48a6f144e1c8c917817b27d601da0b4c51b0aca164442c8d110eea123426d8169258e28a226dc51b0aca164442c86191a22024426d859514511f4e85f87750aca13245358a69144a05ec44088e714b1029e2bc80a681671dd405947bba4262852059c77b06f2070c05985650f7627b44f589e313d2146c2c8885910ba413c44687d3290227723e9d3df0d0a529c9f689e48f7715940bb880914de29a43e9851b29c2285442c8d11209e064c05787bb144e0d34391945304c61d0a3ddc51b29c22164688911b028a23cc1b493df20c20aa48a1850b04f61eea404c37909a620240ae88ab068636ec0a793e5140d22ae9ef88ab0d0a146ca70885d111a484c50b8a0d294e4fb450748ab89a605741bc8a13029e0d246dd4809901222aa478c7232a8122ae1b98379068a41fa0b3c34d02ee06446e68be50f9e34447f3881911560df41bf8167052e4002404c1770aca0da49ef9061055255948a1850b02ca19e428d94e122de21640688d112236064c0a280af0f77180c351869d00ea420c09781290e320ba41f98ce88cf34f7c1b491430c064184285956514d623bc34e908305221c6433283ff1ca111961b493df0552450c1388f0087b312241ec40b38eea02cc33c846501661eec0bb94150faa22343bd8a690cc64f7c351868514b20a449a444658166119433cc77b13d1119633c87d911621eec232877b14d1119692584648f771dec53544658ef62892059c46501651656875818d083a1652232c80908ea119426984110a3647b442c8d1113da27ac33181690f75227687d8a1682d3413c41a866302d24d8a404d3df0d462794232c4d30822146c8f688591a2219e2059c4d30822146c8f6885910ae20fc2b280b308ea11940bd93110afa0d3438d92b92211119623289dc8f7743ac2ca446589a6104428d91ed10b2413c41a8d111452289c3319363223605a626b913e8167134c208851b23da218c40f88591a22215c7f380f90aca22740bd8091245243ec0a4814d01664c441a694dd02fe22ac1bf816901b21ef43dd880906060a5c47a88f108c94c464f6930d9f5a27aa44ec3790b16070c51080ef0d460de41b993c70aa211bc28a889d20fd4c260728066a5fb05c458d80eb121655a443d52ed8ad63f22019c80f00654b26ab4887ca1c7438ca0346f39fbe1bcc2e247e38f1e1f8a93fc67f01964f623f1c9cf0f0a1f8a41cc663092220e23f1c7e3259249fc526905d037225c45308a6525c713dc96ed2cf10b11f8e4f3817714ca49fc526877d0fc6299a96cc5510aa60cc2967d04f1a225602964c9cf14461e14532872302f649fca168a4ca52306e494852c782f65052960cf8904c23af295ec6af1e9549fe3c7927ea5270d747a250d58ad6551486a9408a5230d841c4527f8822298422a89ce96432c8418547718ee239ca844c55f24553f6e05c828f283d2ce62a08551088d23de0bd855f069a1f6c1bf88eb0326042c07e88f691d71f3c6888fe710b22ce2474c27702591c867ed858c88b31c941a7908888ab49fc3908a4d08b2298c47483731466157c2c58775294a23ac41488e710be27f452b8555052e12043b985930d0a216422a86c3209e1824307907b14821b9496148eb94660c1c2c581c313ce0d341a28e6891d328cc47588e90abe162c5338725221a0d3c4f3837102e2217c17d90890302060c101858d2456009c520956912e11166390927f149a1de451988eb11d2157c2c58a670e4a44341a789e706e238bc0b8885f14ae0bec84485430aa606040c182032582009c22c8a40a4ff1c843c6877d24fd4a3e8279480a4ff298c533910d13ce473c8708970a4f705eca04526d90ae21644068d110067413c01952698536503c91552658cb21712056c0c30816062407080aca02719bca9645bf8eae16fa5fac5e317e939e623780749213404c4574721939e162c51187211cf229947de8a3313ce55e453393df0d0a1de453186a314ae12044844e798b163ef439d8a330b16070c4f38e79294a299a73cc3650abe0fc41a88e79067a39a273cc15d142236f41be8e69059639e2390ca4d0f0a1c845324867870e219a390c7210e3a1df453347218f1a298c390885924ca468a390d04f0e4149964a78499090229044b890b914ad496e0e08388a20b030c88250e98a2a46227e4d4090a6e55127e3cfc90f3d00ce0bd8fc70ad64554890922f21d200ca8a3c40f064d20de345871d0ace198c2019147106e2294934525586a62562927c56f21ad1ed60eb81d90f69308e61189c6a493121c95e5227826200f4097520d9296498409851eda3da164265ac36b19693cbe074840723d132d634d926a8d23379c7a182c51e5d096665a8f150d22096476251fd9daa3d4412f8d889c83390471382531ca9474e8e98ecc9bf747d48f882611bf547d615d82bf252547ce1668f38983f2f8460f82c518712f8e6108be3058a30ea8f8cd491d3e098c75b4e9da5224a3a695cd2b19160aec15f8e9ca3df086467051e9801a)) (q (ReplayFast.packedGroup 6 0x25e21eec4d7105e0f721efc351029e56220d0c4dd05c5044e242851d00da484430783df0f890446321809700d60444537806b012e190c08884d306f229cc4bb811302ba285c0a78365034206fc4f683511b79068686d8829259a03445018a5d10e64f8a089c9770a520de483181bf13da068452e93fb14a602ec93f41118aca14cc08889750f3a2854673811313d620644148b7b14011e764ba906313d605dc1a88fda82231c741bc879d10ee0a6c45987c3022206fc4ed89e3267a449428e89e082231c742b290db10524b3406881110dda4cf408988a709f222dc17f919d0d1627ea088c29b13e2283c242868b2382205c3e08889218e044411986c28f8714a41bc9063037e278c467912527f6256c087479d8f3a25943768113208620644b093e31052258a3ced06327922584a0688b28a6729c44bc829b06f2199405c88f10fba2064a2b834b0a6628640a786ed163e4f12299c97920c60aa483081bf13de40dc0b28177033647dc72880d114be3f8c33f410f8536199405c88f12a8a1e7486a814d0f86222c456814f0fee09aca388229021d053605c8b1f2a89044e0a78532821f02e4362810f029a044a2bec2d120a109a60a78a18812f290c44e8529012e09a45378a2902f60d3c2be89ed0fc34cb440b94568afb1c9407681bb14ba42bc4a2857d14a509a62b28269069e1f84aca89eb112f55c41cd84fc8afb15f445b47e1869e159447a4149869e1c742b290431a1a059c3f08149200109a62948565144e225c13489dc912f03b40dd8a21215e225c50f4a4380d629cc0358a71012e22740358565145656544f7829107b5227604b889d14862f965358a291f7644344f68b4982e22c861b884589487159438e8a4314d2146c7dd885710b220346888a2702f60d3c914830d04aa47aa573c17510bd290e38e8a431f762164827954494871594512834f11eb0a441de485f86e2217a339d065116219cc3b3489d80d629c4539806b012e29b47dd8859209e535c515418f8aca1bb48229218812f025c0358a73031e0d441b2889d06a205dc5378a03052e5624847814f02ca418450b489d82ee4f2498d8165033a1f7468887e582ee22720c7c643012e563c4f640978c86333c2b28097031e1f9445995710f3e3ebc45b47e5ab1e27aa0c7c18f04d30a44459418fab1e15943f289d904d2063c4ed4269852e0d9438e958f0a520aa483090370cca551445788ad0fae1fdc44688f513c6225c05f941513ca09a40ba84ab01de11a41238551066d23d6ac788cd096a02b489c88a913ca559c34589e10c1e1afa3f2d58f0aca1f543f289e3267a225c28e89e5226627823f2c3652b1e4f243ea87e515cd025e0358a7100d6025c321483186ca0de40cac34920fd025eac789ef02ee23d404b8a19140a43ec88193e2812f563c4f781770b020d9418385650552418481b829102ca20c447f88fb14aa28143328195282a02fc3ee809726ce066c342847108ee03442368a5e90630d94ab28177199e14a42b284b5015a22a450286652ace292428e860f2272297c23e83bb0d8a222c4488d11209e20c40c8911d0e7d23d61b28ccf27921f5452a87e58cc60de41a4867f1e9a3e241bd8f928fab0d9485d82b5263605b4ab2900503f24f242b784b5015a44149308243047a47448a48409088d1e7687195448c8701ac306c3790f25182e0c2836b036114ce3768c62884b2c841bf439b8e4605dc2b2880f209e0c3412e8742832b02fc33285651a2220d482781952a8a1cfc29984d7084905362b2853702f21d0c45788ad0fae1fdc0c6826904d605341cd87e52a29099e37e934282a3146c8f540978cca13243e787d51a221f643fb888d103222c435f83810e7e190c30682290c161b9c133826b0f3a025c0a848f386ea3642478cd11209e4bb246cc56f093e44ba46bc3751ee122ae2878fb4901310ac21c855680d71de403540738bea01ca3d1c59513d227b44ee90ad27e919e60ec80130046074c0ad82e88b2b146c4f444db8d4601d4842447b8b0e1a7413d9085210606dc38c854f0c5e464222dc29b052e264a1edc34d077b0dfc9478818831f053c37693e318c6206203bc14f10d901ae3bd807708f6159426d851b0b222164688806b13d624f44ba406b8a3615942c883730eea165433c88ab0a3615942c888591a2205dc0c7849910b620bc82788570af60dcc3ba84c911ee446c0c9924d11ae236c46c88dd1452052405780b1143e190c22d93c70a821c6c2a88741102a1d0c37286eb0dce135c32d88090896287426283bd08a20f6c3d1806b0015116e34286a308b62882455d0e113b9202629594d90e3119e64b0897711e2259a2cac51b0aca164442c904f1a224f7c34286a30b2a24f497689ec8b2b146c2b2859110ba22344b793ed12ed136e03b847b06e60de40e4897313d229a414d84db144a0d3472444db8eea05dc53493df0cf21a143518a1314b243eca3a87ce88f701dc1bc820183920ddc7e640778ef601da059c47b148901de03b80b282d31c1437d90850ee6080414340778aca05c41ba8775217e01dc0b484db0a36164442b8859101a3444827859514de289c0bd92290e461d0c17b87d3853e097418745958a3615942c8885d111a0dd43ba817128921f4c47c80eb294e20a497e88d314ba280c5238685090216523e9c51b0aca164442c904f29ae) (q (ReplayFast.packedGroup 6 0x1bfc27791b70a4a40cc8ec9273026e182a3e2c55f0b22147c52447a38ae63034928852509962eec1cf84ff28d217149ff917a89ff12cca5f43dda17e1044035837907ba0e6c29292510ae629b45158a7314e223f40bd84ff10be0dc497e818114921c463b7927289ff157cabf8707028a42740c8872114910f76208806b07ba03ac2b9852506ee3f04a5380750c8615540c187730d3a094427f92730dd7559484344ff8a4a132c27f46e7a322235a2cad09d0c7913fe075957f0e0e055c84e827f00ea16240ea916b23211056806867a87bb1154530439b88aa2e8a181c3512ae222cc07e8fc71219068603a9262833b0684172418f8c5218743668fdf2a96499204bc31506320bda035c0970f02025c3c5819d031e01ac1a885650606289444b8a6a860755e45f2406b831e067404b806b14561e2c539834d0aca29b47dd88eb10b20e6c917418f833a025c20a806b13de27741a7818f0f1627644ee834f13da1c742b287a30b2a27a43728fbb20d655cc7759067226e216c890822d045e13fc1ee89e0831f10544f6818f012e082c3c5830313d1067604b8781012e105403586e70dd61c447dd885710b23f9c68887c502ee55e41a8819d02ca42dc3f247c59f76216482783790b16070c2b289ed13b201dc88b94ab13b61b943e182891dd51f0e49982a9119a23441a591432732081438c86290b8a0934004471180d6025c20a86e70dd61e2c4f48a6b13fe0a2445946eb8f1629b44f781770a360de40e185651f7629cc99e88591432281468881930dd60a24a2946eb815e0d2c830816522de02e405f80d112f2504452a46e7812e134c31b87c286073eec42c904f10ae419428d856513da233c465906d20ce1c7467994ab0dce1bac18187110ece190443547c3a9420d948ff915921751f068218a6a8f77464407a8fc08d0f099469a46738a9e06da000c59f24a6000220ac0970f16105226ec14f0dda55dc0c64415812e1e0420a44258c6a14ac81c441580d6109420a84dd17ca19cc28d93f500ee2d245034673942628941a7818e89bb1374539441580d6025c21286870aca1eec7dd8859209e2f940b888a316423eec42c904f17ca1a4c32d871d1a2215fc2b284d309920de442f854302ea20cc0c88193028a02bc20a8673143d1eee0358097084a1a1c3dd8a2488d7100423547bb82e20dc441482f713fe0a7c14483ac8d13142438c468794e6159426984c906f228ac536817b0e4615ec28d93f510ae216440a8d11209e48bc890907b0e8602bc20a81450dca295489b8723209e1d0c32d885f0a8619ce1a28c608c870de442f44dd943201dc53643e1a34a1c042bb91d91f7e189438c4111852a280204bc0970f0604421efc14f14290446088806b14e20f841ef842514d21eec4f5442586f23ef21f0c11100d6025c538867307bf0f7c5138a69221a27aa1efc37102e2289c22c8fbb14d10eb60bd8725069e1092089c09115d9044604b878302260a6c04b806b0c861a1c1d6811109ba0f82088c51b09a6057407c837903920a6c2b291eb02220d444ed814f1b690eb603583ad13d204441ef8a128d0f190c089829b00d615941bc86870d12146c7dd88591a2247ac42f817521f6281c1a78a188d1301ac089868701f20de414d884114da28944388a588d0f03e4471464382260a6c04b806b0c8619cc1f083ad09bb146c2b291eb069e13721d6c06b07590f861f08a6c8ce7134c087c365021d190e04b811301f21dac1bc81c906e205c442f934b05f61554137907f0eae3e32155cb0b27c62cb20a8c37105ee0bec15582032b25044e04b8783022601ac0a883ad1f76218c40f83e109ba0d3ca2b44dd9f76218c40f89dd080b0d44a2b43e19f76218c40f8a2b13de0d34a2b43ad944a27a4536838d869e1f820a8c113012e01ac1bc885f0302060c2aa855302ea150c0b88371289220a42b281511f76216442d885d1a2220bc446819321f602bc1c6845912ce23744f98a07052e38a417d8205282a287c97e8fbf143a313c249860f094648d4361438d8a3605c41b89449105228ac4bc8901140a2864714870105f60bdc1018205004e4b1c52a8b4d25fa3efc1678a49089a124c3078395075a0f8431e8ea482a30de442f817506e228944b98a6d13fe0d3c39280eb052e0dfc6d988170d0a20341868247050905262bb909a8227025c035878309a6044c148814911c60d94087897312c2484c4b241498aca134c85f8365021e05240a789db14260d440a8414986f2070c2698311029227a44ed89d91f7641a49f1431186a256220a4d3c902ba36d2089c3791f7a0446269836514da27bc9098a19021f1c0487e4097821e01ac08880970aca289c0bd8a71069e3f6c4ba410f821e044404b806b0aca25dc514817b14e60d3c7ed410f8222190c04b84dd0292043c43b829b0e3a15fc2b284c902f60d3c6d993fd283e0dfc34386890d161b9c37580b1102e203440a8311071a1012087c29b116621dc087852913ba287c414934b27f644944f980d11442044c50e410f90ee1c741bc81bf06e205c417b882911b6287c33994db1442121408746738b3627cc0478a1d092e36fa299c71d0f9e1f64339414989ba044404b8967069e15941de8883052e20a40a4896089bb1374088806b0a651e761a689ee8a6728ac0bd872321a90e86224844b0742465a26ec09700d6) (ReplayFast.packedGroup 6 0xab4a0140a7801601ac05880a701762cfc5d08afd01a61de45d140d38ad605dc68690430f3e0b2c85e40a780d602c4005883308aa21ac1bc81c313ce299453183790f264f7c34283690d1a161c0bb84550822157c24686630b26216442e8d11209e22340c993630d7a02bc37286090af21c6483f85050a564e6418d8557014e117c09740b1801601ac0588a61017729944f395790ef2299a058c06b016220cc4358454816f0a5c1ed40b186f21e4c035800b14c2115420882a906f24f7c1b490cf0386450cab281730c061ccc34e86a304e209ec03a8337210621f49a180b1097e489a058c52b0cf21c643179084801702ec3c1806b061602ec00580b101a60de43bd92d310520dc405b834314e628a45018b0b142d04462658e3081a702ec058806b0616002c069878b0ef64b4c0058529105202dc0a3814b069e511440c837f053604420a5c71d06e205c42b5856d099616245038a2713e621dc17f8a1f114e1b946179275213a3f0417e80f52321051e5158a71140a2864ac693e281a702ec3c580bb0ef615ac185882912f2259c4ba834f11060ef205bc17106e2512438387e502ae4042058c0bb0f1601ac18589710176002c058817110520dc417b829f016e0a6c1d68a22816f2d444f88b26816301ac0f580ba8017002c831817106ce5124969856d09960614294858906f24b3405883a5226a0d2482f40b1899614a43e3400b8f1625c400580b1149a299443b8a62816329944b8800b0162298c912906314ae2844242882921b627f4068894a816302c424f840706d603d487484688163298c4b88a410536125c52b868b0776436c41480d113fa183c3d3400b83d6236c3bd906314e6002c3c58a70801715ac3bd8a1911fa23ec47f856d25a6132c0c285290b120a6c4088a55181a18f4524849702f2205c40c80b7107e344482788cf028a051c0a590110dca1be439f87411202197c32e85370e361c7c2f98193249e21bc0588a5f0016034c8bf41798b12061447e837f069605c446540b7a5a623f42b5881114aa18f45248497099615b46068a1911f623fc2948817103220fc688904f18c6233c0c690eb03221d0c37285d10dd202dc05881790cba40446178019026e145c43883b90796297c22b85f301a6214246dc77b12f1232e43887c68c7b14a4257839f213a1be438994bd120107ae3bd8a6681770c2c03588e303d60de446d863d0abe25c422a80bb09ee21646889229144518f631e83790392298429285750dfe49cc1b892568c7b1cec4a9863d14c121063c08b5483d7238c0f5830b00d62104521852506f207240b8837124ae41cc465484194861d841bc87070a4a132c2c4817106e2210417d9191226e1e4a3ddc7bb1fe52c2e1a782ff1f052bb615e881295cf1494383957c94870de44b88a6108aa2b9c3ca49f1852a0eb24adc4f711e2335442c8395028a413caa184f09297470440b93e28c870a6c594439b830a0dac4a541eb861601ac47181eb0c860e6a46dc4ef236e01341c7863d11b50e6e4b8877507362e8c5a9817b0f2923c605d90cb09ed07ae18588e313e2256c521897906f2072447883790686286441481ea91e305c42c48ec711e229549a9957f02ae0542521c95b14d927ee85284da93e3238c185806b12e2256c1cd8ba3174e2d4c05d848f2006468a4adc379061608024a5d55501e5238e18588e2921b1814480c4cb181a15cc47acfdf2a7523c605d85690a4a13dc66a8859028a344441a904f249a14d429b8fb9072a13c4372874114e5233e265853508022f5c2ab4871a1ae51b47ef481181763db4a02430bab2a0c2a22cc34f0abe1c94ab9809087bb1c742af834f006749b4ab98ffb006622da185c06b07ba42fc18584590c87204427791b7009a433432148118a4a107c31ed1b709de1bfc2ba8525099616240b88e290e3243fc3c093530bc20fb488985c50c7a45045a6840905a2468417c818325e111661858459119d11ee292901888b30c2c29284cb0ec20de438387190f2644dc36686d702e216240758371050e49ac8c844138dfe49ca185d0bf14c2288c22a817106e215a41a787252ae648a4208817b0afe116417b91ed0b260a7c27a841310220c2a1eed59507ba01ac23d887114ce13bc8db804d0dfe1494265858902e21e0438c90ff07da17848d4863c91b7433442f487188f601ac43890bf14ce233e1bc81710a4a03ac1b8885f1f82150c465d2731fe60bda438c3dd08f621c40358a670e0e14941bc8719226e18a4873914090e30f7466e847b00d621c42928a6d14aa29cc53888b5891a164c42c8d11106a413c45a4871974e0e6c5d18ba5091a4b742c9447b8eea1de41bc887108f60dd4346877302e251242c48ec70a4a03ac42f90871f82150c939469f90320df223dc52501d60ddc473807502e2512446988d705ee1a7c156847a916b4d8c37288978cc6225c3a148a388d201d244ed1491169225e89f90eb072a32f2439c289259e512a438c3dd00d620cc52690bf10d7298c5328fad144520ce0358a6087bb058c03583dd08221de4419839a90b72eec276909c906703ac22e894b0a4a132c2c4837102e2512497e87c68fc33fcc93a472183aa075c13f43dd80d60f743f084110eea0e6c27794d5028a29b45158a711492157c39080908fcb05c40a847e18aee10442c483790eea0614396839b0996)))) (q (q (ReplayFast.packedGroup 6 0x2e8c0bb80a7164a0a5c1a8908f211a059485b8b4e814f4f241c68b4e811f002c03580a70162023c06980bb0ef2051c0c7817f0abe0de4539835107e20dfc05b8295140505fe3bc81770f2a55e4292817f14322954502865d05fe0a5452f83810d3612848af83bf103a424c3e2418f801627b4005806b014e02c4047814701a602ec3bc85250abe05fc4f7895b13c6276477882950702206440e904f2126445c41086e5223d05fe1bc80b6828f034c3bc8961069a25da05dc0bb01a7023c4f4877901a629ac5368ce71425034e4de899b01a626ea05bc47b0c6e52a2047c379038a051c0c780b70a4a1c1c38c91370ef218dc047817f12ee280c523829500da330a0bfc1772af21f1442c8d1122360514abf817e816f05dc05b418f828e1de40f589ef12c227b429287070e321b3436b84670da2256c46683dd13c6063c4ee430385524d741b281d50de507ae4b8845516022c0c24786692191051e4f48a6b0ef215ac4b9830314d902c600580a700d602c40a3837903d61e4a1a6d57912f107ae1bc81c5069a05dc05b81eb12ee157c346845706e629ba0f5c3a503d623dc2af868d238a289c346855f24d20d2c45e8a2083d74f7c2af868d238a05dc0f586a314b507ae1b485250d1a07ac1ed43a58d1a25d49e3852508be1a8c03a88bf12da421c1d2434d869a27b44b083ad13d6157c91585d110b21b94827907b13b90eb6346855f13d60dce9ef86850a4a0a6c915849910ba223436181eb8c1218bc38c414786f21e4c058868d00d6002c0538a6106f207140a381eb1752254c4ab829b278e1a8c8438b9d2ab2121472641eb80d6002c05380b113d2051c5308379038a0fbc534856b10224f7c1b486a300ea1bac1d28a4e828f029c4b940b18016029c035814706f21e4c1d68177016e07ac058897711ee28a2058c177016223dc29287070e3218240f58373144e0f6e2af829b245612643e5885d21161dca058c1eb12ea0dccab287070a4a157c4b383db1106230405840b7816e25c21a6c34d16010eb64f6834d12c207ac4f583730a4a1c1c38c86090abe0a6c915849910ba223436186850ee61f2c0bd89dc869b157c4b8845510222bfa0a3c3790f2629ac0a3806b014e116c53087070a4a15ac1b9865f069a0eb43b98541213e05140b38a68875b0dccab287070a4a1a8c3b68075232602c41d6864302ca538a32fc1eb1449116e4b888c51376230c4dc85250e0e07ac2b5899f07b602c422d465d8abe52dc42b88592396344482794330e81067e372902282ff25e43ca8a54816f1e5422a40a7801601ac05380b7033e05fa0cac0750b0a3b1a0bfc77906f2070c0ca817f0cba157c32f957906a20fc450190f9142d197e32e8a19140a0bfc539865f0e263914731934704624e140208cc48cbf286450282ff0cbe42744398a548cbf286450282ff0f8a197c431465d94da284c4ff8a6b05fe34320bfc37908f61b9432e855f02fe55e49028831145105fe2af863702fe29cc1bc883103f20d0c515824320fa49b404287c482ff05fc4188a2a8cbb1f0453641958ef206544f489ef13da2764778865d0dca445c458865f903e0a241c0465d8a4a1c742af89d91de219740a284f121460e5429a89e28cbb276432f865d13c1197e84e887313c5197628f93f510b2218c688904f103e06343498263070118f6239917e832b1de41bc81c308f61b944f489ef13da0de4829834b0329067e00580a7016e1de429283790ed61c1c38c847b226e070c31486d70c7a04c409980d1015e197c0a2865d22da067c94b87dc833f05dc98a819e8cbb0de40e189e913de19744f6465f8e0e1494abf91bd09e1197638e855f031a11643ec957311621a4c3e189dc8c7b132c02e901a8a6b19a405f942d248a14d49e7445f8abe22d21d6c2fb0b0e149426586a3210e136ca4d9190861708dc13f40b786f21e4c0058379038602dc053845f075a0c2c22bc37906864f94514430b816e002c053845708be0eb40bb855f06162854513834d02fe23ac04882cb15d90c2e05380b70d1a0c2c317c6f90e0617ce1b985f3278d0c2e05380b70016115c22f83ad06f20d0c0e1852506160dcc1d28e69069a287a2f9d56509b50c2e2af830a88bf115c4f683ad13d61a342c385d10dca1be44ee8fad26fe117c4f145d193ba3eb44f183a58d1a4f1c35180750a4a15cca3383a488bf1e8c28f89e088af0de40e189e9075a0fbe1bc834327ca28921d6c379038620c21d2c68d181a527ca349402861712342c988591a2220d48278896816f0de43c9800b06f2070c05b855f014e0eb40bb81eb074a28a4537834d0fb60dfc185941a874b029c035800b016e14943838719075a07ac1bc81c30abe0e94513834d11d649b4917809129c2164c05781450a3e11c409984f107de29121d2c5250e0e1c642af8373061655941d2816707b63eb40a28297214627e21d2c1770abe23741e588591a222f5c1d2911a8797164c4a7848d288228721d6c1eb13da1c1c4ee89eb1f5a278c84e957f13c20514a81894e874b05148c984f10bc2500a05bc0a70016051c1bc81c30f2629ac0f58a69061615ac51280b713fd0c2e1b995650e0e149405890bb20fe0e3c16884f083d71c1c292871905520da49ef82f52aca05e41388b2b0a863c020bcd3430297136c9ef4147801627a2058c3730e324ad431290bb2152) (ReplayFast.packedGroup 6 0x2c504818d0fb222c42e8826b8f0628e20a6c00b0f0628e40a68cb30f1628dc135896902c612ac5178643146109ae38e9545115a1fdc332800b01720a4c135882928b905360dd800b12d228e41a4856b0e3a053451788110adb1e2c51b414d801628e42b684cb0b061e2c6068a370cca43540a68175028a10545dd869b26bd1a7e00580b9017e26820c6c00b0376063405c89688d37125c516469383ba183c76a87131d9d0e9633483a48cbf29b43c7865e8d1f49d4939816d05ed19e6443932d1c2a229416291168cdb15ac0bb8199001603e40ef8811037e28c49fd8a2e862f0c5c18d82f68cbf002c51d465d8dda55dc87d41df83be1a2c8fb89b70a06210c45c919c85a70e1c83a907324ae0b4c939465989962432321c477106d18f615a91288c5f002c51a45d18dda445a299cd771e76097c75e445b809211120d8c16b030206c20bfc407094603a40bf426784ce3f3c2bb8fbf23b24ef422d870a8a0333ac07d8d9e89fb094c12a8e1d240634d226fc0cb0ae637ca250d0a31ffd11ee25b86750db1119e38e954488bf4174512410f8186043a22dc7370cb1116607a8cb488af351c20fc2631a89105e08b91e68807461449543ef84e6491a1f0c7352a950f7608a893687b70dc458d43d98d922f2a1dec031082d0eb63f18aa8854b012415243a7aa12556a1d2c56727950e6ea1f918c806f00dc33641ff867207fa1c6c5ed09bd0e062e78d2c86fb0d4c27e437383ae557a1a6c56b12790c469169551020240aa16fcbbb05be4272181cfdf25564fda16cc18710fa498c0fd828685571e74515429588a61a3a089c56d185e061c0b6811285134524488424fa2d60e6a0f5c1570755044e2b685210996160c9fc92750225063e0fc818f241505fe882812c828f24cc0a5410f896e209a058c4030c79023e1c883931cf101aea4f8f948017023c3c5800b011e01ac08780b1028e1b9437f817f208629ba0bfc77b14e1051e087877b0f0640440a28a7114de05dc2b581910f9e41943cf40b18016023c03580b1028e1bfc087852902fe07ac1a881770ada280c14b83112a664d041bf908f028a1a1434580d1102e206c27d85010a064c8452e9065105e0e5412787691fae4582127c3a70756291c529860f07b107ae0bf810f0dfe1c1c969837902ce0d0c0f5824f06a228a450b908d1c2a4cb440b837d057a36ec389859b1c0e1aec702424fa8d2304c16c88a9186107ae0fc856d0a52063e7f2927d0479059e1b2956502cd05fe3bd86ff14e5044e499836520b6044a0a3c08f00d602c4005810f028e40440a282910621051e3c1877b14e502c6005808f00d602c4383877b021e1b94821817f262e410c2b58177028e28645158813288a0af434f4147828e28aa0bfc3652aca1c1c3bd810f0dca410c0b3817f1032413c9e2417f94324f8c502416786ca1be438392d30ada14a42c181f9200a059c990817f031e1fd411f418f8c4a02ec8d4417f83f215b42948fe5009e08f20b3d31b02da07e4383856d0a5205647f2947a816301ac047800b021e40440a28147021e05dc2b59011028a0644688881901624cc4026877b25a615b42948167185e49d409b8c31216a0aaa0b3c1770ad605140c880b10e322cac51580d386ca559406941478ad6059a087c9eb021e1e0c4f641139fbe1d742e2410f8ef6043c2b68529028e044c3728713222e22c440f818f070205fc77889d8831f051c3bd81130e26043c2b68529052e27640bfc7f523fd044e087856d0a5240446179275026e0a4485a811313b9051e3bd89ee821f0a4408781d52aca0d2c1bf935d1032511448c410f852214a42b6870720224b4c4f787070e322cac08781138ad60d3c1de410f8e0e055c4ee80d392660d949ae8f3f040a21f418140bb90fa2402058c3510a6622ca053c085208d01ae047878300d6002c04789e70ef62994053829114c5029e4598a66811f023c3c0808f001601ac05380bb01a6157c3ba84ef028a043c058911b1a22216453883512aea1f22058c4ef28d246dc1c7804d182622a437f855f0eea051408980b12236344440c885927c616441e584fb0f920d4498d8a048163157c3ba80b11431043e2779469236e0e3c0268c1311521bfc2ba852524ea1dd40a290b5021d034e05380bb14d213bca3491b7071e013460988a90dfe15d4292927513d21dd40a28a6d06220a5c61889fe8177279c53087750abe299c53180b186a20fc4a2b40a78e02029c2af8775016214942ba84ef0e322cac0a280bb01a6043c0898a2b06a2051a089c55f11d60242087c10f13dd034e380833d05523f1205dc4ef02ae051429287010e32107c8db855f201e46a406980bb02ee044c1a89205028f0fc4a2b8a268227157c7f487c48177149420f84ef028a02ec087c45913b9034e380833d055244041f040bb8abe1f14496885907c2344408940b1814e1dd42af89e714ce48140878a22814f1cec4a98775014e02c44f484ef028a29b418880b785220a2450040b186f2070c277815502ae149438087190aea2cac8db84cb235202c438085250e3215d45958625236e13bc0ab91a902ee05540a28e2914da0d4418893c9052221044aa872509fa444c5a68fbf101e25049e98d3e81631c0438c862506f2070c714876b124a474488983e1169a3efc20489412342062c7da824f1891029e3ba8b9f15fa)) (q (ReplayFast.packedGroup 6 0x23dc14d887108da1b14148800b06f20d949e481bf224a330c724835100da25ea362c37906fa23da236d0630c7d0df639d834485371dec47b873b06f21e2c14d8349001621c4aca89d70016272c38e875d06da22948279065001626fc4e68351095603bc3b3837d0d0a0aa41b2903708d90df6005837d13890a6e3bd88f7121a23fc48b85290016275c4e5895f0cc61d74248829b115a2234362860906e205c48248718921b1dec47b873b06f20d0c47f8917121a002c4eb800b06da4b344e64917801624344df800b13ae257c3ae835126d1243600589ca91ff002c3c589d285570d3c15548fd85a242ea47dc395106a413c89f47458d1612143a2475d8cc61d7247bc00b11df1e0c4ea412b81d604aa476c7fd053923ae22884be918b03d40e0486390c6231246dc5a711b5238e2f4868091bb1f2c4dc48db8b621a020aac1552069233e7e081c2919b245c25f4473971e2e445cb84731735232e78d8ddb09ae3c92462cf9f19fe0f547cb479f970e1e7a07fc8cb118a03fa451c2551b010e4e0b5909687230e441c988a29197232c68a40ff9b3e03fc7a448cb9aca04146c04089802e0222462c10b01fa36a2461cc2718d6097c5e748bd8136467a106c20d18d522e66928d7f09ae3622409cd25057a35b23fac8131e963cec1198cea82071fd40818cea905f003400b80c68f5b1eb40374501905e140245acdab04ae3672459c04721ca05641d448a7813e487a081c1031e91206e40d8e468fc30f543f04897824239c244ac5431a81221e02a8070910714942958ffc90ef150481248738a8246d2438c00b13a521be588800b151521ae5be800b15ad06ce0e481b28d8f178c80f4211892e2e22107c20f0d8e3bba107c20f04223a3c75e420f99a6083c67b486390c63e641eb8cfc90c70f3c1e88d0090a3214475782bd1b9d214615d82c71be9210e4218ecf19a608cc75e48439086089c1148d0090873e1c1158cf6839b132c0e645018a023592081c1031b3d21062b98b2a907b1ce49cb93ab0dc20b9c9004837a2d606da3fac7f519fe041465b481b90363652419c047009e1132418d13125ad01c60158070841b08345e7482f905e32c407e8cb6905f04040838d14904f190414a4821994a324426b8bea903704046634813902634041168f86902708c41178cf6901f09847d247f7879a0eca3edc3d50fb51fd608681011b511f960eb8fdf29f11e660928e70810f014c08180d880b7010402d8235010d0306015809529fe1e6406047e1a2ae1bc23efc3e91ffd1f7635d8ce08d971b2c8df47db80621734748925325f11f163e287cf891e2e2a3e5c92713611f2635492f68f8f025407f87b68f8b1f1424693708f6f0f3c20c85cd0f6d1f164d88493134d1f0e2f391bc8f8317fc88c47a7810a490c31c925e8f4751ac558479fa58a2e342448b928f3b12244d7406d93c201b44ec4769912a155a3aec567295517462e88ba90cce2e6239ac2631b691c7e05c80bf13651c6e2d585b90cf51bfe32a87388de743dc6e382531df91bae0048dc08dd315acab746a39fa61d7ca7c8e988d0f0564866939c8cf30024738465f9c8e34d412f8e1c8cbb39c43438e1c8ba319943348b96884b098c699418f84be41da089c1131426063c21286a30226197c51285d1252227a41a987850cf229aa2e8c785068d063e21286a30226197c2e8958513d205dc0c787e30f0a1974535418fab0a27a40bb88ed11de14943c28a6b0e3a1ba4a168a4f0ae602b40c746e993fe07743748bf503cd1ba63c68a69051a3a8a2e8c4250d46044c32f833b14d615ac38e958513d205dc37487e3029e48642e884f924662294457878d20ca1f5c534876325121a2c52790b914b11ba6ac289e906aa0cec535871d0dd214d43a188a51fce4c6c85d8165063250f2374c525067629ac4ff840303ba1e345348665051a3a9c33f952f0c8e3aa42b4d48d0d16296229ac66509b9117e2d59020884b1a8c3c2811308be293c32f8a6b0e3a25cc92288af107a247c52c86690ad202e429a8811285a0e545348423084a248a22fc11312e61a8c32f845f0dd205dc38e90d509bb1e34534445f822625cc35189e909ba117c374c78514d5117e05c811314261a8c37487e3029e1bb460b845e8dd31a8c292857320ba0d7c0b882f724ae1f8226ec11312e602e450986a30cbe1e1453586e909ba1f8a374c573022627a4292897301721a8c53586e9144a0d7c0b882f72b2e30f2374c11313d230342b984cb0b1225cc35192770dd229ac53484150cca0a4c7ee8f4c8dd31e34351c1130c5d1a4e18c8d4e8cdb128c203943921ad044e3c7811285130a24537866914a10a26332866714a5059e4ed921913d9053615d8d608227197c0a6878300160d24089878b0cfe06340b38288874b3b4415d8f6e8513002c504815d184638220b3c17706921e2c33f800b031a0a247688a09147228bc05f83a525120b1c7c44113869205dc005878b0cda1f7c50488df147228dc2b5871d2a8a197445288af14664cb43eb8289143606440898167028a1b944fa8bbb0d2628b2336c78b0a5219b234dc13b251519b60058a39146e19b44b44643aaee0d320a6c14d0cbd06360c6851d8cca199c5b6418d970619a45b5414d8016277c504814d14660574611818d0f0628e41a492190a3a1e2c5168a37224a199433f8e08831b) (q (ReplayFast.packedGroup 6 0x34dc70f8e5b05b64ac436d82a71b7a200c41582d10f3639da168c43f049107ae16f81650347002c4e2416585a20ce44e382d1067205943b281a312d2277c321834d0dca344489b88ac82cb0b4419c89c70eca01b416883390386068c38e855d13be237c4708177055241c4a16834b145e41849cc84b7015a059445485d3244e07ac49e95828f47062416f8a2a8ecb418c3b2800b05be27123b2c2df03461e344794503988a169469f83dd07fe0a0a1e5c80b0f5d0b7e18382d1848e0d1214dc8a51dca22ba123c78d034701b41e58a6b079601b40c48a6d0796068c4a581de834701b40d183cb14d1068e19c83cb00da289449283cb00da068c3328247114a1d74a40873f1582158c37287e30a4a428c60682df05a20d7448f88fd21820bd2123c06d265a29fa0d1c3cb124a05ec036871d08ce22947f3880d20ca068c1e5895283470a6c3b3876512b2091c342850306ba1e8c14280d101de068c57d495380da0d4c4f449258796077c1e58925129701b4317492580da0f2c5348339079601b451283cb00da473c4e887a38e3a01b40bd90d512e514be1bf83f1902e0fc47f390650a6214bc9954465970a002c57043cb879611943d189d488cb0f2c0c4846514e60ce451489d510e344344f6446586be05c417b82cf05f60f2c1c39075177a06d4839817504de017c2d28919015e1f8c2ac8fbb10b234440c989d487970f2c232860d90e228da232c3cb0672289c2ae8465240a0f2c1c1838713d615740b89073036a2ef417d826f00be24643f18fbb10b2413c00494aa87971834232818900da0f2c3c948f3a0c6286a1e5c339138a1c742ae892d2a8a1f8c457870721260f2a306c18900da1834232871d0aba481447989df137e24940bd870729ae50b445789e30fae50eca4f48f382e223cc1af82fb070e41cc0da8bbd00be2464492c92b0fc524669a9819515cd23ce0c4806d0f251196232818914e111960c4846d031223cc2328339145523ce0c4846529ae22bc3eb891911e605144eb911b13dd24660b8835f178a23cea6b88af2126157449585930fc61234abf8a5488cb062451d437d828a0da6a8193f485d328bc4928a2c83bf01b44e841898ef223cc1bc834500da252c0e183692aca0aa49cc90cf27be1ccc18382b92792119448c80b7031216b43828bf51c8a22a438c82e907fe011401f837d03bd252e4798379110124f628d8b5e926f052c37d8178925b156433294851f7523ce3be88f29257412ca6b48ff8aba40fa479d15311fe01b44fa8a1b11e60aa41b4873327be450c0e19399123209c45fa934707fe34fa456c8591159249e33280bf091a46aa491c4930902248c5164925a112163c4b484811247431451848ff8efa23fa48fc707224524662f9890d8df6464a47fd3c9068923be2838718915b4fd428f8a2c910323cc1a2481189ee211427b848f10b220d49f447d58ad61f522b3c56711011f5684488591a22413c7e447a3801628e2362c14509de308a350cacd00162dd22c0caf700162a022b6c34f1b6514e63d18aac874719fc494437d9a5e099470b430d99d20be214dc725061909ae5d98284831b1a848d9406d8f1601b4438878f00da15b2044c00b137d01b603687830112002c48689d480db1e0c044800b00da26fc831881081ab12d4224408984d61e3c4e3858b074601b43c789df20c60df2036c77b011201b4005878f11fe23ba044c06d001623bc036800b13ae0d441be86c502ca42da036c7830f1e01b426689c680db1e3c4e387d50ef61e3c0368529011225a406a8a39147605dc38e942d145d03563c78a390f1e333c0368a3b0ad614a4857856f02ee119c45288af1fce41943eb870903220d2c0a289b50e3a15ac0bb858111be28cc83080ad099222a429c804308023daa044c1990d4e03e405c81bf011219fc0c694de8113066407c81bf017244949fd8089191a43b468980d505362dd23eac78f14720df63c7837c8d7f379c7a182cd1d4115fe579800b14f90db64ce800b130103b64c5800b12f501b603680ed0afd0a8e882844883bf39747128ccb1d0e1b6c1518d1681db1e3c0ef806d0f161dec3c1836d02c628dc0768a3886db077c3c5877b199e162c08985290f061e3c03689df146e28ec51c81770e3a0df415484670cca50b445288ad145e3f9c832888d06da1c24516834b0faa40dc4fa9139051a183c518868b0d7d077e036878f03be271a47bc8291505077e2c5877b022623dc83181de91ef1e0c408c78f0689077e036878f03be271a14dc34d0fb222c441c846716de4fec5bb41df8f1e06fc3c1878f00da28e43bd878f00da1e2c14d85290ad628ec4ef8969102205dc51781df27f628c231fd5211cbe0b3470c457f8f1e271a266c58b07471dec08940f186e2495c078426b8f1e09aa1b6c17714761c742bf88df096a333c2b5856f0e76160c16f90b9146628c4264868b06fa0aa423388a5115e3f9c832881529761f5c3b184010696064c814890b015a1334057816d25920e8c8c7861681db03b451d8a2f06da28c214dc78f146d01b647b800b0f161dec14d806d0c7e275a362c6650522515c362908e8c7f1cec1bc863f0691245e34589cc8c7f21c40b1800b0c7e0aa41b28291206e44e44df953d139901b647b806d121b0de447fc73b069101b63bd806d08d91b1629893be88db002c4eb406d8f16) (ReplayFast.packedGroup 6 0x436c0688e33032b4b3452e407780ee1f8c3c68589022218f40b881950a4a0d64ab2818505f619640be92872346216482784d314e2294488b8cd506c623c2269c11123462164688885702e216241ac82fb0a4a18f40ca9565030a196486d80d11d922954a8592cd1495104e123811106b205c417d95650c7a06140be858912ee25e4460871d109a1f8c29286590f1a25b44ba928705a724243ae424782220d640b882fb2aca18f40c2817d01f6162446a8965142e091c3f185250cb24b8c506424782221e3407d90db01a24b3412341118efa04442098a2b02e20d7c0be896701f614943c282f714521c74169878d144d0b4e2af90891072216450f904f0ae6565c3a041118f0a05ec08887950826149407d835f02e20bdc870878d14de29442b9885b24ea1dbc52241118826134c0be897712f200cc1a5878d02fa20a44b181710b120bdc4bb852501f625d4169851d24ea044438987f48a3b150c2b981b712da03d445d896e8827104c3f1851b0a3a28ac90c8785145114762098519829e3a6a209c17106be03ec20987e30996281c0bd817d12ca1624292878505ee0bec50b8795141a15cc42d87bb24e9104e07d817d12ca146c2af8591140e2164688927a86c70e547e8417da17e05f48e7800b1436239c2c4817102fa473c00584130eea28e4391884d14661494265817b0ef228dc5188363145e216c37344c9824e0fd2209d1cf06fb002c07d8a0886c7159c27a836281670df424080b286fb296c2498a3e82eb0df4246817486fb29442408a4a82fb05c48e7858b0c1605f43c0800b239e28ec50d872501f628240b885890b1628e44268a330996149428b80330696217c0d8854324e63fcc81b40338e4a157c019417d8016473c51b858b217e217c50d854303020df400580fb1412157c36280911a2221640be8fbb0a32104c519437da39e243a123ca15143238cc50741eb947214745178743091a24220bec58d02f903ee07d877903d503ee123818501f6162c42f424783d6002c07d8a3b048e0a6e3c08a38848f002c07d829b146620a4123429b801603ec50d872502f61c1ca168a2f257655fc28f837c848f162c00580fb14361c940bd855f0af6132428d859111fe50b41b4885710b21b945178145102a3444827885f05da100491794ab0a863fc468341eb90520a6c877829b01f6002c50d80510b1603ec00588e111be217c0c1854306e238a40b8870102a224ec44f800d1f7e24640f582468537002c07d80510abe28e451b89f50faa19941468969267e3d34516867f0966248c7a440fb8f1a0a6a060c0fb018104f62a4813c867f098c19f433d8bea0cf2401c0511a1d1f6e03693648f9301b49af416f872205ba3cfc0511f8911ce3cf8472842303e410847c3823222f23d7c05102251e8e11887da8b9317243e4417382e6475227fc52b09fd1dae797882e8ecb01449b7473780a24b522bfc7e30afd1c8602890d88db70144840462f80a2551a309cc1509dd0bae02882ea85cf014417342ed80a20bb2172c05105c90b8e02882e2868f01441a3434980a20d221a0c05106810d0e02883428ba711043e145bf8e5231522bec05112a114c602890168a5f014483c44ef80a24bd21d3c051074d0b6661682d882d31c840b443a1a95a0e8222ed35302a1108e00e8fea883f042474143f180a22d320cec05103390fb610f913c86c314c4211413d89a204f21a6c2c91bb10cfe740841e867b1aa4309433980da4d82016c21f00590c3e10c8b4085d315aca0442ab8e6e47e214dc2ab053625d490d8a2702f61e5452892e1092a120c522922514b50b7e91e93a3256d0aae3c282aa85b745440fc82cfa29609fa155d21b053601440b88829055643843ea8a288557157c4bb896712c61994a6b828d267e22bc4b590930a56468c635848122590a6e1b081b9011105d623a8a5a81130e24028c06d00a227440368089067e18bc028c0890f0201443ba808880a301440058089067a05d44e241df86a214ba0bac08900a20cf419f806d02ea13bc14d829f00a2002c0ef881713ae0a9e99689be83bf077c028429b82e215f20bac17505560a6c1bf829f80160a444e9429b801620748498fbb139d05d6005817106e2217c41482f702ea02dc14f81df102e207440690931f762b541a7924083bf002c1bf834f13ad01460448051067e271a028c089067e01440ef4247a58e28ba028c08900a20cfc4ef910d0eea28ea028c0890f02022419f806d00a20724044833f105205c41b8934b131e0bec13785be80a3022419f877514760144044833f03bf0cf450d40518abe014428f859110b2344442b880d01120cfc0bd8725032620a40b8837105ee0a7c187860d13ea097412a933e80a3022419f833d03be286c29580890e0216242af833f00da05ec42f817106e235649a9890b0e32150c2a78183178a0bdc0a88ae707da0b3c0408051015e064c0f5cd1110b23eec51941df81120cfc51641898b0a117443084ad22e603bc286853f0aa204bc913946482fb4a14174416586a20fc2044c165001602244ea41658112091c51c408982ca02240ef416580160224036824714690226044818908da06240b28339011228ea0b2c7a301131d9416f816503d601b41bc81c30ed61c742ae82b901120d4499790551dd60a6c0ba817d29564f74130826300120c541908319180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274c49589c488d73eec422846a82fb05f405987e301f6486c7dd885910ba413c446895f13ae132454a8745259a2a420bec58b038205f43c6877d09eb02cc3f18fbb10b2413c07d846b13ad132637694b50b2111ae38e948f125a1bb454a437d8e760df21dcc8b301950e3e9608f3a86bf4adc81d8e9885a713241fd419b85ae0ee20c8ce99256e027c12894f90d3a4f1a0bac387012e34fa0abd149220d05460a98fc30b4902ce3c680b30066274c33280b3006606640a8877d0e76162c8e781750dca055c38e85370d8905d641491cf099605c42c4852506be0bec30282f70e3240242ca867f0c32032c4bf93a7151d055e2ae86e50e7a22bc849862e816705443be8157016627ac39d816706aa55943be81750cca1cec0b383550efa09a42b9819115f2249c05f848d06c1064616989e282eb1f542ae86e5278a229445788d113de258483290930b1a27842c289e509021a2c347858e81671df40ab80b302ee1cec0b3835502a21df42ae857b14e21c74a168a510ae609a43728643222e1ba447f8975114a02bc27a851f102a1a1c52240b382a21df40ab81770e76059c1aa95650aba15ec3ea89270d2609a437287030df24f1445288af1fce424c3eb94e10b1a468c0c884fb09ea13e42388145033653c4068838f016605d44bc8585149105d6832871d233a2054342846a816705d45dd80b28d271f542ae853f0ae629544b68467115e424c2c691a3147a4d340ba46878802250a2cacc0d0b29186633f80cb26721a4c1a3415782ae1b9430c89d312be14de9e288450a6d18660ab86e506ba55942ae88c913a64f1445790930b1a27242c289cd0902468a2c2c58501de4d349db853f0aa633022c8d48f15bd055e1ae815104d215cc29287190b16055c0e085910c3118be29b895e8b2324cc1ae8591263642ec1c4816d0c5e054a0abc35d02a209a42b985430a82149438c95650c3224cc0ab8591263642ec0b6862f271a068444e807f2609164639d867f2082270c4e989c105124e820abc73b0cfe1494155815723a241044e189d30cca4ce20abc015071e1a1c27841518b2214946ac81710e0e03c4414815102ae0eaa2c8c55d03d61df439d85908e87044c54947418e9e0b922c8c1670b210a9e0b382a68e4b2d5c5d58725160a0d4c5d492550ece52e45ce42a7854e1f8a2c8c9c50b2226fa27fc39f09fd0a9e7dd89d710ae0a9c4e2473f8e0e3b0a0d0c0ef03411c8e2038bc0842308443e289a90f3a26e2388c625270d1b9e2a6854721fe444a362c9bd131a00cc4c4448b931203ec4de42118f9e08445c8848b172d1a3e27c919c8cd72a5c07d8b428cc7373c76584d71da9196635a8f4a8c7b0bb409d82e48c3326fc2ae89c50b2348144eb4567833207022afc52b2269147628e88d68a6f468c24c89d28a3b54d49ef45199cda1aec73744f782ce044a269c033022512866158be109ae30e2209c03f0d0d0f7e93a866b24e50eae17683ab05cd0ee616a84a109e10eae16a959086fb059c0f5c35500a250fc04741678efa07ac0b38a2886d3123433191a310b23444827911b0e7e1b940a288fb09e1059e3c681eb1456059c0f58a1f144e0b4e24682d283d707ac886836914e507ae0f5836986d2059c3c6910d14e23eb452a436982ce1e34019930d13c50d8e70c82bd1c35059e3be878d02cd067e9bf819f06d10d661318f4884d3149434741cd8c8e1a920b3c1671456059c07d81cd10b629ca0e6ca7314e2157ca6b88af284629220b3c16701f644340bb855f144e09a45dd814503221f6445881cc84d344342af8a1d0b1a216482781cd88ce28a20b3c03313ba03ec019855f039a07ac233885b115e508c4f040fb8f1a059c3f192130f0a1df43f181671f76216468880fb06b209a488d43599f762164a1b8fbb10b2413c1ef8467142d059e3c2877d01f61f8c28d803302ce00cc1348aeb10da2c1a1a5c05123750ba6020803f05d9091e1ab805105ce1d9417682b1055e07841cd926300f207ec1d3828704fe17ec8fd419d838220ea07dc55f0fc6146c7dd88590c32067404780fa8403093413f408f86ae450c36d820504e24854137824d011e420a0cec1d903a6067207dc78d01f507ae01989ec81f71df407d4195859236c207dc19501f61f8c0f59213140d07ae01989dc832b03ec3f18195221a146450c41958fc60654019851915d5073601989ea832b1f8c3c2851b0066059a0bec05126f103ee3c287e301f628a451587e31f7621648278467144d03ee7dd8859209e344442b880d0a3600cc07d887114e503ee0bd855f0e460da491791550e86051437287d305cd03c60ec81d305c902462c684930c1e336a03bc6a91eb500ce019858b02fa01dc10040338b1605f403b81c920ba02440ca800b1476286c28c8a330a4a0a6c03b800b032a162c0be8519146625a40bd8795145e15cc0e480fb0066216c1a58a2d24ae1c42048c00b00ee28ec51b817d00ee002c4b4908910b2344447088df032a162c0e4855f20ba286c28c80910e4a28cc0a286c503d614941d580f0832b01dc1be41118a6e0ba203bc111030a01dc82e886721b501de03b895d022101de0888359030a16240b890db01a218f4ab282fb048e104c03b88f906c614940e686590772294c27b8857107e4f340ca4363848e104c03b83630f1a29ba1b1c7e3048e0444209807714e6) (ReplayFast.packedGroup 6 0x40b4190917d213223ba02fc051240602fc220843b070e017c8be90990cf6171c03980bf082202ec7258e171c9a391407d8df11ec20b1c30c40fb869a186472740bb817e104402880fb0c5e094c71c868f1e2e3c4c1a680ba8d1f094c110868f1bbe378c1a686188d1f00ec163861903962f64795462f9c42014470d862f0d76388a317ca151b620b2c72040fb81f63b646e88edb1d7e3b5c35d82cb142903ee1298f111bba3ca479382c701771aec50a407380be19ec02880bf181a057202fc051240602fc220843b088610445a5871b0b52191c02f834701f61c4ca5794f10176307463a8c7118f631e401d807281f7005432480bf070e0144901805f068e004c5d780fb008a15f47e18be710f903ee028920308824b6c3f184a11f860c6c66b862f01f61df4089462f80a201b404b8a92894331bc8938be880bf0d1c0289203017e11041c183870c5e2ebc02f84cb005215f43f182530941017e05f84430c8e110421d805107720c6c0c38d09002a014490180bf0026335c50a8293050a0a0402f910512c91a1e07d87ae8c5f19242d480bf0882110c1c18b4b0e360144a5794f1008a02ec2a48cb9066d18662ed803b04520f3c3f5951481770054022801317ce02ea2e1ca870ed116f618a8008884b10947224595858a399a05fc0bf0f0a0a2219fc5950b7a0af419f8dd68b7b3bec6ab45959c56095c12e82bd1ac10f2e6ae814d057a0f2a1b0c3610b2a3da41628f8e8b770144671459f853a21d42cf459586c20b2c15e8f80829b3cdc6b982551e1502fe1c383911cca1e141a38387017e05341c880510b2a409c91d884f1b820c6415e8e5c8b2b1e141a38387017e0e4474382cb057e370472e85950632213a2d6c26f0251165602890a68b230af46b943cb9c5637821b0ce131bee0afc6fe430587960c1205fc051142a0d840288a0d017e270a0a6c14d0b090d860288785167601440368a131386283450b848d06c2249a2c2c05100da099604b8a12829b0e441c38929072209942c8814d063216141c38051214e36c415e8e188b230e442c7c3871a7d16161328391128e05341c38e1a829b0c640a6457b89ce15e22b0c2cb252914de16482cd1bf9144e12b8c1c84cb1e141a3414d8a26434429b856104ca05346b145619e6e0aec7a0453784be35e2289ce3b21e5120e60d8e0b178d063e6458dfb2276063c6bd82c31a9511e675a8edf057e3b021c8c7850cfd08266958e9c80470824011839108f2120c5cb439191ba08262b08209090212144d742098ac226b424c8b9280472e6c3e5848f1729004e011801311bd008e00588c6803f075c0e9923c802700542de80230722004c00f85af0b820e0c10445038c6e08fa1c8c3910b7a075c0e985af1d321e3433d43918722075c0e98e9903a607643a78f6687230e442de81d703a616bc3c2867b1d310e463c48791120a24d43da8166811314ac3d540758a824972012c01503ae4872010d28d03ca011c6ad401b9666002c54940158a6e16ec2d6851300ea19f49518089004214dc2dd85ad00ea19f49518503002a009400d8c0703d24f240f64089a56e0e1c4944075811201d425185c3002a00940d083908a6f46b4044c0890a27238400588c88113005400d80250042144c6038089259a01d2289c78d0b7616b429b80150042031c2814089802a008406380890a061e342dd85ad0a6d02263c685bb0b5a022428985378f0a19ea044c021002a16eca9585ad03da02243c781c08a27005401080c7256e01b40e089288a0700542d68d5b1a9e01440f644fd9d3e3aac1628dc889eb398415f8e7489bf045c04d9199243e0baa201c0091ce238d427e8e4687731024806844487470d9436d433b8976527218ec16521e9080e101933281a70aa4172836501a64e645fa41b5839206d2127c24b049d05d60ba817c862f21ac33382a796d2002c560426980162af20f5c48508fe2d8a0eec9310016240a0cacae3001629d203bc0771eae3d743558f5e80ef01dc35a86af1ec501de03b8f5882fb375435986b91f6505d635886bb1f6105460ca8db8812f1e1404b40b38586386a04bc09702ce05d204bc77d0f0a05f49e4878d02a20d540be95650166025c0ee8ae1122a2b7485d936b056a2fd40f6807f0d0618ec8e88abb049a253c249938d10ae0344077950b159907768a480fb0a4a2fd4a5981ed09e201fca66419d8e6a34620a8c78d06aa05f4ab280970166054448a931b260a05b403f92610342092c9c64151812e05f407d8151070e14941aa931b260a47fc749816d00fe1c4c95b815924dd05460be835502a20e220bec78d03d602cc0be81e717ea149407d89d482fb02cc0ce8387142e280c0ee817d1d4506760598a171406077470b817d851a29ba04bc0972436162c0ce40978f0a025c0bac0b313a9025e3c6809706aa00cc2c5925a812f02cc19d80330b16070407d8525012e05d48a48bf502ae0ee4a5981ed0ae613c4020871f0e26131c6578d2f1a7a34ec8e189aa82eb07040a8c33b06aa07e485d930523fe0c64281409781f61494019858b03820d54059833b0996100c04b851314064d1c38982690a8215cc26f83a2812f07041aa82f7062e025c0ba831d175e0542059c17d239e1df427a80b30e760a9a27ac78d06aa559404784f488d711ac54c44c983420a120bec77d0f1a02cc07d87e302fa)) (q (ReplayFast.packedGroup 6 0x2c4af45638da2171a231c463281514e6020852d97ea07b2231c81710323f9c832904f20b21c22202c78110d90a7e00589ce82cb01b40b2800b13a10596005816508c6275a0b2c40500160d440b2837f13aa1e0414f4401a01a179c340439d8ac633ca00dc39d00da01442c2801a873b025c1ce805114110e762008051073a285400584050f022a5a202c3790e760d221cec0510016118c54c839d02ca1012231c3790eea0d22200c03300a2270a1f8c185077701b442f439d80a20e74028806d012e2ba21cecae5001629da151cb4500162a720d7c7ab2612009a0bec1d30bda1c4c3768243008207b201ac4b50ade00d2095c5e910fd00d622484470bd2102433d400da39e00d40238041001a06ec25a812a801b00340bac00b02c700cc51a400d86e221b400681af02c62a8c30788f682c70dc40b18035009e011c0a491b7001a21b40ba829113a205244e780a702fa483c42b883f0aee1b0432d844d0802272423189cc835f0dc40b18035009e011c0a491b7001a21b40ba80a7035e0a8c1488aaa8547013c023814906e221b41518175014e15dc148839d154614e490783bb239a2282151c291154d06be0b1886d02921b0c0bec91713ad05d6053888920ca05d45558adb15922514a858899153905d64489093111220fc9078ad5158e2adc345858d0a5a118a053c0a7159211f455c40a78926120455a400d86e2058c01a804f0082004400681d3096622b415183f90bd2188c31d8687121a079a01ac37102c600d4259852b014e1c040ba90071fe105d625980a70e02074c0d7900f253d029e8a480a703c905ce352807682c7058c3c9403582ea05f42bb81d3006a06bc91c81730816030c226417387e205ca12ecd5f1eca09746b443f18f5622ea0b9c57702e506be2bb80510e0205ce3af889f00ea21cc08c812501861eac0d7403586e205d40be91b70b8e1d3c3a481d306e248c42f481e90ce20f240b9840b0f5610a4218873b0822182c9188fef006a363482681d30f560c3201ac60d057239ec41b803505220e761d6803316f100d67a385d7203a0e743cd80351a3d05ce2bb858902e6155c0c18181004d0f2628284cf10c105ce072807907e20f240b9417d8aee06ec25a859d0a1641bc0be85e90e9207a437389490f491b9e285855310f105f60dd84b50aee1674285806d03a611242228075109e154c813923b05ae06bc8ad80e50f9d05d61b88ffd1b961e4c0e985890dce452203bc07702ea1adc0be48bb8c160d02298c5771fe207a4298807526d90dc61b888bb096e03ac45e81d304e2231c3d582790fd61a3c2a1855303f63fc494f8444918f030c0c1949286e312dc0e980eb117a0dc400e81830f890dc645d8695118e03ac128837104fd231e25b80eb117a074c0c2836b015a1faa460c6370db122ee25b80eb117a20a445d48bd808e010409648bba53e07a42f186d89173181c2e248b7801600cc5bf48b3a2921112454cf451afa095478c47a58b121e940e980270f9e22a2456c5510a82011c454c04f088d224e2e683cf0bea51e243ec5cd07aa0fb243dd4350d01186e0e1812e89b3186c26c487584363b9a438c20526b90eae292870707560b9c176863b033521b6306809710d91b9e60687070a4a132c0b8891f0dce43fc1f8401585520b9c172804b00291b6e10286ec86ab0d5436d486d8f1e29a2435d383050113c6278881c90cf44ac01348618ed21c6242dc02918d6094c613484f8ae21d7a426d34f1196095c9118f9a908b0aa4172483b812e264a41cc701253920de73d934f117209546ed84d71e35207640687e2902b0afc713480f84364bfa406d34f1172098c7048f9b09ae3eaa405cfa11d9a09847a447679ce238741308e468e4b194c2e245698ede0bea069c78f14da202c06981990f1e20343928b59144a0d4c3b38a690d0a15a2406c8b7209e29ac2338a6890171e3c4e840d38f1e473c4f44015802a034a127c015049d1b9e00a86e6848f005412347e5802a1f92336c0150cd91fae00a883684cf0054133417f802a05fa3ecc01511e90b6600a82d886070054181445d802a11723eac01515cd1f4e00a890082d300540b447cf802a44123e5c01520251f1600a8c8081e7005407947bb802a49823dac01527fd0e9e00a83a68e17005438547ab802a45aa1b9c01506e50e6e00a839a8f3b0054aa640df802a037a0ffc01503fd1e5600a90c287e300541f8476f802a22a23b4c01523a11d9600a91a08ebb005495f4745802a4b2a39ec01510f918ce00a86328e6b005488946ed802a420a374c01521b91b1600a88928d3b00548544693802a3f7a347c01510f51a1e00a8fbe8b8b00542e24027802a009a335d295128e0afc6fc45af8b5e50a2317cecf101e3d2a151c015054518660ac815d009a46c22e3c06d0eae1e4a2d2c2b9022515fe577800b14f111aea308b6116e211f45be415182a211ac163916488d7399c1668e1a86c711ac48d836288d736dc6dc82bb1b6105460a88dc4869b2b5482a857e81f703ec8598c3881f70aec1648c8481770d2402fc05f00da025c4e8405f8efa02ec02f8387017e014434385730a4a055c2d240bb817e014490b864d22fa19ec3be8c0d068e0c6405d815d19ad02ee3f1868700a201b4335846b152501ce0398d7b058635aa039c2bb059235d202fc0bf088610c402f864d2856) (q (ReplayFast.packedGroup 6 0x28223f0c0970e85129e31a84a68fbb09c474c44fba7ea3fec27d91748b83002c4e1427d8b8209f23e1c6af11250f2607883c88ad355942b4406b8a4a01aa127c1d7049d1eae15c8c3685b70d7416d47a584321f723a6c1e5247907d602881f48e4b00c443e438d8dc20e3220fc1d7083d1bd602387c281e303c400942b586ca50fc349833105560ad42e246c383b21b7c2e243a786960e9a211c4d1084511760b8845c8c1f002c4e645d7905e1a3a2c8c0290af331ac12b8c9c8743075c2d885b90c9a0e822a8cd5b243e3a620fac1f51fdd13fe55d800b16c9019e033802688f30b549d7445f80da36bc7b3815d027649e21e5c8071fde16a4972438d86561bfa1a2c2750db10cfe6138c9d04c231aa07ec0fd067e344c0858d92867f0414a8e433798ba39346cb8101199109f637683e083eb0aa496c414f9a0633ac1308cd2829b050417340c180aa1fb4a214001a4760144acf86f52292010419f8753029e2214000814d018211e465f414d841637bc27f845f0d4e18dc2088344818348ec37a8051067e1d4c0a79159110a16e4813801b018209f41e587a5068d0306000875300a2053c4429159067e1c9437a820b2b3e01048a49027003648ec353863704860304208845f0b220f2c7068e0f020e09bc0fa8d8e81831bd431b86a700020cfc1058051229248ec23c8e0d0fc2383a000c75300a2053c44286dd0b72456419b85ed108e0cfc39286f504164524813801b24760af406085d7000209f42c8814d1ef2320c0838347063e155c1c684111a421c4c7be438d80da15e2000d23b0dea01448a4833f0ea6053c8ac888500361c9415e80c10bae082c81386a70c6e000422f85911efa3de408386c280031bd4acf80410e4a18dc12186a7247601448a4833f0ea6053c8ac888500360af406085d70416409c208855104aa0e34138826f0e9a1b5400045d784163cdc79984ff08be1a9c31b84110fc23cd2060c0c1029f1d4c028914924764b6c1a480bf0ea6175a060c753067e567c020915908f233d2000c2bd08221a9c0008f350fc23cca000c6a70822154412a8107071a09bc9108971029e00047bb8f7b1b460f4406040018fc200041eb8f748aa335c43f08d6e871b3c243f08f06868b37b465d87e11bd50cde02891492b3e010437a87ab0ea614fc1c6845f0852411c91d84ff0c6e090c20385ed0c1e154c2a88545108e1c543c69191068a200c179833690071e941a247ab8ea614fc1c685b90b6617b491d80512292183c19f87252b3e010481386f500360f2c0be871304e209bc3a682bd1c1a383c6f78cbf1c221e8c6c7474d9efa33d47bc8f371efe1e8c6d245918b22349a19fc74d0f5617b432d87252476006c0289027067e45240368785012e533c96d87f98f1a17423d5d59f001e33ec37a90bb062a0d741a047a5862a42ea3cdcc7718f2155a392c74d070e014481384790e491d363a983488e4b10947324671979a319c64745d78f1a0d2223cd23b00a2452423c84ff8eb6014433f84e58e364b6ca5744798f1a200a215c1850681107e2fd8724880313fc33887b50fa50c864d18033130503ee7b3834900e603ec7b3875723e903ee66b80fb1ece0ae488a8349214e0d040ae90cd0e5a08261688ec280e71c2466b82b900e608243d281211c31082620082b900e61c247b3806d19ae03ec10491f106420c5417a8e1904de233c8584321a8560c841a2439984ee04ba190cfef0e9901ce384842b08f2334475d8cd701f63d9c15c8c8b045a04340398321222a0e6475b8df90d724344200834906821cb418a831f05a23ac4759837b0f560ef2200c7091c320e1c7b34399a14e08b420884411d66175c01883d1073220b43d98e911b32105c70c432188f23344645810d045a3d9c10491f1025a09bc05282771d164e8c75c805525ce0c5435990151d621fe41bd829c80e71e6c384842b08f23344645810d045a3aec66b80fb1ece0ae43d28073041247c4a158321083e3acc91b84e50eae100220fc419083e09144c84321a85600ac353810d082219d41a4834706f20c848198eb30bae0f441cc87ab905623b23cdccd705721e943848f6723e21d5c05d442b8e120ae47b380fb19ae10ac3cd87ab1d3a322c8f8864d0daa0e4433e93ad13491eae15c8f6701f6335c2158709041247c43d5942b0cea1a2c19083468f570ae47b380fb19ae10ac384820923e250ac214874d01751e6e15c8f6701f6335c215879b0e1247c409483871ece1d5c1a4442b80261e945f390a7018610e4215843b0f9e37e409c8557064253e23d2cc1323311e6e3cd91150232479a3cdcc8b0f3602947b38dfb04de4e8c18a82f48f3708246fc91150f851c2615d82c901f63d9c3849115191609841298f811e1a4534a15902d06423f0a384c2bb05921c2479c46c18d820b2415d8c868d8330ec15f8c2080e701cc360470984be01ca375cbf117fe0aec5fe46e7801605944df46c387aa0002360cd49057e354231fd2d70e3113f627e863f1bca0b0c6f8463f858247ca235c63f1da63712115cea508d608ac75040b39cce02cc72b4455801611545bc468b886e42aa307c6df29e10bf692c82fc88d708c475240fd9c9a34ec07e8d9684d31a9c246848104d2183a053c46b0016029a338c6f92139183e9ba848116cd18365f78bdd05822fea2e3c06d0385163616586ea8b0b) (ReplayFast.packedGroup 6 0x17e400d8d5f1a3a19761658d5c8bf3006c12a82630bf1196e18991e48bf33cb42fc8de11aba0afc785813b128117e61658f148bb300048138d5a8b2701dc43645859cd639cc6638e6f1c8e1e8c6ca4537961e002c54442598036014476287531f1e14dc1618f69063204ec68482588af3192439c456b852603b22a5cf3b057e3cc229ec1d303ae3a62298d3d70aad116e95b835f08b6032a282c6bb269d13fe350847d09fd029e053886c83d707ac5b9849716b90ff634f83fc89f3011c8dc44a786420b8c3c844a18e5a53e224ec7470e7110662aa955c87fb260c05e8aa487f7072432e43f7813e466445643d9808e14c21d8c2e50f210e8618c8340865f170c197438b9f4a17e47cd432190a237fa170cceb10ea3cea16ecf4719d63d2c2fc8ee6841b194c3238e9882cb380c70284191a4903b60b280ed12f2025c3bd897281db16144b482dd12ee03b4332886d0f160832076c58512d203b417088a50642259c1ae83890b0a25a49968961037a0832190c2e1064225bc1c5897305ba25dc2ae88af21262294832858512d21c749fa859309f2147c3b1896b0d0a12741c884a7250d0e2e2c2878f12d10c8619089650b0a25a445f808e86430b8445790930b0a25a416e8977064225cc2ae859309020db63c6886c86431d842c585a512bd0b8616e8977295615ac4af42dd92be002c3c28968841b025c4b941658b0a25a202cc059004d03b610682dd012e01b40e4905d01da05944b442dd85ba0db416e820d00da16144c18321221a262a16ec097041b01b43b087af1309057e0b881b480b7016c0af80512291057e0af805b0bde133c1d8415f8a1a141410683fd02be016c26593b30bde074c2a584cf0a7a3fc416e82350716229c1d0844b0b8a0f64303420d82be0fdc170805b09964ecc21a820c87ef452402d415f8a0a1c640af84cb00b6133c26883f710fa0adc1fd83b704190fee268815f07ee016c027850f18a616447f8915d26aa09cc8a743f780b60aa4807880087633fc431c86270716314420f88de8717132c0148591076e235216ec50d0a0a12cc9da415f80b64524173804f10c904d65b6800b1585016e09a805b094201440af884f05ba2f3a0afc5050942016c0af850d07f60b5411a83b085bb3164635415f8942016c025850f0bc645140f4413580b6012c250805102be074c2868505026a1644a4c809f119e0464091806707f6073e11b931e826b016c2868505026a17641fd413580b6213c0af81d30a1a1414622808b0c7208dc1fb92b30dea0a0a02dc05b104a128202dc4a100b60b5c028882d0ce200a432d857903a63a240e78bb7188a08d45f58c91193231fc5ed8c4700720e2c09a809905ba3132338c4a10ce20832416c05b0a0a143438983fa80b7016c25080511949016e250805b104b0144635405b89420144648865b094201441e68beb10422afc01c882d0f66016c46781251801016e250805103a6132c286850512e2016c1fb8c951d1204145ed405b899625c43388047094201440af83cd0b2246e414585e90d962f6c748828300b62ee2338c15f2561196e250820d80a20832250c5050a72196a1e1c67109420f0c5e182cb17a5196e282850d07f618ec820460d838612e40df44a18ce22fb41658caa8787196c131867117d20b2c63e415f83a6132c2688505119e12cc25788d111ba011c9019027202e48042f183c3004e057c04f802909421f8c0e4860c8943209412b84a091bb23442a5850d0a7a14142269231251a0104a6948d1919e12bc259854b09a2143429e850500a2237422685e911c20fec0208c6911aa01f411a8029004a314430388d10a9e143c13a92a90711238602888d50052188c62848df993a31ac65086ad10d92376467843b00a212cc453859091af00a446acbcf04aa31aa468c1c90082152c29e860d089a30040289230919f143428283f70eb731141fa429f8fc60a7c519436f86de0032306c60d119e480c0288c008c1b2fbc600801b0afa0d041a4860d17ba0c641668009181e1d6c60548cf914e002460546ff899655743bf86fe908f360c3588d868e3f211c38f8ac287231e341c846af8d5e1aec3588fa28d5f1abc7a44815915a18f409d8f670f2101ce7568c2100e51c2605986eb8dd61c2440a807291473c744518f48919720dc3f148c9828204e4173414d8e7a028c3ae814d031522ee9b98606916748c4459458f8f1a163a119c233120d163e2c788990cc648f43a7867f0876474c1ec8713255e228443646af8d5e3d3a20ac8c7201a105433e87491f8522b61768daf0f21198e33182ed0f1a226491e80451b86216c5fb858f115a231c33f874928c9228635786bb1e9d198e44c858f1176163c44c923d11421e4433188c78eaa110c33f48bba47a429c0ae88ad88823b0a331d23d271648f43f183b7269e232c12986629143226491e82b91ece342c6d748998f0a163c449c78d00bd163e2c78e989113134409c903290fb0b549d44879812e29a2248c99514d22c74248899290c3218423e84931679218659b848116691f0e3c29216845353e42ab40678a1e14342688066807700ec11487c290bf032c0638443013a3ed43a48414909f17a402581e8908f1c7c05e8986907f193447148198b822a32401c43b01951e4640187911006025c3bf8742902f1b4c95b41138b82044c54648038b82)))) (q (q (ReplayFast.packedGroup 6 0x6c41c3801b0002177c1b14001803600040ca82c10012058a0d8c0130691058e0b1884a833b01049184195863606546e282bd1cbd065615f82cb1b6d063e36788e882a309bc09640bb8a1a133c45c40298816458a009c1510eae1d4c0098d4f003602ec0ca866a80271e140a8818f0e96004c025824f0b8e0d044a0813b0471004e3a987590eae1e140c7815100521d2c036825d008e105c0e1804706820144009858908563ed4a32921f06de1faa014c02903b606741a0806d008e105c86d81c2805300a400d8d4f252a15f437982cd1866095c60d41518f0a063c0a8875306820c54028806d038606c412d860a82a31e141a0815100361d4c3ab82c105fe0c7c18a805102a2063c3c2801300da027c02384170fd6070a0a8c18f0f0a1d5c3a587590ea6018400d834106320c7c27e825904c2098c60f8be302a209242f882c310da15ac35b86b9024a3b72161c31f031e1e143ab875300a2004c030806d0776071409286d91266461a12dc50b0c31063e3c2818f0681067600d80510906348c1e1418f858a0b0c0c787570eb21d4c02880130626002418c819d125245248c294b30096304c9338027026e057484a84eb061a16b4a4b419d8ea61d2c3ab818f058a002418c825b0eb2006c0ce84fd04c605420cec2c9058a063c3c28753003601448a484f3033a1b9c61143138b7a063a164d56b05850b163c283410eb21d2c0c7825b059200243a9806100360c7c1628e2317de2fc42358ca71012388435a8404858b063c004831f062a1d643a5825b05920b0c3ab875300a2004c030901725620b142be831312921f3c09b832f21be11ea197c18f00120c543ab8061260624744364313901212dc5fc8c090d6e21b2162d2b1063e0c5400d831306860cbc0988809181e2fec1628bdc86872ff45ef82c518210cbe0288ff705e90c6e72b85951b710c4e13b891d08f621b2161c18f0ea6006c16183130012027c8cc921f08d50c4e161825b031e1d2c3ac82c980a200241608319100e2fc47f785c285871d5c49482c30ea6063c00d83130582350c1648d30862700240c742c38ea6063c161800904c6006c1608e431caa0b2615f842485871d5c49442c1863216ea0a8c01b00a235445e4848308ae346c16281511a91096e3c2818f04b6006c0ed87570ea61c241a083191aa9096612c82c31f020b0470942c3859a0b0c6fb42599dc2374c1628eb6849f0144866418f831e1d5c3a9801b1d0e389416682c31b82397412781951891093e3c283a0832b0144685418f8eae1d4c7328e8700a2006c16582bf1b82402c72e416b80620f549e041638b1a3a1a0a8c3191fde0cba0a2c163138d04fe3689216802f005c00c94e6816f0d3c15140b393f64f7a039c1b1049d018605980610f020d22030c7170e260d1c059814500c202dc03940bb8ac2251a05bc13f00a2186405b407381660d22030c14500e618ec38b8713068e02cc0c78051002601b40b5834326161e4c189865b017646240308517099e052a05dc15106860c6405d80510dd505ae0a280730e2e1c4c1a380b300a220a40a8813b0c31051603981451861051e09c8556828b1c4c00d834719ae1c5c0598051028e05143ac8348828f1c4c1a380b30a3901ce0598073068102de0b8815080e71c5c38983470166063c03681470ac61e4c3ac874b016e0fc4039815100a204ec62140fb92661712039c6e3083e01ca05bc0b300da051c3c987590ac61c4c1a3818f016e10ac07d414582d6310a07dc58900a2004c499912902e20d9c18c82fb0bfe2eb43ec8d4f07b6032a05bc0b300da051c3c9874b0eb2158c3898347003602dc0a280fb028a0c6418d8d4f00361584028857d0d3609248db414580361b0418c8145186a0b246564145828a144c60c41458592096c63240b781660d1c38981470ac601b43c9886d04b202dc18c8946816f006c0368cd7028a322c88880b704c61ae429b8a8329960652039c947003601cc94a4147831e1c4c0288013028d0d1e059818f003601441a4902f03da48040008757001e097467d82ff86c2134c131869f0d210976000825d003502ce0c7801b00a21e141a382ff01660c642ef902f2402000412ecd5d0bf209722efc785068e0c6444c45618ac21bca059c71305fe0e1c0c7801b00a202cc817920106c2134c131869f1c89134e32e8920816702cc00d42ff8f0a1b4402f418f803601442f185dd0bbe0bfc3c28383068e198c18c8cd7031e4e64868884102b90bfe31885e30bba177c2f0862909a60bfa28ec01b00da1472269c5ab09a6006c036872f0a3b070c38444d380a201b428e8793236e057217fc4d310da0bfc4e3451d8eea220217fc01b13820bfc14b86be89a7054402884d30a3a1dd41a3472f80a21cbc9d44151803601b40e181508e5f0c64375cd0b1a9d02ce1c386eb0166006a0dac0610369084e3c88a1483ef01440c2836b0696093c1994039879e01dc35a827704e237bc6d08ea71dda00e410980570bee53ec0fb422b846608aa37ac2e306422852350c80b1d324adc04f853d10da1ae435d86b30c5e3ea4106914b0bf61a9413a90d325b219b439787e480e70b2415f80728d3f1a7c16582bd1e711a7e6f882bf1bc9097612e82cb1c56375a338c57302ad197632e8d75057a35ea32ec2cb058a35aa2fcc001003617e43388e2b04ae19746c546718002) (ReplayFast.packedGroup 6 0xec2db85b301be0e8c0228c13027716dc09d403b808a17940eb864d0596201c04f8681088210ec21884430da21b2401d85b301be04ee01381370276416a01dc411100e075c022830300021b0c91d86ed0df21e440b0840d030e1e5464b8c291926326c01d8c8881bf081c06f4157800215d48b1850709de055c5fb4349800232521a3c12502210d0e00088b51b3d0a8e15c880503e10a6e02391e683cb4b4474841df800239ba0b5c001008e079410591491c7e409c90181d30806027c7238e6f1ce21adc109816b1292009ca9484f5027639620b5c0011cd639bc07c811902461614663827102d638b20bac0010cf1044600091c8816f1c1c372878d0f161de43c080b7022205d42328581155e261c56c828f03bd05d60e2834902ea29fc4c28adb06a21c74231417582ea146c1a64175800223fc38e8989051e391a088c0010f161e340e28779001603b405c8d350196104422a817502222bd43218b8082233eec28d885911fe344408841758f1a0a6a05bc2a30e0e1b943c6878b02ea0004065878d0f161e041a380b707fa03b45558aa50cd2123c6c286d51b0102de3c0878b0f1a0d1c3bc80b706862b144088988868f0004065871f155e261c1478d6485471c1437d87070f161e343c0877905460d1c2328aaf130e244c56c8ad3051e156428d91eb069e2a7c4388302868f0a8c38386e50f1a1e2c3bc834706932aac55883ad0e3a223a1a3c2a30e0e1e2c3c687790dca02dc1a18ad50a364dfc8318aa086871c7482988ff069e146c8318a9a816f26145688adb051e0e74458881f20c602dc1bf42a388221c1c3c5878d0f021de4372800b0066115445b8b81073a22bc3eb878d01da02e43c580330f0222dc917906305450cbe00081c50ecd0b460008f67076103c600080f106810826000876681e30fdc74c4017800218dc197931f115a20545ea8e99067e50c4000861d0c52027c3f28637263e22b402280f1102a009c16887911ece005c194820920790b4604f804505ca40f476182d1065211740c5432f865e0d0600092b6865f18a431b829f83d2012c035c00100d641041d58ff1053d01ae31d806b00023ff414fc80d053d01ae2f1852500d60eac44e42c3807e0b0a195d1cd2491016601e809b00b10c7e534803315590c6e0e1800d03910c660e18c5e862b3d2495e8f4e862710d40249208819f09449cb8fef019d0c363c5921685ff193498382cb8bca0b26326867a83fb090c0fe824503c61a4c1d342c5800222b2161c52510610b062048832836b06d428b42bd900e4ada114cfef0451036e1938228800f036c00380dc855b1aa47a742a99ea2098c6c44265a5b23fba072c09b23ce0394013425d84ba1ae432c425d9f3e1adc7a4425b9e9a3e943588fa880531d243a782e7029a00a437442599b06477c7a5424f908e09543588f22848f011c2f4885e832b02a40078557032a016c262801a84731304723422b9ce2391c1318d3483b3070433c413fa76644947fe40df8da21b249dd87ca807308ac0a08009027e011c0ec809d004e15541c8803908f2480c5db882f01be091c0c540df81be0032115c13f00120e4401c847908864e2c220843124062edc2f480010552184c3f18821082a155c806877f0f1220f209fc785027d065621684332066458c02d91da827f00240ca8ff1027e0b541c880392afe403c7fe419580120e4409f81bd05aa00e42f481d900021f8c41b864d242e06542e286c90c9a0aa41ae820510d506f62b985b4832b0ab409fc391001200e49188d39275e452400088cb017f48c4020928d027e1a0a01cd23b0dbe0b5c3a7888522924b6a004c001001200e491e92b70c9a1d3c0ca4039800200e405f81bc84071ad435d8f4c837b000401c8766836329fc4e2835315b500e601c800107223a6404f80cd0092032c8ca80090e26080a01cc009000210440d88e9917aa0cfc0de832b06520b44404878d0e2600044058e99013e18bc101919921da053c12283f907ae08ac4d58b171e8e173401c4203800218bc4058121029e09141fc83d7045627da0edc65303b506f600081b11d32027c19f8bd5070a00248a594f903b605040c581b9037a025c74990ed0002053c389862f045627fa0edc8090e261e342c941b1836240b42c741b1836201442c741b180121d3c1c2800129e606563c6917c80c340b41958fc28013018400483910b1e3b0c028864d072215cc2658001088210b4219930f0aae1d2419586e10dfe2ed205fc38925be163a047c861042501863c6886d00c2163c3c280090f1a2d2c3be83910c9a01441c69099011e10c4477408f87220004461930f255a435c7f0868b0d5d01b6000937880c300243c781d90efa00040308daf05da1f82030c0010722110c91e815d254e023c9d1405fa9824262028c5550a92153c2a183292ab9006e04f918080271ccca7c400980023a64004832906564adc04f833f17aa004c022903d05a23b0c6e140138f1e00046d782ed04c900260008e99256e027c5ea8fef100e53e42dc87ab03220d741c4809700120bb42e185970e85002604f914b03b204ec022919922ba06841014001836200042ef81b100022264009801b00be0e0c1c3806100da21e486f891c8003000402581b100a2006c05f838302b204ec004416387321b6200dc78d036100260ae93990ce100060d880131126)) (q (ReplayFast.packedGroup 6 0x46c0938dab0f8e3e8214dc001112d08ae000822b04d7225c681422b800209ac7d286a701f20a6c7cd872504563bda14dc29b04d6001c35380f91ffe0f34154c0011f4a3d34105859e845700041358fa51e9a0aa408c8dab0d9e08aa154c001006209ac7d283d505363d3410586a701f21b64101827b1b550a6e000826b1e9a0a6c77b8f8906f639c47c9812504f21b6214dc06903de090a135c0011e9a082c00380f90c72311411b81d11a063bdc7cd805500621b3436b8fa91f42510c1e887ec848b1b347d442339f3608ae3d18fa884070a743fd8e90800f1e2c00381ca83e7045c73841d984da3e4a003c00103b24adc000819903b23b440f98d03005e12dc7d080f91e9a3a641018223022e36ac02982070d9a3ea422980070f5a1ef2103c001005e3e843538fa50db20f5c2e783ed040d080e25b910e83e700040ec8897256d07661b8878b0397000405a88e482df08540f940b58efa02d206cc2711ab502d6000806d0f1a21b40b7822b016a09c46ad8e99232a3e8410181cf1f4902d6000816f1e9a1e34436828d00da0e147c48ef7016a032c8ca811702423e846d58d0304064bbc7d287ef0fce03647688d170e263eaa06cd2b104fd02d6000806d045605bc3c78f4d0f1a21b414682931b0a356c95b81cb04ee194c0ec8dab016a015c97787f10f7e036422884770d4a3e842fd8127097e3e9468183cd189508ae000816f0f1e3d343c6886d051a0a4c7c4806d1f52096c3598fa1232a361495b81cb188a1f7c08f8d031b56025402981e51dee203c3f887b10f7e221c06c83cd11d5079600092b70bc608dc0f487170e26012c278416f80021e34436806d1e9a10440b78d851ab64adc0e581d91f52096c35985e31f4212cca37800102de072c3c6886d1e9a01b41c284111b0a356c95b81d91f521acc8b88fa083b300047a6828d052609dc13886531b563bdc04a805725de1fc43df80d908a21a942fd8fa50d763e840938d0304863fc41c541cb8002356c6c2878f1e9a1e34436828d052601b40e5827704e236ac77b809500ae4bbc3f887bf0ace035a0e5c001256e36143c78f4d0f1a21b4146829304b6311468181cb046e40243c2897d13260df44cb41cb80021e344368f4d1f521acc7d082930f1e01b41c2828d1f123bdc143880f0fe21ec444383cd118a13120b7c0011e9a1e34436828d00da0e147c4837902de3ea43598fa1024a10d47cd81d9114e24bc0048ed1074a33642ed8301039507660008e9905360a120b7c00108221e3c7a6878d10da0a34149806d070a05bc7d286bb1f42049421c84351f3607642308dab0456229c13f883b046a340c37883d500620792115c00100da0e1400490df1d3107660008f4d0f1a21b43c7806d070a3e9435d8fa1024a327464f84c503b200241af8e99007a09c417e41d9914e011c90f91e7013a193c135416f800201b41c2878d0bf605bc352820d0ca6011c98f8237082e09fa0b7c6090d0a1e34436806d02de11c40928439086a1af44458891209e424c0008f9b0f1e3d343c6886d05261e1438b87131f5642543f1848b09aa483ca5589ba82df00043c78f4d0f1a01b41c28c9d02de15042a1843f0ae63e6c3f187131f56135c704804503b20d7c8f388a706164c7a0ecc001008a101c0618117230636346e183310d8e08dc167416f80021dac203806d070a14f4222804902de030c08b918308d2549c28487130faa49d429686a082df00042038445009214f422d91e7114e05bc0ec420784e23bda0adc0010a3104ee00082a91f55037e000822a811b1de4436404d800241fa01dc0012535006e000923b007648f4326874f22fa1e34000923b007648f432685e50e9e1a048be88c3261e007c36a86d1009a0f349898b39011a1384273801b088e55742a986f90fa6081406f8fe502750236000804d079a4c4c91d803b247a19343a7917d0da21b540ad8205011a0572102c00110c5056e00092a705bd0136000923b007648f4326874f22fa1b542f28681009a0b7c953801b89d2139c00d404d800248ec01d923d0c9a1d3c8be86c90da21b542f28681261e007c026931302b6139c22385530df21f4c10283651175056e000804d007648ec91e864d0e9e45f436892ad0a660574046824504662a140058b0c811b000491d803b009a48f4326874f22fa1b44461930f003e00fc38a86ed00ba4c04046404d809a000491d803b247a19343a785e50d024c3c00f840102b50136026815b800248ec01d923d0c9a1d3c8be878b0392197a026c001247600ec91e864d11864c3c00f804d007e056c0ae81370abe1bb2026c001247600ec91e864d0e9e45f436486d10daa1794340930f003e48841fc826f009a10b421e80e70eba4dec3ca41dd8002071432f414780022fdc42d929880771d3c0008147008a48ec2f2803b0cfe16bc8be887f20ae2fdc42d91d30882110c32483b91f6a04e4013800110b62fdc2c787150e26466c02e92af04660914450886e82c30004267885b03ae19342e24147800248ec3a7803b17ee216c0b08207028d05863a786490cde329c3c5857a828f00043a7803b24761794340843110b6110c5fb86d1008a1e340ee85c50dda1b7437c814702c107760ea87cd0dde0772103c5b1000216dc2d985e50d02110c218923b0076216c5fb80450ef2037c103849d1f6a155c09c8026840f) (q (ReplayFast.packedGroup 6 0xe43a0411382261c0431e8001247a044c0318441236e1c04a1882ec828f13440c08414822b00047cf41138002044c43686751d31044e000923d00023a640008147018a1a9c08986770e9e1d245fb885b082a04540ac8dae82a3000473641478002018c3a4874f022615dc6d78001028e48f20a0c001247a10ec74c411d878a0632089c001023a044c109858f247a3a6421d91d30b822ccc24c8998823b000408982130b1e48f474c843b23a617045998493090204445978b31022e3f62089c58f0eea162c08941158002108c09c8f7281bb000420140d980020bbc25340c18002398205dc0011801025605d855680c30144030402d8002083a003c007005901be38e9486800f000473880070181016600080470129001e03780011e9a3e840858d85020a36ac0868d030a7a016400390e481af000473880c1816a001c0e4409584ee3a62043c37b02dd01be23887da80cb10d4941406380023a6202bc04923cd00b600380ec80570c1c7f94007800200ac7d48f4d000e4adc03286b30f323e82003c0011e9a001c77b80c10002018c6d580571e9a00ac7d492f30fe21efc03286b304b63e84037931f02c600b2037c0011f4208ec3cc802d8002018c6d580f91b0a04a404a80b50f92428406b4007805a01bc04381f9000e02d44374087800200ac12d82370bc61c4c14f406f800200ac7d48f4d000e082c03786b304b63e843e083f301b101be000820b1e9a001c03787c11f4a08bc7c4406f800200ac7a68063276e01bc04380d9848a340a043c00102c501be000802b1f52018c6d580071f42114c05a8b7300162b2a016c0011e9a073c7d2802d046209aa016c0010056073c12d8fa500c636ac7a68fa9005a01bc68187a31f3607e47f8406f8002001c09182351f422c5c7f883cf1f3500b6000802b039e096c7d28fa91e9a018c6d58007276e07e47f88b231f36114c3d18fa10246340a015c00100563bdc016806f046e09c498f8d5a80df00047a6802b1dee09e47c9806f06f63e22037c0011f4a00ac77b822b00de340c1388d5b024a3e841eb8f4d0d7608c405a800701f20aa4588406f8002048406c402d800200ac3ee8ef680570004738800100c636ac7a68057005a049c681821725d6000401681251b0a049c681802b1e9a085c0318dab00ae03e4037402d800200b40318087023a04b2043c0011e9a04846818217016a07bc003808701ba08f443740dd80023a640908d03041a0af47a68217016a00b4148800103de08f4389884526722c22043c0011e9a0484681802d1c7e3e240328291010d0266182806e810f000415c821700c636ac02b879703e10196003886c805b00040318dab1e9a03e47d28c4d0bee08643f98855010e356c74c8e71024204946818fa1005a0f5c35d8e0900ca1852043c0011ce200047d280871a063d340318dab01f2049c7d087a51f120dec13a8f92810f00047a680631b5631343f887bf0f62086402b80f900d239c40438d85025a4adc04a94ff23ae035c1e68f9b03323ffc25a81ca810f00040318dab189a1fcc42a82190bee03e40928fa1005a1aec1eb8e090702185476880658b9648ec7d540638002018c000822b022e356c7d08f4d000e09dc7d486b310d9001e00080071e9900be0058ab2800f000408a8d03000e3e6c0328fa107a200c4017818f01f205046d580870002340c0298f9b1f420f4401886a71f4a0fe436c82311d2209e413886990f523e4c7908b190f720264101835101ad021e00080530d4e1b347d4845305363a443d487b30f621ee442988490ffa037404385a109360a7404c831d06f6076479041418002019408a802f03e60542032c001000e3e6c08a8d030dae3e943678f4d1f521e8c6d58063823e39c2003c001022a340c1678215005e063c00380f9193a327c0a0806500c6075417e8ed1040e3a6217ecfff11364eca0eac0010f3208520a0c001009207547f88e99013e009c3b788150ca254449c884a70976148c27181410db2181436242cf8c6a0b3a14dc001048b08b47c44215822a00bc10a8151800205446ad42158002001c25d8fff256d0456000811502c7049c73841158002045436c829b023b311495b4115800200bc13888971ab500be0008ef7005e340c44b8001022a3e6c0c78ff1256d04560008ef7042a00047d2802f1a063d341228dab022a046c08e81631ab509162e686a7061d08560008ef7005e340c00382151d3238f495b421580023bdc0178c451a05030610a8f88805f000401782171e9900be000818f000e00bc06083cd048a3e6c7ff82cf1f4a0f5c7d08799256d0b3e00080071ffe074495b424580021a9c07c872507a23e9436b8fa0805f0004018802f1f363fc476840c1800203e406093c11f49030600080f91e9a0304122418f8002063c31b8fa484570004738418f8002063c95b8897000218241158dab031e4adc74c809f1e9a001c681824104e23ea43d18f9b04670124066422b8002063c0f992b6831f0004115818f1f4908ae00082cf1a0608ac6ad8d851e9a082c00380f90c7208dc7ff8ef71f361b5c7d0812d07a209dc4438fa91d1a1ea20c7c001059e340c1158d5b1e9a001c304824304de36ac09684bb1ffe063c11942cf800208ac6ad8d851e9a001c35380f9010a08d411d8fff1dee3e947cd82cf23de36ac13b811d0db10b3e000800b1ce2) (ReplayFast.packedGroup 6 0x181a13ec06d04fa011c20b88a7271909f63c781fe80bf017c19641ff83fe025a132c7690e2209f20ffc1ff002104ee1ab801081af130c06b4039812e0b5c16a80390756448a05ac30904c60c0a01cc09705aa0b5c01c80b503c2078c3f18413201e0ed205acff11ff2104c3f140978f0a04ec05a809680030004132431580020c5212ec00104b90af600082bc849f0004127431980020c6211cc0010471119600088d688c700042c2425980020962230c0010a79117600088a088b70004253433f80020cfa22bc00111450b7600082dc85c300041704455800214c20b2c00102c9114e0008bd0841b000410643fb80020fea228c0010cbd111e0008816887b00042c842b580020ad2081c0010205053e000814e885b00042a8442b8002216a212c001106d108e000880a88270004406440d800218ba010c0010041102e0008770803f000400f42df80020b7a1c7c001071d0d7e000835e8813000420943df80020f7a155c001055503fe00080fe88070004461440180021fd21fec00110850fde000850087e7000440d43f180024d3a1f6c0010d450f6e000889e878b000496c43c3800247f21ddc0011b850ee6000874c876300047b343ad8002356a1d4c0011b590e9e00091d2873700041cd43a5800236ba19ac00106690e86000943e86430004190439d80024c3a1ccc00117ed0e2e0008bd487130004956438780024aba1c2c00124e10e0e0008e7a8703000491e437f8002434a1bec0011aa50dee0008bce86f300046c1436f800232621b6c0011afd0d9e0008da686c700047c2436180023e421aec0011e350d660008f4686a70004735434f80023bca1a6c0011f2d0cce0008c90866300043af432d80023e8218ec0011f390c3e0008ca0861700047d1430980023d3a183c0011a090c160008fa6860700046c3430180023e2a17ec0011ce50bde0008ef885b7000465142cf8002353215fc0011d950ade0008e1c855b000466942a980023af214fc0011cb10a760008de885370004635426b800231b212dc001192d09160008e04847700045dc42318002300a115c001066508a60008f4a84330004773421780023a8a10ac0011e91084e0008ef4841f00046c04207800232c2101c0011a6907ce0008cde83e3000472341ef8002331a0edc0011ac907660008cea83ab00046cd41cb80020cb20e0c0011e3906f60008ee28373000478f41b1800233920ccc001196d065e0008d948323000479d418f800233da05fc0011b3d02d600087e322924564a2d8837017e203204bc785012e04ec3f19149016a1e340c740b58002004405a816321a64b6422687f8831f00048a493af242e0a8432288368277063c3c280b5012e04ec0c88ad90efa16920c8c0b5012e14d20c7d14907224ebc96d418d84c6001a09dc13b042505be00082a1242e19243258bd111ae155a0b3c0011e1e095c79d40d7804601aa067c001000e199c0c086b705b901ae06b805f80020d646c040458cca001a008c05f0f0a025c0088ad902ce1372008c7850efa13dc0008163019e01140b8806d002205bc02f8785016a025c3c6882905ee17447f8886905aa06f440e404580be01b40b187850022033c0b78045012e01ac007914b29f21dcc3c68a6902ce2d5c5d58353160901ae0c6805f00da058c3c28011019e05bc3be84f7217607e443482d5089e01ac38c418d80be01b400880cf02de02d404b81e90bc617b40c0818d0002058c3c68ff514d209c4156418d8d6e0db20c0c0011b06098c7a5416f808e105c403809f0b520b6c98e40cf8002025c008805f0a7a058c0368d5b008e05bc0008d5b008e033c7f8931f03820004090812510c61fd41fc8b1482df105c0dc81710bad059e33280b4819f00046ad84172719011600080b52526098c6be40118022017c004804505c6033c3bb87e0819f017c02280b500120044067816702dd01160008e99256e201c32a809f17aa0cfc0368045233240f40dc950d0452076c2b98dc282df000425382e30dea04ee3328b42819f000402f80b51d324adc04f80090022033c8cc84a705c61bd43328a96819f000402f8163254201b40dc8191012e06c2008c05f00020ae403680111d324adc19f8bd500120c847b3809f100e40f48cc815d29f2076c09284e91129004600080b50572452400881ed247216ac06793a9056e40c400e8d5b2922033442683a90fc5033e00082b9002207b42d49239019e201ca48854b04ae3c3c15f8f04819f00048e3813b0a960afc1318d6c8023000415c800f0022011c0258d5b238e09442dc82b718ae098c409405f80be00e40698785019d034e000832100363d9a02fc78500be033e3c680970722033c3be80470bd20b24095816301a6479c14240cf819e17a4164812b00720e440b7877d0002059c0b188a910da1c4c0698259049e35947988eff0612065a0b7c001007217a416481631152033c436812b138a1c4c12c824f1625033e01c80cf02de00042f482c907220b9c8a492db119505be0b7884e819f17a4164812b007201b490084df02c60a1202fc58f000200e43c283910c9a40b49d180cf0ae610dc21e803b00be4ab40c0801b094e45f20c0c0010fc60b941098e950a09033e00093a3015240b498788c31fde193401c8557019e0b2c38d82e50d1a15e2067c77f019e0b420b7c0392176058e1c2806c82b3))))) (q (q (q (ReplayFast.packedGroup 6 0x81400083410636037a102c0b70f1610d4102822b0db21c4c00b40f1800203c2115c00100c602748a5818501e1081605b809d0092031c0008ff1016e027421a810f04021e2c4608695040a201c13b818706364832102c00104021e2c18d8174840354fc05b410f88c2110400f40f18386082205bc0f1021e02dc219866f0da2007c1028200843b081c0ec821b84aa06c2102d1491106459c38386ed1ffa08ac0428fb68403043c05b86d123fd07fe8f08fb6816f07fc05b84b722921b5c441822a816f00040ff810f01e21e2c05b8371075a186c13b88c0816f07fc8a4810f110602dc8b341ff81e20d02087c0f11fe2043c2198340821f03c47f8810f073a0d04201903282d714ac91f410f81e23fc41c088770cea1de41c6821c81e310fc21a844102d603c408782011fe2081403187e50d2e07fa102cff1087e110408785eb00c60fb4009838d05a108062208435040217bc2f080630db209c4281420181e210fc220810f02d610d41008063040a1f92100c44101e210fc0b584352292220c2a3854d08c218dc36c864f0e321c1c37691dd0c022532078c16b088210d421f80f103a617bc7f8820104361cd4349869d0a8e1534460864f272e459a10dc697043508ae05b8718843703c47f88621086a110436c42058d2e2302100c88301e305ac220843501e217ac07886dd08c2018c04f87e5230e07fe30e86d882d711040b5833f03fb132c02d8ffc82d71104217843f0aae000427791490715037606e820901be05aca4c41fb8dda1c620fac21b045a3ba20f2c20503c30fe40e241cb851a05ca0e4c40723c607120dac56f1f9506ce377817282ff1dec04841718daa0812048c091028b00040a2415f800206ca048c77910da1dec0af81cb001607140b889d1012203ac46940918aba1a14048817e82e30a5c0bf415f80020dd40b8877b0b0e07240af91af017606d413d844e8397002c3ba89d4837f00040df41c5838a000451641c5801627220bfc82902e505f600081c882e700044e0800b13e905a610a81d907a20d620b1c3d506f1056601e8041068104ee000831e81d3150c0c2955c81c700040e1845081b31b5482b401b81b20bbc00d40d380024c62067c0010f161e440e180cf056e1144685829f05760302067c001063102d600089c6814f09c4121401984c61b5c114834109763ffc1ac8019016a002c0538ab2816b000400c82630dae08a41a084bb1ffe0d645ad80a787aa076409380de80330d04208841b00320f1c02f409780022a9401982a6805f0004a31848d092600ba036c001014d002603585ed00120eb43a780010f260eb415087310e3617ca004c06b001217b40f38701000201ac2f6800903d2003c0f38c691fe21e4c90b87130df60004009801f09b61dcc200826d019e21ba035c38106821d3c1654009800200241d6874f22fa04ac3c987310ee60ddc008c001002100e600081c5047100460e182388013000400485ed0416007c00887510f26485c38986fb0ec2136c0038181067a02d2008c00100121c1c0f085ed003e00443c992170e2624dc1f78fef02d21134225826d076a0fac12140118e02002691d914925b648ec8a48009002215dc91c80410bda007c3a782c10dee1c442e24011800248e400785ed0e1e19142d9825102fa1e4c13893de80130eb43a784e48003058c000878f002200240698039078a072c1bf87850f1a485c22681ff1fe100063c68000803310741318358800300240718ff107221e3c00880d300720f140e58097000201b41ad9143240e40dc13781e504e20b4c00c8ce908de233200cc86d01c60e443c780110012034c01c83c50396000403b865304ee04b41258c6900d6169c00c86a5269a38da035c78f0722034c035800903a6000409688bd004e03a403d8472826f09c406740e381a61e3c0ff800881a700043c7801106ae01b408b81210012074c0698e3f263e08dc100826481a700043be878f00220d5c0368117024a002402381d301a60e4495891e922d20334264843d070a09fc39e839b0c06151c34985ed0f1a3f8434480e281a700043be878f00220d5c0368117024a048400481d301a63fc42358bb7263a01d41a5878d0b4e16a40bf817310d9034e000878f00220d5c03681250242002402381d3048607f40fd878d2292480c39e886d00ea08ac138807680131e3c09d80d3026e056400880d3026e1cb41a583410e4250c400482e2826f01b400081f50682049419f806301a6027c00883a10a5e00241bf83c505ca0b8c81e8445262617ac39b9431069604dc2af869283eb07d4004821d88b6006e00d82d083eb163c06982cb00120b92069c01106ae1df400887e100da0004004837f078a034c1d8832106820574274910b214d023e047803a81af16a4a8f40018f1e1e14008878d0002058c00481cb01ae0d049cc82fe81af00440b180010012072c3be809f23320c8417187e0800309f400085e303d211ac3c78713082d00061aa827d08f2035c3c68ff10f86058c3c78039002200041bf844c81af11ec23c83550f1a120c10e827104de0e441aa827d08d6058c3c7803903ea3fb406b4483872211ec23c827d1fe21e3c263849100d511ee13e846b18d217b43c79215002111e6453835584fa1e3c008835508d71e3c80b8096882f011c025803905cd0cb65db817484fb058c13e43038a2a) (ReplayFast.packedGroup 6 0xffc84c8b4b0e3610dc25a84a30c92035c806822b046e1c5c3b9813d0506028c0d6814b031500a60288453070200e400f812d026606ac0aa86d1006a013c8a481fd1ffa00a484c8649075622240d040298702039c01481bb03370244006402987023ff48a4804f08a6007c103819b0051081e29081c283fb00d402881ab070218ec7f8403580a206ac0aa86d1007204cc096838103fa0ffc59c803504560cfc3b941fd80720554028878302660e043ba800d038505560aa81ab0da219fa0b2c21b040d0556028845702aa05940e28169043a0f4411d416582aa06ac0288381079a07f4010884f057240d43898383084a29340b2873b1a520d6411dc36d04aa0d720fec63b035505560288039025a0e0400f804f22923ffc9d98155034106ae028838103ca1a0c7f841538a82192439a887a80a300e4326805102a606ac0f2812d0bce09bc05280e70cfa0b249d184a103fa087c09c82ff229107f60fe8402843f007c8198139009e1cf20d5c15300a200e40d58241086e10cc21484b3038a087c90b8749047607b499d81c3062107b62f4864d04a2557400782ff03d908ee11d833307aa0dba120c1532566087e02881cb87fa04e40fc8172835712d40c0c7830cfd054e02880390daa079409680b704de079a09dc1cb10d904262ee86d3096619f2028c03900a204b409481090c9a1b4c84c85dd0cfa12d40048429003e04ec12880a910da0a340b9862507921d942c481c282771774326867d00124264436828d02e60f2499d81c28213193436990990e92177433e84b504d60a6c34580e90385014632680510f161e0c84c405180a200e4083c13301d6070a028c039014a4e8c2ee864d003e1b4c08f90990cfa15dc25084b5085221b400481f1051a05cc3b486250dc601441188794807303b4084815303021b54214813b04820fdc083821f08a608e40d5874900721a2a0d5c0ed027609040a98181021210a436a810707ee087c1c085e90472007c095822b16961a740d58772843f19340528277043e0942083c4710b360ce40838202843f03b49ef822b2676071c436829303e10606076815307ee04241d680a501be166c0c0800903e608ac13980ed07ee0eb413b80a500261dca0f9c57709420cc20c0c3ad01da06041fb4153856e03b41fb8153075a060613781f3000e04ec08486d70552087c0c042b781da0424436847101da0a4c0f8833902f9054e07683f70212054c1c0864d04de00b40b98139177e111c33e415381da04ec1208153056e19fa120c29b020e0dea0a9c0ed021217a409d847107ee090422982b70cfa1d54806835502a60ce401cc1a700710d5607681070406069c2cd8038856f1b54084424181da04240eac6d5256504ee08481d9040e090c14782930172001c36a8240800303e40f2813b0002032c21d8007029e095c15b41b9800e053c12b9499036104ee07c81e50196200c2588007038a098412b81b90839000608080f903ca032c21d800704c200041a188a703a900060f280f9051e0a4c1aa83af019610ec04d921f027600021d7c0f903ca166c1f98311038a12bc27c928102a50df607c80ca865b1db41154329878e0c2435b8304862307bc0ef83d506a50c1e0ec83ef045106e60dc82b7914e06c20dcc8a703720f541ae424383b2098c10341f383e60864083837c83ff05f406f41e7825a0cbc2f383af0d920294326868101de12843a78755081e0adc096832f014a4e8c326801f03fe17141f086e30f4e079c194820f873a155a085c24303210426085820f042a04240ed420f821a041c10742b79ffe04e2085c1d90ffe042c10342a9848605ca0ccc1f3060e1ffc4138198845f04bc07e80ec825304a418880ec845b0cb408842278da2316a111c86d0443088435c86ab06110886110821483230644117812102e64c7c20042218d5a0c2a0c8c22f02e604840c7c18f032207641138216832308b411082ac831f063c1548223032108be0f88173056e03060ef822f01810ade0f88173263e0adc11080c0885f08b4060441d829e10341ea82be8837108c130841787a20afa1fdd14d00c50c86048832087df0f541ac43ed82a20d4c1e781de87d7085411483cf06b105c63688170878f1ab43548228878b12ec0e243938726219a09fccb3027d0ed603e81c487530efc0e243918a4e07121c6c27707010b2e165800b14f50e2e1ae81c107a20f3c0d881b9188a1b44031438593960dfe005829e85c72b3c00582e2865f1b6413b83ac80030004197431b80020c6a0eec00103b9055e000815680e700040394135800204d20f5c00103d50dde00084fe86eb0004306437180020fea1adc00110310d5e000857e84d30004134435580022692153c001054d0c5e0008316867f0004505433d8002182a0d5c00103550c8600083a8863f000449c431980022d1a17fc00109dd070e00081c2838f00040e342ef80022cc2171c00116ed0b460008a308597000457842c180022dc215dc00114650a7e0008a2e852f000451c427f800228d213ec001147509ee0008a1a84db0004552424180022ab2115c0010f25081600089de840307641568253036104e6666824102e5043e09c9430816f1e2c05b854f0a9215541008441021e0e0407480e2821f08043378433021e45247f886371106459c36487070dda3ff41e08fb7046a181a100c2010f16)) (q (ReplayFast.packedGroup 6 0x480c02381d30b06008401688c70b3a045c0dd81810186019c20a810f006e485c43f8282806f1d3c34382e705623a5a01ac16904020e9c01a83d104a60afa016c021000205c419d81c48043000401081e50da2006407680210206079400085dd006e00b4135829b03e210540d381c6806f006401081e5105e00042ee80ed0206026c2c1803702d20a6c0f881c5094a10540d380f6806f03b4016c29310d900860008803003100060008019005a011c01091e6800300040288019005a00dc0e78307038a00e401080ed07e6014c257817c80a70084065801880a300e40108019086a032a000c019005a00dc0e78039004203b40008065086a0c4c1a18101037100de00c802d008e008406588a723ce001c00c8039086a014401080ed068604040168411006e38fc0b3821905c2014c15140378032000416e402d80720084076801900c60c4c016829300021b5c436402d80c600640168271061200e40108313042e027c0a78007233209bc14e80bf00a60154183840d07fa00dc2e44055831e00e400c80210196053c031809f23320a742088007042e0c4c1ac838f058e17543f4882b127e1c4c1f8402d805a08f40b94039804203b400380190206026c01c921f23ce10b40a7804900b204341ac8309077a09bc411802d1e060862025c54505fe22ca01cc039079a006401080ed0206026c00382150ffe0a2c12b91990382091413b830b04de084c02a94430fe21ec430840398032008407681030136071401c921f084500e6010803901da0064081809b021a487c0a7403981da040c00c805702d10086003801900620084038886d044209742fd804b018a030c01c85e12a4e10fc0b580871c7e018c10682bd04ea1f943a283de810f001c12e82210bf6199423087d50e0e1dac04c8377042a095c04381c08073001c018802110da09740388038809700844368071038a00c400380190096013c7ff86b902d1029e0a2820481331cd406b40878ca6452c0bc90f080e300c400c80210322001c436863b04b9013e00382150846095c95881c0804300c401080b703ca00640c892430071008601880190042013c36c86390321013e00c804f00c60084138802d00e2490c0b94071813e08ca027c02100620064023804f27663fc4105863905521b643c58523129a14548bc9177019a070c04e8279036d01460ec82570361013e0f29243263d012e0e28019029e108c02583d703a21032018c031096e12ec010c019004201247ff83fa806300c4003886d06520064092810b04e205d2018c00710da199c1c28019054a030c25984b5087200c403180f100260c82025c14f000e106c0b44031804221b400c8039024a07c42f180191c7e001c356803102ce0c0404f841f22961c4c1f04031800e0a4412b80191c7e0ae40c882370072012c10580f9009e0d7401881bc809f001c3568291003238fc15c8191046e00e4025820b01f2013c04f914b05ee0c74018c05500620262027ce3f08c20934132404b803204940f7403980420714003816900721ffc35c886c8073001c0e2816904c200e420b8422807300640e2800702d2095c01a809f0322118471f804b00720882025c02110d900e632982652295004e00984a1045500d61ae83d10381008600c8191004212dc31b81e480431a9c0e280190322082c07c800700421b5c366816904c2095c1c5803500720d3418e82bf0c8208dc1b1834f010e0a541b0827306cd00e600c83d12562108a01ac26104160ab411b8199022e07ba010c01903ca046409286cf08c5006601c8021000e090c01a804b038a013c028941300321b5c0b1836c80a301440108035014e21cc00480d704560084025817f00e1035e2bb8330814f0084003809190da199c1c2407180a2070c06f4051809e00d401080070072035425e87830511013e02581c5006a0084003824300be05a41e8826306d9012e027878b009600e4083812c809f008401c804b025a0eb400382770445012e01c84bb10da00d40108341075a001c025804f208204dc194404f8042001c1d6863b00a1012e01c84b30042001c333804f149a12e41e6803504860d041d6809100e2104c02582d503d2178c92c832904e20be2038c021000e199c3308243007203e437280710e261002038c0711639024600386670cc212e425984bb079a03e4105900f0dca0c5c038c4d900625412027c021000e199c3328039096600d42918707236204d201ac021000e0d041d680391fe200d402784bb07d221b4028c0a70651013e01a802106823fc41d68007007204b413b822110da18e4197403580420d041d6800700723ffc05b8035096a21b40968277044100d601083411ffe037c014c31b0122070a010c051070200a40108ca900420714028803504b20c1c11d83d502c900860278051005200e425d84b30cfe1d3c1c1873b070217a436583cd006a096407c886d049e076c0ec80bf0612014c2fa807100423fc442782b906b234a414e40718b96082c03885a30f65013e0288029009e00e201ac029006a01443698039096619fc3aa84530212119480683e5009e04a40d28374806b00a40288039006a013e08f8238806b014401486d30702528c2f48035203e0a0a01ac0290da601441c094a3006a17a401c86250eea0a0c32386a5094646fa01ac0290da601441c085e908ca114c01c801f0cfe) (q (ReplayFast.packedGroup 6 0x1c40e2400d80ae017c018800d07020e7401484030f061d24aae807b038a0e2401d83cf006e00bc096826f01de039c10f81e708e500de1b682bf04be0d62017c0570236003401d878300f60e0401b82710f0221b4036948b005d01ee00681cb001a00a4018874901021e0c1c0839d08065574039c38101c60dac039400d806217a400680d7000100363c180310bd2007c02b8029001a114c2328001008231a403c807b0022021c80687810cf9021e0d2809680f71e0c0cd8010801b1e0c00640719eae01c4678400d80ae00c4014801f0e920034000407187a23d52006c64d033a010467482ff038605fc006807103ee0942038c18300ab17a432692b301561b2404a403180ea00c402a8341014220e2033c069068100c603a834100e2015c0e28fff011600c4034806680ab01c403a83ad0682118402b802906621284007807b011601540e2803100ce178c39a862503d100c61e7803080ab01d41d680290662128400787290e560d04230808700a902860428000810f178c31981e880ab015c03a83ad07b600a419884a1001e14ac230834100e201ec3c182d30a2a015402fc127000101561d6801d001e118402f805510da070c36c827501e501ee394872b0bde0ecc7f887350c6602149c3407180ea0d0402b802900e20cc43938877001a12d40e14071875a0d04230807b0cae01c4a0980d5001101c602b842700e202dc8a48ff100121bf438580850b3218cc7db407b868200a4226861700e101d6032805780f6015c0ba4055805e12a402a405780f602cc02b92b10411015e000807b00ae00d405980c5018611840918c4507b21eec042823502ea134401a83d903c60bfc2308029094207cc39080870dfa48ec03883cb112a0d2c3ec814304ea0c0a02bc0b3018a01ec0618057014207ca02bc0b300f600a403185d922920cc402b8074814348e4104407b8166000405080c30cea03349d184a100f613440c382311f8501ee43680c3024603943dd87cf02e61dac03d828d0f0601b410a40db85fe13440c380db069503360508675016619dc0618001007a048c072802902262edc901804b0f7613443a788c9082902860598001007a03348a680f1188a027405080290e921d3c47740f180520e6421587491f6903960308bf281b30f3c72540b38166037a06bc08518d102ce22880d7017602cc11c40d785fe067400040b381661144014872d0002092c2f4801f008231a40ce92670f761cf4157834b066a04bc34592b30312451a059c02901331d24aae4097834e06a434740898b120c7c0af84190a1e19ca043c2d7247101c67fe870d229101860e981d70225013e1df8fd5011246fa014c7550aea15dc03093b3009e01c40438029038a019c1e7808b86da06341ac4067845206341bc40298aee013c030875500e20004033853f0ae2021c06f811b075a11c42a180850052070c8c181b700aa0d1443640878eaa15dc030800100ce4ac4090817480e30184034cc450001019e3aa85770ae2032c0ff40618eaa15c42bb806101960dc2030c06106820196090800080c31d54104402f838a00bc24482a6809f013c3aa80610ae200040328127015e037a032c0af03fd01863aa804f015e017a02cd2b102e9015e0918000809f1d542bb85750ae2013c3c0886d000e0c5c333809706ae09b452681770fa1013e2bb804f01da032c14781da809f015c2bb8755009e38f4000404f809e04940ba405784061d54018c05f024e00c200ad35d002a0e8a028c9d500160a5a00ac015049a1b6a024d5172745006e1068381009230fc1ee8283050a07e41c0803d25ae0bcc031820d0b6216a40b083990036145c43683e7070200f4031863f070e1d3c06c845d074d0126982818f02e500e673e8e7f0d5a393201bc23f036500d61a08063006e053c04f803521d900de0348000806b0484104402d816e2ce2014c5150a163fc43ad40219ea60f547ab401987020d04aae8fef0c9a1d245da4013813e004a000c0190002008402484410ba6179c1db84cb0a462fcc066914d013a028401680290a220f041f181530492138c38c402d8cfe309439a81568053006400080210882032c2e983b70a4625340c840218042000400c802d10da00e4463803503a6011c90185e905fe00dc09281e500b2073c20a8555013a51940288147035e33e40144051806e00e40e140378002006401a920305fe17a402381d3005a231c010819110da01440f78353017607c420a8555013a519421d81e502a20f4435981c505fa189c3da812b021e00da028c8c7028e0394098843b20ae47a4066874911560e4a01ac019004200d40f281250222006401a81e50042049408c813904e2118a01ac02d000201443a787490032231c010819110da00d40eb82270876016402b92e904d6096c35982da80b30a6c1a4808b0d660c3a02bc431018a193481681d70bba01847e183270cda02cc87882d8806b00042ee802d00a20064010842b0732044c20a90910aa60d1c0288113007200b443683a7006a07148f1805584d20a9c23b80538582002c56440518042006401681910002415c0f290470c6207141648034807300b40108001003200e402881e50bba1e0c1648035038a18ec0c84051805a00040288018807300b40008019007201463c19056807300640008bb703ca1894294801903ca073c48880010bd2) (ReplayFast.packedGroup 6 0x1b6030886d0016005413f80511f762164827846680c3002c00a827f0a36029c0288fbb10b234440a281c302ee15943bc803100de064c13181f0802b002c13f80a705760054027910d04fa1de400582bb04fe029c03680510a4a21b40308369053d01b6005827f014e0aec00a804f221a1dd413e4061802a013c0cf851f00da3b0c27692da80bb17a4634405982e6039401940398006014443682930cca02b400380e300720042029c49500a500e62f4808e804b142c28a8070800b03f406e8005004a04442288209013e00e413b805900020ed402f805d01ed01661d4947280730094088845101ba03f407d805f00ba011a012c00501ba03f401c80250472000402f83dd02a204140cb40258006485c03080b703c20ed4020819d00be011c117802d0049011e04f80c68073037407e80df02ea011c04f803904ee03ec063805e807300e403b806110d9001606e80fd0192001402c80de800b03f406e80c902a2000c41f8103047201841be805f01f6035404d800481930444228809f000200f4064805e81bb03f407a80dd02220824326807d010618b407c40dd81ea03f408080df01ba041c02381e30fed040607a8003107e17a411c80470fee041a07ac151000603d40e9810101be05d404f8107016e452409f85ef10da00e48a589370455041e03483ec820303d408180b70201040e436808b0d660bf2080c6d107d903d608884510412193422080f507d903f6019817281f3179c1f640398072380472986b91d0903de1b980e8806703040198c4501ee07c2019c0f9041600ca07dc33701ad03e606082090c9a03d636880848197032c43640c1818207c203bc07701e903de21781ee81eb1b64436402f893e101c3c5802f11b1008e1c880230b39029605280ec81e701f4003402f8c8e00ba078c6850391035606a81e081df035443640ed81524d2a075c78b10d9031e07c80c6819303e406440e981f203da073c0f9038d039607c817c81c303e40df40db825e03b206bc13101d9019603280ec81ab0f14076405f80be03b2067c4b701d9033625a80ec819712b407640c5895603b2061c4bd01d902ce09380ec815b048c076407f80fe03b2055c0ef01d902a607580ec814b06ec076407980f203b2050c12101d9026607080ec812f046c0764095800605ba025c53b009500ce1168238802b00cc00a408f80060b22045c0030255022600182a0810f000c43f408580064262041c0030d010206001867a80fb000c33f407b800616ba03ac00311b501ce0018b4a80e30fd40e2406d873e0712032c4b30389018631c81c480bf02140e2405d8106071202dc61f0389015e31581c480ab14ac0e2404f834609ea021c60f05a100c6236827c805f000c5da40158006162c00083650742149400a8539005e033c1b283a1002a149426581c3046208ac02e87330e7a10241cd816d056500be2928fe5008600fc2a185731ff20aac381868102b100a631d81c4804f071425c80ec804712bc0e2401384ba001a006c2e51b1a0bb2001c003001a004c3c181fe80270004006815900060d7c3c187810052003401183310026000c0be81748047000400681590e0248e2006c783005e008c32682510152003c7f78057001a007c000800300521d24018819d0bd207a40f682ff004e314433a811d032900c6201820e804f02a4007819d03d208d417f80548047008c017803103aa1e0c001800100460674020872d001a007c01781f7037e02ec01882ff005219d421984290012009c8c582e7236e4a92017c00d00061e0c01740318002008c0ce85e9008207a4396800d000603b43c18031038a01f40be802f004a03f2018c783079a008c0008041033a1cb4006800301da469c0fb81c701f9008e3c18031001a00ec02d805f0046015c1c48403073a1cb41c080e9206600dc1e781c500d64b0a011c0030422008c07a804e80b7003401883810052092c1ce84030e5a19d43c3805f01d20dac22c845480631b5400683810052000c02d80310986017c1b580f50111017e006800303b900c6006803080b70034201800308524cec3c181dc80af00340008c4500061e0c0be8450801b00040018d67000200f400180ed005200340308675022610ec22084310096091c024cc450a1a016c7448469038a012414781eb069101262a7854d18de31cc1e7879a8063166c228402f82fa08e2006c0cb0007003401886d100ea003400180690701000e03a80310052000c201839d013200bc0188075001a1774326801f00921e742ff85fb27710126396802f006201d4001800d0bba193433e801f0f06002407d8717073a100c2fe85ff0bf6188c87f8723050e0bc419283b10d16023a017c05702360002001c031001a1774326867d005e01d400f8057188a3fc48208049029205cc3ce826721e204ec2ff805f023e000c3c1862300d9000e00181f51e79017e0968287096a0c8c004879e804f092c06d8026804b1934052802504e60d2c128402f801a01a4018800d0bba01d41c0864d0cfa00a41ce840310da015c3a4874f2aba00bc11e803100ea0e041ce802908061d24aae800d0bba193433e801f04de17fc09685c50852462c2df402f815a100c00f8127010a1eec03f803b038a18f4039866d08fa117c2e082ee801b015c032800c80430fe40e2802f00be0084677405f879e0f5c676402f87f2)))) (q (q (ReplayFast.packedGroup 5 0x30fc05181ad01d2053424f8008801b002c00e8429086e00440a0864d0daa2ec4006840305fe003c01f82df23160baa005c01d0022001c000819d0016050432686d501022ec443683c30526085c1668c0d02ba0a7200ec011000e007407280de803b000c028878b008a21b2008c001000e10ec0ac84610022031c04e801d0b361f140694011800e031c04f843b02e9001e001803b006e00b400880cf10da001c0ef81f10d620bf2003c025003e014c2c38051006e00b400880cf10da033403286850176077c0f8840b065a1adc00384330d160c441a9807900fe0f4c39e804f2912013413f4025804a0042029c011019e0334115403b82e600dc01680c0806f00440598000805b01a40088091068200960568000802300040088055010e00b49f980b708921e2c033802500be01fc038819d063607dc052402582e601741c4803b006e0f3c012833d00d5004602a80b7010e11243c5806700020044049809902e601741c4803b006e014c0ed8225059d026604380550f1602dc22480110132036c000802d27e6019c02f831b00e1004600082df2746017411a86c9050602a4008408780aa02dc033809a80ab21b403380130046021c04585e7014e02d41c4838d006e1aec0ed8055017d02d6033886d0026008c04385e701370004050809a814f019c0008215007602840ad409b813603f2052c06b02e6026e002815100be0364727406d877601b2033c06700d202462ee86d10102023c00d406780ce01a400080a1041101c601d8037079e0e2202dc05b10d901b61d282ed0015008e01183150d761acc182406b838600ca030c27701fd002e005835a80ab002c3e3405380161eda01cc00b13a100be00580b4804f092c0274023862a0454358830a80330154038401588fe014a005c00b099a0052005c015001600643c5886d0526125c19c4019801602e401c801906fa03841014019801600e400a856f01c2008a005c015012200543c5886d0ade033400580270b06000c000805101421994003802f08fa017c02e840300d6211400c402f800600ec186845680170054013800b05a21e2c030856f002a1e2c062800100c2025c050802f2915009e00a80270f060142013c01500da03341bf801500da031400582d1002a01b4061886d004e1dec3d0803080db01b400a80918f160182037c05f01f901b60da801480c302440794039802a03ac00a877b00721e0c0289063009e05ec005831921a900e605280158006002c030886d002a09fc0288fbb10b2413c2b280392902013a01cc00b00da09f4030886d002a09fc0288fbb10ba22340a281c327be4e6c342804309020544000803925f5) (q (ReplayFast.packedGroup 4 0x1c149800f0882008401e844300a6006c1f5839908560e9c1c3845d00320ea403f876d002d006600780090031006e00a8009000e0a4c0078441004200f4218844300aa01c402580490c92005e7da80c6802b003c00480130012001c00a807300c20e0200ac00f0012008a007c02f000e005400b81730532003c0048215000e05cc14c8009090a125c00d8031008603c42b6401b800e12643bd8038802f005400480070052125c040401581d6001c0088058801f001c00d80eb001e039c019801102e5002e0058713002d003e00d804d003600b400780eb0012001c0058035002a108a01ac07d0076002c0048067263d00b600d802c801f006c02b805b001e013a00dc01b00f6000462280348037006c0348062803700fc0008c4500350206149821480f7177403d407f8d4e0732024c6a70091015e02b886c80fb02dc4364017802e21b203dc6a7011d01e6162886c809f0ad402740738d4e022a038c6a70111019e460886c80cb1a9c03e40558d4e01ea029c6a700e50136717886c807f1a9c042403ba98221b201bd3e1009d00b6366886c804b1b24436401d8d2a21b2008c63710d9003e0c2804e801b1a5c436400b8da221b2004c01d0866002c39f80010016007421b8011003e001c00685e90082017411a86d5012a023c04582830502) (ReplayFast.packedGroup 3 0x1400180df047220fc228400788ea0542000c007000100262028050800f001c05080970166002c202800900ee00341c08283008207e41dc400d800a20fc32691ff001a1794041400d8e320b0c03c4009804a0eb40ac827504e20bec2b482f5089e05b4013802b0e31001e0508009004a001a004c0050166002c03b80750142025c059800b00ee00241c0828303f20172004c0050142007c005891f080a20fc32686ed05d201b2003c3ad04e209d4006801d03ae113c00581fa800b001400780eb000e03940f840058012003c075800701ca0012007c009001e004c00a8009000e0a4c0078441004200f402380150012))) (q (ReplayFast.packedGroup 2 0xbc16582e306a2002c06894c710ae13ec004400b800200bc01981730ab648140058487072e1a1401b400d800203b2005c0ef000201bc06b40078002002c23a855b0b160004057800701de02b49248859106a10841ca800d00d605cc000801106210036000953708ea000400680ef02a1003619580b08017) (q (ReplayFast.packedGroup 1 0x3ac1534007800a1014028800110220e12000c08d000203ac01c4001800a0e1400080070196002406b803302a205cc243805e801302ac003c00d000e) (ReplayFast.packedGroup 0 0x18051000a00040328044800300bc002800700020df414781db017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33337 : (runProg 6 (evenMask 217) (s33337,get4 s33337 0) p33337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h22 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R (R Z4948 u12 12) u76 76),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1890,(R (R Z6258 u16 16) u30 30),Z1890,Z1890⟩,⟨(R u113 Z2613 113),(R Z7257 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z3818,Z180,Z180⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5071 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2057,Z6518,Z2057,Z2057⟩,⟨(R Z2785 u86 86),(R Z7388 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z359,(R (R Z4120 u12 12) u76 76),Z359,Z359⟩,⟨(R (R Z1435 u27 27) u60 60),Z5301,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2223 43),(R Z6851 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2985 124),(R Z7574 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4757 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5782,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7003 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7728,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,(R (R Z5005 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1965,Z6308,Z1965,Z1965⟩,⟨Z2661,(R Z7301 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1275 u27 27),(R Z5147 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2078,(R Z6590 u30 30),Z2078,Z2078⟩,⟨(R u87 Z2832 87),(R (R Z7424 u88 88) u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z390,Z4224,Z390,Z390⟩,⟨Z1501,Z5397,Z1501,Z1501⟩,⟨(R u107 Z2269 107),Z6906,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3113 45),(R Z7601 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4860,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1769,Z5855,Z1769,Z1769⟩,⟨(R u49 Z2495 49),(R Z7114 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,(R Z7783 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1988,Z6358,Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z7330 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z269,(R (R Z3976 u12 12) u76 76),Z269,Z269⟩,⟨Z1315,(R Z5167 u78 78),Z1315,Z1315⟩,⟨Z2097,(R Z6766 u16 16),Z2097,Z2097⟩,⟨(R Z2864 u64 64),(R Z7447 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1566 u78 78) u86 86),Z5639,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u109 Z2316 109),(R Z6929 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7648 u88 88) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z4905 u12 12) u76 76) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z6014,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z7184 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1108 22),(R (R Z5042 u12 12) u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,⟨(R u22 Z2747 22),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4084 u12 12) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1353,(R Z5192 u78 78),Z1353,Z1353⟩,⟨Z2197,Z6800,Z2197,Z2197⟩,⟨(R u113 Z2937 113),Z7484,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4734 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1606 87),Z5756,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2334 45),(R Z6971 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7680 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z923,(R (R Z4928 u12 12) u76 76),Z923,Z923⟩,⟨Z1863,Z6174,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z7223,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),(R (R Z4981 u12 12) u76 76),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u109 Z1924 109),(R Z6276 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R Z7261 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R Z189 u76 76),Z3826,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1212 22),(R Z5083 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2061,(R (R Z6536 u30 30) u92 92),Z2061,Z2061⟩,⟨Z2792,(R Z7399 u88 88),Z2792,Z2792⟩⟩,⟨⟨Z366,(R Z4156 u78 78),Z366,Z366⟩,⟨Z1477,Z5342,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z6863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2989,Z7583,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z664 109),(R Z4767 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5791,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7007 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3305 128),(R (R Z7737 u30 30) u92 92),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z1004,(R (R Z5010 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1972,(R Z6316 u30 30),Z1972,Z1972⟩,⟨(R u124 Z2665 124),(R Z7307 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1281 91),(R Z5151 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2082,Z6648,Z2082,Z2082⟩,⟨Z2841,(R Z7431 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z400 u88 88),Z4246,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1509,Z5408,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6915,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3137 109),Z7613,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z753,Z4871,Z753,Z753⟩,⟨Z1774,Z5864,Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z7139 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z7791 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),(R (R Z5028 u12 12) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1992,Z6374,Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1322,(R Z5173 u78 78),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2868 128),(R Z7453 u30 30),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z466,Z4616,Z466,Z466⟩,⟨(R (R Z1571 u78 78) u86 86),Z5718,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2321 109),Z6935,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3186 128),(R (R Z7654 u30 30) u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z4912 u12 12) u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1830 107),Z6044,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R Z7190 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5047 u12 12) u76 76),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2044,(R (R Z6456 u88 88) u92 92),Z2044,Z2044⟩,⟨(R u22 Z2754 22),(R (R Z7362 u16 16) u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z333,(R (R Z4098 u12 12) u76 76),Z333,Z333⟩,⟨(R Z1357 u92 92),Z5242,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2201,(R (R Z6819 u88 88) u92 92),Z2201,Z2201⟩,⟨Z2953,(R Z7506 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4741 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1611 91),Z5763,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2338 45),(R Z6980 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3236 u64 64),(R Z7693 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4932 u12 12) u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1875,(R Z6186 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R (R Z7229 u30 30) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R (R Z4985 u12 12) u76 76),Z992,Z992⟩,⟨Z1943,(R Z6288 u16 16),Z1943,Z1943⟩,⟨(R Z2649 u60 60),Z7287,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z193 u76 76),Z3831,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u22 Z1216 22),(R Z5120 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2065,(R Z6574 u30 30),Z2065,Z2065⟩,⟨(R Z2811 u23 23),Z7406,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4176 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1492,Z5378,Z1492,Z1492⟩,⟨(R u107 Z2235 107),Z6872,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3016 43),(R Z7590 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4791,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5807,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7055 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3310 128),(R Z7769 u30 30),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R (R Z5014 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1979,Z6332,Z1979,Z1979⟩,⟨(R u124 Z2669 124),(R Z7321 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1287,(R Z5156 u78 78),Z1287,Z1287⟩,⟨Z2087,(R Z6722 u30 30),Z2087,Z2087⟩,⟨Z2847,Z7436,Z2847,Z2847⟩⟩,⟨⟨(R Z404 u88 88),Z4274,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1515,Z5610,Z1515,Z1515⟩,⟨(R u45 Z2301 45),(R Z6921 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R (R Z7634 u30 30) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z773,Z4879,Z773,Z773⟩,⟨Z1779,Z5978,Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z7173 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7837,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨(R Z1093 u86 86),(R (R Z5032 u12 12) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1996,Z6406,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R Z4056 u12 12) u76 76),Z300,Z300⟩,⟨Z1339,(R Z5178 u78 78),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6782,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),(R Z7457 u30 30),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4648,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1582,Z5739,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6944,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3196 128),(R (R Z7658 u30 30) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,(R Z6068 u30 30),Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z7195,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩⟩,⟨⟨⟨Z164,Z3793,Z164,Z164⟩,⟨(R u87 Z1187 87),(R (R Z5053 u12 12) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,(R Z6468 u88 88),Z2049,Z2049⟩,⟨Z2768,(R (R Z7366 u16 16) u30 30),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4105 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1398 91),Z5270,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨Z2205,(R Z6824 u88 88),Z2205,Z2205⟩,⟨(R Z2970 u60 60),(R Z7526 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4745 u12 12) u76 76),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5769,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2358 109),Z6987,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3246 128),(R Z7702 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4939 u12 12) u76 76),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1880,(R Z6236 u16 16),Z1880,Z1880⟩,⟨Z2574,(R Z7236 u88 88),Z2574,Z2574⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,(R (R Z4990 u12 12) u76 76),Z996,Z996⟩,⟨Z1956,Z6300,Z1956,Z1956⟩,⟨(R Z2653 u60 60),(R Z7296 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1220,(R Z5126 u78 78),Z1220,Z1220⟩,⟨Z2069,(R Z6582 u30 30),Z2069,Z2069⟩,⟨(R u87 Z2822 87),(R Z7414 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z383,Z4210,Z383,Z383⟩,⟨Z1497,Z5389,Z1497,Z1497⟩,⟨Z2242,(R Z6901 u16 16),Z2242,Z2242⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7597 u30 30),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z724,Z4828,Z724,Z724⟩,⟨Z1754,Z5830,Z1754,Z1754⟩,⟨(R u128 Z2480 128),Z7071,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3319,(R Z7777 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5019 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,⟨Z2673,(R Z7326 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u22 Z261 22),Z3884,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1307,(R Z5160 u78 78),Z1307,Z1307⟩,⟨Z2093,Z6742,Z2093,Z2093⟩,⟨Z2856,Z7441,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1546,Z5626,Z1546,Z1546⟩,⟨(R u45 Z2312 45),(R Z6925 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3153,(R Z7641 u88 88),Z3153,Z3153⟩⟩,⟨⟨Z811,Z4894,Z811,Z811⟩,⟨Z1784,(R Z5994 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),(R (R Z5037 u12 12) u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2020,Z6422,Z2020,Z2020⟩,⟨Z2731,(R (R Z7344 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4078 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1343,(R Z5185 u78 78),Z1343,Z1343⟩,⟨Z2176,Z6789,Z2176,Z2176⟩,⟨(R Z2889 u88 88),Z7469,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4704,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1601,Z5746,Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6961 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3200 128),(R Z7674 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4921 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z6118,Z1858,Z1858⟩,⟨(R u49 Z2531 49),(R Z7217 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨(R u87 Z1192 87),(R Z5065 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,(R Z6476 u88 88),Z2053,Z2053⟩,⟨Z2781,(R Z7375 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z353,(R (R Z4116 u12 12) u76 76),Z353,Z353⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5291,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2213 43),(R Z6842 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7536 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4750 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1625,Z5774,Z1625,Z1625⟩,⟨(R Z2381 u78 78),(R Z6997 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7714,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z4944 u12 12) u76 76),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1886,(R (R Z6248 u16 16) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z7246,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4950 u12 12) u76 76),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u45 Z1892 45),(R (R Z6260 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),(R Z7258 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z3820,Z183,Z183⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5078 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2058,Z6520,Z2058,Z2058⟩,⟨(R Z2786 u86 86),(R Z7389 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z360,(R Z4126 u78 78),Z360,Z360⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5302,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u43 Z2224 43),(R Z6852 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2986 124),(R Z7576 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4758 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1655 128),Z5784,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7004 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7733 u30 30) u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R (R Z5006 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1967,(R Z6310 u92 92),Z1967,Z1967⟩,⟨(R u124 Z2662 124),(R Z7302 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1276 u27 27),(R Z5148 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2079,(R Z6592 u30 30),Z2079,Z2079⟩,⟨(R u87 Z2833 87),(R (R Z7425 u30 30) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z392,Z4232,Z392,Z392⟩,⟨Z1503,Z5399,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6907 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3115 45),(R Z7602 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z750,Z4863,Z750,Z750⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z7123,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,(R Z7784 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5024 u12 12) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1989,(R Z6362 u92 92),Z1989,Z1989⟩,⟨(R u49 Z2687 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z277,Z4030,Z277,Z277⟩,⟨Z1316,(R Z5170 u78 78),Z1316,Z1316⟩,⟨Z2099,(R (R Z6767 u16 16) u88 88),Z2099,Z2099⟩,⟨(R Z2865 u64 64),(R Z7448 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨(R Z1568 u78 78),Z5645,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2317 109),(R Z6930 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7650 u88 88) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4908 u12 12) u76 76) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1819 107),Z6034,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R Z7185 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1111 22),(R (R Z5043 u12 12) u76 76),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨Z2748,(R (R Z7357 u16 16) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z330,(R (R Z4088 u12 12) u76 76),Z330,Z330⟩,⟨(R Z1354 u92 92),Z5198,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,⟨(R Z2942 u123 123),(R Z7492 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4735 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1608,Z5757,Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R (R Z6972 u88 88) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),(R Z7682 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z924,(R (R Z4929 u12 12) u76 76),Z924,Z924⟩,⟨Z1866,Z6176,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z7225,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z4982 u12 12) u76 76),Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z6278 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2635,(R Z7263 u30 30),Z2635,Z2635⟩⟩,⟨⟨Z190,Z3827,Z190,Z190⟩,⟨(R u22 Z1213 22),(R Z5084 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2062,(R Z6550 u92 92),Z2062,Z2062⟩,⟨Z2795,Z7400,Z2795,Z2795⟩⟩,⟨⟨Z369,(R Z4166 u78 78),Z369,Z369⟩,⟨(R Z1489 u30 30),Z5372,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2230 107),Z6869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,Z7584,Z2990,Z2990⟩⟩,⟨⟨(R Z665 u78 78),Z4774,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5792,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z7032,Z2435,Z2435⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7738 u30 30) u92 92),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5011 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1973,Z6322,Z1973,Z1973⟩,⟨Z2666,(R (R Z7308 u16 16) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1283 91),(R Z5152 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2084,Z6694,Z2084,Z2084⟩,⟨Z2843,(R Z7432 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z401,Z4248,Z401,Z401⟩,⟨Z1510,Z5410,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3139 109),Z7625,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z758,Z4872,Z758,Z758⟩,⟨Z1775,Z5868,Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z7141 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z7792 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),(R (R Z5029 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1993,Z6386,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4053 u12 12) u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1323,(R Z5174 u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R Z7454 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z476,Z4624,Z476,Z476⟩,⟨Z1572,Z5721,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z6936 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3188 128),(R (R Z7655 u30 30) u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z7191,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩⟩,⟨⟨⟨Z148,Z3771,Z148,Z148⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z5049 u12 12) u76 76),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2046,(R (R Z6458 u30 30) u88 88),Z2046,Z2046⟩,⟨Z2755,(R (R Z7363 u16 16) u30 30),Z2755,Z2755⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4100 u12 12) u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1358,Z5246,Z1358,Z1358⟩,⟨Z2202,(R (R Z6820 u30 30) u88 88),Z2202,Z2202⟩,⟨Z2963,(R Z7507 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4742 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1612 87),Z5764,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2339 45),(R Z6982 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,(R Z7695 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z933,(R (R Z4933 u12 12) u76 76),Z933,Z933⟩,⟨Z1876,(R Z6198 u30 30),Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R Z7231 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R Z4986 u12 12) u76 76),Z993,Z993⟩,⟨Z1947,Z6294,Z1947,Z1947⟩,⟨(R Z2650 u60 60),Z7288,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R u22 Z1217 22),(R Z5122 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2066,(R Z6576 u30 30),Z2066,Z2066⟩,⟨(R Z2812 u23 23),(R Z7411 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4182 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1493,Z5382,Z1493,Z1493⟩,⟨(R u107 Z2237 107),(R Z6885 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7592 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4794,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5818,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3314 128),(R Z7772 u30 30),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z5015 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1981,Z6334,Z1981,Z1981⟩,⟨Z2670,(R (R Z7322 u16 16) u92 92),Z2670,Z2670⟩⟩,⟨⟨Z256,Z3880,Z256,Z256⟩,⟨(R u91 Z1292 91),(R Z5157 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2088,Z6725,Z2088,Z2088⟩,⟨Z2850,Z7437,Z2850,Z2850⟩⟩,⟨⟨(R Z405 u88 88),Z4308,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1516,Z5612,Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R Z7636 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z774,Z4881,Z774,Z774⟩,⟨Z1780,(R Z5984 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z7175 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,Z7843,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1096 22),(R (R Z5034 u12 12) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2006,(R Z6410 u92 92),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z307,(R (R Z4060 u12 12) u76 76),Z307,Z307⟩,⟨Z1340,(R Z5181 u78 78),Z1340,Z1340⟩,⟨Z2155,(R Z6784 u30 30),Z2155,Z2155⟩,⟨Z2878,(R Z7458 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1588,Z5742,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z6950 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3197 128),(R Z7667 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1851,Z6094,Z1851,Z1851⟩,⟨(R u49 Z2528 49),Z7198,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1188 87),(R (R Z5056 u12 12) u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,(R Z6470 u88 88),Z2050,Z2050⟩,⟨Z2772,(R (R Z7367 u16 16) u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4106 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1403 91),Z5271,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2206,Z6833,Z2206,Z2206⟩,⟨Z2971,(R Z7532 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4746 u12 12) u76 76),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5770,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2360 109),Z6988,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3263 u123 123),(R Z7703 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4941 u12 12) u76 76),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1882,(R Z6240 u16 16),Z1882,Z1882⟩,⟨Z2575,(R Z7238 u92 92),Z2575,Z2575⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R (R Z5002 u12 12) u76 76),Z997,Z997⟩,⟨Z1959,(R Z6302 u88 88),Z1959,Z1959⟩,⟨(R Z2654 u60 60),(R (R Z7297 u16 16) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,(R Z5142 u78 78),Z1221,Z1221⟩,⟨Z2074,(R Z6584 u30 30),Z2074,Z2074⟩,⟨(R u87 Z2823 87),Z7419,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z384,Z4212,Z384,Z384⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R u43 Z2243 43),Z6902,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R Z7598 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),Z4833,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,Z5843,Z1755,Z1755⟩,⟨(R u128 Z2481 128),(R Z7073 u30 30),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3320,(R Z7778 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,(R (R Z5020 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1985,Z6344,Z1985,Z1985⟩,⟨(R u124 Z2674 124),(R Z7327 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1309,(R Z5163 u78 78),Z1309,Z1309⟩,⟨Z2094,(R Z6752 u88 88),Z2094,Z2094⟩,⟨Z2859,Z7442,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4540,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1549,Z5630,Z1549,Z1549⟩,⟨(R u109 Z2313 109),(R Z6926 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z812,Z4896,Z812,Z812⟩,⟨(R u43 Z1789 43),Z6006,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1102 22),(R (R Z5038 u12 12) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2021,Z6426,Z2021,Z2021⟩,⟨Z2734,(R Z7345 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4079 u12 12) u76 76),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1350,(R Z5186 u78 78),Z1350,Z1350⟩,⟨Z2177,(R Z6794 u88 88),Z2177,Z2177⟩,⟨(R u49 Z2902 49),Z7472,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4716,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1602,Z5753,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6962 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3202,(R Z7675 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z883,(R (R Z4924 u12 12) u76 76),Z883,Z883⟩,⟨Z1859,(R Z6134 u30 30),Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z7218 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩⟩,⟨⟨⟨Z174,Z3800,Z174,Z174⟩,⟨(R u87 Z1193 87),(R Z5066 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R Z6484 u88 88),Z2054,Z2054⟩,⟨(R Z2782 u86 86),(R Z7377 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z354,(R (R Z4117 u12 12) u76 76),Z354,Z354⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5293,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 Z2214 43),(R Z6843 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2976 124),(R Z7567 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4751 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1630,Z5775,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6999 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7718,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4945 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1887,(R Z6250 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z4951 u12 12) u76 76),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1913,(R Z6262 u16 16),Z1913,Z1913⟩,⟨(R u113 Z2617 113),(R Z7259 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5079 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2059,Z6526,Z2059,Z2059⟩,⟨Z2787,(R Z7392 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z363,(R Z4138 u78 78),Z363,Z363⟩,⟨(R (R Z1439 u12 12) u60 60),Z5305,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u107 Z2226 107),(R Z6853 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2987 124),(R Z7579 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4763 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 Z1661 128),Z5788,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7734 u30 30) u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R (R Z5007 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1968,(R Z6312 u92 92),Z1968,Z1968⟩,⟨(R u124 Z2663 124),(R Z7303 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R Z5149 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2080,(R Z6594 u30 30),Z2080,Z2080⟩,⟨Z2834,(R Z7429 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z394,Z4234,Z394,Z394⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6908 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3121 45),(R Z7603 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z751,Z4864,Z751,Z751⟩,⟨Z1771,Z5859,Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z7124,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7787 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5025 u12 12) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1990,(R Z6364 u92 92),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨Z1317,(R Z5171 u78 78),Z1317,Z1317⟩,⟨Z2100,(R (R Z6769 u16 16) u92 92),Z2100,Z2100⟩,⟨(R Z2866 u64 64),(R Z7449 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,Z4592,Z459,Z459⟩,⟨(R (R Z1569 u78 78) u86 86),Z5712,(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u109 Z2319 109),Z6933,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7652 u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R Z6040 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z7186 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1114 22),(R (R Z5045 u12 12) u76 76),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2041,Z6444,Z2041,Z2041⟩,⟨(R u22 Z2749 22),(R (R Z7358 u16 16) u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z331,(R (R Z4092 u12 12) u76 76),Z331,Z331⟩,⟨(R Z1355 u92 92),Z5237,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2199,(R Z6809 u30 30),Z2199,Z2199⟩,⟨Z2946,(R (R Z7502 u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4738 u12 12) u76 76),Z512,Z512⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5759,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2336 45),(R (R Z6973 u30 30) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3234 u64 64),(R Z7683 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4930 u12 12) u76 76),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1869,Z6178,Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z7227 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R (R Z4983 u12 12) u76 76),Z990,Z990⟩,⟨(R u109 Z1931 109),(R Z6280 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2641,Z7274,Z2641,Z2641⟩⟩,⟨⟨(R Z191 u76 76),Z3829,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u22 Z1214 22),(R Z5117 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2063,(R Z6552 u92 92),Z2063,Z2063⟩,⟨(R Z2809 u23 23),(R Z7401 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z372,(R Z4168 u78 78),Z372,Z372⟩,⟨(R Z1490 u30 30),Z5373,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2232 107),Z6870,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2991,Z7586,Z2991,Z2991⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4783,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5797,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R Z7037 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7739 u30 30) u92 92),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z5012 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨Z2667,(R (R Z7311 u16 16) u30 30),Z2667,Z2667⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R u91 Z1284 91),(R Z5153 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2085,Z6696,Z2085,Z2085⟩,⟨Z2844,(R Z7434 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R Z402 u88 88),Z4250,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1513,Z5607,Z1513,Z1513⟩,⟨(R u45 Z2299 45),(R Z6919 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3141 109),Z7628,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z764,Z4876,Z764,Z764⟩,⟨Z1776,(R Z5968 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2509 113),Z7159,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,Z7833,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),(R (R Z5030 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1994,Z6394,Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4054 u12 12) u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1327,(R Z5176 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2871 128),(R Z7455 u30 30),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z477,Z4636,Z477,Z477⟩,⟨Z1575,Z5734,Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z6937 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3193,(R (R Z7656 u30 30) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R Z6062 u92 92),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7192 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3420⟩⟩,⟨⟨⟨Z160,Z3773,Z160,Z160⟩,⟨(R u87 Z1185 87),(R (R Z5050 u12 12) u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,(R (R Z6460 u30 30) u88 88),Z2047,Z2047⟩,⟨Z2762,(R (R Z7364 u16 16) u30 30),Z2762,Z2762⟩⟩,⟨⟨Z335,(R (R Z4102 u12 12) u76 76),Z335,Z335⟩,⟨(R Z1359 u92 92),Z5267,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,(R Z6822 u88 88),Z2203,Z2203⟩,⟨Z2965,(R Z7508 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4743 u12 12) u76 76),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u87 Z1613 87),Z5766,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),(R Z6983 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3239 128),(R Z7697 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4935 u12 12) u76 76),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1877,Z6218,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R Z7233 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R (R Z4987 u12 12) u76 76),Z994,Z994⟩,⟨Z1953,Z6296,Z1953,Z1953⟩,⟨Z2651,(R Z7294 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1218,(R Z5123 u78 78),Z1218,Z1218⟩,⟨Z2067,(R Z6578 u30 30),Z2067,Z2067⟩,⟨(R u87 Z2817 87),Z7412,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z380,(R Z4184 u78 78),Z380,Z380⟩,⟨Z1494,Z5385,Z1494,Z1494⟩,⟨(R u107 Z2239 107),(R Z6892 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7593 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z696 u30 30),Z4795,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,Z5819,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7059 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R Z7774 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z5016 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1982,Z6336,Z1982,Z1982⟩,⟨(R u124 Z2671 124),(R (R Z7323 u16 16) u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u22 Z257 22),Z3881,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u91 Z1293 91),(R Z5158 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2090,(R Z6732 u16 16),Z2090,Z2090⟩,⟨Z2852,Z7438,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),Z4450,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,Z5618,Z1517,Z1517⟩,⟨(R u45 Z2310 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R Z7638 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z775,Z4884,Z775,Z775⟩,⟨Z1781,(R Z5990 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1098 22),(R (R Z5035 u12 12) u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2017,(R Z6414 u30 30),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,(R (R Z4072 u12 12) u76 76),Z309,Z309⟩,⟨Z1341,(R Z5182 u78 78),Z1341,Z1341⟩,⟨Z2172,Z6787,Z2172,Z2172⟩,⟨(R u128 Z2880 128),(R Z7459 u30 30),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z495,Z4694,Z495,Z495⟩,⟨(R u91 Z1599 91),Z5743,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2327 109),(R Z6959 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3198 128),(R Z7668 u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R Z6108 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z7200,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3455⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3795,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1189 87),(R Z5057 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,(R Z6472 u88 88),Z2051,Z2051⟩,⟨Z2774,(R (R Z7368 u16 16) u30 30),Z2774,Z2774⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4107 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5272,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u43 Z2210 43),Z6835,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2972 u60 60),(R Z7533 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z618,(R (R Z4747 u12 12) u76 76),Z618,Z618⟩,⟨(R u91 Z1617 91),Z5772,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2361 109),Z6990,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7712,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4942 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1884,(R Z6242 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R Z7239 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R Z5003 u12 12) u76 76),Z998,Z998⟩,⟨Z1962,(R Z6304 u88 88),Z1962,Z1962⟩,⟨(R u124 Z2659 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1226 u23 23),(R Z5143 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2076,(R Z6586 u30 30),Z2076,Z2076⟩,⟨(R u87 Z2828 87),Z7421,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R u43 Z2244 43),Z6904,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),(R Z7599 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4849,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨Z2483,(R Z7098 u30 30),Z2483,Z2483⟩,⟨Z3322,(R Z7779 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5021 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1986,Z6350,Z1986,Z1986⟩,⟨Z2677,(R Z7328 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u22 Z263 22),Z3886,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1310,(R Z5165 u78 78),Z1310,Z1310⟩,⟨Z2095,Z6758,Z2095,Z2095⟩,⟨(R Z2861 u64 64),(R (R Z7444 u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z4548,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1552,Z5633,Z1552,Z1552⟩,⟨(R u109 Z2314 109),(R Z6927 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R (R Z7646 u88 88) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z813,Z4897,Z813,Z813⟩,⟨(R u43 Z1792 43),Z6008,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R Z7180 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1105 22),(R (R Z5040 u12 12) u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2022,Z6430,Z2022,Z2022⟩,⟨Z2736,(R Z7349 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4080 u12 12) u76 76),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1351,(R Z5188 u78 78),Z1351,Z1351⟩,⟨Z2178,(R Z6796 u92 92),Z2178,Z2178⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4732,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5754,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2332 45),Z6967,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3204,(R Z7678 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4926 u12 12) u76 76),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1861,(R Z6170 u16 16),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z7220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩⟩,⟨⟨⟨Z177,Z3810,Z177,Z177⟩,⟨(R u87 Z1194 87),(R Z5067 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(R Z6486 u88 88),Z2055,Z2055⟩,⟨(R Z2783 u86 86),(R Z7384 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z356,(R (R Z4118 u12 12) u76 76),Z356,Z356⟩,⟨(R (R u91 Z1412 91) u123 123),Z5298,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2221 43),(R Z6849 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2979,(R (R Z7568 u88 88) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z631 45),(R Z4752 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5779,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7001 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7723,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4946 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1888,(R Z6252 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2604 113),(R Z7253 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z981 87),(R (R Z4980 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1918 109),(R Z6264 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2626 u123 123),(R Z7260 u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z188 u76 76),Z3825,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5082 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2060,Z6528,Z2060,Z2060⟩,⟨Z2789,(R Z7393 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z365,(R Z4148 u78 78),Z365,Z365⟩,⟨Z1466,Z5312,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z6857,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2988 124),Z7581,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4766 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u128 Z1667 128),Z5789,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7006 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 Z3304 128),(R (R Z7736 u30 30) u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5008 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1970,(R Z6314 u30 30),Z1970,Z1970⟩,⟨Z2664,(R Z7305 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1279,(R Z5150 u78 78),Z1279,Z1279⟩,⟨Z2081,Z6638,Z2081,Z2081⟩,⟨Z2840,(R Z7430 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z397,Z4240,Z397,Z397⟩,⟨Z1507,Z5404,Z1507,Z1507⟩,⟨(R u107 Z2273 107),Z6913,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3134 109),Z7612,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z752,Z4868,Z752,Z752⟩,⟨Z1772,Z5862,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z7138 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7788 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5027 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1991,(R Z6366 u30 30),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1321,(R Z5172 u78 78),Z1321,Z1321⟩,⟨Z2101,(R (R Z6770 u16 16) u30 30),Z2101,Z2101⟩,⟨Z2867,(R Z7451 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z465,Z4596,Z465,Z465⟩,⟨(R (R Z1570 u78 78) u86 86),Z5716,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u109 Z2320 109),(R Z6934 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3185 128),(R (R Z7653 u30 30) u88 88),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z828 u76 76),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u107 Z1828 107),Z6042,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z7189,Z2522,Z2522⟩,Z3412⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨(R (R u22 Z1117 22) u30 30),(R (R Z5046 u12 12) u76 76),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2043,(R (R Z6454 u88 88) u92 92),Z2043,Z2043⟩,⟨(R u22 Z2750 22),(R (R Z7360 u16 16) u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4096 u12 12) u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1356 u92 92),Z5239,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2200,Z6812,Z2200,Z2200⟩,⟨Z2952,(R (R Z7503 u30 30) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4740 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1610 91),Z5761,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2337 45),(R Z6978 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),(R (R Z7688 u30 30) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4931 u12 12) u76 76),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,(R (R Z4984 u12 12) u76 76),Z991,Z991⟩,⟨Z1939,(R Z6286 u16 16),Z1939,Z1939⟩,⟨Z2647,Z7283,Z2647,Z2647⟩⟩,⟨⟨(R Z192 u76 76),Z3830,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u22 Z1215 22),(R Z5119 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2064,(R Z6554 u92 92),Z2064,Z2064⟩,⟨(R Z2810 u23 23),(R Z7402 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4172 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1491 u30 30),Z5377,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2234 107),Z6871,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2997,(R (R Z7588 u30 30) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z693 u16 16),Z4789,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5798,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z7049,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7764 u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1007,(R (R Z5013 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R u124 Z2668 124),(R (R Z7320 u16 16) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1286,(R Z5155 u78 78),Z1286,Z1286⟩,⟨Z2086,(R Z6715 u16 16),Z2086,Z2086⟩,⟨Z2846,(R Z7435 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R Z403 u88 88),Z4252,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1514,Z5608,Z1514,Z1514⟩,⟨(R u45 Z2300 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),(R (R Z7633 u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z772,Z4878,Z772,Z772⟩,⟨Z1778,Z5972,Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z7160,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,Z7834,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1084 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1995,(R Z6402 u88 88),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4055 u12 12) u76 76),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1338,(R Z5177 u78 78),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6781 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2874 128),(R Z7456 u30 30),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z478,Z4644,Z478,Z478⟩,⟨Z1576,Z5738,Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3195 128),(R (R Z7657 u30 30) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,(R Z6066 u30 30),Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z7193 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3774,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1186 87),(R (R Z5052 u12 12) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(R Z6466 u88 88),Z2048,Z2048⟩,⟨Z2763,(R (R Z7365 u16 16) u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4104 u12 12) u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1397 91),Z5269,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2204,(R Z6823 u88 88),Z2204,Z2204⟩,⟨(R Z2968 u60 60),(R (R Z7522 u30 30) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4744 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1614,Z5767,Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6985,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3241 128),(R Z7701 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z936,(R (R Z4936 u12 12) u76 76),Z936,Z936⟩,⟨Z1879,(R Z6234 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z7234 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R (R Z4989 u12 12) u76 76),Z995,Z995⟩,⟨Z1955,Z6298,Z1955,Z1955⟩,⟨(R Z2652 u60 60),(R (R Z7295 u16 16) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1219,(R Z5125 u78 78),Z1219,Z1219⟩,⟨Z2068,(R Z6580 u30 30),Z2068,Z2068⟩,⟨(R u87 Z2820 87),(R Z7413 u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z381,(R Z4188 u78 78),Z381,Z381⟩,⟨Z1495,Z5386,Z1495,Z1495⟩,⟨(R (R u107 Z2241 107) u123 123),Z6897,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7595 u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4797,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1742,Z5828,Z1742,Z1742⟩,⟨(R u128 Z2477 128),(R Z7062 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3318,(R Z7776 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R (R Z5017 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1983,Z6338,Z1983,Z1983⟩,⟨(R u124 Z2672 124),(R Z7325 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1305,(R Z5159 u78 78),Z1305,Z1305⟩,⟨Z2091,(R Z6739 u30 30),Z2091,Z2091⟩,⟨Z2853,Z7440,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1518,Z5620,Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z6924 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R Z7639 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z776,Z4885,Z776,Z776⟩,⟨Z1782,(R Z5992 u92 92),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z7177 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1099 22),(R (R Z5036 u12 12) u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2018,(R Z6416 u30 30),Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4077 u12 12) u76 76),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1342,(R Z5183 u78 78),Z1342,Z1342⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,⟨(R u128 Z2883 128),Z7468,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z505,Z4702,Z505,Z505⟩,⟨(R u87 Z1600 87),Z5745,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),Z6960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3199 128),(R Z7673 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z6110,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7215 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3797,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1190 87),(R Z5060 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,(R Z6474 u88 88),Z2052,Z2052⟩,⟨Z2777,(R Z7370 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z348,(R (R Z4108 u12 12) u76 76),Z348,Z348⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5275,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u43 Z2212 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2973 124),(R Z7535 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4749 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1618 87),Z5773,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),(R (R Z6992 u30 30) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3294 128),Z7713,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4943 u12 12) u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1885,(R Z6244 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z7244,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z5004 u12 12) u76 76),Z999,Z999⟩,⟨Z1964,Z6306,Z1964,Z1964⟩,⟨Z2660,(R Z7299 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5146 u78 78),Z1254,Z1254⟩,⟨Z2077,(R Z6588 u30 30),Z2077,Z2077⟩,⟨(R u87 Z2831 87),(R Z7423 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z388,Z4220,Z388,Z388⟩,⟨Z1500,Z5393,Z1500,Z1500⟩,⟨(R u43 Z2247 43),(R Z6905 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3111 45),(R Z7600 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4854,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1768,Z5853,Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R (R Z7109 u30 30) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,(R Z7782 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5022 u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1987,(R Z6356 u88 88),Z1987,Z1987⟩,⟨Z2681,(R Z7329 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z3974 u12 12) u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1311,(R Z5166 u78 78),Z1311,Z1311⟩,⟨Z2096,Z6760,Z2096,Z2096⟩,⟨(R Z2862 u64 64),(R Z7446 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1558,Z5638,Z1558,Z1558⟩,⟨(R u109 Z2315 109),(R Z6928 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7647 u88 88) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z4904 u12 12) u76 76) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1815 107),Z6010,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z7182 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1107 22),(R (R Z5041 u12 12) u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨Z2745,(R Z7351 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z328,(R (R Z4082 u12 12) u76 76),Z328,Z328⟩,⟨Z1352,(R Z5189 u78 78),Z1352,Z1352⟩,⟨Z2195,(R Z6797 u30 30),Z2195,Z2195⟩,⟨(R u113 Z2928 113),Z7477,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u91 Z1604 91),Z5755,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2333 45),Z6969,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,(R Z7679 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z907,(R (R Z4927 u12 12) u76 76),Z907,Z907⟩,⟨Z1862,(R Z6172 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z7222,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩⟩,⟨⟨⟨Z179,Z3813,Z179,Z179⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5068 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2056,(R Z6498 u30 30),Z2056,Z2056⟩,⟨(R Z2784 u86 86),(R Z7385 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z357,(R (R Z4119 u12 12) u76 76),Z357,Z357⟩,⟨Z1424,Z5299,Z1424,Z1424⟩,⟨(R u43 Z2222 43),(R Z6850 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2984 124),(R (R Z7569 u30 30) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4755 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5781,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7002 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3299 128),Z7727,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4947 u12 12) u76 76),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1889,(R (R Z6256 u16 16) u92 92),Z1889,Z1889⟩,⟨(R u113 Z2605 113),(R Z7255 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33337 ok33337)
