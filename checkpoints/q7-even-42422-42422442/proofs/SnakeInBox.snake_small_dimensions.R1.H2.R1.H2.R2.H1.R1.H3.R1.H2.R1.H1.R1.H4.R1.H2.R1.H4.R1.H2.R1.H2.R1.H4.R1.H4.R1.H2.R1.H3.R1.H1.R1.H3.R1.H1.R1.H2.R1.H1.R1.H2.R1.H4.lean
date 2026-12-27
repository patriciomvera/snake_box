import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 9371954888128416448552) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 6789203541226405904404) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40134926082057) (lf 3539279) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 756688302966538264) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 138550948364346) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274569) (lf 9002839860469435924516) (lf 7047274569) (lf 7047274569))) (node (node (lf 87420906365063) (lf 9663963152) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853293572238) (lf 9372080980121890029592) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858316945) (lf 9298167931624653324364) (lf 114912858316945) (lf 114912858316945)) (lf 16577896691)) (node (node (lf 99516071190661) (lf 1144021519011135528) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 1144052852273938460) (lf 3825639449) (lf 3825639449)) (node (lf 729173) (lf 7674593206973476683784) (lf 729173) (lf 729173)) (lf 14020088513050675347548))) (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 106113677910161) (lf 7379382255796850196496) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663171) (lf 900822191598796858) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 90170691289124) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 139651667968076) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 855785088431358000) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 837753098071392280) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 1409052) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101206673) (lf 127554087092307) (lf 15101206673) (lf 15101206673)) (lf 68727329169461)) (node (node (lf 10268893319) (lf 954862082686615587) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 7379508364282998194206) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 8781587002582412951560) (lf 761883) (lf 761883)) (lf 14093884494345342271550))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 774711504548462608) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 116560312827956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 936849888300892216) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130965958639626) (lf 7822230218754297856024) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 8781505964177399201848) (lf 15906676941) (lf 15906676941))) (node (node (lf 114909770817677) (lf 105557411520540) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412501) (lf 13825064988) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 1098994319904112696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800691)) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840493) (lf 7379562407478526738462) (lf 12550840493) (lf 12550840493)) (node (lf 1663131) (lf 828739301008605196) (lf 1663131) (lf 1663131)) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 112159850332176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 9371846808334429126708) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 828752495148138532) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218149) (lf 9297996766251510611992) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 9298086860234290741312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1958119)) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 12416622757) (lf 1008911876090232860) (lf 12416622757) (lf 12416622757)) (node (lf 1777875) (lf 828750301493657608) (lf 1777875) (lf 1777875)) (lf 8389615675)) (node (node (lf 3959660571) (lf 17047249022) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705567) (lf 9371756729744811786280) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 7674728318260832927758) (lf 14832804045) (lf 14832804045)) (lf 3211535)))) (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 10551960982613777367054) (lf 1008922871206674499) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 864790096044884020) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 9002812830075578630164) (lf 15101272273) (lf 15101272273))) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 837753097467166744) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 113262583201856) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 828753594659766310) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 837748699420712976) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 864777994168942620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206735) (lf 9298167936022699835476) (lf 15101206735) (lf 15101206735)) (lf 16846315699)) (node (node (lf 810731505810817156) (lf 112161730093132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825541145) (lf 9297915704756752678942) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 936823494652854280) (lf 6510288921) (lf 6510288921)) (lf 1711436585663037532))) (node (node (node (lf 1335435) (lf 3309867) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 711647907975233552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681115941660810297348) (lf 918844286689706056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1098968479770247204) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3195235) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 139651802185806) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 7010591508201761865778) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 954870333587488792) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 12080021532) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 950357388916310052) (lf 1745107) (lf 1745107)) (lf 139104664461525)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 12819325107) (lf 102265185058846) (lf 12819325107) (lf 12819325107)) (node (lf 1007691) (lf 6789041407241773760524) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 837764098355052560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 7527109350565335220276) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 1098979474886524984) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 102264782405656) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9371900854828492554298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 8707746009480191049784) (lf 15906480301) (lf 15906480301))) (node (node (lf 936836693155233932) (lf 109964249595932) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987297813) (lf 17046683676) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 630578717843881992) (lf 729171) (lf 729171)) (lf 7986913385)) (node (node (lf 119307817394313) (lf 14228414548) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980123829) (lf 9298023791147809767454) (lf 16980123829) (lf 16980123829)) (node (lf 6510321741) (lf 7010591487311040937996) (lf 6510321741) (lf 6510321741)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 1324080283297005574) (lf 138548129792016) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527523827993837576) (lf 9371873829932193398836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 7010564478907416199204) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819194023) (lf 7822284261949826400280) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 9371900858127027437632) (lf 53331750412365) (lf 53331750412365)) (lf 17114718439)) (node (node (lf 15944596496389) (lf 1144001175226703902) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 927851479636181020) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777815) (lf 1062937482117349384) (lf 1777815) (lf 1777815)) (lf 17114833147)) (node (node (lf 3959644179) (lf 900825489529700416) (lf 3959644179) (lf 3959644179)) (node (lf 1432213954964701214) (lf 112161460944936) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 794719) (lf 738671705970737172) (lf 794719) (lf 794719)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 8191075032088930599054) (lf 1135030259721961507) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581241) (lf 12886310976) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 8707691946493453205524) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3359067) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 927825091356753944) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 8560118003799113007142) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892706439) (lf 1008913528579162128) (lf 13892706439) (lf 13892706439)) (node (lf 1369129474381381648) (lf 1008893184392282140) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027432137) (lf 1004417075240370184) (lf 14027432137) (lf 14027432137)) (lf 7852679221)) (node (node (lf 954862087250813060) (lf 139651064365182) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288604825) (lf 918828892587393054) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 9002812823478508863496) (lf 15101272277) (lf 15101272277)) (lf 2072813))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 1144026467081896012) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 114359947362352) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 837764098891923480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939107644646129676) (lf 138553498501216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 8781478939281100046386) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 79724190736521) (lf 1143997876692082712) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 927840484519739420) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 1098994318561935396) (lf 1744981) (lf 1744981)) (lf 1135041812513980596)) (node (node (lf 10330573011789929414664) (lf 12483584058) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550824107) (lf 116558836432926) (lf 12550824107) (lf 12550824107)) (node (lf 1827037) (lf 9002677717688710758412) (lf 1827037) (lf 1827037)) (lf 2089185))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 1144008873016803344) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 9371783757939645825076) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 747687701318516772) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797112474236461066) (lf 3449251) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8633913990596238000266) (lf 116558433779736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 7822320312737077985344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 9003056044246666379320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 138551552344092) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 954865381221548060) (lf 101716973740197) (lf 101716973740197)) (node (lf 680007) (lf 6789041405042750504968) (lf 680007) (lf 680007)) (lf 1693418338862825528)) (node (node (lf 7969822190145161576596) (lf 15033720928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1135012671697354924) (lf 9298077834343338311710) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8389369941) (lf 9002839847275296391180) (lf 8389369941) (lf 8389369941)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 9371810759746200797200) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 9371954894725486215220) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 8707664933691781955620) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270727) (lf 3473791) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583339) (lf 8265042148516679974936) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412305) (lf 9371873840927309676616) (lf 53331750412305) (lf 53331750412305)) (lf 1958097)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 954875276826345500) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 738665108900970504) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 12550627475) (lf 1008913531800387648) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 139649252048936) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 7674584206371291693076) (lf 1843423) (lf 1843423)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 14228488276) (lf 581699) (lf 581699)) (node (lf 876647) (lf 9002866873271107174420) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 1143997876691763224) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 139651399532616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 7010591503803715354666) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878454323) (lf 864783491727163420) (lf 63225878454323) (lf 63225878454323)) (node (lf 14027432081) (lf 10738098224) (lf 14027432081) (lf 14027432081)) (lf 8389566517)) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (node (lf 101716906541208) (lf 1144008873956327454) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272217) (lf 7674701293364533772296) (lf 15101272217) (lf 15101272217)) (lf 2089087))) (node (node (node (lf 2483101701) (lf 3162419) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 1143993478645252112) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 855781796473192498) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 6862999526919656341528) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 7822284280641524072506) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 9002947954557074407474) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 286748) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 12482723868) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 950360688390766642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 84122774184073) (lf 12886237248) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 7084387480700872769566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 1098966279404814348) (lf 1728715) (lf 1728715)) (lf 2072769))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 9371756716550672252944) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 6567806592340562624548) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234445) (lf 7084387477402337886232) (lf 11611234445) (lf 11611234445)) (node (lf 131405532717199) (lf 8265060184905422045248) (lf 131405532717199) (lf 131405532717199)) (lf 16040943823)) (node (node (lf 12013707411) (lf 10603487262) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 900825483422728220) (lf 12148170901) (lf 12148170901)) (node (lf 974919) (lf 6789068426640514777096) (lf 974919) (lf 974919)) (lf 2056315)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 11544100904) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 828740400520232974) (lf 8389369885) (lf 8389369885)) (lf 3227913))) (node (node (node (lf 40133852209159) (lf 3359055) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786663461) (lf 9371900831738748370960) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 112162668904506) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 7231952429390097743908) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961376916589078724614) (lf 112163272884259) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 9371873814539030609944) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 9372081006510169096264) (lf 53331750363153) (lf 53331750363153)) (lf 130857723298000)) (node (node (lf 83418980840616371454885892) (lf 918841537642201128) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 1144027563506122780) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 8560027915313891016712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 1279072873654468628) (lf 1135017065582231619) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325151) (lf 7379562412976084877352) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9002776801278559600660) (lf 1843297) (lf 1843297)) (lf 3375389))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 1135019269370642508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 9372080988917983051816) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 7010564470111323176980) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 94568200765464) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 139650460008506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258185) (lf 7674701308757696561188) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 130854635782286) (lf 756691601501437980) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573321) (lf 9372081008709192351820) (lf 123709085573321) (lf 123709085573321)) (lf 16846332147)) (node (node (lf 117108257235077) (lf 107214464712756) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 8560036922513145774088) (lf 5973385241) (lf 5973385241)) (lf 1711436586065756268))) (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 7822104113566684741648) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 954865387127341114) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 801730904363253796) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 9297870665461944008728) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 116562057658446) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 936849882931986480) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 878307490654584856) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920815357025861650) (lf 102266124582940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8265082710607389065360) (lf 134151156957267) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 112434676543674628493180980)) (node (node (lf 10671546515) (lf 954870335466537012) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 7822230222052832739358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 680011) (lf 9002947931467330224136) (lf 680011) (lf 680011)) (lf 17114816759))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 10773132748219717271556) (lf 92368640737296) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1044936279357980728) (lf 7315726437) (lf 7315726437))) (node (node (lf 42332338626571) (lf 3342703) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736881380117200906) (lf 8264952076524132401176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8117504253868195217548) (lf 9298086856935755857978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 9002866893062316474424) (lf 15906676909) (lf 15906676909))) (node (node (lf 720655664502898824) (lf 105564055535644) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638464533) (lf 14227767324) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 1099000916973879352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987)) (node (node (lf 101715631349909) (lf 13691805772) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980074677) (lf 7527136360068471586846) (lf 16980074677) (lf 16980074677)) (node (lf 2056347) (lf 936825693676109836) (lf 2056347) (lf 2056347)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 113259361976336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1044925280483147812) (lf 15906676901) (lf 15906676901))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 9371783742546483036184) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 9371873836529263165504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718415)) (node (node (lf 15944596496403) (lf 954870333990141982) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622741) (lf 1135012667535654940) (lf 12416622741) (lf 12416622741)) (node (lf 1827033) (lf 855771899257929736) (lf 1827033) (lf 1827033)) (lf 8523833459)) (node (node (lf 2080595987) (lf 864793393975787578) (lf 2080595987) (lf 2080595987)) (node (lf 1432179870104240158) (lf 102265856147496) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 16980353237) (lf 738678309751390228) (lf 16980353237) (lf 16980353237)) (lf 3244303)))) (node (node (node (node (lf 548871) (lf 3473695) (lf 548871) (lf 548871)) (node (lf 88521357582479) (lf 1008922877850550356) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581247) (lf 918833291573428276) (lf 1581247) (lf 1581247)) (node (lf 15101272225) (lf 7010591491709087449108) (lf 15101272225) (lf 15101272225))) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 864774695634042904) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181295691) (lf 116561118134336) (lf 7181295691) (lf 7181295691)) (node (lf 15638257833) (lf 1044926379994775590) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 13892722831) (lf 13892722831)) (node (lf 167130062790696) (lf 900806791724777500) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709085573265) (lf 9371954912317672259668) (lf 123709085573265) (lf 123709085573265)) (lf 9224480056519836713138)) (node (node (lf 954862087250813074) (lf 112163273670732) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511056563710483300376) (lf 9371702681051725103134) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 729161) (lf 1044909887320358920) (lf 729161) (lf 729161)) (lf 2072827))) (node (node (node (lf 1597579) (lf 3326251) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 94567663894544) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943859833552900) (lf 1008916279237279816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 828755800662409258) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 128104447385737) (lf 7084306412609045069848) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 123159530176596) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7231952437086679138354) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398537) (lf 1008913529116033048) (lf 44533509398537) (lf 44533509398537)) (node (lf 837768498751226002) (lf 837768490630152220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728707) (lf 1004400584444756004) (lf 1728707) (lf 1728707)) (lf 139104664330421)) (node (node (lf 31337759301641) (lf 1135014320561684532) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325099) (lf 105563719991326) (lf 12819325099) (lf 12819325099)) (node (lf 614427) (lf 7674485122781442850828) (lf 614427) (lf 614427)) (lf 2089213))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 900814493138354192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302181895) (lf 7600896326860307644468) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 1098982773421408318) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932933) (lf 3375481) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 9298167921729048674362) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 9002893914660080746552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936836693155233928) (lf 116559171977244) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716797751741530132) (lf 864793387331960860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729159) (lf 7674476113383164837896) (lf 729159) (lf 729159)) (lf 7986815033)) (node (node (lf 119309428072601) (lf 14227767363) (lf 119309428072601) (lf 119309428072601)) (node (lf 16980123821) (lf 9371810767442782191646) (lf 16980123821) (lf 16980123821)) (node (lf 8389402717) (lf 7231952416195958210572) (lf 8389402717) (lf 8389402717)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368224616482) (lf 139647641436176) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135754527527676485877768) (lf 8265096207105371308084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 7231925407792333471780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11476983951) (lf 8265006119719660945432) (lf 11476983951) (lf 11476983951)) (node (lf 44535523155985) (lf 9371954901322555981888) (lf 44535523155985) (lf 44535523155985)) (lf 17114718415)) (node (node (lf 29139004497941) (lf 1144001175226966046) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 954873077803057180) (lf 12148056213) (lf 12148056213)) (node (lf 1728711) (lf 1071944681372106760) (lf 1728711) (lf 1728711)) (lf 16980599027)) (node (node (lf 10671579283) (lf 918839888039215168) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 116559507521576) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 6567779561946705330196) (lf 778319) (lf 778319)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1135030259721961539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581217) (lf 13423181896) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 8781478922788425629716) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 954846689523630104) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 116561655005256) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 9002839861568947552294) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892837519) (lf 1135014318145765392) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381381648) (lf 1134993975837704220) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912724066449) (lf 87970326142988) (lf 114912724066449) (lf 114912724066449)) (lf 68727329415221)) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (node (lf 864792845361676440) (lf 927836091842150430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368585) (lf 7010591485112017682440) (lf 14564368585) (lf 14564368585)) (lf 2072797))) (node (node (node (lf 1089541) (lf 3260721) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1144030865128407124) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 127554087092272) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 1044928033423917192) (lf 954857689203769368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 139653010145376) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441399517284) (lf 9002839868166017318962) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520417992845) (lf 1144021517937393688) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376418857106) (lf 954862082686615580) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 1099000915631702052) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513849524)) (node (node (lf 10330573028832560988180) (lf 12482797626) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12550824091) (lf 123155906297886) (lf 12550824091) (lf 12550824091)) (node (lf 1810635) (lf 828750301762093068) (lf 1810635) (lf 1810635)) (lf 2089153))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 98965710602256) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 7379562419573154644020) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 6567788577942053109796) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797112474035109892) (lf 3473785) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11611234469) (lf 123155503644696) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 8265042170506912530496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 9003074058645175894072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 139646432731164) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 1008908577555300380) (lf 101716973740181) (lf 101716973740181)) (node (lf 974931) (lf 7674485120582419595272) (lf 974931) (lf 974931)) (lf 1693418338862694456)) (node (node (lf 7969822186296669536392) (lf 15033172035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551351525556) (lf 9298113863140357341214) (lf 138551351525556) (lf 138551351525556)) (node (lf 6241820701) (lf 87970460073998) (lf 6241820701) (lf 6241820701)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 7527172381168909221904) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 9372080995515052818484) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8781451909986754379812) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 9298059816646293913624) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (lf 1941737)) (node (node (lf 46731190509573) (lf 837761893560287267) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 1135019264605519900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023623) (lf 6567779555349635563528) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 7822257249148155150376) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 9002749779680795328532) (lf 1827023) (lf 1827023)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 88521357598865) (lf 684626310076760080) (lf 88521357598865) (lf 88521357598865)) (node (lf 614467) (lf 15033794656) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9002893894868871446548) (lf 942183) (lf 942183))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 9002839863767970807850) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 10939990040) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289668610479358230546) (lf 954855485616750620) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101206729) (lf 122607895838776) (lf 15101206729) (lf 15101206729)) (lf 7852564533)) (node (node (lf 2080563207) (lf 864790095440904244) (lf 2080563207) (lf 2080563207)) (node (lf 105565532782744) (lf 98966650126366) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564270233) (lf 7674728314962298044424) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902529118))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 774706006990241808) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 109963242962996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 1098976176351641650) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3342701) (lf 13624500363) (lf 13624500363)) (node (lf 58827831861259) (lf 7084360455804573614104) (lf 58827831861259) (lf 58827831861259)) (node (lf 130306960629957) (lf 8265006138411358617658) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441399468108) (lf 9003074055346641010738) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 114909770817679) (lf 1335324) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864371) (lf 12885426204) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 1004403883919212594) (lf 121510330671253) (lf 121510330671253)) (lf 974963)) (node (node (lf 101715094462613) (lf 12885450816) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953542837) (lf 8264979101420431556638) (lf 12953542837) (lf 12953542837)) (node (lf 2056403) (lf 6567779557548658819084) (lf 2056403) (lf 2056403)) (lf 16980385985))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 102264245534736) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 6789167521225479897124) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218155) (lf 7527109335172172431384) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297862) (lf 9298077853035035983936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1958123)) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (node (lf 16443154611) (lf 918839882200645660) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 7674512142180183867400) (lf 581655) (lf 581655)) (lf 8523849851)) (node (node (lf 2080612379) (lf 17046683683) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244511) (lf 98967321215016) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 936826793187737614) (lf 15101305045) (lf 15101305045)) (lf 3178765))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 113262180548666) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 7674674287159932289060) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593089371192508422) (lf 107212047613968) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 8265096191712208519192) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 9371873843126332932172) (lf 114912858317001) (lf 114912858317001)) (lf 1990771)) (node (node (lf 99516071190675) (lf 1008913530189774888) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1008922871206674460) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 9002749773083725561864) (lf 1777753) (lf 1777753)) (lf 9372081034555501134010)) (node (node (lf 1279072873654468620) (lf 1144024269602144328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1144019871287689374) (lf 7822284270745919422504) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 801722100888240148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 1144026468625399884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 12081004596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305041) (lf 7674647256766074994708) (lf 15101305041) (lf 15101305041))) (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 810731499300290584) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 109964048269376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 9002866882067200196644) (lf 7047028777) (lf 7047028777))) (node (node (lf 113809185431687) (lf 9664225296) (lf 113809185431687) (lf 113809185431687)) (node (lf 130854635749518) (lf 10603446300) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027448521) (lf 9371900865823608832078) (lf 14027448521) (lf 14027448521)) (lf 16443662515)) (node (node (lf 117110136316053) (lf 1409187) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 6862945487022662680606) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756252))) (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 9297843639466133225488) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1008908582655885370) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 828752502127525924) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 9371657641756916432920) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 123159127523406) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1044936275599491120) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 918817891967852568) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 109962706092060) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 134155385176180) (lf 696403) (lf 696403)) (lf 139104664576213)) (node (node (lf 10671546503) (lf 1008905279020367907) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957843482) (lf 9297969747952281223198) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007699) (lf 720654015100207116) (lf 1007699) (lf 1007699)) (lf 17114783983))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599102173218) (lf 810742500590780432) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1062950677867495480) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550774955) (lf 9297969744653746339864) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 8265096210403906191418) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 7674728341350577111096) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674566190327676371080) (lf 105557613084700) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 15033171996) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 5239505895649074839560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783975)) (node (node (lf 101715094446217) (lf 13826023502) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980074669) (lf 7822284265248361283614) (lf 16980074669) (lf 16980074669)) (node (lf 9224371956932425629850) (lf 6789203536828359393292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 116557896908816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 9371864822732938641460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1098968476816900132) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15906218125) (lf 7379562404179991855128) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 8265096213702441074752) (lf 1712209) (lf 1712209)) (lf 2089199)) (node (node (lf 29139004465171) (lf 1008913529518686238) (lf 29139004465171) (lf 29139004465171)) (node (lf 16443187381) (lf 1144019866924613660) (lf 16443187381) (lf 16443187381)) (node (lf 1777863) (lf 936836692550746120) (lf 1777863) (lf 1777863)) (lf 8523833451)) (node (node (lf 2080595979) (lf 954865381221548067) (lf 2080595979) (lf 2080595979)) (node (lf 1432213955031851066) (lf 105564391079976) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 16980353229) (lf 828750302298963988) (lf 16980353229) (lf 16980353229)) (lf 3490065)))) (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 105014166282383) (lf 1135023667417153620) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575609) (lf 1144013272942362676) (lf 12953575609) (lf 12953575609)) (node (lf 15101206689) (lf 7231952420594004721684) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 900803493189877784) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 123158187999296) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 6789203551122010554406) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480971) (lf 878307490117713936) (lf 10671480971) (lf 10671480971)) (node (lf 167129056083984) (lf 918821190502694940) (lf 167129056083984) (lf 167129056083984)) (node (lf 14027448465) (lf 9372081013107238862932) (lf 14027448465) (lf 14027448465)) (lf 2007157)) (node (node (lf 7822230218758660702340) (lf 116561320181844) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 11544018974) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 6789203534629336137736) (lf 5973286937) (lf 5973286937)) (lf 16980599021))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079184) (lf 810727101253779472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 1144024268058640456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 101165807632432) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 8264898033328603856920) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 138552693194836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 7674674294856513683506) (lf 1941613) (lf 1941613))) (node (node (lf 10035389073414974177288) (lf 1135014318682636312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089973376486105250) (lf 864790088797028380) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1990867) (lf 950360687451242532) (lf 1990867) (lf 1990867)) (lf 134705544077493)) (node (node (lf 31337759285257) (lf 1144021519816441908) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325083) (lf 109961766567966) (lf 12819325083) (lf 12819325083)) (node (lf 1007643) (lf 6567707499954620760076) (lf 1007643) (lf 1007643)) (lf 17114833121))) (node (node (node (lf 13221568645) (lf 3162431) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 918828891647868944) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 7822257255745224917044) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 936856485370658884) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 109961363914776) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806735) (lf 9372080998813587701818) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 8707800052675719594040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 936836693155217544) (lf 116561319460892) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11363716797751741415444) (lf 900822184887795740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974937) (lf 720654014831771656) (lf 974937) (lf 974937)) (lf 7852597305)) (node (node (lf 6789122479188201341064) (lf 14228676692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980025517) (lf 7600959365160463040542) (lf 16980025517) (lf 16980025517)) (node (lf 6510321693) (lf 7674674273965792755724) (lf 6510321693) (lf 6510321693)) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 9297996761853464100880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 9371900851529957670964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 7674647265562168016932) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 9371810764144247308312) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412361) (lf 9372081002112122585152) (lf 53331750412361) (lf 53331750412361)) (lf 1958125)) (node (node (lf 46731190542357) (lf 1144021518340046878) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 1008916274136809500) (lf 16443154597) (lf 16443154597)) (node (lf 1827015) (lf 1098966279136378888) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 10671579275) (lf 927847087293972544) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 123156577386536) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 6789140490831622602772) (lf 1040479) (lf 1040479)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 13691617356) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 9002839851673342902292) (lf 942181) (lf 942181))) (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 1008889885857382424) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 123158724870216) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 6789203553321033809962) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 1144021517400522768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 1144001175226662940) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 936825693877698572) (lf 15101206733) (lf 15101206733)) (lf 8389566565)) (node (node (lf 2080579607) (lf 12080930868) (lf 2080579607) (lf 2080579607)) (node (lf 105565532881064) (lf 954857689606422558) (lf 105565532881064) (lf 105565532881064)) (node (lf 14564368537) (lf 7674674271766769500168) (lf 14564368537) (lf 14564368537)) (lf 16980549869))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 918813493921284112) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 1144037462198173792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 134151156957232) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3195245) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962468488) (lf 1144008873553674264) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 139654889193596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194860933196) (lf 9002866889763781591090) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114908697059469) (lf 107212987154460) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 1008905279020367900) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 93464058789930) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1103514964915290292)) (node (node (lf 10330573028832560988168) (lf 13087752250) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16845856947) (lf 138549069316126) (lf 16845856947) (lf 16845856947)) (node (lf 2056413) (lf 936836692819181580) (lf 2056413) (lf 2056413)) (lf 17114603713))) (node (node (node (lf 11074183301) (lf 3309887) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 6862999522521609830416) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 7527136372163099492404) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461060) (lf 3506553) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 95119232770189) (lf 138548666662936) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 9298059838636526469184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740300103782) (lf 9003083065844430651448) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10134659219) (lf 139646432993308) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 1135009369000722460) (lf 134702591025331) (lf 134702591025331)) (node (lf 679959) (lf 6051198663690790535176) (lf 679959) (lf 679959)) (lf 1693418338057388088)) (node (node (lf 7969822190145161576584) (lf 15033983072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138551351525548) (lf 9371900839435329765406) (lf 138551351525548) (lf 138551351525548)) (node (lf 8389369933) (lf 936836692953399310) (lf 8389369933) (lf 8389369933)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 9371846788543219826704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 105565599039546) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 9002812838871671652388) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819161231) (lf 9371846792941266337816) (lf 12819161231) (lf 12819161231)) (node (lf 44535388905489) (lf 9371900862525073948744) (lf 44535388905489) (lf 44535388905489)) (lf 1941713)) (node (node (lf 46732801187861) (lf 837761894164414504) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1144026463994478620) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 6789140484234552836104) (lf 1630359) (lf 1630359)) (lf 17114816699)) (node (node (lf 1279038238836817932) (lf 1144019869408149568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325179) (lf 9297996775047603634216) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 6567806583544469602324) (lf 2089183) (lf 2089183)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 6641512492847125954576) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 16912842876) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 9002947938064399990804) (lf 942187) (lf 942187))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 86871619387416) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 123158993305676) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 828760191729549360) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 13087473688) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920815357093109794) (lf 1008898681950502940) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 123709085524113) (lf 107762877620292) (lf 123709085524113) (lf 123709085524113)) (lf 7852433461)) (node (node (lf 10268893331) (lf 918833285130780707) (lf 10268893331) (lf 10268893331)) (node (lf 864792845361676440) (lf 6862999530218191224862) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (lf 14093884496544902398014))) (node (node (node (lf 2483134469) (lf 3227955) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 855785095008075832) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3211631) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1342104577679573002) (lf 7379508360984463310872) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886822541) (lf 9371810782835944980538) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 7231979461982978293816) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417976457) (lf 548892) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 13422362652) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1098994319501459506) (lf 134704470204565) (lf 134704470204565)) (lf 1040503)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953542829) (lf 9297996769550045495326) (lf 12953542829) (lf 12953542829)) (node (lf 1728667) (lf 6789140486433576091660) (lf 1728667) (lf 1728667)) (lf 1843393))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 105562780467216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 9002776810074652622884) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 7822257240352062128152) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 9371864829330008408128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718439)) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 927847081589604380) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 9002677715489687502856) (lf 974871) (lf 974871)) (lf 8389615731)) (node (node (lf 1946378259) (lf 17046986878) (lf 1946378259) (lf 1946378259)) (node (lf 69823350956091) (lf 7084360464600666636328) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 9002812826777043746830) (lf 15101305037) (lf 15101305037)) (lf 3244301))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 9372080975723843518480) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8560118002699601379364) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 9298113859841822457880) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573325) (lf 9298113888429124780108) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219)) (node (node (lf 117108257235091) (lf 1144006672784883747) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638497305) (lf 1144030862041055260) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 747672308155727880) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 954875282128011340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 828743699055116308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 10551960982613777399822) (lf 1008922871206674467) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926222979120) (lf 837768498280611892) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101304993) (lf 8707664924895688933396) (lf 15101304993) (lf 15101304993))) (node (node (lf 92918464454791) (lf 3473749) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 10200776728) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 112163071557696) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 9002947946860493013028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671497359) (lf 13087408144) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 837756396002066460) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 9372081009808703979598) (lf 114912858284177) (lf 114912858284177)) (lf 16577880243)) (node (node (lf 117110136283269) (lf 1597612) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 7084306415907579953182) (lf 4362543129) (lf 4362543129)) (node (lf 794713) (lf 828737101985349640) (lf 794713) (lf 794713)) (lf 1711436586065690716))) (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 9371630615761105649680) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 1144016571477246010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 855774099891798052) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 101716168319113) (lf 6641584554839210524696) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 138552290541646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1098979471933243440) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 918841536568459288) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 139649520484380) (lf 133603213615283) (lf 133603213615283)) (node (lf 679955) (lf 90165523906596) (lf 679955) (lf 679955)) (lf 134706483601589)) (node (node (lf 711652314142883974) (lf 1008905279020490804) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104749883086422042) (lf 9371756724247253647390) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 679963) (lf 639588116121894924) (lf 679963) (lf 679963)) (lf 17114783935))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 11543904272) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 139650057355316) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1071957877122252856) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626565) (lf 3277173) (lf 42332338626565) (lf 42332338626565)) (node (lf 11611234443) (lf 9371756720948718764056) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 9298113878533520130106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 8560172056890246201400) (lf 16980484269) (lf 16980484269))) (node (node (lf 936828446616682632) (lf 107215269134364) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 16912449564) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 720652915320127496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139654554599654)) (node (node (lf 119309428007061) (lf 14227767331) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953493677) (lf 8265006123018195828766) (lf 12953493677) (lf 12953493677)) (node (lf 6510321749) (lf 9002812825677532119052) (lf 6510321749) (lf 6510321749)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 9298086853637220974644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 6789203550022498926628) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 7527136356769936703512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 9298113881832055013440) (lf 44535523156041) (lf 44535523156041)) (lf 1958095)) (node (node (lf 46731190509587) (lf 1135014319085289502) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 918844280247222300) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023641) (lf 1044923083607834632) (lf 2023641) (lf 2023641)) (lf 8523833403)) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 3959676955) (lf 3959676955)) (node (lf 1432213955031851038) (lf 109962437656616) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1135030266232471756) (lf 1098966279941685268) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522833)))) (node (node (node (node (lf 548875) (lf 3522847) (lf 548875) (lf 548875)) (node (lf 105014032031887) (lf 1144030866671910996) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526433) (lf 12483657786) (lf 12953526433) (lf 12953526433)) (node (lf 8302034753247350751392) (lf 7674674278363839266836) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 918817891967795224) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 9002812839971183280166) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 900827137522073616) (lf 10671480967) (lf 10671480967)) (node (lf 167130062790672) (lf 954849988058529820) (lf 167130062790672) (lf 167130062790672)) (node (lf 123709085556937) (lf 950373879711924232) (lf 123709085556937) (lf 123709085556937)) (lf 8389566579)) (node (node (lf 954862087049461892) (lf 139649520787582) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973658265) (lf 900814494077878302) (lf 101716973658265) (lf 101716973658265)) (node (lf 729113) (lf 7674647250169005228040) (lf 729113) (lf 729113)) (lf 2072821))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 1008911880453030032) (lf 9663905808) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907840344261) (lf 1135019267827138636) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 104464342564912) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 828755251310133384) (lf 11543969816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 139652204838996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 8707691962986127622194) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605750792) (lf 1143997876691820568) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089970077883973778) (lf 918833285130780700) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 1004403882979688484) (lf 1728659) (lf 1728659)) (lf 1135041812513980628)) (node (node (lf 10330428896601853558792) (lf 12482723875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845889723) (lf 112160789856286) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608356753915930) (lf 6789068428839538032652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833089))) (node (node (node (lf 10000375941) (lf 3211583) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 1135001673762045968) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 9297996781644673400884) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1098992669026058320) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15772115115) (lf 112160387203096) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 7600959383852160712768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 9002947957855609290808) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 123158389325852) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 918836583665713180) (lf 12416622771) (lf 12416622771)) (node (lf 729111) (lf 639585917098639368) (lf 729111) (lf 729111)) (lf 1693418338862825560)) (node (node (lf 7969714099905612644488) (lf 15033172003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565599989932) (lf 8265060166213724373022) (lf 105565599989932) (lf 105565599989932)) (node (lf 6241820749) (lf 8707691942095406694412) (lf 6241820749) (lf 6241820749)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 9371783738148436525072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 9298167918430513791028) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 8560090981101837107236) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819193999) (lf 7822320290746845429784) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 9371864833728054919240) (lf 44535523123217) (lf 44535523123217)) (lf 1958121)) (node (node (lf 46732801155093) (lf 11275624488) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 1144024264971190300) (lf 16443154581) (lf 16443154581)) (node (lf 2023647) (lf 6125057697579801018376) (lf 2023647) (lf 2023647)) (lf 16980598971)) (node (node (lf 12550660251) (lf 1008911880586788928) (lf 12550660251) (lf 12550660251)) (node (lf 12953575583) (lf 138549740404776) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 7010501419716539875348) (lf 778271) (lf 778271)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843072142) (lf 1144037463741677664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 13825835086) (lf 565315) (lf 565315)) (node (lf 827459) (lf 7674701299961603538964) (lf 827459) (lf 827459))) (node (node (lf 110511187435657) (lf 3539291) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728186064937) (lf 1134990677302804504) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 138551887888456) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 9002812842170206535722) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 89620398440472) (lf 1187857) (lf 1187857)) (node (lf 32439150206995) (lf 11274616860) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709085556881) (lf 122606553661476) (lf 123709085556881) (lf 123709085556881)) (lf 8389566549)) (node (node (lf 1677910023) (lf 12080144436) (lf 1677910023) (lf 1677910023)) (node (lf 105565532881048) (lf 1008900885134966814) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272265) (lf 9002839845076273135624) (lf 15101272265) (lf 15101272265)) (lf 16980484317))) (node (node (node (lf 1409359877) (lf 3326257) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 954842291477118992) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 102266661453876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 828760198708920370) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 98966247473176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 7379562422871689527354) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441399517260) (lf 9002893911361545863218) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 88520417992841) (lf 107214463729692) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579237) (lf 1144013269854748700) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 107757710114864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041811574325428)) (node (node (lf 10330573028832560971784) (lf 12885426211) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16845856939) (lf 139648580960286) (lf 16845856939) (lf 16845856939)) (node (lf 1810587) (lf 1071944681640542220) (lf 1810587) (lf 1810587)) (lf 2072801))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 9297969740255699828752) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3539321) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 9371846814931498893376) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718443) (lf 9002947961154144174142) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 139651063988252) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 1144016568389681180) (lf 12148170917) (lf 12148170917)) (node (lf 778263) (lf 6567707497755597504520) (lf 778263) (lf 778263)) (lf 1693417238545760312)) (node (node (lf 7969822190145161560200) (lf 16912769148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138551351476396) (lf 9372080983420424912926) (lf 138551351476396) (lf 138551351476396)) (node (lf 6241755165) (lf 6567779558648170446862) (lf 6241755165) (lf 6241755165)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 9371864802941729341456) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 7010591500505180471332) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 1597475) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583335) (lf 9371864807339775852568) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395921) (lf 9371954905720602493000) (lf 53331750395921) (lf 53331750395921)) (lf 1908945)) (node (node (lf 83418980840614172431630340) (lf 864783498371137576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 954876376337989660) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 10478164980977407000588) (lf 1135017065582231587) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 9371783751342576058408) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 6789167512429386874900) (lf 1826975) (lf 1826975)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 123705863954585) (lf 83572547584016) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 17047060606) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 9003074038853966594068) (lf 876611) (lf 876611))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 6862900447727854010392) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1098976173398310960) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854089) (lf 837753097467224088) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920812058490978322) (lf 1144006672784883740) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027399313) (lf 114359947386960) (lf 14027399313) (lf 14027399313)) (lf 68727329300533)) (node (node (lf 10671562903) (lf 918841538447507508) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 7084360459103108497438) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102))) (node (node (node (lf 4630618117) (lf 3309875) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 113261777895476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 882806692772347960) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 1342130966965346338) (lf 7527082313574408159256) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306960629901) (lf 9371846811632964010042) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726061) (lf 7674701319752812838968) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 1597468) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 13690830876) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 1099000916571226162) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974951)) (node (node (lf 101715631349911) (lf 13423108168) (lf 101715631349911) (lf 101715631349911)) (node (lf 16980123835) (lf 9371783745845017919518) (lf 16980123835) (lf 16980123835)) (node (lf 2056395) (lf 9002749775282748817420) (lf 2056395) (lf 2056395)) (lf 139654889996480))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 109960827043856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 801730896981262372) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 8264979098121896673304) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 8265069192104676802624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 954868679756480540) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 87970057420808) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389615723)) (node (node (lf 1946378251) (lf 17046683715) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956063) (lf 8264952085320225423400) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 7674674275065304383502) (lf 16980386013) (lf 16980386013)) (lf 3293453))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 711652306021744664) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 123157785346106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 8707691955289546227748) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 878294295977984016) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 9298167903037351002136) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027448525) (lf 9371900864724097204300) (lf 14027448525) (lf 14027448525)) (lf 7986896947)) (node (node (lf 117110136283283) (lf 1144006672785104936) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 1144037459110920220) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 6789149491433807593480) (lf 5973385289) (lf 5973385289)) (lf 68727732084845)) (node (node (lf 1279072873654419468) (lf 954875284275494988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356228145) (lf 9371810772940340330536) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 1098959680723877908) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p30939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc2794c2391e51093e797800b073e0cd411c82d31b0a093c6c78f711b2a0aa46ce82df05c2352c6cf80a70d36190c1608823065a1f0c38288b31b461c647774f71849e363c797800b073e0cd47bb8da3068e3dc46ad4f77849e363c797800b073e0cd411c87050659093e1698d851e5e0b7c1708d4b1b3e029c34d8f7f1b2a0cec6d183391ab63cbc169800b1b0a0b7c6a580a705c2367c34d83a11b32093c7bb8f85054236743218f878d6a22cc3e1882305813e166c2869b04ee360416088250f8e207c13582690ce2018c6d08f8185f6354a7bfcd8504ee0a741548d811b3a19bc1358f5b05811f563ea88ba9edf236440e4f2f846a361416982371b1e08d47978d849e4f0b4c3e8400b866a002c11c8f270cc60b8412f4f278016095c6d187d105a636141918d9f0c960cd445c8d9b1e4e3dae16f8d4a9e4f029c2558f2d058522e611c80590cd2098a3efc64b082e00fc255842b0e421ae23e8cd9f066a08e479f825d1b3601447c08d4a8647367c19a8d8904721a5c34d8da11b0a0b4c79f825d1b3601446a584c505e612ac79342579b3e0cd411c866704be098c019805100b201546a58d9b1ab60c8c34d82568647367c32684ab082e1ad445b88b90f961f4443387df085605d406980a704af0b4c6c2400b84ee002c6c782571b2a0ce419d8f6f1156356c6d18d85049e0b7c1708f691a96367c41188250d361f0c3e388b3103e3ddc35a86110c8609ac6ce82a11b01095e12b82d306451cd645986b486473dac12bc2a91b3a0a746c0800b1b1e09dc19a8f7f0066014402c825700aa356c1a08da306463d8c6c2432382a6366c32384170cde3e0c35087950d9a126c135881d103e1f0c3e38865107610ac19185310df61cd27c1cd9b1a96367c7c0c4c5095630527bfc2a91b3a0a746c0866f0016363c13b83351b1208e413286410cc619a43338d9f1b36368c20b86fd1efe36144c480b101c2045c186883104d61f2c4104989847209943348d9b0cc6367c6c48d4b098a12ac4c48f269eff3d8434d882b115f18843ea88ae9efb01441324f7b8c423d4c45448ab866a08e419c833b1ab622ac6d14f798d6a3dde24d84ab0d4a366a7b7c33504720ce419d8d5b1b460b4c455c0550cce0992072c3b11b09002e0728d5b04720cd402a800b04ca189c76e400b81ca356c13b833504720b4c6c28f6f1b2a0a741548d811b3a3da43378edd104a209c37d87050f8e1f2c6d1881f11561914136800b0c423dd634d82e11b3d3dce6b281c3072d3dbe7b780e51ab60cd46c482391dba1c146d183a9077a0f146cc83ff0e32323a7b7c0e51ab6056419a8f6e9ee305647b7c23906553db61ff830a9ed7361413b8f6a9ecf0c2c7aec81d11b220b2072c0e51b0a0b4c797c33504723cbc312862707620cc401382d09e5f0cd411c8265002e00641d883310c660b42072c3351ece3d746d183471b2a0aa46ce829d1b0209dc6c482391eda189c331866904ae3cbc1978d9f1b36126c013869b09560afc6a5882301ca1f0c08b882d06193db619a8f5d1b461914337823904ca0064019805100b20cbc6a58d9b0c66105c79a849b0956367c3c886cc9ecf0cd41288f671b2a0aa46ce82e11b3e1a6c32182bf10461f0c4598eef0efa1c646d187050e613dae14e82a91b023674337826b103e1f1c4128f699ebe0afc6a5869b05c6367a7b3c251066a0d1c6d187051ecb1e3c3984f6384ee08e414e82a91b023674337826b103e1f1c4128f5f1a96014413286631b3e3d8634d82be9ebf029c15e4f5d84721c14333826500320cba7adc81f1eb3236c4124f5786da097a7aac15306353d4e3e3881f04d51f6e7a487da9e5708e41ab8f2a9ea3107402c8669087d3d3e20e80590cd211027a6c23304d53d2e0bb87ef8fa21fba7a4c8d910453d1e40f88db1075132e004831e898b132c2d984c49e8b22643ef4f439192219a7a0c70506613cfe11c80590cd2098279ec8c910293cee327804104953ce633387050662006413249898cfe262413286631e6f0bcc37c4f35814e3ccc3e1881d04d53cce3ed886501a605d42154f318f9622ac3104f2f8c82198c6cf869b057e3cb635a882311b222ca795c3a91e530cac19680190c4e0992793cd4b1aa6051c08d8a4c9e4b176c2c8860e9e4708d4031826c9e4323ac40248d3870a0e1c554487191a623144384f1f8be2165c28e860e9af717c429485910af135e614282791af135566aa8d5d067a35ea6aac341067e355277cc5f109fa123426e44778be63be2237c47708de15e278ec7790eee18fa78dceed04323c660f68030890b12142b2847e8d4b107429e866508851a8e35286a30b893c5e2cd81d29e2b166c0ea4f13913a3c4647088829e1f07b405e4f0d910a23443fe4f0b8b9a07dc2fe8f098ff63c1e470889c9e0b12242574f03892a138a780c38f030a074a77fc55d0aae1e7277ec5f3089a123427d84dc9df70b141814ef9889a138277bc48d09813bd640288eb0fe13bce2f781e70ece081c778c79d101a228c47941d783c20e8a0e6c1d70ad20732777c69b0d653bb60d181eb04313bae1bd84009dd307bc1094ee781361202772c1cf03a202541ca4ee38bd215f42e385fe9dc3172427b84ae9dbf17242f484f70bf716242fd40b3815e02cc2e246378c6e189402a82649dbb05641974edb8462091a76cc04f01c5) (ReplayFast.packedGroup 6 0xb5e16b836d0632368a007c2c1001e188218cc24f00160a746ca82a10fa10aee0f981f10061002e15d836106a2002c18c861b0822302218cc24f04ee09546c28d8105760aa46ce866f09961f2c3e188b311620b8416f8d9f1a96190c18c86870d6a366c22c849b1ea1186e15d836106a209541fe8d85046a093c7b1839f079d132e12a8d850d361a7c6cf86ed1b410d866c0824f05760aa46ce866f04aa361411a82771b1e0d847a9882486c3360412782bb0552367433782551b0a09dc005861b09960e7c1d08d9906c210241e744cb846a0afc15e861d000e00341368f4706410aee12a8d811b0a08d41278277056a197426582bb1b1e09ac40f87c7104a20ec30d82551b0a08d400582391e72356c0a9831f0c3a1bf41608da3014e0db47be8d4a8c3709546c2861b1ee90aee12782771b2a360415d8d991b120ffc12a8d85046a132c7b3826a85770aec79547cb846a2074411826d0c2b001c16042bb899609546c08d85046a093c13b82bb1b421a7c30a826d1e46001c6a982c1104620943e187c7105a22f43e583fd1aca0ea410683fb0f321b523e5c24f04ee0c2c6c4461584aa36146d0869f046a207c3e388250c360b0215dc2551b0a08d43e58f6913120aec30a498984aa361411a8f270f97093c26582551b02361413b88250f8e207c7918f808c2b09546c282350f95132e26582551b0a185430dc0a71ed518561278d810ce2368430c82551b0a08d413b82c1104a1f1c40f826900c6354c17d8d9904aa361411a824f04ee186416088230f8620b46ca8f6d1b11132e6c086711b4218641278d9504aa361411a82771b12132c02882531a96262405382fb0582366441183ff180d132e30d824f056a197412a8d811b0a08d413b800b047209941ab8f391b1e356c2658153000e18523e5c2c101563e02265c2551b02361411a824f04ee002c30c861b0582209441387c70f96207c41e84cb04d13dd612a8d85046a3c9e7ba82c08c2b0c7c7a3826885ab1f040094255849e09dc0058d8905aa3654169861504aa3de41ff8d991e720db41ab8d5b1b46363c0a986fd046e3dec6c0831f10761f1c40f8f2704d53dee16a8d951b123de41ff82e91b31301e3e18c069ef30b4c6c48f79016202dc6a581471aa6046c5234f799ef21f0c40e8f7b0c2a0b4c11c82d1077630427bdc24f04ee1a843538da10df20a846c082330ce209aa7bcc24f04ee3624603c82d0615291608d83089313352c0058d891aa6051c08d8a448c2b0b4c16bc00b18090b5616982d70d4e0d8416a839f049e0aa46ce823905a2005c4c442d786c20b5a18ec7c500250b5e12782a905aa0e7c11c82d30df2198c3508265002e0b4216ac24f05aa0aa418e82d70df10c7618e8d8f06a2002c30a42d5863a363c1a8800b05e60b5430ac3b1180d0b566a9800b1b120b541628d4b028e046c52a431d9ef6093c1548d9d053a3604337823304ee002c11c831d1eaa0c6c30a861d0dfa356c0048da300aa0dc4137866704ca207416b82d50f86367c6a588b31ef13dee1278277053a36041548d9d0cde20ec3e3881f1e993c9e3388f269eef08cc13582690ce2018c6d082f31aa51e5e46488b68f1b1e5c3c680b29ee310747abc4bd08853ce611c805506d6099279ac7eb11921f7225dc5930a8512ce25d84b30b893cbe3f48f2991b220e2793c2f11b41302e41e88c9104d22ae17a8d528ca31074221432380e615e2130c2571169093e1278da304720c8c1b08d950ca2014416f82610cba1f463a68d9c8ca3352c3e88f3f1b36093c6d1865106460dac6ad803b082e14cc00583571b1e0d846ca8c0b0856054c6c488ab0f861fa4416817702f203241c48387061122ae191836b1ab60d5c6c78153049e368c37e8237001622aa605c1530dfa08dc43287c3115720e418f47d186460dac6ad83571b1e054c1278da30dfa08dc00582d305c236146cf869b0c6f029c16088270f9620f418f4323849e368c00588b91b36194419186631b3e18dc6a584c50956302c16983191b0918de11c805105be097218cc69b046a0c62191c24f1b4622e46cd8651082e08e412f826305a60b7c170803300aa36146a58d9f1ab608d4053869b095614cc160842b10462364432424f8472199c127836d05a6097a12bc8db105d093e33382391eae36141708d9f0d3608d41b682df1172352c6cd80a7095619347c3400b8016093c1918da305c2095a191c335001608e431b826300aa356c0288d4b0066093c45c8d9b082e3cbc32882d305c236146cf8323014e12ac1608f491e6518de1278f6b0016198c7938d851b3e0c8c32083351172366c7978319814e12ac7c3424f80160cd411c825f0cc61f42005cf2f00160e7c19a8239049e0c646ca88ab1b1e18dc6d183471ee118de11c8f388633093c13b8f2f00160e7c19a8239053a0aa46c08d9d0cde0c643338265003200cc028805900aa3d046a58d9b1ab6363c20b86470c6e36141d08d991e6a102425583d10f2a367a31bc2391e5e002c1cf83350cce09940288059002e0b443508f828633368c18c8f291b1d0c661548d9d0c8a0a746c0866f049e09dc797800b066a08e418c83411ab6015413286630cd2367c6cd84170c6e361434d8f7a8c6f0cd431b80551e5e002c1cf823905a2262605889889e53093c797800b073e0cd47944f719ab601540ac82650c4e)) (q (ReplayFast.packedGroup 6 0x343c688826d1b460cfc1258045008200f46cd8d5b1a9612f4204836305ca0e62136c00b1aee08c4391824b066a10241ca4255800209dc0058d770ca6368c6c4828b1b2a10241b283948003003c6c7800b1aee08c40008d8105d20bdc17a8d851b42354c34f8329104e20ac4648857102a22ec0728335067a0cfc6ad8da301d6190432a864f0493366c6cf853d05c103ae0078d8f001635dc072833f1b460cf46ad8231048e00cc02287231b36367c33786a48003002c6bb823101d636141248d9f0c9e1a6c00088c9104e0b040018007048e0c9c1344001846220544108247000209a2124c26d075e0eb41cf80eb1b0a003c6c7800b1aee08c412a8443067a0cfc46c8d5b1b4620441248723048d09b60078d8f001635dc12a8335067e0cdc6d18d950f2a10241e9425581d636140058d7701ca09b44088d5311b20bec34340eb85e236843388f4d103a236445988111b42003c6c7800b1aee08c40728335067e0cdc6d18d95075610240758d9f0c9e1a5c35a82470936011412a40eb85b61e541e840e5801635dc1188243048a00cc0228041007a193c3298d9b1ab6352c6cf8da3097a1a92007c4b31b0203941af80eb10222364411881d001e36540058d771b120a2c1188f7704d609a46c286190c2912ce2598d9901ca0d7c075881111b2208c0058d7704620ba417b82f508de3612259cd8901ca003c6ca83ff06be002c6bb828b0fa203aa15ec6a101620b74168425784ae204a072c0e5075236646c4800b1aee003c6ca83ff073e0a2c1188d0f1a220ed41d984b301d6204440988d911b6208c4178f5f1ec20c246a58d9f022e0af417280e6896736240058d77001e365414582311a1e344419a8343068a356c6d187c30492091c40888d910463d7c7b082bf1a96367c34a82bd05ca1e5432f86cc8493002c6bb8d0f1a2212ca075c00f1b2a002c6bb8d890516092425f40e781ce005c07544b38caa193c6cd8d9f00ae12cc35244bf801635dc11882450486194c3e18da28493002c6bb823106b60d646d18d5b0ca60104124435f801e36540058d7706860d146ad8da3047e0d7a25bc6650e6111be6d08d5306531a7c237426d80c608c425b826d0c221864122832908dd12de118881d103e236446d8811104a0914309846e86bf05641af8f4088df02ac16044298bb6150a1ccc04f01d21e341eb43299e922042193cf6f10210af625b84bf0b89093e1238277072906ee0e1839c829f013c0c440ef8d361ae2039c4510061003e11f800b1aee08c46878d111b12003c13b8279051e36046ce867704ea0084038807306560ccc19a835306aa189c3838d5b1b460104329824b10321a4c44c845908de21a46cd84170a6610a2039cd89001635dc00782791b0209dc11f828f1b3a19dc13a807100e600846878d110c3e189c38383270af20e642cd8692801f08fc0058d77046206ec077839f115636140a7870904ea0a8c1a787c7076a367415e86390df60ca43828da30a76204446c8823114e0d4400780ab049e368229dc00b1aee08c46878d11048a091c1a48033008a00f46ad80311b36352c059853b031d0af60058d77047e08c476e87c11ab6368402082f9048e354c40880ab11b2208c15e4709801635dc31786790cee36846ce86490f81053e1cf8d0f1a220054010807300e201b43848d530e0e1c141938579029e368a455c3b101dd1f0611f800b1aee08c434f82bf104e232440a8245048e0cd40208edd1ab51c2611f80210c3f0d3c197436181560d420a7c00b1aee194c11880ab057a209c4648815048a0d246ad81c7031103be11f814f01de00841b0414f847e18bc1a7832c81df36240dd823f001635dc1188d1104ea0a8c6ce86490e1236141a7832d06561bec382814f02ba056c0ac8da31ab601041a482431022204c46c88db0f82208c453882f001e368417b82f91b3208646a980ab05820d4430f801310760c240778411173d20ee1ed8b9a801f1a7c336800e8e1306ec38482ed047e0d3c196863305a20b6c37c47d19026095c1854709847e009c1b0c34f065506ee11f800b1aee08c46878d1106c22364408834f0f8e091c0198045008200f46cd8d5b1a9610740ac8189031e071c0dd853b0f96189c3848707016615e40188451087e12d42e283b306551f2e11f8edc8f8f0d3c0058d770ca6368c382800b1aee19043278d9f0f2a1cc23e1c00b1aee00cc02280411b36356c29e8159031d1c8e32f800b1aee00cc0228041007a366c6ad8d4b083a14f47ab4361869e0d82343cda10ce21a7c3e5461b8d2e1aca265c0a5023603321b0cd81047e0d84195800b1aee0e7c11880e50887208c40e82bf057a1864003826c86c3208c6c0823f001635dc1188027003200bc0ac8d5b00820d84265832d0c4e18cc37d87051b46194c1a48249102a205c46488c1116e231c30d82d105b6367c22187230efa10441e94443801635dc32985310a66366c221866f89361ad230dc00b1aee08c4411881d1b0a0b04003826889970e7c0058d7704620afc0724361801635dc40e8d8104621864135435184620af218cc5930af10b863ca873684ab09546cd42d780e609d212ac00b1aee0cf419f8d5b1b46015c352424f85f2354a005c24f05ae002c14e8d9504aa361411a82771b120b8416f8d9f1a961a6c05382c110461f0c416830b061a0ffc08d88ab1b31) (ReplayFast.packedGroup 6 0x56419546fb83c207e236ec1f90d4b0b743f946a19dea06ca34ac19507c51a1e1ec84028cfb2014475867b90b2100a337c54f0bfd194e0b683218a4a0c82324c7610f09190636b86dd0c7d18662f686188c3f23ac44d43278bda0c9a30cc5ff113623ac193c80511d20c9a194c5d90651185e0f680fd04210d462c1852506a118567718611880214ee45088a310bd12fe44d84bd91d623a2259c2cf0c7d0ca61ef832888df16242ff44438f3a23a4475840f90b21002206c8e111bd0f8e2f783db03ce08121e8c8e3073214e21d7c889114623943c243ad81920e8603e8d4687332344442438b8a4a15f429c8f131dc50da62f6875b04d61e741afc8df11c223b21a8c5390366220c47087f2865317b43ad826b11be238440388ed064f08142ae879c864314e444288d10ffa07e218dc7850bfe0c5e78388de85f716b43c242f78e1a1e12172c8a310190b8678481f885bb23843fd42db8ea60b5e45088a311a90afe20082bd900a09b6475885884d71d6c3c2424f83f2091e40281bb91d61fe2072c19f1dd102c62f88f24808b011412340338bc210b42a04011870e163c0da400f8cfa19ec2bc400d847619f416b4009809e03a2000c0331b12003c6c7800b1aee08c40028117037600246c080011b3a0a3c32480e5102223644118839114e093c1908011001a054c1a88d5b1b0a0bb41758da11aa619b408d86211a961a5c058804f1b3e0b6c070424f837636240058d770002367414780e5102a232445b881111b220e44118033001e363c118861d1eaa356c0dd80091b02001408b80331b12002c6bb8231057e36141758d530236352c02780b101c2038c16e849b1b3e193c35a424591aa010645187f6800306ec0028117006636240008d99001635dc0208d9505160ffc07288111026236446d884d108a0f8c1c58201035235942098228808306ec019800f1b1e002c6bb823104d6368c32986fd048a0d8c6ad804102a6093a122c1bb00123604151824484d706ec0048d8105460d94122c411072906ee0058d77001e363c19b8d95067a356c19a84111ee503e616283d6801336240058d7704f2003c6c780330462039440888d9103a20e413480090635001607c80011b3236246b283ff1b2a0ff40078d8f001635dc0dd88c9000a0cd419e8245072d06ee07c81bb1b120926418830c837700046cc8d891aca0ffc6ca83fd0066003c6c7800b1aee08c413b82490376356c0208153072a0d946d186530dfa093e12583211e5220420ddc363037509260078d8f001635dc19a833d073a09160e18d5a81f303e41228d95001e363c0058d77046209244648815000a0cd419e833f1ab6368c3c7826b1b361954022824e84d7199429e873684ab0a8c1ca42499b1220c41874005806636240078d8f001635dc1188815107a03941478d9d000a039413b86f304da367a122cd89001e363c0058d77066e0a2c184825701c900166d186530dfa092c002832081f336240058d77048a092441888c9102a039414580f884930c3c6c44245801e363c0058d77066e03e62088d94806736240058d77048a0a2c6ca8411000236640078d8f0742361412482ed1b420bac0198d89001635dc6a58d530236091413b828f1b3a19dc12a8d9f0d2e193c01e839f046203e41878831105e232446d8815116a092c35983350efa0f4a07cc00b1aee00041248d99001e363c1d08d8505d600cc6c48d4b1aa6046c1228277051636541478d9d0cee09546cf864f014a00f411e823107b609d41ca805d066a03e41258f3d0fc509566cc800f1b1e0e846c2823d073e1a8416d82d1003e09d2122cd89000236640078d8f0742361412482eb1aa600cc6a5811b001635dc01e81470462091412380e50c9e192419b8d9f1b3a365416d82a3148109166c480011b32003c6c783a11b0a09241758d530066352c08d881311b603ae417830c806700046cc800f1b1e0e846c2824905d608f41cf8d89001635dc15e82d904aa367c34a864f0066204c40a88db119220bc45b86b30d6a1df424d80eb06160ff41ea40eb9b12002c6bb82d9051636541ea826b01cd00ce6c4800b1aee00046cc800f1b1e0e846c2823d073e0af46cf864f04aa18cc31282d901620924175823101d60a2c6ca82451e76092c6ad803306c60f3c070826b881e052a122c00b1aee003c6c78335067e3d946d140eb9b12002c6bb80011b32003c6c783a11b0a08f41cf82bd1b3e193c12a869505b208c40758245116a0cd446d882f06160ff41e74249800236640078d8f0742361411e839f1b12002c6bb82311b0209e41708d5305e63684338826b103a236445988110492352c15e82551b3e1a5432780ea8493002c6bb8279001e363c118803d01ca091c19a833d067e190432a864f1ab609246d142e19b12002c6bb8d8104f2003c6c780011b320e846c2839f046203b4031830504d21a9c40e881f11b2236c40887c501ca0c5c12a8d4b007a029412386170025095611e80b105b20b42000c00104aa3612000c001001635dc1748d8904f2360212ac001001635dc11882551192209c6c482791b020bdc17a846e84db002c6bb823105c9095612a8815000209dc0058d77046236241458d9504da367c1708da3081a0b961ca833506d23cec6ad42e1801e363c0058d7704620cfc79d8d5b081a0d8c1ca426d801e363c0058d770462))) (q (q (ReplayFast.packedGroup 6 0x11942728fb4801330440028bd900121eac3db83851f8e303c1c285cd0bd2351c793889d156a23843fd86fb1eda05840b68c0d117630ca615cfc118553efe7df8c2a9f8b0e147de85e90b0e351c31b88a1113e2ad461688a311a2020434288d50fea3eb67d681b49f7b3ef461040099822001400487ab1f893f2e0cf821b012e073a7e2cbd90f6e0e147e28fc717b20e142f485871a8e2284451885f1f92303a7e2c3850f6e3f127e4c63708020f6c5cc4fc59f8a3f1e6128c359e4e30d27e2c3850bd2161c6a388a11146217c20383071f8a294431b8a489f8b086c04b851f1f87041c0a540098f562f640028c1100123f0c6168c21070a3c9e2f68f269f8730440028bd90f6e3f067df8c249e4f1d9c7934fbf986a1a142c5838511d31cf43b383dd100b1d5446586ff91d617b4474879c80131eac0048c2d1842161c31b40098bd216147de86371322263c1c28d471142228c42f8401080e0f6c1838b9914a200247da463783c217342f4876707ba17fc44d889d114223ac47088a3108e23a43fd885f07460e943ce879f0df607ec402823702a61bfc34f8636907b232441e4fbd8b0a17a461383851a8e1a1439e82d70ea93eee2e687671f7307841f086198c32153c2a68ef09f6f03246da40098a32086c0cf85f7020e08440f581ed1b42073c00481429f6b086c0cf85f7020e052c1088085011e07ac78c4fb384363ec60cf85f70b6e041c108480d8b0e1d9c1f086188a0f17dc2268507101922262ca888881bb03740184faf8a4a14da792c5ef1e493eb62ae87549f570b7442d40058f6e0012190c5d306413e3621284649ecf05d40fc4d8f82ea0c82002c005183522661ef873d070a17bc0ca858f1f1a3d9a3e7c01311321f3a604c5cd03b622162f7888491131cac604480586ee10022a1c1950365133629485e30a8500164448c1117b208043d58fab04560014116447787be1002002c1170bde351c44d88eb100a228445188d511d20e142c381db183e1cf41ef87a10eaa081c6c786cf0d0a03b414c8c13012e147c0028477099a305a7d5c7ab111217bc6a3889b11d63eac2f78aaf183e065439e83df1ecd3eae3d5888917b217bc6a3889b11d6201445088a311aa0e142c381db183e1cf41ef8755040e363c34280ed060e304c5238fa9812e3e9e28f814a9f4b291c0648c149f4722747d0c8e10ff607ea7cfc39503993e762cd8097029a052c05680e900a6013c23e8f958aea073a774c8cf11a23e52444c7b71dd121e645188888fcf218c3f341b791d621e20d7c1b70a9e06ba40ec5f1043e2072774cee917193e6e2d6859f03f13e661a081f89f2f06cc7c9c83910b93e46292858102ea1c742e985388f8b14a43e240338a5200ca03fc6850b1601fc22384ef08d53ba660883c317b23e446028c1b07e617a41bb8d471142228c42f84070f5617a46a3889f11a21fd445088a311aa161c1bb81ef1dd2064c7c98ab502d621327c9c73d0eaa3e4c557453b8bd2351c29d8eea9f230f0c6028c1117b20ddc60d8bd907e617dc072821b0bd2351c45088a310be3e426c7c5e91b1d14fe219853e9f2b217420344bb8a52178c39584ba9dd307bc2fb8ee911560862604c5290bc630227c9c5f7060e0a645238011020e064c10c4f91948e3e3e18384069f1b23ac42c88cb0fe210143aa829903693e2e28284769b1f363c6a34f898ec21cf47bd42bf8bde0afa7c3c52918113e161358f838ea63d5e7ab88de857b0f6c0ca8401057a0f8a7c0ceeb1e9a3dfe206885a9efb17640b589890d4a06ca7bdc3e11de317b47784f638b1e3d8a7bccda30ea5110e2f684429eef1d6c7b94f398a4a05b479c4f75830e05fc0184f738e320c6a7b6c1e113113dae24685c49ed3161c771871d05b534462f485cb0eb634427b3c80511d208142d6879c9ec706cc12287529ebf05d42e9871d06413d5e47088cc9ea7200445188e49e9b1d847a3c7190f093bc677882049e8316540e84f3b8a4a3ce638b85389e5717642c787170ca53c9e39e83dd08853c9610282bd080909b613684029e47046c2014f0782c207e2770c5950fa13b7607687949c9b025c78a4da39e2223326d0c08f010a00c26cfc71d0ea5367639e8368863717a42c385cb0635212647088489b3723343a94d99897a232a446c8eb111a157a6cac7430e8a18fa6c7c53b0809150e2ca854290c3218c4304d8991e221fe462887e9b0b1b1428c84c69b0305b438b83509aef3b842d581fa9ab701f40da4d53871a07326a5c7190ea522ee294872b1175351e2c385cd0bfd34463ce84bf0bfd343e2fb83f71dd130260c28542980f14b42e24a418a1a13824c4c16b03f10c9e2128e4c837707e40dd832687db17dc1f648c78b0a13e42fe43ed87da3ba245dc5e30a8522c62e6846e9157041c117466f90b2217c47588a3100a22843378204885314a4214488588de06544528205101f218c40748698bba145c307484d8b9a162423781b3108b227c41cc8d10fe9209647583269047216442f88eb1146201445082050b4217fa15fc2bf040909b613688e8904317dc1f98ee8903f17dc40ec3f301c9187e30f8804902b1dcc3b8863e902714b43b8870a902317d43ba83f70f51203608484dc8fa314a42f085428f8f14a42a147c5885a14fa3e1c0bf03f51f060fd8795817e050a3c6c5290a7d1c8e45188a08e13) (ReplayFast.packedGroup 6 0x108c0b08540a02b16343868547084611b480a8466a06f03b410c503590ee1ffa819c065013d40c60108188a05f21fc405502d8c6e1712815c381036640a62ae8752a04f3e4438e8f78a04b16a43cd50238b5a1e72810c8ed081a3d5280fc58f0702264280ec75b0e7a1e6a80dc1ef04314066024809ea02f009c0c448d1901221f446850158ab61d340da50138ece404639e879c8edb1c343b644d98d46136424c500f884a3ffa806c2f90561344639e8d10a017111c268400b80160ada804c48f0b89401e33f86ad0df1401608584dea00706540ed8202a0031b9c26f4fff8b8e1c5c7718ffd9e2614d27fdc5cd0bfe076c44d8ff99e42080a7fbc24704053fd625f85fe9fe73c4444e85fe910f21dc4434ff19f5e3c447f7c89d0bf93f8e7f187a89fdb068c0184feb8e7a3fa63ad879c9fcf17042714fe59f361e127f1c6cf09a93f8647187849fbf199421f4737891a136a399c7370c4e1cca6cdc5830e2e174429c83511e2215746cd42579db6095c1894fdb891213427eac5ab09a13f360d1815e9f131f3c44a4f618cb610fa7aac5d90c913cce09b8091118d3c2e785874e9e370b543f446a78d4e0b42780c1b510723c02785c55908c93c0644f8602906b1fbc41a4ef38912133a6c7c2dd116935e633f82b69a8f17347ed4c27895a16a43c34a418f1a262602b843e8fbb033c3e487dc91d7113423d48e182c21f4246dc049009a150246cc1610a89105e20b8f3291a317ac7ea48cf8b2a3f32464c5d31b1d21362f4884c904717a441146538ba6194a337c5e90cdd231e2fb8f1a918b17a478548c38b363e22460c1e7184d20360f3880c8717171c1c548b58bb22622456c3e11de522a62f98a408cab17a446340458caa0112451c5e91a8d186e321861a90c70a0c6bc4237846e3d5211ac2351ec109a62ca8f00840f17bc1034233846609a2301c5e90c050c7e11b831e858308d416042c3846a0b0a213c417084d10ae20b842a849708c412544d18bd6134229cc5250a7114d629285348c0317a4300479d8bda1e72101c5ef040508262f782088f3f17b43cf479b8bda1e6a26ac5eb09a9133e2f584ce89a717ac26942438462090a425c8631095210e43188429123228c44847e591461f92400c8a3100121ce45188728f9323243e447eb91921faa3ecc8c90fb1224e46d8892863b236c18e48a791b622d243bc8c510ed157e468855e912f2344467484191a221023e9c8e10fa521d64708874911f23ac447484791d6211a42bc8571185214e46088528fdb23043f6462191b2188216ac8d905a918864538620912b22b43104893915218822d7c8970b5d224644a85ae911f22442d747d3912616ba2afc88f0abd004e3e980128f9b1f3400947c98f92004a7eec73d1ef71d9c0f38f7a84df08cc1374f658cb23d92102c5ef04093f6e2c485fd8bd217f23e2c5930bc21f127ecc19f04251e862f687a08a7f178c29f48698be221a27e5c59b1f951c2611f87089e0717cc781426584720992131c23904c5110620e84408e1714b4385415f8a5e057a12fc23904bd097611c825c84eb08ec13a460f8be2183a2a3c5290a8d150629485408a8b14a42a244998842126221ec41d087910fe20e843e89bb17cc26e4457883e115a168c23d05a1137e2f984de89b717cc26d44e18be61382271c5f309c51ea62fa87a8866308fc1984333847e0cca197c23f065d0cae11f832a865b08fc19642178bee085a108c5f70421084e2fb8212842b17dc10a450f8b2e143a409c74310253bb62fb8eec9faf06740e742198bee08627eac2030b561342422c021031917ee2c485e9036a21142fd4fd39b321d4a29fc5290e5214fa7e8c6730d253f3e42488069f9b07440ea817d1b41185e2fb86169f931ab426243d18e420f42287c5f10bba143c30748678bb222823cbc79710cd3f1e2ec86fa9f7f1c847df43d18a4a17641e84fc590f22392450c1db03f11fd63ad85d90f090f463c2817507a111be2f4846f1142227c45188d111aa1fd47d648b18bd222c207ec0fd020200c27e0c6e510213ce62c785d91e713eb62c7838901021a147d64fbf8bb2363a7dec19f1a1d17fe2f485fe9f13147c04b81cf0aea120a61ac761063530ae36e81ae984f06547c44c258b1e0e240408685036a09143aa4c23843e0742610c5c10d5503962f8821f01c9264639e875b0bb21c644c84ab18e7a1d6c2ec8a498b021c5c4c8c75311bf233447088df0f09263e466874e910717bc0ca820490df174c0b686fa8fef2284451885f070a101a3b6c1610f8d1dae0b081d08c6f1db43b5863e8af7234443745378a4a05b437d8f0d0a6d11fe42281ae801321742004005982200145ec80090f5615ec2b287f70b2e166c2c9838508fe30d42f485cd0c6e2ad46198d4702da200e45286fb0ff7218c401447f870a309c5588c2518461cf42e6852502da3b8c44e88a1113e238445188d1110623543fa85370eaa06bc211867f00ee01ec23f851f14911fde3fd8fc50fee3efc2c883851e4e2ad46168c33010222ee2e9816d035e1a9437d47f79f8a0e142bd8c2715623084612873d01021a142c88755184623540b688a30fee06ba3fdc57b0b32165461585e90b9a3ef431b8991131e30b461983851a8e1a1444e88a1113e238445188d10ff6217c46a886f0df63f2420387550eae14cc183855914a2)) (q (ReplayFast.packedGroup 6 0x1a7c160467187be2fda137c67104dd459e0ed85cd03ed42462be9090a2bf17c42fb822c8613457c1844243807a090a01cc0391db545860539160a2cb00f476d51639ea210fc02682b6a2c31a7c186915fa1860b0287bc3ef21ed21a62cc822710d1457622384ed09a127f64ff89fd006143de11090f6a2b71c141975157a2ae383c73d833d1d5944de0238131226d45661a183391cbd455e8ab8e05068639b28abc337067237c236fc6df08a6136a360c5e1091a13fc3608437098140b62f2902ca2ab11e432d804d0881454e04b88c3039e1a342ba865108f945462c284ed0bf902d60ab80b5006144be2c2912ea22f16143014d998a1a1be26bec595011e060c0e74d718b9a18442ff4d6f8e7a3662149c4f3222d0a26144828f050a0a646b7428985120a4c13f8d7c85130a246b8514f8032038a051c049014545364d889b51b293e967d28b20a2970874109425f8cce097a421c71d1085187e08d81290c3e080a8a4c7f305ba07d27f7c2dd1fdd210e7c881751116210c1a642d785ae1d52144c2891ca1451e84d8f6c9c13009c0c74e0181663c640704deb9c02382473a83471bd538261a283431c1138067598e010692399a8a2c02d005e36528a1c04f031d07fe00d801d1b2907d60fa85a103fd45062c385fea27f134c2ce85fca27b1a4485e513b8b9217f289cc053226f02b407151358e1a1f126bbc89d10ea0b742e68d76883308ec11c82b280b3015402c854083cb18ac00d863b03121cc43e341e3885a437a02fc037110608242d381db03ca078c02f855f02f2106478d513389ca180a898c68108c544be2e585fca25b163c0d9512b8b22176c89187050f964492894c65f0e6144863c691210f8d449e2f08546a24b1cc43328540a2471f1c3c681592243015c0c4511f8a3e447634884829b331d4c6cc879aa23718dc3814495892a00c2860c4e109be15d42e082188067164c0194f19809e014c2a040fda21a03f444ad10d042e08540d28f188fdf03fc08180308bf70244043803085c7014417145a38b1217fa256c6270659118e27985cb0b1217a42fd81b3006e117403c8463111a168c29384af095a1abc44a87ef2181446604c814aa1e708848795117884a171c78288751fdd44563b38662a22707bc10a51118ad215d4240510f8a261212082c455020a137286fc09921bd436e39e90da9f9f3f3c1d1510d83d6068c109510b8e420e2a7f9c5c71fe5442628f814c9f9b07ac7e651078ea63d5c3c451058d961322881c89d1161440602380e2a1ff13a424484d2a1fb1c347b150278b02409a7afc5811ebd0d460b78350a1f706545cd4fed834a3fb287cc07d035d43de083821495df16042c58aeea1eb1cf45a450f387de43c60838216a1df165c28e8482a1db0fbc10b4f798e2e3de2875c1db110543a644b8754a1cf03242eb81faa1cb1d843c34f799ef214d2871c4990b89438638c8c3486a317441a843af8ba21c5c1d78538a1bf1a4428f8484a1bb1cf465a41a782aa069a422c015108919d62c386748d4306543508882a163015c3284afb8b3e17fa33ac5810b1e2bea339c6750ce615e2331d0b10bf90b8e33182e304c9436e2e39044a1b3160438e85cf20893ebe2128faea1af3f1413550d59eae09aa7e9c7190eb63f4c3ce50d38ea60b5e16b85fca1a31cf456b50cf8e7a32ca866c58f112e20e43aa855d036536960798da4910f109444350cb859618fa864c5810e2e174482250c78e3a1c6457e50c58e2e3112861cf59105d43060bc80c50f9d42fe0f085d903f536966d28d4d024a374a85ec44d0a0a120a462c587118942ee2e6858720f122862e688a0a133173484c88a2a17305ac42650b783c207ea85acf4905813bde3628ef6a1671ef460850b18dfe226a789cf131f2101ee1c4807b035d06462f286c50981062e0c8801903150d2e29c888b10860d2a857c16d109942b603d8c2aa1571c5c3a950a98ba6426477150a78e2e1e12852c519028d428e0b583811099428608984e2a13f3b8c44e8f111e7121963108864a13b3f1c84dcf091161426644e82dd11410b8617088b0a12f0ce41d1509589fe137a614c4f709f230a2849c4210b89411e38c9046a123171c2fe508f8aee0862846c73d0ea5422e13882aea09b03cc82684d2a11303cc101508783b60812842c4570af1420e079900a910f173c78288870a69420629a8da30e9d41fe2af88eea09f1fe479081b71df3413c101411188aa044477c4fa19f4221ea83ec62f0e61212e1d1884b11cd0c862c08717064141ee45090799e1217fa83bc8d520eb1c8c2ff47038e061cc2839c0f31ba941c644b8752a0df1dd43d4506d886e1502835c44d09b53f9616e840d1fc93c2e44b857b1e153c0e3758f02a0d3122444750678ace15dc0e7506585aa22ca831c57703a13bce2238ef2a0c3171c2be84f3084a3fc27f9cff30a71417e10c905d821a043c018500189fe12348004ef789fe3bda39ac6210e69416e34c888e88bf1b9c454400b88be19fc231800a8c3f187c2fe5059812a073282bc5650aea074a82ac1930405414e348851f090a0adc02b86690ca141460cf81d4a09f156c268504d8b56080a825c0690561412616e81f6a08f0e043a950459ef214e2821c053087d36262678d890f35410646d82b6a07f1b943d448d19072234281ec3d9042540ee2bd8466a073) (ReplayFast.packedGroup 6 0x1d9c90f901111da23bc42488970e9e0cec1d1525b86f63c9a92cc73d234a3dec477854f20e1495e079848907be494447888f310fe0b94925855b04113dfe1ed86491efe1002354c6a9093149562758f04a4a73c742e2525187be3faa8edc0f3091217542f781e707b61d8410391db100e15543e9480f86f6162c2ea80f309ea21f4407924f912e40a2926c42308c9492e27584d0896348f425844f589ea122484152498b2210a2281c597089a140c23e4073883e01ca923c45d0abd488638c9220a48b0e0461c52438b223c6490b521d8e7a4762468c07d01e6111c4688010848b1d5c122801093cb0e1c15e805f11021c5c4f24881870e163c39e83df2439203e43d8881081a203c7a385ad0405490628486e70df1476e2f7848901e613ac8ed82030aa21f4c40341058a16041291fc1610e1a10a291ec42324771c348c652398a3648de34886f8a46b148405852338eb61d8465e523187be32ca917d22718fd45de1ed8c7e8e531ca43e3405f870e06542c785ef0e7a0f7c3ad879d22ee23bc47988cb0fe20b943a9801103661c5c02f522d8baa47828bbcf21097a45da915c62b245318ec398507d8c4641f2913c3870579212e4258648a44b18a431c8730a44718c431c87471fad1dee31c863508421dea910c71718d941162c09044a213025c884521f8e7a1d9c1f0880486cf0d9c02a8262a43b1d4c4658f21097a408c441443f8666189c21f521b9ea2463290cc7010e62188c3a352178b2210a47ef878888eb11d446d843e8633114418c4f6198fe0f84659435388e63d820acc15906a60cba90ac5811e75484e0538308a423189431987309ec706541c0873d1ec5483e032809ca41b065484445638ac61712905c5670f5133ce2c0858b19e5482638c91eea40f01dc0a5520589d244ea829c09920a5480e0858148a403199c1314fd38e7a3f4a8ffc0ed1df5478e39e91e2a00b14343739004a3fb0b1417f504ba0960ada8fdc5870b921c747fe51f998ee01f452d51f7862e19228fac897211947ce2a884d0a3e31c5c38c8c40a097412c04f429b852e0a6c09751b987c2404a282c505237147be2c385ff113e225c41c902a893b103478885d50b021c5c29a849d237d3ff627984251ffa17f28f6c6670e611e0603e9014893b12743c051eb8e3a14e22d1c5c90b4547a61f09114a3cf236c0e751e59eae1d4255ec37b070e2af28f1c1951ef545be1ed8c82a1b745bc86d8bbea3c3100415f885b0b5a10347a351df9efe100a8eec7590f51476e24480f3040640bc268440f87be103c8eacf21097a47528ebc195070e0f7c8eb8feb11de23cc41c82e50022047c10451d987be0afc2d68442881f0e1c20751d78e7a0f7c2028f2510b216b437f51d587be45de80885ad11053bd61ed819522ee3bd400851d39e4212f410385ad202147462c783870ea9473e345868f1029473639e8c9099cf339c38c871718b1339e62e871d19cd3f5e20f852b0af1035e06b80db00613b262ca817d1fad0c9619291ca9d8f159c2bb8ee49d8b372c7628ec7094e1bcc76451cb833a057a831c56720c547260d0807485c71bcc17182b69f2b15947ca519b87be0f745ce4481812e466c24050db87b6436a8e3c48308fa196c32851c587ea1b9483751c38b36073c0e8809b0729367e2c08d9ea383146c30751bf8a4a173c3e9494b9296253401851bd927e24ec01851bb830a46da3a8c7510a9a1d5a8dcc6e720d546de1c7905892b7256c4af8030a36b026c1c781cca2270fcc88951b38e7a0f7c1b451b18e860cba8d7c7191f0946b62ea84251ef146ae10b82150ad216dc30751a987ba2d228d3c5650c1d446628f9118a297142c30785650ad213742e082109f5f173c7d750db87ba2eda390c58721b50d463908350a01f16148074fff8afa3ffa194c1db06512bbe0cf914a8463163c5774045846201127f8c57d0b8e3fc28d1c19f23451e262c887888a7f164c29f51a58ece0f748084357862a0e9c15c835705cd36062ec8d80a15316041e8461982ea42a224ac75b07be186222ac4e109be115424a51a3843a0fb218cc5290631133e2768447099d468679085ef0ec20f8c0f38555111d13662e280b909b13e1639e8f8487a33efc2d683d0a33f07bc108519d891245728ccd19913461c5c4d5519b8c6218a41448692a3331c7438c8a0c875f15f41d7518d8b22176c3c64df3883a18e431485950a821e340c287308ef71dec2e24d839bd6385419b8df290c703b403b81428513147c8c6427d851209f44318e57051a360a240c41d083e166c240519787c246563ce91938aba0812773c59b083a107c3488ee6a3231dbc2e2518f89fe064620e84210321463620e841f012e166c23e5153883a10842f286c50991362e2cd915284fb0a246c58e6304fa3a2a8c5cd471e123db24fdca0513f610945074f71870e44b2475c50511d51e262ed85408ca7160c32947838f06167c3c446e18b3e16b4442405380a619847b846db8dc21b6c31f51898d5618fa8c3c28f17b146163f58826a2ef079c44142938b160a4a152c2a522ed460e33b8274a30309d4180517f8d7e18fa8bec1e11e5545ee5d58c9122f30f8463a51778cee01a413a51758d360b0285ac69f216945ce34b86b4a2e30124050516f87be0f745d4516d8b8e20327dcc5d90ec23ee2137c06104dd45ae05582c0a2d3)))) (q (q (q (ReplayFast.packedGroup 6 0x3da640d834d1ed21c3438e90e8a23b14ec5a350e98eea327c4eb89d9195a41b68e285e10ace1d0c3a2878d086e190435ec63f0d7a0b3e24782cf0d553da640d87b106f60d347b4858b1962327c8e285730e721d4c46a86e50e46445c27284ed0e6e329a7b4d1c50e861ce42b9856710360d34874837b0b0e3da43a98c9f192e32b446a906d0e4644ca874c81b0f6232c2814c5a10bfd206e3d8837b0e32309c92e83d910360b6c8748c7e8e071ccc2df85b50e0610dc81442db8e7231fc2c382db1c7d43a6944831aa1a716fc2da87c5085a1c0c814c65f098126fe3ac831a90370d341bd87b10e32497481483fd137e162c40d91c50ace15dc2b987390e861d4c46588cd11aa06dc16e840d0e461e0c3568e3f1f56420c87486e50df2299c39b90d309de3292874cee502c2219c5a250d39eca393a841c4e50a3213fc533908319493eae2d4859d1e8d38fe2e585fe903726fc1a6837b0f621c6492e90290f320ff41cb8e490e6647143a187a50e623d9472384370cbe199c7218e3f1c8a389434286810d2e011436a8857103526fe1a6837b0f621c6492e902907fa26fc7d591c50b3615dc2b987432386144483687331c920e540e2911ca0db1f1421687310cb211ea763c5cb1d8d3eae7d58c94937f0d341bd87b10e32497481483fd072e39249128733242226fc2888593085a47142b987431eca11ea4dfc5e10e32325456689bf238a172c8f785671b2a0584836502998f232747d5c5870b9647fa763c58721a536de1a68c9e91a306544684c278e320dec200885d112e302c8f085a1057d302e2a79028966b3b1c15f4b31863e302c1604a2d870e150a4fbc5d5111e12843c344cf8aba43a225bc3db19010f462a084b70f8d0d361fe83d3069a27dc2ea84cf07a22cd42ea8c3e87a336dc267834d13ee0f4405885910bb613948e08509184e2cdc51692571661309e2ea85ef03b63eac39e83df0eb6494477888ed0aaa0b7461387d3094207ea7d5c1db14b2318427a8c689b6f133c1a689f70baa0f4491a8b35187f076c6218495188d2cd659a85870bfe226c25e9251166d133e267834d1651309e43a840d184e48f43c144cf869a27dc2ea81db0f62310c2c385ff1136227479081b705ba07ec05f80c9099e294c28f8149221203b455b81950405133e5298c051876133c61f850d2405133e8ce8489099e03b436783f51df5309e2ea8c2690833d4c0fd434d9f560ff41a6880f8bf21efa1a6cfab13ee175438c91b307a20d345bf80b10b22176c91a91c1147214245b7880f16f10d364fb922d1f56175438c91b307a2076c91880b10b22176c91a84e523821bc46db8a6b0e320dec2ea80c903f61ff43ff82dd0ff6210444b887710b6239c3a884071e8e19b418385a90ebe12bc36a8423117e1e2479e8161008a0d326dbc5d5093636dc0648a6a9b6f176c2f8852903f636dc3fd9243009e239c0718f470eb202ca7d5c9f70e320dec2ea8fab0b0e47fe2ff889f112e498c3a94fab93ee1c641bd85d507fa48b41ec87b1168a076c7d591c515a6159c2bb87390dca493c3fc87fd1e42225c3a9854f183647fc101524f83f607e406481611dca299a827c0f30912413c0fd523f858a0b9a916c71906f648b476384009f57076c0ca858f1ef93b1e42e854f249d27de62289f70b92161c2ff889d05ba0ff45a381db0a7642640fd83df02c205ac0648cb515aa29a476391c493ef27dc6224fa1895611924fbc3d119622d1c3d889f693f33eac20349f78bae076c2ed8591016248d48e0850913ee162c4fc83df14fa341c27ac0c91f4213d24fcc1db0b220dec77582bf10b621742ae82dd112e1d4c91f81f893ef0dec4fc89f719f21c442a7921ca4e71ce481f507182c2073a807c3d9207d0f461e8871b87fa0f4a1e8c3d10b0e17242ff889b113e12f444b871b201e49449438c410e321d4c9318caea01f32b438dc3d10b92161c2ff889d1e2217e439983fd25021c5c90a900f1ffe058494187bf0e3630ec8e1857723891c6e2e485870bfe2294430889f112e2274206837b24ea49ca03cc0791f111c462eb81db06f61cf41ef9071243a3bac22187110e3606640cd885910b621743b284bd05ba225c3d081f903f61d543368171018a3e22464c5810e3a2322949c19502d6076c2eb92918dba3dc2945c3971c910f461e8928b18814a3e39e83df0eb6110a945d28b07a20dec38c907119564a363d88caea5170f4465651af812e035c0a643d1a5020f4462187170f622ca41948c4687a34a042e7858107a20dec8d78b490f622d12940d281188a16045a388c983b62322944c759207d4a0e39983fd250632b41cb928723e23922943c37b18814a0e39983fd25061c5c1cb8e49250b0dec1c38ab6a5071ccc1fe839724fe3924940c71d218949fe1c38ad4a4fb0f6c200527b87b63baa202c385060e101293cc3951c993f6e2748fdaa4ef1bc4837527587fa161c2fc87190ea610043df86f10e720f6483752739c9e128c3c15271870a2faa937c3db186d49b617582e6a4d71094934524b8912492a934c5810b9e14d2933c8d710c21002932c38517d9498e39c91c4a4c311a403b81cca0e30f7c39e91d90802153c838885ca4bf162c2e784250a6a1d34232525d86f6079c1ed925d0a9e0afa92ec3db03ce0dec77582bf249e2172840c5812101487e39e81e707c2) (ReplayFast.packedGroup 6 0x8c419a80ab167242640b085cb03b6161c71f889d05ba07ec4528861113e225c206805f08020f64559870d05b64a243c24ab38b2a1f443e38c790b6a032481f8a5b0e72419c04a8755012e2f8c3428c768c3f017c118861f15a60e1c15e8c7f146f0f0460d461f946e08c419a80ab0c3e29de5648a7587822aba30fc5d903b6161c71f889d05ba07ec4528861113e20e444d8f2104620cd4055805f07fa0e1c0ca8c09080e080c008861f0f7e0f64076807719ea296c3728303058a291a51bc55f144708c41e08b208abf157c54349f7840606d4076920693cb176416e840d03f61e1c25084a71a3e1f4a055c5871c7e2274206889b108e3c842e581e70155242628c81488d4b076c3b0869910ce19942ec927d1efe21643878847063e0e8a332c15102a61a922afc387057a2ce222dc48d0a02131a1d6c89b113a10344fb405f846217bc02f8599075a1cf492888ed11de23cc16e8f11112e0b943328351121214942c085d10e2e485429a874f0ea605841ba838503a2064c2af8b1708b646d459e49098b321cf492888ed05ba23cc172866513ca166439e925111da0b7447982e50cca288c4848b709447146c2cc873d0bb6061490b88db039e07340c9837523b124262908509146e495c5bb46658eb60f7c2ec911d06ea110a1d6c05f0b32199448483ad16721c5c2e886491efe237447283751e4221e41f190e9242927960588b429213199402f859904620cd41d6871711821ec464148c18bb20f6c3248f7f0d3223741ba8f2122391a663fd88e70ff2211c79085d903b602ae1ed87610c9246841f183a5040e0e8c3c3870f0d3206640558b308ccb08c423ac7b108370f0460f43ad80be16641a8928d00be08c40c280b10bb616643c487c70cca11d41a6c36503990b567a5883e80bf08c419a834d075a0b5446089e500be475c91a890885ab0eb41a6925111da103416a85d10e2e0ca43248a8885ab0b545b98ad085ab0eb41a6925111e60b94476875b07be08c419a82d5152602c491a85091512286c54791db15210eb61a683ad070e4a3a1d6c34d24a223d443088f305ca23b416e83df14ea0eb45b985150836288c549892583b617640fd8f23040d106e54981db0bb22b021d6c231069a29d492888f305ca23b43ad83df066a0b541d68a93016214245478a1b24ae2a421d6c231069a29d491a83ac85ab103416e85ef03b617640fd8867040a081c3c380a5007615540cc819b0fa605dc20d84a10fd2249416a4a758ba21c5c8d943ad87822aca1a6c34d0a2a02c43d883ad11a109161c380810d0a0912468c7b115ad13d616e840d03f61e0c05f8fc888530f6c899434d8f620d3457b8387032a10a4058923509ca142428d8a76885333fc6c08b74869b1ec41a68ad7075b2d241c381951b0232ba1a6c7b1046202c491a84e50a12146c27a834d14722de44688b6e869b163c1c380b10bb61644100834d02c210a43c4921724861cb423a8015002e045453a83ad14d529d653a8da519e113d62ea8a99144e2be457a81db09e931c678c80e2987f10d446d8f1900b2016a33ec67d04092b061038a8583f603b453cc0bf029126862738ef28dc305dc797831e8d4b3f3c1f144af891240d4257434d8a861a94433423184620d3462244fd8b0e0f7c39e819523aa1b8444d90291de10d3611884fd069a494447987231886206e2c38e3e869b13f4118834d1036166461e83518bba0d424cec5d12429206e118834d10362dcc4ce871706522204542499d9342017c560481b933a017c55f44fd903608c461f881b046229e452c834d18ca143c5b98c610e66488428a8e4f09de13f46344a79903608c453c8c3f98e2172c61f8b3699eb076c677c1fb15fb3b741014a7990360d341188c6510d22dcc5638c6d070e06546c08b368463206c1fe82310f7d21163428750854f10b404b910e84632bf42ee8a7910362bf45b987330a1e08c41538cfd081e343467c8a7d0e3a05bc03e8de71ada211480c4afd9b6e08c6153881b15fa17745b98733046229e62cc83518a2a183a118c50f16e608c47e9871906f614547278cef032a0d4453c8cf509de13f46824cef8a1e289c57a84ef15f213f637384fc96e714540584afd90360d341bd928f194129de53b8cef11a233ea153c81b246a0a9c5b9886915f933f6399837b07fa431c9454afd95fa103c68688c917012bf657e88c9152d2dce153881b246a0dec1a68cfd1a061cf46cf88cd1e223e445b942a7a46a0dec38c91c30a2e21a41534fd386f63f4a153c73307fa39241eb83d3073a1b2406f814d054e48fa8e1c81b246a0d341bd928f16ea42a467f4fd387be3f4a7b4c5d10c91206e40d8f691889469e06f814c9ed3206c7b487b1234e30dc3b08c4323e20c6a8d3d26f186e079c9138ab7188616542c385cb1c7e19bc44d889d24fa3c8416e8375223a2ca28cec161213144ce3b091df0f0913f62ee84fd234e1cda88ec1db040a07e4874c1930ed541b628e80b09ed31dd440d834d1ed21c3461e91f1133226548364f698f62206c62185870b9638fc8e2889d113e1ce416e88970ea60dd41c38ab70636418c2d6816103f22ca20f2c02d03c92d5621b918c90371ec440d8b55223a32c25aac81b1ed243a438683db0f62332c1a68cc10e3a331c5aa909902c205ac3e8859515c143a67b4881b24ba320281dd03b113d)) (q (ReplayFast.packedGroup 6 0x65485c8c3a88bf0a9c22f8af1032a0e1c3d5921d19ed117e24e82a70786117c63b834f070e3eec3d58af489eb06544fb445f88be0e1c546449d8b0e163c578445f951a0af45a643e58216117a153c05f054e323a188c0bf22110ad60b081cc854f3c8c15a890910d20a9c02f8c8d0a32076c38b85d106223b8a1d6c3c118210c467ff889d084613d2171c3750ea90a9e02f890919160ad4434805f191a0b8c02f82b50a320a9c7918c850b1617640ed8e3f062222741ca82dd012a1f0c0a642e380be0ad44348519054e32142f08595237606143e3854108463234386858b00be38fc44f82e30d0a2f92171c57b112e162c3a8874f06ea156493042a78066060c0c287c5054e0b8c32c922885c716542f08529006610b404b90d302fa11f42b68073016612446c042b580be321c1d689090baa1d5c02f85210f62473464587170b0212746428425235a42041ba867f0d0a2f9404a82b50296053415b80ad05f20f9417186f887cb288c1f2449d8b021c5c8e685ef1676076c55988cd093a1d6c6484ab3812e1d4c3a783750cfe39342ba90ee90c70dfc4c84757a46a0eb602f8c8d075a017c4848c870b0e2cec71f8757113a3c442e585870b36218c0b08f3b19151d5e2c385cb19161c5c7fe8c848e970c0c036c06d04e9198676480308cbf198432f878c875b3c8c02f83ad0eae0dd4646831183b60c4402f85871c7e226c44e889f1e420b7444b8acb0e96165404a905903aa05840c98afd22cd27960b088a08eaf0eb4791805f191a0c4402f85871c7e226c44e889f1e420b7444b8acb0e96025461c85d903b61c640fd8c0b15f91d2e2ec81db072a1d5c04b8e4d0e963d2a3abcc390e322f944228c84875b017c64687bf1e461d5c1ba83ad12120614559490986223dfa1d6c05f190e31d42c38e3f113a076c2f783ac8eaf3c8c02f8c8d0b0e38fc44f857b112e0c4402f8acb190e16548dd818517ca218c64284f30d0a1d5c3aa870d0ab249342a24863913a0b7444d8f210bb2076c429c0971e96073c3a5c0ed20a90c4602f8c8f1e46076c02f83110a4202c47958c8a86230c4402f8c8c87cb0934074431187ca3c8c0ed85cd1162227416e83110f86065444d8f21040603b448443118bf2017c1888c8687cb017c647431190c60e7c79181db0b0e38fc44d8f21032a080c0768c09113e20e444e82dd0b96017c2f78f2f07122f94188911919090c462c38e3f113613cc08b87bf0f320c4468c8e310a1a1bdc6448e33088e1d2c446431186220f94429883290c7017c6438f2300be161c71f889d03b617bc4318c75075b1d8461a83ad13ca1d3437b8d2090c7161c71f889d05ba076c44f883911363c842e588629f93147c2414f7f80be2b2a7a5c51f0f86051279ac70d0a890eb644e82dd03b617bc3b083ad217d3cbe0ed88638f86218a791c05f1675218e0ed8195036a218c1014f03a13642fa779c8ef112e1d3a76ec095029921161bf88449b6f10e42614da58e2e30d26c0c513085a130a67dc091028522162e5888497d71604855461f870a2c5a118c51f08f9017e02f82310d4a2fac67d861f00be08c46c0838f0b3234146408c9f03ce3f748d2819311da2d1c0e882dd0bae3c1a6c0c61f00be49fc793921d032a2b82682c59906a133fe08d81fa94f329e40fd426d84da469267ecf2715c133ee02f8ac119f6017c352823099f7017c30f8cf59e4e3202678cafb20212fae30f8b798f322cd61fe87be864b07c419248af8cda22ba560c38517dd288e04981810399187e30f805f11831ec465a461f8c3e219e02f8cb08c3f017c65a858700be219c46081e707b6187c2e688a3069e19bc44d889d080642641ba83851e420b740b08bef040e07ec82c811b14d12306433805f0c3e32044608375124a4712460c05f0c3e320443388c1238924968ce906291831ce445188a510c2227c44b858700be08c43aa919d20c6419c1c78bef0d0a325c04b8f8f14d1219e2c3805f24fe219c1a78b4690cf017c1188c810d4b0f0460e461f80be2d1a1a7c3db1ae10b6e0bb8f35019d02ae2e887170c91017e055861f00be08c416d81db069e05840c28321864232aa34cc51909890d3e118833500be187c05582db146e0d3a332cb3508010d3e2ec81db035245dc63f869903f60d3c1ba8385039a2fb404a8a67019232743328cab0e2e3d5446e88e71e42218449246658b2a1f4438688c0869f076c3b0869910ce19942ec81fb00761a947bf883f0e2e3d2a16dc0ab00be2d1211bc8970e1a302a055c61f00be0ff43df82db144642640b08ac10b96288c0ed85871c7e227416e81fb017e42640b082db04620cd405588a510c2227c44b8407046e471439c90630ea61d541c7871717d60c1c3428a652212324a11bc03b02c2161c0d48231066a14c411b8595238a1ce483187530eaa0e3c386854507823cfc8c3834f1c4508de11b82d582a60b52560c3751567418c8e24a2394460b6e11883350156161c71f88a510c2227420682dd11363c842e5805f167242640b08ab318fa1c5c3c2875905b60dd41c2906317c646dc52d900f12490b6e2c38e3f113a10342e587850eb22294430840105b6403a559c231066a02ac59c909902c226c44da81db0b0e38fc44d8f210b2a2acc1ba8385039a07445f181930aea06740d091bb0126080c0188a5b01da03cc7818c7a9567) (ReplayFast.packedGroup 6 0x248448f81db1146226c79082050332066c2ad80ed113e15ec44e8f1105ba17341bd909903f629e401d80a50a321f3456d84cf8fda133c0bb4809870e2b4a22ec0df02850af60ca858b0bde1cf41ef91d5057a232c3f885a70b5a11743aa46718cde100a2d2c67106f62ca415383c30b4a0a9c44487ab0f6e2d245a18b4522da2ce2338c2a70f6e2d1415387ab166e0ad45a445a5854e1edc074858b0bde1f0c2d28b7f24622a54867819523aa0af446587f10b4e16b48e8845d8022404422e907e8b4b1f0c5a484fd150d11de7ae823288df0f6c338428d82c21bea040c081054e1edc1468bec810311bc0ed828d010203a415385cd1146226c44e889f1e420b74788857b08ee0dec3d58bf117b60f7c8e98889040a03b4938855b099e16945f4447788de228c4528861051a0a9c3d5847717e120162a08fdf0f8d169628c8a78899f13cc92f40eb912603aa237cb17051b03a42c5868508de076c1c2845b054e1edc074858b0d0a11bc0ed87c3070a48c42e688a3051a226c44e889f1e420b7444b87550aba2a14101449d8dde0c12146c4e508de076c1c280e90d0a162c2e688a31136227444f8f2105ba225c2bd87550aba1564101828d08d5116e22d840088df0a9c07487c30f6e2cdc5a283850d0a162c2078b4888bf41d442f445b857e133c42e440f8e7a09143aa859f20ed091639e8804828b179406f86cb08b5020615387b701022aa40408ad3070a03a43428081028a076c3e1858b1146226c44f8f21112e1d542ae845f04090206074814503b60af43e182a7048a020460042bd870e06542c585ef0e7a47541ef8ef111961fc444185a50eaa0044923880881030a9c07487c3028a09141c3819503b6162c04081b50fe23c849188204848b0e1c15e81950b9a13f485c846f17c20f0c5fb4145828a091454342b58f2a1002122c7c301d20a9c3be82b5073a09142078b1e848b06542c58685113230941228e430e7e1bbc3798e471c8a1a5c32586d50d66229c45e42b5856a2c7427e8b1e856b22640408ef507862d5a146c0770939093e1bd8385070e2a9a0a2c385070e2a02074c0e90f6e0a9a074c0e9049e0ad455e87c3028a0a345a68b7513a2025c15385e31d922bd45784bdf806203fc05981429667025c348841915e3166c04b91192212447c0568072851b05142cd8097166505165f38b4516ea076c04b8f9f02c227dc153853f0bc62bd41319231072a05147268d611c4a064c1468f24828b2f7c5788c00817300c415d80b30b8a02e40a24be7864a0a9c444848113a2040e04b851f1f4e2f9c0a680ff020603747ce432582f60c925f3c0971f4e040c28f814d0a2646bc06d817b1b152dd665588c918852d365a28abd856a03a43e18853157a2cdc5a487951dd62ca259bc3df16911e562c38794957b025c153888915792cce1c78e4d0aea447a55ecb4916860f7c7718abd1135214e451889d05ba226c79085cd233a076c2cd8852965f073c0c98cee96570b1417e4afd86f62ca257ac59b030630fa15ac2b51929168e78387c6856b03a42d180950f862cf464c8be707be0e1415a479590b2217c25e872319e1168e07487c3167a228c44d8c9907be474c07688a3113a0b7415a8375039a05843ca9166856b1844451424f81d2168c15a8c7f03ce025c1538b4515ea0dd44fb8e4d039a22240c9816119560f8c2e9824e95eb0f6c0f3859b057e10040c9885b10ba073c16e889702c21bec60585d30bae1c3465587c519392bc6775873d088613d642d82dd1f350ad607485a3012e0a9c2c387c315e213d41a78375056a426227ac09715fa171c2e48b43111213d41bd8af495fb20345a44af595ea4974793870d16fa1f145ba4af5966e2ccc597913524b12bc659c88a3012e226c64183df157b474c0768fa689eb161c27a85cd165113d61ed81e70bfe226c44e8f2105ba081c59480ed09e92ace0ed85cd121127de1bd8c428f830f7c8b745a38f82168c1bd8c3a8f831f0407449098cde10023e0c5a30f8246dc0b08b3d213232523e0c38517cd168e64a858718ee0d3c59e40e98b4603a415385df1e3e2b322d1c387032a03a415385df1e3e168c59e875783b60afa2d1c2a70bbe3c7c1ef87ad193105be386924881d30a9c074816f078a306a0b7c0e9245e2b4a074c16f01d20a9c1e28aae89773c848e9820703b62a6222fc3df15ad05be074845f02de2b2425d837b156d12ee2c3834f150d05be15384bb113a0b7444d8f2102de2b240f383db040e03b44698a87013213d62e687c08977161c4518ee30bfe2a4c2e4872b0f8a2a3a0b7c8a510c249f456440e988be12ec3e184fd01d2228c5a440e98b0e0e1c27e8195113e20e42a180e902de42e48578c6c82df2cdc0b78b7c81d3161c1c382a70eae227c41c854302c2178c2c98541086a00cc0ca81b500ee147c0a5814d015a0f1407444bb88be0a9c3e18587070e13f425d85a30a3e13d22d1c8a31dc62df227ac587070e13f444d889f1e4220e427a81db169112ee0ca872b09761f140b08543109a20e45ba889f0b451f0e3d582a68eaf0e1c15e8757070e06543e190b916711f0e595926f18111d5e1c382bd054e1d5c2d188a31dc62d3c5a8872b0f891d5e1c38587113e20e42a18161054e12ec3ab45138a26469a3abc387032a2ce48578c7c893b03b43e0445f88be325459e8abd159a))) (q (q (ReplayFast.packedGroup 6 0xe3c23640f581ea1b4c7c446898d1a1a224a1c59b2222074a490c5cb1e991a26344863e918703b48ae48998a56424a218c6e3086121c636484c690a713c466747c38b9609aa280c6c50a221302085c10b0a02123426f47218b8e47aa36fc3170f0d1b068f88cad0e3a3112334c5c70a6915b613891c889f70dec6a544f5891a13fc26344b5a38a1efa23dc30717b111b604d8f1688d301dc0e9444d8a221be221cc69108f510c62469094837314a42f9848d09fe1b7c0dc442f8be63daa20cc1b71e4216b42d48ef887cb10e42a042bd89f201f478042a781e641342ad84d484bb1bac24684fb20d5057e27885c90bfa226c79081b702bd06e6360925282f718fc78e8c0682bf122409fc0f31df1040e4058f2110fe226c89f4081889a0f92029c2a7010222f40298869020622642178077012a04fc4f889ef18b62ff4342837f02be05ec0dc81c516c20974467849108d105ee4348bfd06fe1a145b0817b04bb33940c8c71d1f22368c3a8417b90d22ff434285e50b2a1f442a0870d084610c42238cdf091a11a20afc0df182104fe45e842f012a2264081805301020a9c09f815f04ba05ea0afc8bd085e226412e813f011e040c22c82a700a6020428c86c508d2064426285c109221104313862b1b4206740af891f06590976081858b057905ee0b0858b10d214643628469098a123421187ab02f6117458c837f08d905ee62c8c5709da3fc209fc1030102106404088bd00a60a9c2f281030b1622642178095072a04fc2ca808f03a21f442a0819d2402456c20e851908d2123424884f4827f04fc0b081b902f504fe047809501be0974098813f01b216540e887d10a8215d40ce915b083a12d426e84f59b42266c4f684ed22ad05ee05f80d902f6251c4a188ce88d317946c2445189da40ec8a844318b161d444388468885f014c04088bd10d210bc646441982c2106459d442f8206162c02988bd0a3210c476e82bd817e10bc15e443180a6146444c8103117a02041ca81cd02c205342c580bf02f62cea217c1db0b9a3e8c2ff44198b16117217cc4f511d905ee2e6907922cd040e17c8053117a0a9c28c81911242025c2cd810302f6437c88c8691223e3b7420c8431085e12d4461856b0ada113c22880b5205905ee2cd8097072a3e7c7268575033a11f4218818e820722f4490859b012e0a9c029851903220be4434808102f619a43d5872113de040a390c081054e0f0c5534669917a24842cd809702f60a9c029851903220be40408943020515c61c78a2288db1c845b042f9917a1654153888900a614644908097085a11f42ba81e324f102e6367830080a7014c15380810f6e3232029c081190e0be405c85f900a602048fd8c8a85c73c4c77140b98102321c45e82a70bc617e402982e30b0e020427985c90bfa227444f82dd112e02e417c87c3239a2cec0ed8a790cfe0a9c0408aa70ede473445e80951d9216542f185290b0e1064236870d0ea626f41ba905903aa060c2b881a117bd0be604085f905c630e205cc89f112e227416e8595187202e438687c702c2228459d40b9908a2f92029c081191a1f0c49088bd05c602e404b851f10a6437c88c86911dba230c02990b10df219a417c82b290a7166c1ca8f9f03aa15d48e3805708f91c865af8b65165a18de38e87208173020464382e3017111b62f1846c817322f415385e315ea025c7648b33117a0a2428f82a70bc62bd404b8ec90a52166c040839503aa15c42ba81a109061a2431b8aa70ede26e405c4637917a0a2428f82a70bc62bd429f80971d9214a42cd808116ca2cb44a188530c6e02e45a548538e7a17242c391e9150a487a236c9e50f8d11762e6907a85c7020464682bd0b9a214c2c585ff113e15ec44b8459117a0a9c44480811916321c830842509e605848db8be50d0a11b422e80770ab20b8c0e648538102323415e892110a622f2553cc911f7631d20bdc19d02f6073a542c67f09d242f45ae4a798eaa1d3c1a381f8926305b429c492f803600b40c448bd854e1edc45e49218102321245ec08115960af43e1819501020a9c45e8ceb1fba32ec48fc3c5182122f60ca8081214630e444cc2a70102224e1e68c1091071c3484648098f8e151c2c98f508b4b10e42a344f590920e9222ecc851f1a322a15ec081167503a60748aab06fe2aea074c38107122f72040c0e9057a169404082a70f861edc04a81db08ba13d415f84010326157442f872311462dd4659859520e2133a27ac1db07be48c462385cd11464264464889b113a05846578f2105ba165459744cf888612ee27a840088bb0dd41bd9059233a310a074c45d01d2169404082bd012a46dc0b082a711121edc84c81db0b1648c46598cab0ba607e43fc87fd036e12f48e98399202203b47d785a90296420c64e445d81d20af415387ad0b4a02048db81611112076c2c590991956174c0fc87f90ffa3c841cc8faf193a1eb41e1809522ee081c076845d18350af615387b7057a0e1c2d287c315ae0f7c404837b156e0a9c07483c309750af63e185a501d20a9c26782bd15662b4a15ecc09057a32ca267c3df0f8248c456b819521720f0c62344bb9106076c451889b1e4208140cc819b0ab60e1c25d80ed113e15ec44e8f1105ba17341bd8fbb0df624bc49881fb14f200ec05285190f9a133c57b4883870e228c44d84bb070e) (ReplayFast.packedGroup 6 0x1e32539c4a5024e29ca840c22700a527e64fc81f4801343340044d9b82da366a83fcf3f0a8941ee0d58c0a8f430f7c3d04eff91da201c3b38eff07c541e6117822d033e406a478cfed0af119ee1ef8abf0cf521fe22384ef09a916762c384ed0b3a45740db887f113623c42fe859f20211bfe27886fe8b3b161c39e85a90b3a198a83bc3d90c2922f611588bca0eb06540ed83df1de1343e08380fd1e32236c0a144d99a1e0fdc3ba857709b20852258c7ff0ff621dc47387870f0616a42585071862a09341b9506d8bb205ac90449318ba624c2812c38718163dc27f0c3990b5a3f827c9c16b06f23e4c0fa87fd05ba20e442d81af0256101a7c9c129024e101c7c981ae91ab233446a88d705ba01044309024a0d7108c233502582d60de40fa9025035d418e0ed90e6803f007c071505582c207d280cd019000107de2e9816d03ed414e277900a8363175c0649254835740540b081af03621d340d5504f83c2439a826c5e30b8941160ed84949ea73d4c3fa503b8ff20b7425e889d0f3a15342ff5035833e0fcc80d4fe983b60f7c0fd87f91e4212f4843855d1fd1221e2c58717110d3da604981d28fef1fdc451412f880e04bc1ba84688d0f03b408d8687043122463b085250e2e22444728f68a05b076c06484eb209d40ae0c98c0b06ea0742124c7c9049140a604a81d2a04b04942035023820e444a807c5e52209402625c913886bb0d743844fff8bc210b42604ff987f2044c3d485bf0b86138c2ba82189fef174438b8d9c9e2b026c78a447f88fe17fa7fac71d070241127f8c61111613fbe0b09248815f02bc0714fd3866e3aea5d1cfd317453f7e11f823d07713f562968330974b017c51e4ba397462e927e9c7190e3a2f4a5d1c71717451e563ca84029f8b1c5c7aa8fc513393bce39e8ef323713d9e2e98f668397086c7de41bf839606fc2bc4fcf833e087c8cf4faf82d64272170c16b05c1075e3b081d69a23161c688445f88be100a7d4c54d20e93e9e38687f49f473d540b083150e1a0dca7cfd0090c7d136626c87a89f1b09347c3c2b905cd212e3b0884a9eff161c7fa91a490472164411866f097a1534811408d8342023478a4f6b8e7a0e1c2214f5da11e1ea27a5c3871e4d11462c2844708a13cee2ed88db242d22ae274913b1802226a2ddc213115608622dcc52b0a5a16e42dd91889e4b1a6c8b54f1f9e9208d2764cf290df9356e34d82c2898b1b24262400d801a09d4038857898b3334c2778cde96e3054c0bb46fd8dfa0c7a597c3f90dd6044c8604023844a008c7ce496f8b1a356a398c59b00e600c4046847c8a2707ac10844af8bae49248c68161084612bc0fa450b8a162cba240c1a104360404108440988120e5a118c6590e6100a63de8c428047008c11280970a2600a42089053039900a61128029090208c40d0819d01ae4422315c5c70b9217345b84231844a104472640298046089404b85130b3618ac00d802d0ca208c41c68029031e073a014c0970b3600a2118c0970b363c54014c5750461008e11280971d923c7c8848fa9017e03b44b78f3b1e2a073462c819302c2008c792893a8047006c014802312b53cee4b78f1f071a26541de83cb136243844eb496f844a3c7c83689d084fb09f44b74f1f85123c7a797c5d70bb2340216bc58705ad3c960ed8ff722cd3c7e04b82251d923c7c06d8f249e571c645cd4f25844a1fbc7d44f2385ba22743004f1f844a4422763c7191d8d3c4e2c38ffa9aa7089404b8d529e17088c78f42f785ee4922780c73d188d02d67848fc680cb07540e88065009202d277cc04b1cfb19741314e338a5e14a40c74e01833e08748764ded8b2a060c8f34ddb8e0a0cb26d1c19f21e5362e2ea80c91fde42fa6c2c4f1169936067ba92489a973e440ba888b0ff607d2690c54f0ab611aa0d5c58d0ab606ac2354d198b2a3e1a61fc593187d1bfe68c84bf234919f63ad83df03b619f4201855d0dfd34662c3860297bf06dc25e8bde99ef163c1c3875282df176416e840d1f8e05bc3244cf38ff223747e38f5502df05840b74cf18b2a178489287d0862f3b8c18b8f5499df02940674ceb9cc239f41428e5498db37b41a08e8098b7003c8424c59833e087478a413f836e3c8409f4c078b9213dc3004c018bd617248344be782ae06225f0c1070432051c77681a501ad2f7e26a84d30ab24092597c109165e088c2d985b709ba2dd62ba821082171b9c08544178c9a12ac20b4b5782da1a82405c5cd0bfd152e0f383db040d0a9e0db8f21054d040e405810310fe152c26a4b4d8b961802599c411072d1f063e090da965f088c8a546698afa19a258fc58719e515fe2bf8fae95f714a47004af78b1e40aa20bc03f082d12562e5849495eb162c7854af1891e1aaa56dc5cb23ee38fa55fc1e7097a3c843b39196957b0f7c6574abb8d921322412c3df10492ace27c9116841313c430082091135223637b86f30989169e2d3888c95530fd483746ff8dfe21623d0cf21097a1e7c3d085ad2325208e1ef885910be208c25e872315f63bfa0c6c02f003a0632553c421083a1322542c75b0f0d29e66d581251bb5288e297852d065d02f616680bc93df16847fc4209836e3c840798209040e156c7ea47218b0e1c824a1c09b128527969228aca93370dec1c38abe928f0dec1c38ac68d1b121c2828c8888db)) (q (ReplayFast.packedGroup 6 0x46f44ea84390f6214da37fc717098110e63d884388b2f166c2cb859313aa1a9e00e802f005600948de88a3113a0b7448e886f139910e620e801d083e009437f85970872146c35390bc8dff285c7a5892a8d4f147c20e841f0b2e1edc23e86a700ee0e1c7a588bb1dea283c4b685db1e1514de77382890dfe078429b91a511da0b740f08f27070a25ec47f90e701c225e229bcee705121bfc2f58a170f6e038477c8a19194214dc50746ff8dfe17347bf8915130227f618387f68dff23ec37f895691ef086c0cf88f693f7122450049c18436067c72645c78b8e07844518da5113a0b740fd8907017e032420e842113b2270c807898692e317647e387fb11ce192247bc3f921e11e7610d90f08e9317c43a44603833e488a1afc9bd138a180c4e0835f202114de2e7848911210d7e00e802f005600941af87b10f6e14dc3ce86a710d23be45018a0513fa20d61ee8ff68d4f24b42ec86a68f3b0e7c3db841d03521e7486983d48a6f0d7c3d88521106a163429b8f4b244e02c4111896c906b1ec43db85210bae122460081e10bd61a9c113859921023be430785b7106a283c4488a18906b12242f591a511da46fc82089628d4f1074499892d07ba1cf43538369247624a229bcf4b141e175c212853686bf1ec400e802b01c2038c0f0835f106a28143b383dd234a496c79388ed133e0e14424897913163e341d2483581c2241c2eb81e1083a439c3fc87ff097a21dc8d281b113f61e240b086cd12661edc77c46cd870e01f4615435f8dea038431a862906be1edc366479d99423d2c493435f8d5a03843638c01003a00ac07181e10f3a175c41a891512260d7c8d248358bae12242f584ef21ce03243fc8d15111d1e766508a03234a17641afc35f1509038620e801d084200ac0704603938226f44e289d50b0a180c80881e10f3a27842c2920509da172444d889d05ba078487381fb113e20e42bd840d1e2221d4223841d082a20d448388f712e21eac4ec8761186a3dcc6d2870f0e2a2cc43c3870d133227342aa85530956147469b8465123a0ffc89849718b0a35c429d925f070a0e1c4cc89cd12e2247410d91ba906b256c2c29205113a0b742e481e103f61bec01d90e7114a218444f857b1e22226c79084ed088e0f6c1a7869524f60f8c201925f070a0664186883502ed1e76902889b097a1d9c1ee879d0aa622aa301c9c3138a27542768585202207842e68603113a0b7420681fb017e2a9a832d0650d692a9e8a989d90b9a1d846d287870d5a2a9c2f089cca1b70fe40838302a1a7146406f84c4a19317846f950c787ba091285ec09d08f942c628886c91ffd1d260cf86838b32488a231c5c909da44bc44e840d1e9a227c41c887511361d8434186810b1e078461a88ab0e9a1d24387855508c53ff629082230161263e2fc822a89831e14206898e81c3177428a84c101c2130a21cc41d083e165c28d843881c31b240704deb8afa3ff26c1c1e7241931b66c18deb06760cfc63650ab824a4582831c1e703c224d281ec3ef15dd40de87b8a64a0431d842ec90bf1f8e1e1c01d80a7019e1f6c8ba4d13822e17ac24d84890bae439c06480e30ff2344c4474c018ece1d8450c495b803a00bc015802512b52cc62748c0111362d323a0c89b097a211c0f083dd07460e943cf879d014e1a7c3a08b30a0230074017802b004a46f244cc76f11314006115805e913317dc0f788989df3176c6f9451d8b2a14726c1cdeb1b060ce419e8e8085570aac77c4ff585ba418a096c1fb025a076481b4fa1888e3e827bec58f07023df27ecc5e30f193e76361917e897312e40714f41830a00ca353cfeb0e2e408233cc1851e8112fe2e68767202212fc8a0462d87b234422dec2dd217d12b62c5899084c712b413142d187de07b611085f7020e408c87b90f30d4e16f40f685690aee0034316867905a20c0a353c221020e408c87b82fd060a07b43534f95847a08ec08383ef05f9141e10885c10a0d3a9611190229b6b1edc60e4c2f87be307a614c11320012e660b585d31fe909ee13d8ea497271cf41bd84ce9723108c0d84a4fa146301a51dc0c9180e3c240fa451d830a15121a9c05706a514160cf821b104107563de8c1318522e640ea8c110f6e017a0eacb210a1e147407385990f6e146c058860f0b6616dc2828c111476293c201847b0136075460e4a4f90b60b7442c84bd1fd6404461785ad21cd28ee5328ff7149d14161ec85051fb228ec5c88b93019213ac6da41d583aa11f48e38057039e067c5c641d58e7a15d47ca81d502c20dd486484cf207a2e525ccc7b7182630a47ce87b11732207c1ea4f9d98223e742ef805e9f3b16648e0451d8a1e14747ce5041833e041c108426d87ba09b2614cc291825316e1c38d9a98532c843de8c110f6e146c0588aaf183a0e1c6cd8c18910f03244434b57a082412a526c38716ad0c8e1918c5a949730a452684f31495091e0ed88a1048e0812851cf0921cd3bde2f28ef69d1b3a4c72a833f1d1942762da86aa84bf0db412f4d7f9b0e35fc13c8d74896712cc1814e91815a3b62744c74306591b5e36b86aa851f3a441478e888407080c44d854f0bf9426e16e90e696af076c2c18b56837317840dc40238a3e008a84ac5950bee067c7008ded24464172849c62f0d25423e2eb902c9efb076c0ca8f7ca087196c82150838b2a) (ReplayFast.packedGroup 6 0xf6478980ed022a227c44b85870c6200944f091c50ace15dc39c84fb13321b94182827504130e3c81441f780a6017c48641158402263c029805f1246483448640e1831a276408189bd2022038408a85b1123a366c4e64115827e40442ec818d0206038408a81db083a1e248c681610e1a07e43fe88971072409448e4115840240044f840e193aa271409f818d2022040c840890713b2176481689c321020382081c13f202206344e287bd05261ecc08a810313b2076c11281f7244a2664451889d05ba10741718f730eb63e6c15a8a0e83ef48942f58a15142e26a42ec875b21521c64505826b1a46432446e89fb111d04561dd82a6820740443de89d50b9a04fc1538201138a00ac0128115120e040c10483d903ed0fb63678efa856b165446c4293827e0a9c0c690110f7a1ecc48e89d5032a076c14983d913c2228c44d84bd1e2603b44ec901d03ef1b3c18182c5130d06360c687b9137906363db813f054e1eac0c683c3054d06364ea841d031a26b44ab82e32132283c0b0816b0bc615042ca8932831b0f7c1e2898306f60ad209fc13f136a06340fb87bd137907de4ad81ef0a5607dc1f6862083ef07dc4ad4621923a27644f083870b1e107400e802f005600948de8c5b0b2e48ec4e645b1870e24721f6c95b0bee067c1f68683031b06344ea43ed92b60fb40c683f701ca27521f6c95b033e06342fb813f0c6a18a44f385991fae45343a4418d92b616c41f6818c8b8f0dd43b543eda3460a9a0c6c2a7082606321b8c78d06e215020c6c3ed0ad206342e38620831b1ee41dd86390c521cbc2c3801d005e0cbc5999199031a0ef41328c6d134624642ef89368c430eec2f3460380ee35e22f3c41d003a00bc0c492250a89177e0b68ff28b6316c44ad45cf833e1e722d8c5b1054d171e2f188988b6307dc40783c5130d07de0fb89868b5f0fdc0f791c50aee16ea2cbc73d1f061fd229bc275060914ae2f884210a56177c8c8452583b6081a254c0971e2d105683c911286bf09d417f42a7827e26d2149cc09110a2542144cd8f1139080e1ec8400820717340ed84f101e6040c153820283ef1dd41fb81ef0c7200bc1e082c5065e0ee20afc1610e1a25c209fc15f027e0a244e2901103ee1ee41af892d0b9a07842c3841d1b4a30d440d89290e1a227416e829303f2249c0b0912686bf22c444e85cd09520d7c20a44a985ba078420e84210a3207ec05f869909861ab42f0840d05ba07840fc816d21ca283220ac5cd113a0b747b6899f078e262a1afc5cd113a0b747b6841d0b0e0a4c4d58327878e3072149c40d05ba17340f08761217e22ac3c384ab082634720fbc907202204fc14489c5052610540fb8933125236941af41f78b9a161c27885fd113a3c4416e841d084207dc3dc89d91e72362c85f898d13fe02fc55d41f78b9a161c2fe889d05ba078419385e50f5e281450780c903ed0c9e2e685870bfa227478883270f6614da20ac5cd0b0e13c42fe889d05ba10743dc89d9186a362c7e3870d02c2151c2f087b314090d7e3d7892c852704fc48e89c50e7a40442e6858709e217f444d84bd0ece1e6c36986d1113a3c4414989d91e7227342e685870bfa227420682dd083a105461a8d8b1f8e1c54387870d0f0e058435a85471166178447c8620864f161c4988c3514190a4e3dc8288827f40440af82890f660a4c1448da3027d057e2e389d4827f171c4ea813f0512057c49f82930f5e270c4ec90c91b4a2732149c5cd12b620344f0415f8512007431c802f0c5208741af8aef0b6e1ee46f9872f2022057c1e3818f233230d46f38a0d02ea26aa0afcc1d1b4a263209fc5c7138a04fc0f382930b0e057c4834293929e423c488413f827e166c2e38289138a0a4c47d88fd122207842fb88870b0e12a448985b70ec237cc455852514c90a4e149813f0b360074015849b01c6171c14486390c520c9c4a78965019217dc25485b7110e37cc3978a1514161c5c6dc4327827e166c00e802b138a122414485eb005e00942c39205113a0b7482789350bee0c9c25485b703b246fc4a586a71be512a630183f187e22bba193c7670ec2255c3d78950852727142e38289043a418c49a89650b0e428c902413f8936171c14489c5005600942918327043a418c08a813f126a23f44b08965019213ac2c58d8b0526259c3538962827f0074015849b01c6122420e890709d603cc09f8dab1bc2226c25480c9129219544a743278936171c29189c5083a00ac01285b10b2e080408a88c51222243c27483268b2f16c42e38289138a160429287b90f6630042cb88fb122207844554597980214c424d85e70b9e16042928489073e17ac29584eb0b2e17dc3bd81d90b5e22ac3fd894f142a032485f45b18936171c2918289138a007401588bb0b2a23fc3dc87b31be630042d8860320c624d468988fc91ff271401580250402045448388c589d641ca45dc01d0056126c0718a0b129a29942748fb68d4f171c4e2841d0b2a178c2a08161110e23f427586a6910f0a242fb819f0f5e488a353d063126a259406488c48b8f1ef41444597926a23f44b0888712cd14de507871714310d9e1548366887316d43d4435f87de0a261af89bd138a165c21c901103c2228c2e6889d05ba07e40b085370d4e273414485c68a6f10742a085450bc61c3461a89d888730074017802b004a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203e3b48b470b8620ec40783f110ad203e3b4884f0ed22ed441d880f21761dc43b485b503b622847b381610efe32b2427c8570f6a32c241dc749109e217c3da880f10761da43ba88858b9a440c16e8f6d1901217e3b48ad490af1d24427c769191d20ee3b48cb0904717348a340a18032028232ac5cd0ca9203e3b48c448fbb0e1c56247cf830605f482f47cd907649bc5ce42d582a600ec16a86fc8f4736840e7479f8e323d1c47288e30082225c57b479d8b220f423bfc59507a11dee0c990b88edb17643ac85b505ba10340fc876d0f091dce8478ca68ed7216c20147498eea1da438d47418a5e3f5236bc095056d1aa63b383dd0802110c7d4885e81e302947a280cf01a603c40b387ce8d4f083409d822c8d3f193434b84ab0d691a76106822a8adb15b401846998d3e45a4336882b10ae1b522b1c3f3077115862b085628d2b12ac7664683868a3f4a2f9c385170515ae1d48c6c88c3118453944d78be615ac26b85c48ce337346e784a31b9509be34f826f1eb60b02337c71724d518d61ef88228c6313dc6c5440f8b0e103a15ec58d057914062e885008bbf15f42ef46218402263a2f2c7730dad15b6045856c8b93164479d40ef8c9e03ba2d8c5c91bd5161609a90088b07160c49842318e0208c22a1c5cd1e5d017e3be805e817702ec354452ba31e038207ac6d101e914062c08f7889ff163c823448b8bca1402127c5890a85026604c911e81d3093c074447787be45e21f2c36b00aa062214bc0c90baa0b7420690e703ea16b40b082f68523079c2e5867084bf097c83f428f8c9e3b6a143c283050235fa13fc5e107c909ee13f827b19d60a041438e6284ff09fc147828b05223a2a13fce551ca20a5c72b427b84f209fc13d44639d72387419c8ece8707365c6ae83391b210ad66d78db1067636b2031c06308ee2912121c33d06920d0c74e8ddb1d4d06865e487171789004e2e681e10342090c532801317620a4e1ed866f1146100c44d889d1e420b7467f854a802706841218a6503c217340098caf0ece0f7481d82b5194613c4300889b114a211c25e8861074a0a4c34f879e856b17340098caf0ece0f7481d811307ba1d9c0d0824314ca07842e685e921ce326c77e8c930b0a13e45598663113622942a98847097a218444782930d3a1e7a009c1a104862994568801309a6328a0d0c1e10b9a22c444d889d1e420b7434a86fb03f63db45d8816308c632bc1c181a105690e0e45885cd113a0b747b681e103f61bec0b18463195e226c79086951762004c8738ca3193613fc59742a78dd63fe2121cad103c217344e389cb04862ec41ed866f0802228c44d889d1e420b741f1854b0df607ec0cc819b014a00ec3e687ed06f605da121c24311ee32ba121c5cd1efd068660c85cb14ca041c4e489cd0342322c1f782211b4643cc5a18eed15a2069406b814909ca462c1e38c40834329942e581a11efe32ba0d0c3fd020e17e44e489cd07f206842e78b430b862b442dd821511623ebc0c9889f188220e40088077054e2f820d0cb4307f2173c56888b1113a10343d98c8b0b9a1d843c386ad05ba3db4620889f112e041c37287a90aee1ce410b91d10cfe0a9c37c413f87f21bac0898ff90f463d72009c4f10bf2045c1fe89c9138e272c4e685cd03c2180460c889d114a0b7443086fb03f600ec060801301da03cc078811b1762101c1fc813f15a208bc8c581630706225462087cf04b220641218e20827f13c42e68601114a21840f0889d05ba07ec009811b01e62ec4201840d07fa1eac656813f1ea9004e2e681e109e2180444e82dd03f6103444d8f210a962ec400987ab195a3d543b090e10e2a06843c3429383c21d9c1ee86fb03f60e8c1d284010076054c0608339058246140bb40139162173444e82dd1eda1bec0b18463195e00ec4528861081a226c0db858903c2271c4e587ab0dca32b43b08f55070e1c5438784071832004c53281070526326c274848923e622aa009c8b1113e20e444b889b036e17342f580c109e2049400885550ab615740cb888f09aa4744009848b115d134e375819f07f2044c7fc82190ae63f9a231c7670e810b5e3d98cae856b1eac65642a784362b445a18223195613946a3889d05ba17340f081fb113e15ec2068589138e272c60c83cd195a1d843c385190a1a147c64d8ca31926118c7d0429381be1b2428c90d30df245540a341f7814a03dc3ee413fa3e2228c44e840d0b9604fc3c3876118fa06361e08c18827f067c10087190e2a0f6409f87991146226c0db85cb03521dfc0c681a118fa0fa480d884f01da044c4538ca309e243fc269848b0d6906863bf889d05ba226c42381e10df642fc873803b0182068434d83a716e2054c76487e8831b228c44e840d0b961e1c8f887190e1e1c5409f88a50fce0b7444d884703521a5c0c68c7d03c21bec85f90e7007603040d0c6b5116622dc7a487eb05822dc41d3418d833e08041ec87991392271c4e58c8b139a0e7c80d8325238a0fa4076811320ba159c39c88511946060479884f10cda04bc1ff82d6827f17e43be87be822b063c01881a1119d040e126838f055d03860c689d92022040c07088a3113e225c2c382a7022a15744de84fb13320f044c34115a022038409f89c5054e063408189bd2132058482285f90402076c451889b1e4242240fb822d040a) (ReplayFast.packedGroup 6 0x6547fd80ed18320fb480e40ff82c22132028c0510f7232b2028cb4319561df402880ff0645014663e8cab103e326c33a863114ca1ecc2528ad104421d840f085e919361754458889d05ba103485f8787017e129c25584a10fa6347c68e840b078e147c028843c903f1ef424d8cab0f5f01b45a147358d5a215a127cb6b0b3a2dda0a4c51901be086c127814d038a052234ad10d20ba085a0a4c6c90a32434c10d8fcb0291093e364819f0a32434c06f821b0d2901b6036824f03190a4e0f085cd05251a56726814982921a5225ccfbb19d105260a6814922aa3cda127c06d049e1ebc25c88a30d8222742068f551959093e03686e118661ee41278d0d06360f1c91046e18ece1ee4656831b09721b0234acf4f05cd19c67dd8bb08bf70d5c1b945c780fa11422b1c1251c59143637e83a689730f1c60c44538d2e114a252cbb11f7632ba16bc40d05a9093e3b387611a1906360098c8a81ff2b444118c4080db2d0c0368c7c81b314647da40bd81b212440f980ff017901b612782d7094a063464d85430bf21ccc5d881ef103e14141f9907914ca03b4086811301c214348e2806d059f23ec60e406d8e861dd47ef86e50dd20b1436491fd0d720b3c03691b10c7e0064128868f0cd60b9c25c86f88a870f1460c450d995e32b44e589c71882328c2788b4d11362f7c36986d1113a10343ad85cd0f861e1c389873489bf0dec20344a585ae322c26f84a5238a1ce465685871146227c44b84fb0a17063462044df8f560f0c55e853b18811296657904519590efe27180e085af0efc16b447f8a2248da1dfc3bf195a1d6c7b983bb1881114e336873486630f6419881f8885f2274405424f849e10bc63e85f9195a114c22ac1ef07e616ec2bb8fc10f7d114e64585f90456017c5d840dd81b20372217cc7d073b0ef460c4371907a2142127c24f078631f2127cb430f722b44458889f1072227416e85cd0bf2322c620837902d642e47f8824f03f2064c1ec8bb1066307642dd4323998e2d4456e906d1899026e126809b056d0b560f081d70bb23d547e390bf1f320b5213ec03b02a7054c37041cf8802171c7e3414b9ea20dc20a2c323001e1d1a09ec599043e067c0e740e98bba10ba026c50d165d012e0a58047029100b601685fb0295012626f81090a1a01241f986e72181012649983cf07a6086c37381450d8e24cc09e8109005a143422a8f8b11521be406d84530f1e19fc0a38091009601240268693073a189c1988c6d01d230f43388ec5094a1a5209ec93309be086c09e827d03de042411e823f0a1a142c0a3807708fe0f5c3b7856288ff08f411c83c505ce1b244dc891b132a0de449d89d10a8605ac1c9c58908fd09f611e8239079e0f4c36382e6827b086c11c823b027a09f41cb82ae84fb0e4c497863b047208ec11f899518da3d9413e49338442137e37381090a1a137c45485c116e924c61a48e9e8723189c8494225844a0e4482c402d884200b2496c92b05fd136e20f842109b60382016c41f005a0382495c6e701c21b6a494c3471c51249e294904c805b143426e401b803600b40c74923804200540c741eda0ba2252028c1ed020e33ea027c04f00a231b248ec91d1bee3a6c1a08e94923b24746fc83391d2d24761a3833b1be919ce33986929233246448e8dfd067a3a7248ec343066e37ea48cce6122b237a200bc0171c11245619d8d2892270704024818892233b0c70583491ced243e20882b6921b04ac08f8a7892131da45f390e28dd31ba43a28aa88ee31dc438087a890970784425408f844a023c0e647358c961cd2483c64b09421cd2148c2911705097e1c6859504bd0a4658b8bed17c617640ed87611036226c44e8f21108e0b7420690bf0f0e241c5f283db052246842a583a50236128481049079f721ecc5f8425f86e60f1c12f48ff8ebe416c3c347978bb24a4235cc775077119362e8875b070e1cf4524403f8c9a00fc3cb86b8900717344018ee291fb23f447f8e9f066e399247fc3450676397a47ecea71cc20cfc74e47298bc61ca247dc3f30aee406c07687390ace07bc09f80e10eea3f7c8d18c11182e13c46c28587113e229444b88610fce13ec602832520ba0604097847b11f30e3c7b445598e7215647f148d983ce0f6c484457f8bb23f92213cf0d0afd00fe326803f084d1f8e3f18123025635323f1cd5f0242374a30ec7e30fc220f47ac831f0c3a0b02462c11f1e4a22ee861830c915f173479181f491571cb43e34899908e0e9a3c0c4f90f0121060f085d910823d52443c5912241217e11d823d05fd0fc63d983f090af02fc7c3484f802a40c21bec16b06fa42b241dd1e51ea9203e2be8fbe8ed3005c80b4749a3da486a1f8c84f101e0fc43a4883b187217643b887690b6a3d3485488e510023f1c0b0877f191520ee427880f07e207842ec87490eb2215c42f883b03f21fec4738f4c90bf215c427880f07e21d243b887690b6a17647a690a911ca20047b68fc715d205843ce48578e9230e241dc16b1ee62baa1f8c74907e21dd463a43f187e21dd461b43f1901e213c2ec87710ed21dd42e187590b6a20ec42b83f10f6a2eec38c81db0f0a239440088791f223314783877e90af20ec2ec87750eb21c643c288e511c6010444b885702d62bda42bc7b515bd213e4278b450f6a1d2459d484f9652203c41dc719137d)) (q (ReplayFast.packedGroup 6 0x374480842d037208a44dfd0d307ad06e60f7851507fa16442f385db03ca037448087c50e0644ac1f988f481bb06e42e181ef01ba08a2480d12b07fa164428a85db03ca1ec42f88529137e07bc48083f311ea270c3bb888716aa24ac0d1814523fa0f5a480c9bf2256164428a85db03ca179c2f88789249209fc7e6843720fa48443818491120126fe94287b107fa26fc0b083b707b205521dbc5d9080216ac42c885b0e3212f416e8feb03f2076c5d34155a25614542ed859103ca17c429489c3110e2d540f8815511ea1ddc0a283b71259270e2ed85910a7a1c0c47a85c117ce3c6426149bf87fa08a494287b124921c342d583d907d71454924870322560fac47a45ab8802216442d885d1e4212f42bf88971fd6302c84385aa87d7176c2e083d701be0faa4d6c4011fd6251a248c1f3092205ea369c6d31769220e1ef837b17263bac3ab816110ba153c9248897110503a667983db01d22104790811b0a4926ae51e81bb14d526a61bd8b9a9347087c5da499f83b62e6a4b3c37b14a521f643e91a49237313c66092931779241650e8a2714420dec25647498bb616442f88529058a48fc3d18749100a18cc3bb890888172e6c54e835b870e1c64205816b0b5a15fc3cb88cd181502ee2ed85290be2171405d835b077124067f6896691c313ac257435b86b20d6c924487d897a33ca26cc1ef09b11dae08382fd1a1d145e113923481f30fd407c86b88197210427580ca8653044c3738509218106ee2ec81db07be0ca43ad870d249205840dd448da07207d2082c70d1fde07e2074c3db02de1daa06ec5170bb614a424680e9020a07c406e8db7057521ee2ec82dd081a415417b484ba05e21fa362c6c50a2218e63988ffe86ab086c0cf8617119e16540c28d190c720d547e646d98db20b2c19147a39e3201641734731892200cc216851102fa1cc20eec48903b918e60cf821b0c2e1e8a314c6290c72246a3b9c0a9094241923a5c6e521b51cd60f085d90ec242fc1d287350f0d0efe20f8421077d1c7e0cf821b1dc91c4e2b385770b4616ea369c773193d1b462ec884a8b572a940b58ba68223044415d80e88b1b3b0c73b833f1d5113567258e27067e38e225dc3a90e1110be2178a6489671c34470442f949e01b21bec6ab15e216cc52087c686f324ac2594247858a1d2a0eec4e72015060e0c1827e8367228412382dd0a9e10ba0d7cccd1602340c6018c7303c2175c1be40cb8e1a12ba03cc5db03de17dc5298a6114be298c50f8901120a05ac1bc858d0912111c25d83d9036603b480584d510f621f436886d305ba15fc41c88b503ea1c7c38981af03be077406580788367176c80d8eed0326221c0d9870d0afe1fca26ac75b09aa2f7c43d87f10b5606cc2ae8d88931f032425742fb85ba103417d90e6931b06dc80546558bc226d44d8819f0b9a1f1c3e2817d030631dc82f86551e12168a4c5cc0712f228ec44e842302c210347d3854493070f044c2496783de0fcc4b3498180ee44f24bdcc071476293c4bc889d02c216b4211840d1e6a1e124bcc0c91aee301a4b8c70d0fa125b640986408c23184460349679fbe417a4b2cf1d1f3d258e0be818320b916ae29485ab090e1db42e24435886a15124b0c51f18ed168e2db81d90b45153609d86f8897712ec22184010aba15347cb495b843641024abc17d239522164428c4489bb1374070415f8066057c3e2495195ae253e6418823188d0bf611d823d05f925362cc852112973ec43074949871e025482849378bd641a249ac51300911dee3bd88509267186461b44278192109a497c3dd18fd246e495842121420382174c2e905cd23e60648f5303e9109e21381f491eb03e41dc4653878a307a0e7c8ed11ea0b7443081ce8b07174c3298fe10b0521c6089903490af08ec11c82ae8a73435c29c485183de0fcc2dd484d8dc63e2a41ecf210a95075e16e884903ad207e10f8fbc8413159c2bb82088e971d2c8fe48118ace0602097c567025d06060c088f88f5f0fe4153910d01c207b2153c3f9054e044c2bb82168f3f20441fb857720351bae1fb81ef07711b86010819d2109190637580e10c8117ee35685fa83af10340eb46758afe216a338c291171116f60ba910a8a87287c54e82931591142e139881483af075c7d18fc687d71454438405180a21ec41f544a5893644da1f5c0510f6e0fac56843ed8d921be21f5c3eb07da32b221ec60d0df10fb6657901f0a150fae1f683ea881717640b5879e87db102c568405180a2007c1f685430f7d0146028801f0b5e0632028c01f00a2322c5d88abd15a23024655405180a210f43d58bb1003e0e746564051887a299400f8ae919ca2f143d780511dbd01d6080807489270fdc20a443d803e08ac00f80531761102e63e8f4b195d0fb600f818d98fa063465543eb803e322a16bc2dd10920b5a1cec2010452017a191c4930d55007e5a1839d003d01467fa889c803f31f43dc8323003e01443d9881f19360fac6d18a64811f060404743eb8192301c370889d0b7a3432191c7bd1955014663e87bd00a219c465540518f7a1ecc2528d0a803f1ef40284015802a007a028cb430f722b446568051064607bc81b881f0f660fb464d83eb18d6407c68543eb87d631021f6c3bb00a10fae0b58a3a86472b443d98cab00a232b41f58caf176222c444d84bd0b12) (ReplayFast.packedGroup 6 0x10342bf8297112e3d1c3c1816102ca05c465087510b5a1d643af86ad0c861e24924877f0a2a060c21b803303f61ad4915907d2422486438280bf018222dc08886e10922131c01885c100ba23d41ec8c2712d625a43e4400d8196003402b8ad502df3d2c640415580660dbc3e2400d80ae0034082c3c11b69032e02b88c0813b0f7c39e91d9099e10040b0885d046e492202bc00d0f62015c04e80cb020a06ec7a58ba8820b320c9138bb68197163c1c382230176165c386924902fe061c3ad8f6b07b20ca41c3858f0b2e1c348c6841d1e96176452d8c7b136241740658c7901922382065c32918f649240b085150f8a31dc8fc86cd09de00040ec809f00ce086205dc387017610041ec8329019632846418a6b011232a2065c387017610041ec83290b1e176c641816f02be233443687f314d632a464c807d12de13bc83d40bb870e216c42e816f112e20e45378297194202ec38692490f8a058487c8cbe81770e1c2bf8c0b02c225bc0198cbe813b015c468887d1591022606480ca80af00343d88057083606ec039c3c1171901be78e86db0d79015e0068a750b1e0e1c0f780570eb6165c7b5870d07b24634924841d02c205fc0c3806f065202ec2df898303de417482f81931fda3dc41668f0f0fe602fc43d406f8b1e0e1c2cb870d2492061c0bf8161231a10743ad8f6b07b21cf42f681ef044614543e28c29078201bc531890314be111c82f81931ee21e5c2d387f080df061c0bf81ef1306304c60b905f00fa13bc0d2901880af1ec420d800c801f076c2ec8401057e216c42e854f0aba0b7444b81050ea500363d8806f001a003c13f807100ae246c7a5809c80af1ec4006806f001e09fc038822300e61cf47a58a6d1982313c46a8f9300ae032467b83d90e1a0ca42578cc280e71ec4037800d001e09fc038859118e629f46668ca100e605ac0d781e10bae1c343668c2b02aa260467c407199fa2c02007c0710406003c1ad80890e7a1d6c8cd8442811331449138ba6801f080c00787190b5602240dd8f27153d022657183db154901c61118071070e163c1ad80890e7a1d6c7a585970886312452a870d07b2032419488e1189502266288ca114b205bc064878510820f64194870d11c231a2038c22300e202241ee8ac881131cf42ec878506d205bc38c8ab880e32b8c6508ac7144e032438c8840801b01bc3d8800d04fe0224038809d176a163c0ed888107be1c347f786a0813b31cc5eb929319410226006806f04460224386807107e60ca464f8a69188a027465341558f6231cc53e8ca11a0e02767c9898e81131ec4037800d044601c42c7827f00e64234466887505ba0fcc19485db0b22022452b8c6318ce032424681b081131ec4037800d044601c42c7827f00e6423446a8a6880e731cc53e8ca102d6235457b80c9229101c60068ad480af1cf413f81550886216c2d6909a801f06e4563400d80ae01c40b0800d0e322adc87d899f0f2d00363d88057040601c40b083b707b2213c0d3912b07fa08a42ed859103ca179c2f8852902f615fc04e88cd0ea219fc006918d110e10cc0f883d711ea0b143bb8f1d001e24b2006c60d0b2217c4294907d0a7a486486f8485001a04dc59583d680e344ac3d8805704060ff411485db0b2207942f385f124921e7438692190eee16ac1ec817b013a30fc47a81f303e20aec03987ef063202248778071093905ee2c7835b0b2e311a04ecacd0b16165c56b4057a50a176c0bd88870f6201bc11184c502c2199c38c81f507b246343a384330a36068c02b85912246213c0f781e50bce17c429483fd072e23d43bc87771e3a24ac344800f089e120c8fe809d04ca0ac20fac4010f0a216416e84bd03ea3fac65080c914b11d1e2ed84c502f6463403789890c4e188c44381a3109e1ec43a38d7b08ae1f761f983288ccf176c0bd859100de088c262876918e205842bf885b119a1fcc20390250cce146c1fe83971ba23b3c0948a1e8ccf13140b0857f119a1fcc81287b121a22b342c5875282f713140b0822300de1ec4386857f119a1fcc812817b06f6251c4cd88f9143905ee3d884c5242241f403785db0b2207942f381610e1a15fc46687510cfe1e141ec87f3204a14f43b481ef0bb616442f883fd072e43443a9858b159a23ac24c817b0cbe199c21e87dd0a3612123eec84f0446176c2c888db013a244c8068eec8f0b23b442d89ac898b07bc111806f0bb61ec41fe92490f3a1c343bb8705250a13141ec88f4898b10042ec885910b612f416e840d1fd61e1465085ad21ce289c1f5c35b14b109fe1bd87dc84070dec1c38947037306ec54d415588023bac3ee40dd8256049c4fc406f87fa0f4c1fe806f0452037421689be81bb0ff40dc85910bce176c0f280dd0f62080c0b0827f02a9080e94283fd03721ec486e806f04524924386890111ae218410183ea80df01bc01981610f8a07bc0dc85150f620ff489584c504ff0f6413f406f83de06e41fe85910bce176c0f280dd0a2a1ec42f88529225601bc1f984c5110e2d540d188f50eee24ac0a291fd1b69131629e870307720f5c16c84c484ff4a1486e84cf196901be942912b03721ec486e81ef0b22176c0f285e70be21e24924827f1f9a10dc386907d242248642488fed006235ec037821907b2499c480ccf70ea6162c57941b987fa16442f385db03ca))) (q (q (ReplayFast.packedGroup 6 0x320c07281af8836311a0d5c7170ba602ac214884111ba046c41e4183819221020bdc7b1196a05ec0b2871703062eda0d3cee90ea5060e2cc821f06a232840648841103a320a0bdc165196a05c662d8ad682cb1ec40068cae81cb1edc00680e51192059402b8cac82cb003407288c925190396072816506f6003439e902714ca01442908bb10b32089c4a540e58f6e05940b8833507fa05ec07283d282f700340d385d31f223d7c1cc85ad11c63d1c0bd40e58b3200340cf821f103e03941ec81831f22222c4308eea83070cd41fe8a651a1a3b9438c81610cea3baa0b8c7b7001a01440ba871d06f60cd40c583fd02e105963db800d02ca0cd41fe81ab03060f4a0d5c37b0e7a409c5d84183801a0dec39e9027103a01420b2c16503061edc19a83fd07a606ac2e98f911ebe352c1cc85ad0192238c6508f47103e2f420d5c00d103a069e3d88bd4830705941bd8335001a0ff40c5805102ea1c746a580c919421eb40b8c733072e38520b2c37b066a00342ee81650e7a409c02885150b32183c3db821f17462f4c3ad87f511ba238c25e88970f361d44367867f07da2e520b2c00d02ca05c42e98f911ebe0e642d688e31e8e1edc2cc817b043e0d420bdc7b117ad05c62cc83510f62087c5ea416589360dec19a800d07fa062c02885810ba605d438e8f9110863d7c6a5834b073200f42d6831511c63d1c6da81650d960e5c1208e110c9e1aec45b8f3d051e0c1c48c416584820cd40c58733072e31b20a8c5cf14b500363db800c829714843d88a2514da3d2c53e413981ea3ed2088c21b1291043e10d894c81eb107c31440f386b212ea074c7750dd5023e1c6808e81bb007c5af40cb8b2a060a02bc75b0bb20f7c7f588ed081a1e1c02b85ef03b61cf477885550fa6128433e88f305ca081c08d82dd03f200ec052907502a2309c7fb82da8177087484a409d8b1606aa03cc0f701e901ce19a824280af17647f4400f87c23bfa006c00d246a01e400680b10a42015c0cf800f001a01cc1ba867912cd01ce007800d0bb6015c0cf8ded016216441a8851b0f6220140c28a6914be29ac2568a5280af00340588521001e29a402b800f0f62296c43e80bb144d015e007800d07fa015c1c38073174a014c4d485f323762a72039c38706ea02c42c88073033e3f3c82886790272259a039c0b10a42287a02bc057001e0034058852114d1015e00680b1001e015c0394079801a003c5d240738a421ec44d54057903a003c0068b7301621424070851b0a4217c429485db09b2139402b841b14ea163c48185972226043c386810d1b01015e2c8890500f20faa007c00d0162176c2c883510a36015c039800e813734641b28678801f176c006859106a202c428d805702961bdc08b800f06ea2d5c469400f801e1ec402b8db5078201c40b7800f1181015e1fe83d3001e00342c8835101621424369800d01621bd437b86f1001e20741cf83fd04fe0e5c7228e431c8e307430d88b31e9208d41628e2a801f003c02b800d0162176c2c883510a361c6c039cd19030a17241a6400f80ae0034039805f016213942c883510a361ec40078bb680e7015c00680b109ca16441a8851b0a121ec4039800f90fa045c2ed8c79159247e463b8297070e163c0074073822e02ec6508af901122b8a02bc00d00be02c42ed859100ae0d4428d86f700e6207404e8d19030a026c396878906ea458c2f9409d80e6207400680b100ae146c02f89a9175a12b45cd4073801a017c04e80730bb616441a880b10a12038437881170782444c1f9910d01ce217c82e88db155e3e941d081d4813b003405886f50a12146c2c8835100be045c20585db0b220ff4889810d18e21d241eb4057801a017c02b881d0f622eda02bc475001a017c08b85db0b220ff41a887b11942251c0648057174e0d6c5524057a2260e5c0868c711b65003e2cb886d0fe606aa006c00f00ae003428b8a68801f003406e81850f12108c02b800f019603a404e83850e7a32045f7826d1ef62afc45681930a9e156c435811f024611b42338c9681d3037402b86a4813b032c04e800e81bb003c065888300ae3112065c0571346003202bc00f001a087c0dd887d1752003c00680570376087c039409b8bb6346438687f511ce218447188970376165c3a884070b1619fc1838b8d175a2e0c1c7809a80af003410f85170f6226ac00781bb001a087c4d4800f0376003410f8057249205840e081c31e56365c06e860d1d9d015e2c8800d1df2087c00781bb0eb61cf422183d90bb60ff4386922b20fa1fd446e88e511c612f44008897203a1d44367867f087a197c894911b0e0a23d40ec90e7171a1b245d7400f8f6232d4006821f0a2e1ec44d587b1001a087c02b800f0bb634643868bb701d2320a02ec6c90879003e3d8805d001a087c02b87b10f8217640078ba71f022efa02bc7b108361ec402b805d86f6311a02bc00d0a2e1ec410f89ab0bb23be402b805d19420a5c06488cd188e2edc38c81db211e1d448738ca90cfe12c4356924080bb145c10f89ab0bb2164429485150306311c5db89dd183e1c640ed86c90c72326402e88cb119a0b74206876d03f63d1c088812902361064654405d98161d4433f843d24821b3c65480f31096422202bc7b1001a087c28b89ab0bb23be42ed85910be214a41fe8c4709be1c6442d885d05ba) (ReplayFast.packedGroup 6 0x27f45278161017e04b460e89d7194e2fbc64f84f1049a0e3c2368c97088e08dc0c6809306e607d429984510c0611920fac0e10a6a108c1fc86e50d920b9c1ab82c90eb21ea4446866b1b29024e26980e107f2067c37286c90ee20b9c397868f05620adc13882eb012504b6451889d05ba173485b80bf0df605840f0840d1136211c0e78761186a30545f487870e1a09341c785fa81e3228c45287e7113e15ec44e840d1e220b7444d81b70b9a161c0cf8201001a0ff463d89af1366320427889fd17c604b40c68717133a429c17d816102e616b42d4846d03f631dc8ae811b01e2117c42a83e8825b067c0c2826908da01dc63b812d088e032411b8c7882e30fe447b88a3113a10340b88a5314b62484534417187e2228c44e8f11001a0ff40fa8f91031a16540b841f58b0e311461b81cf0c6230f20b8c8a3113e225c44e82dd0b9a161c1bd86e50f521ce43a984fb0e1a32040f086fb149e05843e88c9e802701bc60f812f11462274788817100263e441e68c468027004c6644171825e228c4528861113a0b742e685951112178c62381710a760f642e78a6b1906078437d90b70d8e293c0b080bf024a32842a084f50066108c6548451193107962d187cf0f8d04be0068b3480df04bc3d58505238a01bc1e08c1d11f6291a037c50503ca01bc52341e5a38a0b3c037c3fd238a1d0c0f780f9065e1f2c1f987751fbe40d408688710a0a067c070806e825f194c097418190e2038481a85950bc6258c3e3412f983e0f04282818113ba04bc5354181996a311c2de8cae825f40d4076887101c2228c44e840d113606dc0cf85f70a5216544b1812f243215e46548cb5188e11142788fab09a104be3e885451942108c4bc408b81ca07940f880e511ee003453387ab001a306c00680e5040e134c11a820303c2329465885eb0bb2022c064848921ce210444887ff0e1a32ac43b8b910a39022e045800d040606041268cb10ec217642698ca50bd607840cf83fd03ea327446e88e5108e200443987e510f207ec7e3816108da32542c584ef088e08dc0c68717112214d42438423017e0fe40cf86e50d920b9c26482b90b6a16dc1d287a90d0e0ffc09742378b2a09a42f0807720d61502045c00d0406060465885d909a632942f589d103c20fe447b83fd080e1b9411b849b019213ac244808b1122063211bc24d071e003465887610bb207840fa8c9d11ba239447186c9108e06dc4008873112e11fc0fd8fc7192a02fc08d8125025205842c5844706ae414c2338373090e108c38684c90ea616d42ac4181a4ca3e3c5f6408b871e03840cf8595030a09a40c0846d0116148c46391371b9908d6072820710b60b74206820303c2439c0fac00d196232742ec80ab0c9207d465542278d921132103c7ab0e35080e0068c7e83eb1c340dd406f80de003a0f2c00d146e07c41f981ef0eea3f7c0069035021a21c40708505033e0ff437287ab03ca2aa407c874323621f2c1eb806f80321b9455487430ace1eac3748775058a47f47ce81f30e6607d403780e305ce0a7c14e81d283eb1a3c12886f90cd6161491f41f380321d0c3bf8cf10b66038c35582e704a245120f8c00d196507961f9800f183507566be866081cf039c2f08afa839f228c44e82dd0b9a1bec0b0840d001a0ff40558c35039e0632049c093118d073e3868ee08377178468c41b99146229443087f709be2f6a0b8c4df188d039655781b902e203942e68f7f159106e60b880e5001a2b7c92d91a507ba3c9c56188ed070a0b74424840d155a093439a83cd15fd05c60728799001a0ff4087c3c50f7d03960728171021e080400683fd0456014c2a1417181ca0f1400683fd040208ac02f8ad481cb03943d58ad682df154c39f88ff120e1f4a072c0e515ae1c6c0b7810f153a228c44e82dd1136211c19a8ad515921d2c0f08761186a36947e390bf05720e9c387827c82df1c6c0878a9d07f2161c00683fd045e1b9442f87af15aa287c5648631186a36940098acf0e1a05960c3814b8bc21692087c00d15a5039600683fd153a16bc56b40718f7e003e37486e5048d00363db814b00e20f7c02b800d07fa003c840810e801f052c03880570e7a00346568a690ba60394640800f0cf622b416e811b216d03960a5807100ae36d407283c11889043e0288a4d15a901c60b280711769017602e835080e301c4082810f043e067c2cc8165001a32b40b78375158207445348c9f1e2a05842138c9682df052c0b28071103a33d2082c21f1a0901c60b2927f02ca052c082879902de01c2082c17102ca04120d5c30717dd05c60b280e5188905960b2814b02e21e6400681ab13522ec47fb8b8d07821f020d5cab1176105c62cc814b001a067c10f881d0bb205c41ba81d102c205ec63e91a507ba073a0bdc5810e2e14e20b8cab11e4e31f20b2c14b001a01445588ff707ba316c53b928482970ff40a581f1029605c40dc810f1769052e0b881650ba6052c0ed81d4829705c45da81b9035606ec0b8817b04460fe4083814b235506ee1fe81e5037607c684081b883cb06ec0ed817102ca174c0eacad502da1b742c0816d145906ee0b881b91d4a2ed20dcc17102f629a20d5ccb502e305ec0d5817107fa42043d88a6a82e305943d8817083571ec40bd81ab14d6043c5db41ab82e205920bdc7b1196a1ec40b2817b0356)) (q (ReplayFast.packedGroup 6 0x1c445180fb01e20f7c60f88a510c2227c44b8587002603940068407022247142b385730e721d5433f818117b21a1460940fb826e01c607883d9001a01c2078c00f0786003c07d80f1066a022c45188a510c2227416e889b1e42173400980e5001a100c0b381db0a4a42640fd81610236026410491c5183a12540d7416781e204de0098b8c81f703c404588a3114a218420080f9870a2f62078c3c1001d03ae0ed88a311363c841ef8205033606648e9889d05ba173484c81fb0f2a05cc08d80a5814a092203cc08b124a0392007c08b001e01e407580f1186e3eec3d58c4681e3022c009853b0f561f02075c08b1146226c007889d081a0b74423801301d630dc3e68151188903ae007808b114601e444f88970b0e004c29d83d90f8212dc1f8927309f501e6007808b114622944308013135210043e087cd0f5601e2054c641060501e604588a3113a10340098ba912422ed2007c00f04ee022c45188a510c2227c2bd889d05ba226c79085cd0b0e039409b81db213207ec0b080bf007602a41ef88250f42474c29d8795080208143b180ed023602944c9899706ea064c2ad81990336294c254831d012a30ec3eb87e1028e020c07d84e508d611443238078815302a4045813721320584451800f113e225c2c380e50f5627844ee8c4706f614ec46483d9157a165426687290e1a1c94605892b1ff603b4182827306f102a604588a3113a0b742e6813703b607ec05f909902c2226c790800f113e225c2c3801301ca00341fe80eb188e31144ca91c507ea017c2b38739045a025405483750ea61c3436085a301f246c40788c0481d7003c045813721320584451889d05ba173413b889f112e161c07283fd06f614ec1ec80eb238a1b942b3873910be1d4c27d870d0d82168c07c91b101e23072075c08b1146229443084df06f6227444f8897081a161c009800d07fa276c4ef8cb500be3dcc27d8719045a1d7c3ae873f0f061d4408b864301d504de0458587002626a40b38b9b132204da0b3c16700261eac5db41678116228c4528861002626a420083d9001e227c44b889d05ba17342c380e507fa2edc1f891c50ace1ce43a187530e1a2e8c2d180f91fbe0cbc3e583d701e31b9401780270e8615dc2b386e907e20b148fe8f9d1df6073c0f9400f801e022c2c3801301e20f7c5c18b9b10c604de5c683c51769003e00787ab0ca5021639c84fa801f022c1fe800f001a004c451889b1e4206e4088805301e20f6444e82dd0b9a076c0fd80bf213205841ca858701ca1efc8e286e90dca159c0548137010a14da088c3fd045a026402f81aa81e3228c45288610a7610041c28bda8153074c0c985771ff6421c07683d924ee051a04cc3fd045a2e92007c3fd001e00141fe83d6801f004c4d4808b11462294430840107b2003c5db407187fa0f14038408b811603c404c8057001a02a41e68c1a813300344fb80e50116026407840a9801a32c204cc09907be076c39e800d088610048ec84cf0cca167c3b2876310b2216c2a781990336058438687a123a60b7422d866d03f6191401d80a5099a02a446489a7134a3e22054ca0714123e2204cc3df00ae076c0068a11142631bc464875717261994684854f02c21c342ca87110fa23402045c1110132022c00680f103e232c4006801302e2076c2f7833501ca17644e789d303ae31fc1ed876103ea1004932809503ca32ac2c0871701563f1444886d110822374472816702e602a4790884710f2152c1f183a50a6a066c30e849f03ee03ea0f2c3db01ca14c4134819307c60b5c40341d7801a47142bb81e50dd20fd437281d683eb216442d884705ba10340a841e5812a082413481610641054605582d48133022c00980e5001a07c40788171013200348bb815081331b9400683fd13ee0fd437491c50ace15dc2b9873919621764621871903ae026464a858b09f6441c46686ad0afe306c0b091fd039e3bea0ebc2471835073e04a8ee503a60a8c2a64181812e3f220b8c3fd045a017c53d41519886309c658408b81160446006810f8f5632ca078c00d00262eca045c00d00260ff408b822d00df219c5d9401381ca004c07885cd1efe022c088810f02a2296c4da89b100dd054608781711112044404585cd1efe2f8c63e8151070a41da0b8c111011617347bf8c810c5a0542087c171021d0446088808b0b9a3dfc0c083cd181d060608881719146022c44f8897113a0b742e68f7f0b0e1cf40cf800d07fa30dc4da89b106f614ec813908d07b2063438685950bc60792088c8a30116227420685cd1efe00341fe8c810eb61f0c68890a70e1a0f640c685950caa262c63c408b821e0f0c08788a3113e225c2c383f303de1dbc7ef83c50e7a30141bd9027211a022c60c410f801a2de2078c013001a03c44978111021e0dd49328c1b18fe09348d288ed03ae0f34658410f81e200340874111801a27dc087cf2718fd03c63cc800d07fa043c60d4093801a306a045c70d030101be4ad81eb020e086c0cf8617022215c42b2856c8027039404580130f56004c1fc84d311ee01bc451889d05ba226c0db85cd033e00341fe809314b629a453181e11b4a073c3b08c35031a29843868595126e168c2a8821901da3f6a049c06f002605c41fc84d31146227c2bd889d1e220b7444d88470b9a161c0cf800d07fa03c40f086fb216e) (ReplayFast.packedGroup 6 0x30d4028870d013101c60028387035200341fe88510326020403790af014a01442f18070810300141fe81a9001a1152037c00f0125015e02b807900de003c6024079801e2e3202bc3fd001e0f3c02b800f001a2e5c00281a9001a0ff42d74057801a310c002816b025e0e1c0d4800d07fa433c5cc80510bc62ecc0d488510ad2064c0d190fd2241003e03c87ab000a06a402b800f00f23d2c1cf83cd12a101e602b800f00f200142e688a3113a0b7437d816902c606a44378051070e2294430840703c207ec44f8839112e10342c78d7107b2226c2f49227073e00341fe812f010202641158bb512b225743b08c350f0e03e438a86ad23a203ec33f80bf00ee049414c8a3d0ce2050c126926d01e10206372885f0b1e0e1c386872d01d61d443a98c0b13b219fc39c80110f5201dc14c881517de09cc0784079800a1734451889d05ba1bec0b081a910de01442c783871ae2208c7a5839f129e3114045870d1869003e02b80051e960034087800e8083068c0f585ba801f00140d48057001a32c48be80510bb2003c072838707fa1b94020883b0e1a01e40b086fb219a1ff2020c05701ca1b9400281a9001a32c48be805106b6310c00783f90ec217644e889d503c20e1c1fe867f0082064c2ab85550b7617042e181eb0f5215cc3a287431f3a1be4040870d00f21c4c0b081870ff230ac3d7905d111e01dc117814109c6429465284891939020600283871eaa3d5c60540418cfe015c07286e5000a06a40068cb122fa01441ad8c43001e0fe44e889d50b1e0e1c040870d0e5a3d5447288e311ce010444b886100221d4c203807705321ce45f687a90a1603c207dc1b50aaa065c47f87730fa503e6387840d02de1e1a078c24d056503960028f4b03e1029600281a90e1a1cac2ef805080af02943d58056814b015c002858f070e06a400683fd014a228c44f889701ca32044d8906d18b63fc461b805107b203ac04c822b00be2ea204cc005070e3fc41ec88a3113a0b742e681a9001a0ff404c8713207d03ae38687270e5a1d4c18d86410e724772072c8a3113e225c44e82dd11363c8400291c50e7247441e083fd001a471400281a90b5e08ac1fa82c50f320e1c1cb8e2b0f4a0c0c72380ed0d32400c0ef8bb5116a2e6a052c3fd18fe16bc0074099800a06a400683fd0b6a170c03885ba811700140d4800d07fa1f343728078810300140d48c5b00a20fe400683fd0dca01e40b0818702fe1e5c82e81d9060608641638fec80f30fe403c85bb0ad215dc21c87c680f316dc2e1920b0f8d015e002812f00ae0f1464184fd175201bc1e68c3680e300141c38569032603fc3e3406f9146227416e85cd000a0e1c0d4800d07fa42e429d816b03260cc202bc00d078a31fa009c0770122021c0da80fd03263cca007c3fd045601ba002c0050f56003c04588a3113a0b74038840d1136211c00983db02a23072009c137001f003c1e6805701ca003c03c838f049a1b5c04a810310ae022c451889d05ba173403886fb02c2082485b80bf000a103444d8847014a004c1ed815113b2473a009c013000a015c0078079049a039404588a3113a0b742e680710df6058410490b7017e0e3c36b80950206029442b895f239d01e600287ab011601c4451889d081a0b7444d88470b0e01e41a783db02a22b0203cc08b00e2015c00288a3113a10342e6858700262e0c2f98bb51ae21d841ec87870dca1ab404c867f0d0a1be428f8bac80e301e40728057001e0204045807100260014451838f049a1b5c5d4909902c2082444e82dd0b9a076c0fd80bf136a02540818857239e029637287a90de60ba2040c07900e22f8c1c28057000a01c404588a3114a218407287f708020f6437287ab1902026433f8685053231dc04082270a3e025c63d8c7909d2000204cc00500e2003c04588a3113e225c2c380e5001a0ff43aa87510e721c3438b87a9031a16d468c4057800a022c009800d00ae029414987ab0131029607280a504ee022c02b81e100e2003c0098a3d149e2e3409683cd1769029604580570b0e0294149834f070a290a052c08b00262e0c4fe8a3c80af004c00683fd045a015c02f800500e21eac6404057802601c45d440058116015c0528fbb000a307a052c00500f301c46074005811600142e68f7f001e0f340784005800a003c126808b1146226c02b8071113a103416e884719060f6c39a83cd1969015e038808b0b9a004c02b8f7f1751015e0098bb6800b022c03c8071000a0e14072800f00ae22242e680a51efe25cc4ba80eb17e5029603c808b03b6228c44d8f2100e200141c2846f040a066c0cc8525114a218444e82dd0b9a2fdc4be897f052642dc37d840300760292002c05707fa0014009808b1146226c452886100e201e42c3834f00ae1b1c3e08be3190610143d0840f14b61b3c33f868512c21be202bc0710116173403c80f9070a03ec7bf805717e903ee03c807101f20e14237808b1146226c44e840d05ba211c5fb8151180503e604580790b0e0d3c078c0710116004c3e08c831a22320203cc0710116173400980f1070a01e2078cb8b1efe2e1203cc01300e2022c45188a510c21f042004071801a0394009800f00e20e3c04583fd02ce42640b080f1238a03e403c40f1801e03c41e08c2f02cd03e6104822c80e301c407880fb07be307c3d580f90116)))) (q (q (q (ReplayFast.packedGroup 6 0x2c62007c0590f621ef43db85f900ba03ec0078ced16ca2f2c66e800d0bb2076c8408a71211e439c67187fd0ff60e6447380b119d2061417b8c11078248ca058c71724d249ac211850319ad003e07d8c8f01622eac2ed8599017a34640c2870d06ca074c0c9800e817b17e405e40fb99222eac64785f901d62cec1d684771fd623cc17290eb159503ae39e800d165a2a2c0e78b5a80bb01643d887bd19221edc3de87b100b201742cc85dd0e7a02c4647875b01d634640c281550e1a0d941b681d30326003c5848bc10bb2162c260867f0d0a0adc5c3400f9fba0eb423b800f169503ae2fc87bd0f62016405e40b18bf2323c05e8bab075a02c205ec00d167502c6645875b02fe237455f8c7480bb32445d58acb01f6060428a8c8f016208a402e875b0e7a163c0ca80eb021a309408580bd01c22cec2ec89b917ca04b4924870d06ca0db46bc84c0825b0dac1b1908b1ee904360aa8c8481d7478c0758b4a80bb1cf42c785f9001a0f5c5968b0901be0e0438c8f6309fe06540a38161119603b44f7805c81f7323c0f2816d167501663db87bd037201640cb81f5027a01fe40e83d280b306e400287b10f7a1edc0cb805912a6255454c807f1942175407d851b0a421bc437a86f716de28e403e8d691ad6359c35886af0d021b5445f8f310e1e1cec3ae88df19ed03ee0cb800515320e1c02f8b1501622df438b80fb1f8628e207dc1eb0e660d947168d610256390203fc00500be2c5428a83510a1e02c42b48b7d0e2e3f0c0028a99070e28e4410812d03d60f4c1b28d6080b31edc3de87b10372065c002875b03e207d4101851b0a42142437a86090c0a03840fb807f1ed60f6488681d7222624ec82e80591e3248fc590407f8a520384002891715222a0c03f882122260b142ba8577021a1e8c07d407f800a2a3c2ea8a8d14361cf41e98a8901f20f748d2836911de1c342bd9249231a01fc1b1818701322a02101c0b103ef06bc3268005168507d602f81f3800a2c120f8c19700be145405881f106a215a441081d7000a2a4c41a8a8883e3001453f864d161d07ae7278e35025635b20e7c71909fe175486a41b98f621edc0dc821f039e069c0cb81bd07821d6c39e80050f822c1459c8ff708863f745a1861f032609a20f2c5810e2e174429c41df800a28ba0e7c197000a2c1459b8c27165106e63d887bd037a06bc0e781b90782069c0ebc0050eb6040c7b541b9839e06bc3d881b9037a05140d3c0051691051630587b70f7a0f4c3d8875b1ed60f641c3864d0e7a07bc2c78223000a17c45178b4316521f74162852922561c6427f83b91ade069c46687770d9e0c1c206830323fa2c5c3c1820b028a1ab491c41cf8f6e065a0dec005164106e63d887b7000a06bc0cd8b49036b00143ad81831ed5066e1c380051702066c58941af800a2a1a0d5c12302523512093c1271b4d066e0ca921c83331d6c476840d02fe322a09ec599027a0d8c8284197800a2d1a0c1c3df1609060602880dc82ff174485341738d0a05cc1c48ae482f71c5c2c1417399a2335c66a85d10e2e16047c241718b0203c20a8c15109e613a4667416f82b60caa0b5c1a30a2505a620f842109b9059e00c832a82a3334c2738cde826f1adc30986ba825f067c10c412d953201f45b74111839206f42bc40fb8bee23c206ac77d0d650346068800301a9034e05380fb01a5043e2398f50808f011c9074103967646a459c40ff961a2c2c2128b0e81f71f6c8b440f986da0dac40440f18e7a1d6c37f40eb800a2eac8f18c7481332624347904a810346e45c640578b32015a037c00519da29c465e818319b9015e0cf8c22805337b404c400d80de015c0068c0518363df46da400d810200a4006408181e201bc02b800d010203ac1e583bd23c6332a078c06f1efa015a075cf7d077a1eec8f18c808103311c0378057001a32cc7be87bb196901763ad924905ee1c348fa88e2801b01bc02b800d00ba001464791e3078a31d202ec0051efa30e202bc05d1836020402e806f01d60f2c7b08cb31886015c65840eb877a0206040805d8f6e0172072c0051909017603787bd00ba02ea052c685107501760028c1100ba0032045cabf19e5017602e807908ee015a02ec005011632440ed800506fe00445f285992102323c52e85d900ae1c641ec87f5058a237447284bd1002407487381fb0d9e321c05f805d23fa1b2415082e6811700340ed85ef000a004484080790bb21d6c38c89910fea153c2a4858b14ba23746428f21111e4224346406f80de1ee4045806e81271554896406f81261ef4621806f01261ef40528cb08177001461c4093812601ba052c71902d615fc46687f315ed024e0028c39000a003480f8c8e80df01bc3dc809281330fbc34a409380de022e3db808080df01bc60d806f000a42ca037c06f01022ecc569903d0b6e07ac4e880bb003e32cc6588c430bb205d40bd4081800a3232037c7bd00de0f4a03cc005191d01be03787bd103a01c60028baa80df0ef400840658b2a37cc03240578e32003a008c0051595003e2ec8d9c801b3244002c00d000a06a41fe8057040208ac0ca81db001e0e1c03785cd1146227444f88a500a60b7441c886103f600442038125148d015e03c805701021eac038800f000a022c7a58c1e8117003c607408180e204bc0378005001e06a460e8c0f18b6) (ReplayFast.packedGroup 6 0x19fc3aa8465219a154c39f8043095610ac47f8864813f027c3d98c8f0f6630441e08c750b0e38fc44e840d10ea226c0db884707f202a42e784d3033e172c3d98c110ec21924853806b0e1a1c3c38a86ad01f6251406e8a3112822d742ca81851a32147427887d10b6a16dc2118b5b207e086492a86af094203b489c80c70186134407b8449089604b60f48f8881f7172c20686490e1a1d8416e83f90b9e07847e390bf085e058405f85950a3a1db42d1903f01ef03dc11c823d05cd03de26980e1033e0fe41ab91cb20be096421d82e7059207fa062c3f9018902a63d98c110b96161c1fc82010f320cd471f80f711362274083884705ba103407d87610c9201ac38686ad16762b2c0f08fc7217e058c05f8357102602a417382b9074e0e9437e837107cd016e02d812c81530bf412d82d3015104b612682b305ce09c417682c7077e00c202dc01d04b2016c173837308760b241cd863f04e60aca07dc3c118e903de1e0800b045e31d440d889d081a1d840bf81811676172c40d889d081a192438682dd0b0e07840fc816114ba26e431887af0296321a062c215042e170c2bb903e80bf0fe42c987c70b6a16dc3728f5c80bb085410b85690b45015e02e81f300ad017602f80570136172c002881b11362274423840d16420f0459c805d0ec2079c1ed88d90c9206141d183750c3e1c34838405f8f66015c04d81f30c42017a04dc00500dd015e04d81a9013e172c2f487b3182204b408b83c1066a206c44d889d05ba03dc5848bb9186a369485f8fc70ec21c5407d803b00d62f0c35780c50942015c29381770fd21fb47a4881710660b04125830f1a6a0b4c69340f7813e026c09687b318220f0463a881b113a103416e889b0352172c2f4833500161d84324806b02fe1c3459d89bb136e063485f8fc7030a165468c803b0fa216cc64380c50942015c80285550a4e3224789817701ee3c6a04dc7b3025a002c04d8baa825b1ecc60883c1013e04b463a881b113a10342c385cb0ec219240bf870d027b2cec52e8c8b0c6206142ca87d1190d04b63d98c11013e0f0463a881b113a10342e587610c9205fc0c08bab1036227c41c857b113a0b7444d8f210b0e2cec52e8acb114242fc3188d832006058408c811d190e322412e85e1202a3212086c7b3191d03fe0f7813f01c21dd40f783f71fbe067c19291c51022417207dc70d0376068204ec0050139027e3d9809d8016323204dc2011179022e38687170115025e0b08185075e007a045c1bb003d01ee386871702ca007a038c593086901be0058b4480d71b7c40d4069903630d427c807d113e15ec41c809c80cf002c60d405d967201660558b4280af1d840f0888e80a31f048bd400b80a21ec40d380510f7a002c39e805900ba015c03480052102025404b88690a2e019a034c75b000a01a40da8a7e80d30f7c7b581ae80af0164752805680bb016402b87b10f6e014400287bd1d4a2c4c840819b152d01663db8051032e1d6c39e805100b201a402e844280b31ef4028806b00b21edc002800b07b224fc49d8a870c9a2d0c2c885db11b601fc034814507ad01661ce875b000a29fc02c8f6a80d71edc0288005168e015c0288069103a01743ad873d00b2110a034c05700de014202bc0510f6e015c0cb4067960603fc08283850a01015e02b87b100a200143de8a8703ae2d2202bc05700a200143d887bd02061edc1e9809b000a2d247fb8b4280af1edc3de83d300a2001400580570abe2c1202bc0050f62040c2cc87b1000a2c145a4893b1672017c8dc8ff70c1a181c0e088ed16863f7403d840d1a3222ac2a78ef30f061c9c495900680a31ef407d87bd16761ef42fc87b1001a0eb43d887bd19221ef403887b100ae022c7fe80510bf21ec400687bd246632440aa800b0bb6164446d809f00ce01ac6bd873900d240cc3de8c7519e612f43cd8feb0d9e0f64182408ba46606040bf88e510f23ce456540578bf21ec400687bd01360eb49198c8b02fe23944718879112e26740b0805706ea47345f540718f7a2cec2fc80710f620032038c7b10f7a01c43de83ad22f632447f58c750116066204dc19f043e176c04d410b800a2ce2082cbc5000a2c3a07cca3f000a28a2078c00514b903ae0298aa0817b1d9c17c40b19ac2158c6d9409995c20f845514089881a05fa03fd10d03d901ee38687171a322d0a037c3c1037901760028afc80b300140c1400f87ea1ae2005c0590f621ef43db85f9001e02c40058b65001a03c4576805d03023ff41d68cdd14e2032457685db0bf2003407c859119da32f4919806f011221ec3868ce30fe649248c6816106c6061c03d8bff227a026202ec7b70f621ef40bd8cec8017003c3de87b7001603c403f400b817a02c402c87b10f7a17e407583ad0f6e1ef43d88059016202f402e800b001e01467fe8c8718ea33cc52e84bd01123fac64483d90651002e3ad8051001607940bf851b02da23945738ae510f219ba07dc7b7191d03c610f813c817b01643db87bd191d02c602c87b10f7a324400787b70f621ef4082851500b217e4647800b00ba00340aa8acb0a2a3ff452e8c8500fa30a400084ef1911017602c87bd1675002e3ad873d0302160438b85d103ca05fc07888e511c619fc43c88970a6a2fac2118375090a05cc02e816d15ca002c555405d8cfe108c2428b590016)) (q (ReplayFast.packedGroup 6 0x2ec64140298f7207840088013043a067c2e688a3113a0b740fc8161013a40f42db802900be007c3bf8ded0c760102014c09d1146227c44b85870026004403283751e021d4c81e85b7043a067c4ca80290d8101963dc80130022468c10e819f0b9a019481e81d91146227416e840d03f205840e88595003e05d46278c510eb605fa032c011002608740cf85cd03c20304008903d0b6e38041f781e1043a067c2e6876711461cf444d889d097a0b743cd81f90d9e217c032801f02ea369462240c19146227416e81f902c207442ca801f02ea369463940bb99023ddc61b407f988e438465a404187de01fa008c0bb0182004c00880cb0bf2001402040c1800a004456540bb81ee00463d987b9002202ec1de8c1c817702ec836801100260ef460240118176004c44280bb01ea004405d8589002603fc0868013186e058c3ad88b1113a103416e889b097a211c2c485cd03c218c485f8f5501822a14325901d0d2e1ad44598f491e5245d4286401181f600440098a52821b016c61b41058d363cb416140ffa0da22c444e840d05ba16242e68c51213e18c402d90bf1eaa007c6328161181a02fc38685e102be151c36484f518c2108c2e38c6881f702ec008882314b502ee05d83bd155d0226044889c81772b243dc80fb21c22b5202fc1751005012e002906d191d010641190b90326214463a40118082004c2fc80050022012c4118c7501961dea008c0410021012e00980bb0083004c02082210f72408c02f40418026088402480e101f60fbc0838f950082012c00f851f0a3205d45669061159d012607f81a3009103fe084893481f7004c55b40f7802602ea07ac82320da320202fd0f703b222c444e82dd0b9a017c7b688b51901017e4cc8c37188a010402f801e81b31ecc65a404184420fbc879804121ed024e2108092811f14ac04740cba50a2792063c013001903163bc86d88187004c20440b5803e0412023c131008d02ae0098f648153004c1e7409f80260f4a04ec63d01e9026e7198908813304540c440978c4a0df2043c0871e65024e0658730811f032c362408d8a5e1b82045c0f501b100fe255803e8103099c143404b82d2012c07e40138102004c1e681bc8103004c1e4889280fb139427689ed027101ae2e783d913d232dc66b91cd02721d9c035407187be01c203dcfbb1901004e03d800500262d1a03dc013191e004c193406795c2026425f8a968027004c03e83c70026019a02bc0571919013658a80051795004e02683c1037a004a026c04d0216004e009800b00f60eec3df407b809a31d402683c7181d017652e8a4f190d0136009800b0f7e104c1e38013009a017460f838d078e1d841cf85cb00f6161c04b81cd010223b4479840d0e461f0c0bf85fd0e1a022c00f8a4b0cf214748da808d08f2067479f8bd904be0ccc317827504f501ee1c683c70ec20e7c2e5808f0e7a161c04b82251aa62f6403d8685098205c4386808b003e097c33c851d033a10fa03dcb251f722e3a02ec04d078e368c1c68059003e067c3b0809702fe0744472859b0e46424452384f9182501361e38013009a307c2e5880d171901361e3801300ba2c9c55a81e10b12017c458804d00b6007c44f81610af620e40498a51149e30c40aa85e10f0230b202ec3c70ec2172c0498d1122820c6c1ec889d0e1a1c5c5908aaf130a261c88682dd003e3c0c02e905d00f63e92049c3c707de08847ca810705a203d444a804b0122094c37b890e80bf15f402f407d813a01ba03bcbc7000a2c42038c8590c6a3c8425e85a10b3e4652035c4e50cc5017e0b6805b816a38fa02cc19f0cf1015e0028b44809b2b6c60e4043847e08f407489e2808316dc2b4876a8027004c02b81970026015c08640138026026c04f4013813e065c04f800510362294430801300822ce41fc85cf013e00143d9800b082a0f0407f8a2b08f6187c20340418026206c44e840d10ea226c0db88470b96027c00287610c9202ac035870d0e1e1c545a186ad0f660fe41cf83d50ec2173c269819f0b9616540c28d190a3a1f442da85b7084640fc10c893d168228bc49c8b3f01da44e4278924b0d5e3c1407b84490896030c063812c8027206c44e840d013e00143d9800b00260134021881b113a10340098041009b027c00280588027027c00287b30016004c02080438b5e2c8a020c09f000a0f0459c401390362294430889f113a10342e5809f000a0fe43d9800b073e1924386804d00822a1c49d83870026101c0ec80430b7615a42bb87c70b6a40fa026c7b307a9004e2e5809f1036227420686490e1e1c343b0806b114a218444f857b113606dc00283f90f66002c0208a87127224f41c384070086004c08b822f054e03143d78b4101da01c42788b3d057a01f443f81dd08a63482009c09f000a172c40d889f114a21843d9800b07f201045438387080e010c5178013009a2d02021ca8702c20f941b190cd072619fc03b8299056e2c5a009c81b114a218404f80050f66002c5178107150e0e1c203893d127224fc1fc80410b96227420686490e2a1c3c386876100d614c444f8839112e21d444d85870bd20cd402f8b3d1f5a13b42238b170026016c0548b3f1662010c04940a981be4292021c7610b9600145988f05061a149c02188310fd605e202dc6ad0ec214c42bd8897108e02fc1ab881300b6) (ReplayFast.packedGroup 6 0xf1403440258d46025a00ec01d0037006c034401d803a00bc0158025137a00148de407f9cbe39941a08de880fb0fec0288e2e80e301c41ef8eea80f71cf43b381e707c246e447688ef10923c4444b8721212e367a034cb21002601ec0068b2100fa0014034407d983601ee59080051822004c602807b183a3ddc3d98c1e80f700143dc8c1080d70f8405e901280d31ed46084067847a432a032c0650236048c6e640659bbe04a46d4402d805a379202fc33f1c4901767498ea704f20a0c1428e811b2e0aac768405b8bc2420a024ca8700222b4a00dc7b900261ecc02483bd00362d1a024c7bd002601243d983bd00350126009804880b31bd437684db1f3901265a287b316923ddc59440438b020912018c58b048900a60b382628037006c00640238022003200fc70702b1006e00d8011176a007c00d8030803f320400dc013003e006c00890e11735007e0088ba90037006c7dc80130f6601fa00dc01f0036165400980290022206c63c889b113a227c16e8897008622840b080230082296a011c7190bf2008c63b8845044a0a4200dc0130036076c02440298f6601640148c8080b300a402c8f77190501660148013186d00a63d9802900263eec03f4029803600445da802900b6007a014c0130052007c2f0801102be43845d08069153500a60148c8100b200a42c3880b1136004c0218f770f66320a02cc01b0053007c01485950b0e01747dd805901b101760088bb5003e00a402dc5950b0e0162014c01100b600a45de807b0f663332014c02900b6228c44d906d0036004c021c0430f663142014c01100b62a7c3d9802880b7016c018806480b70174458889d081a0b7444d88471e42208c0f0858709361d8461a8f0300b61c3c01d816300ca017c801406580ba208c008801317350176008805d00ce1ecc580405d8b0e126c00f85311016438461a805b113a1c3c16e805d217d017e81083a7063e20fc7a28cee80bb00ec3b0889d081a0b7444d884703c240840a983a680b32b6c259805a809330dc56482891161010e55f8c36805300a4571403380420282018cfbb01b100a67dd8ac8803f007c01886190f72007c01480330f66311a019cee3113a00cc6224031803e00a41718011173500a61dd80310036004c0144033881a173438b826a80631ee4009801f00be431418b8c44805b0d146f140299266007a00dcba90023004401688710052001402e87ab191e004401985f70b2a1734018805909e2180444d81b7005200b42fc811700ba124c076806b00360014021806500920104643406b80b200b4019805d0f56023c1f881ef0a5200a42fb80050b52121c24485c50bc231547b98cda80cb4574642405d8062045c01681ef002200cc2ca806b005217dc00289f500ba338c45185e30ede249c278889b113a121c0db887500ca335c0248cdd019206c4211854102c222ba018c0e1005a0044019806b0052001404489f5006101660028029191100ce01987ab00f900ce008805d09a600b4008805d005200140478ce7011617e40e5849301da1dd41fb8c8b114622943f3889f112e2274788889b036e161c02e8029002200141c58f910cd200cc0b08c5d084613c42ac8beb0e9e0dd433f829b17ba250c02c8c52811f00b401480050759022e014802d0022022c02e4059a0a616a402c408b800a02260e58a5c80fb00a4002806b192100ce002803280f305d4830406b80520014035891f005901ae3cc805c80cb230c81a405d8bf200a43df40598b9a02242ff4031806229c2024cf4100b900c60f7819f0436185c6be88cf090207540188095064a0e52020c5cd12f500ce62b85bd19c100b6002802918ea006e0f080290b9a001400d804900b200b448588a3149e227401989ea805b010402c8049003600a400885f7005a01762cd808f0a22178421687c50126130c38190b101cd010602080588093004c0148011009201642ca80650f56228c44e82dd03c2173400281f902c201748708c8e80cb004402c8595000a00a402485cd1146227416e8c11113e225c2c3801303c2067c8e680e51872438437d8a4f03f601e40b08c87017e178c36384cd0a8213d438684230ea632241ba846908a101760f0800518ba293c61a897118a90166009801b00520192024c029003603c2020c0290036004444485870a620014020870d027a01e2020c029186a01e2016c0050036078402e401b83c200a4008819f0b9a001410d8587003600b47e5804102c201244f6805913d6481444e82dd062207f202ccfcb030a27040f183948093147c09c402d8022161c10d8029000a0164024806b005a08ec11e89e913d627b4902889b036e07744d080ed017100b6008821b00b20124070801b0b2a161c0cf861703c200a42e688cf072a1c7c04a816102fa0754080802d0286139405f85fd20922272035c029000a26e404540598022067c10d801b1afa1654014818500b23ecc4024059843601641ba8185111246ec2ca80050bc243243e883550e1a27a44bb80a513e5006e008806b0a3e3f2c009801a80d70e7c014801100d60524054406b802223dc0098029000a322c008821b0092161c1cf80290b9a00142e7806b00fa473464383d923f6445462f401b803604e2045c08b002100ce16e828d006501960f080051872017c21740418212141a014c7b30f7200a400880132346))) (q (q (ReplayFast.packedGroup 6 0x4ce1bd837f17c9024e0498bfc824f316427c8852824728f402b8a5c8243077c00d8a5c81730aa41ca40a1817202846de411d800e399a064c0c916ce13e451a40c989ee13cc5194091885a1f14245853f0e4a123c05d40878122021c06440f5866a1b0203ac1a500e9031607a80c4813300bc04c41038f56040a08cc01b0e3d04165bb84ef16d501960328dc11bb2047475140ef8fc638c46ea811f1ac9034658480b503222e7a025c0d1000204840258d4e81ab00046a881231b0d034608c812680b3016405d868f0df102fe6e48d931d7e118475e409380222c62025c90d035500f66468011167500e60058162800f0dd401c80b901fe024c47e8c6d000639d40448e710c96006c005800706ee0a546b9804b061e045c01e404b8d3620b44178f49114e3c9435a84a51bad001e1ba80ff012623f473a80891ce2192c63680071ca60224738804b11661f547a488371e4a0c2c6eb83ff05ea39a2003c0891ce21a6c02588b31ede3d2416080070465012e0448e7100363bbc025877d022e027c186839f1e3e20b2025c0891ce21a6c00d800b0d6a126c7488dd7118a012a01cc089017e00e407840af8c96129c8b98063a16a22ca01ec1631c4500e600180891ce2006c73a800b06ea31b447e80391ce61d34737837b007a1f5441b830f022e0494025ce2302c635ca01ec6971cea192c63686b50d3e126c2538e6b06a6022a01cc37511fa000c01c828105da394a01cc2f31bae0bc41768e691ca60ffc031400386ea000c05c80890d060cdc1a28c6d1d3e00f4327801b0516459440c8f45007202bc12b804b000a132c6ee40af8016049471d81631b21012e327828b22ca20647a2803d0036002c12b800507fe034471d8eb5094e1a9c75c40398c9e0a2c8b288191e8a00f408b8257000a03442658e3b094e377409d8eb880070224341801b066e0d14005837518da0cd407f804f11fa024c14580030072027c1cf804b022e02bc6ee81331c7502be45d836080973a4476c80af02da37743b4819f118a08440e08d9080730d1419b80890d060dd447e80ff01260a2c00180390d36193c06a40398c9e22cc45b8f491e7a3c9401c8ddd226e3642001c0890d060dd407f80930d3623f4145864f0036126c001809f0efa012c077400386ea126c044868301fe024c34d88fd0516193c1cf86b5020a22dc0018f3d051d05b61168e3a82cb05941a283371a7d0596699833b1a5502e60508164810b350c19f8d2e809722cc45b8f491e7a3b6c00182c08083027400d80411eee3242020c04100362cec0428c8880831df400d85cb011202743718b3b0172012c4518f730e3242a40768acb113a227c2d68c8b086221342ca82dd081a321c64281fb0f0613cc02084ab15ea297433f8d988173006c04e80111756076c407877d0016012c645858711461c647898acb113a227c2bf81930aba165444b81610ea640ac1ba837f045a074c04a8be4810b006c042809d00222eac0ed880f0efa027c009804b1916228c7bb8f730e322b2c44d889d192210642bf91c509d205843a18cf1190d021604e801b0efa027c07680b91eee32441fa808482d3076c2e682e10139059e2ca908313121f1a0b2cdbb067636fa0b1c1c1045d057e0e281c302990486091811d1a9104660908118824f29e40958126829713cc2748bcc80ff01fc0a58dfb067e37fa0a5c33d126105260a5814880f301e404e415d9aea35641a48d9680bf392402f8e3682b30e5415182fe82ab004c1d9815d0655054e1d483fa827f04fc6f88e87068e39ea09fc13f1c3a0d14707413f86860d2476740df80a20fec76b8e1706923a0a044c0890016006c3df86ed01be03d4044802f003604fa0a5c14b1d0a0d04734414b86920cf475a41499c0637bc19f8e188287050c7438e6d068237c20a1c1431d720cf470e41458036027a0a1c33f0692381209fc09f017a2aa209ec09d0c3201b2085c00b179e015c66c40719aaa35ca02bc05700e20e7c1fe87ab013d0216372830280e3021402bc00507fa0274005805700e22d22042c10b0056042c00283fd013a002c02b8b470b0e206c44f91c5112e021204ec01b027a001404e413d802630e208cc90d14f204646e14131997600145a9412d8022015a034cb6116b22d742ce8b64803b007403440c5818a01a208dd23f00d1016602c8068822b434c034410da3fa01a2070c0e100d1035e06b806882030b7c03440ff85b201a207ec2d300d103ee164806881ef0b2c03440f58d7e01a2078c2e700d1037e361806881b7036c03440a381be01a2049c0931cb2397419d8e5a80d7079c0354067909e028a00ec01d00cd039e00e896481cb00744b14087803a021a04cc01d0131038600e8be081b3007434440d7803a035a064c01d01f9030600e8da0817b00746ca40bb803a18fa05cc2c500d102a6116802d805a02a41a18928815339241a48e2480f301e458b402d805a379a03cc00b000a02a45fe8bfb00f22fe2054c00b000a2ff4002806d0c322e1a052c0a51a5a350419f8d38814b029448a8d30814b0cdc1a28d3c814302846e8833f1b89028619b83451b8d02760098b288127024c74d83371d2d024e1a2833f1d29023e04780931d5e0d047694093811e0d1c19c8eba811f387c703833b1c21022e7368e87067639ea044c6c700d100be017801b137100be002893a8057) (ReplayFast.packedGroup 6 0x1eac045c01b0002004c017800b013e1efc37783f1011603dc1d580bd0f51022e00d809f00161efc00983f1011200040178083238901e604e800b00f102162cd85930315020e3d380bd077217042f24081813a002c117802c80b30fec021c01500a2047400383371d0900de04e800b045a349468b83451a35007600e83b1102500d6009832f0f96056c254805a8053004c01b88b9006a0aac00d800100161bdc3778163005200ac1d4906f0f7d00a60098037005200d201bc691006d00fe1bd8381151500f601f809c806f00d40aa803705520a8413b810101fa004c155801b013a002c3df878f0f261e2c01586f70dde0d74196832b0c66009c0219057030216540e685611e9e223424c84e100b20fec028822d007a00fe00280c7007e05d4031c06d197100f604e805d007a382c7618ebd0a66037202cc09d0026008c4ad820d0206017405f40438056018c02140378dde00da02ace890f5100de150803500361eac04f83a9021900d6009801b001600d402a8e7d006e027c3df86f70dde1a2c02c82312389016607e802f0112204c02c85e50b82003a021c0890026002c11580cb029a010c058805701f1009609d8025012e0c8c046818e804b38cc5f38025031500de0158013006a015473e82a104ee00041b3810101fa0aac00d800b006e1bbc3d580cb00c60fec028822b1c79018e00980230026032c08180631d42364c6e48e9921563b02031c00b06021a7408380b10241010e1158e2d1c8a36cc71580b1008501761bd8b3a80871a6c9094037802600d40b0801b0f5600dc00280c70046161c22e8baa806f006c59d801b0002004c07e8089006a015473e878f0f1600ac37787ab0d22040c345802f013a002c33f837b006e165404b80bb0e161ce4200885d112e1d542c38b44806f02741bd80570026015473e869102c20404005867f031e3d3c5828157111a256c87a8037024243643088b7a807f004c00280c7004606cc05b40358036004c05c8034807b015c005814d04362c4458a8b070c561aa201bcb4f1942326c1ee8767008500d601b809d011200d40a2878f011e03f448e869b02020204053877d00260aac00086f70dde00f4150867711721a4c1bd8459010a00fc0318eca807b02741bd80a7013a02240478013010a018c1c1805d1d2609bc76a4037803600dc005803c80db02740f0806d178a3b8c7848f6680db027430c84b8806f027407e8035028a1e3c48e8089011e0404040877d00260aac00d867f01061bdc377803702fa060c1bf8129094e0c4c1308136806f002c053809d0112023c3be808500c60e0c2318e151c923b5401b84a70456034c266804500da031a031c69b0c960d0435980631c2502160538eb31d5a02bc7584083806a01863d58144806b004c00d800b073e00ac01a8231096900ee0058b6100822d8a01ac101011203f400982ab013a0204047891d014e1a6c6ad8827105220ac7a48f430fb23d143ea803b00c2356470a8dfd006a04943ef80cf1c1a126c253810f1c1d018604e8089011e03f448e869b020202040538013055605f4030833b1aae0a5401a8125010901861c18035024a033c24d84a70956118c0878e1a8077027407e891d020202040538089011e004c15584170076022c0be83470672364475b8295024a06b445c808305420184747408b813a0404040803b0112023c07e891d0d36029c00982ab01160e0c7538ecb024a033c24d84a7021e118a045c03b014e004c155809d06823a747558d8d1172049413b8085819a0014184408182f60ad2019c165006501e6115800280bf135c22b400380be04740018e2880cf02740058b1500ee18dc05a405b813a002c115802c8003004c00084110d1e0e52022c191013900ce0428d3a802f0114765833f1d5500460028057167e027400984a3011604d40a08b0502d60262000c09d0cba19640098627030e1f2c47e865b0cae1894311802f0dee1bbc06c868f003604cc000802104ea3a3400b800b006602040b8815700b600444ab8078802f02740998e8d02ae006447e80130016005c04f87bf00b6255c0e5807901ea017202dc09d0266004c0058067010205c4008822b00bd00460088b16802f045404e80130f261eac3c5802b002a17dc4ad818b01361e340848565115100561fd80510b19000600d80010026189c3e5800b002a053c8a180ff0b2a420c7ec85b702ee027a00ac09d0266016c04e80130c4e1f2c47e8623005e1e4c00a90831246005c13a80c11d1a04e40408078802b004c0058067029a051c083822a8003027431180130c4e1f2c00d81330016005408d87bf0f26000484181848003027400986270f96028447e892322e2048409281290001046e3d5805b8236027a00ac013029e450c07f805b002a3a448c041878cb219743138623002602746368187065a0cbc1d880210dde1a3c1af4187813a004c2b581868127002c58e80930c2a2c6a0c3c32d18d90616117805e83070dd42318347067638120c0c16f03a505fe0d08bc317822f142d88bc6823b0d1419d811c82fb05f41a383391d3d05f66ff833b1bf505ee0bd8dc7067237420bdc3470682371205bc09d00162f1c58482e3016902b605b80ad01e104b6005812c82f306cc5d54177801e1efa0b9c255060105c65fe8005163905b6373811309c1058e2b3857308fa3f4209dc5b32139)) (q (ReplayFast.packedGroup 6 0x2240a28b3b0002027400587bf06f6471437286f90e7213947638b468007000c00d800f1675000e00d812d000a00ac00d809d0026000c3d5800d000e005400840038f560014015801b0f1e0274004816102ea1334001401595b23eec5504007813a004c0118823000d00465768cbd10462d92007c7ab034e00140158b3924b60272004c013001a008c0288178800f05a45dc40038026002c06e8cb919ca008c03640018036000c0048001000e030c1d48155028a1eac4ad8152800f000437786f700120c5400380030036004c33f800f028a1eac1ca839702aa0a8c4ad82ff05720dd40058011002a015c0268077160e161c474401596ca2d2c0358b08802303fc15c814506ea002c00280c7006200540b4801102be133200ac005009a2ee439e85870eaa1d9c0f088991195004611580ea801f00241d886ef0006006c009815880031bcc37780090052006c0008013005e002c00785f7002200541f880550f52288c0aa83b1082a1d0c3a280bd236204ec07880ad01ce453a00ac011001e00b400480030036002c3df87930f1600ac009816f0e8217dc1ca839702aa0cb4195868b025e084c383802100be06fa008c00f005a1bbc37b8009000e000c1ba801b0026002c33f83d901860ea40798395028a133415182ad0f5604840118011002a0c0407f804a802b004c011800b01da044c03486150031003e37786f70012001c00180290036004c005822d072a0e5c1568015001e0ea40308152801f004c00783f120de015200ac01f20cd003e005822d02461efc015809d00261c2403e805101be04ac6b140098de6001c00d8001002600bc00483f10f56027c374801d001d002600a8017000e00a400d800b0f7e00ac00440158de61bbc37b8017002a001c001802900360004009800b004e1efc3c9878b024200943458394804b17dc01780bb002600bc04e80fb01e216e4578817301664404748802500fe04ac0a140278f56027c374801d01d100960388d551b220d246ab4017802a001c001802900360004009802f013a002c37b86ef0de6005c2fa83f10f56027c1ca83970d221a2c0e580bb003a04ec06280f115e2020c06d8167004a050c013800500ae2c340a58076804f002c01d817f02a204f40854025838e009200bc0030036004c1cb801b00161efc01580010036000c00386f700161efc00b83750cfe00b401384cd0062001402b8b07009a1d9c58f90c680630274009800b01a200c406e8b4b16ca01ec5b04031818e0114031402780161efc3c98375002605840af81c30146059c013402d8036000c00986910729009e013805301a1009e002805700cd005e0098397005e04e200ac007000600a400d8013001619fc29688130f7e1e4c3c586f70dde1c2c2b38573072a0a8c1568691002a00ac00b4019849e2df200bc013072e0e5400b83fb00a2004c1cb809d0292070c26a4017805e256c10d811900ea055c06b8edc802b004c1cb857306ea0274005802b0012008c0908103002200540e18143019213e4278873716d1005600980230ae615bc017809d0016419c26a816d01de03b410780e500d217142008615090e21645b58b77020a2632008c13116fe2db43b380308013027400583fb00a208b426a40078036002c055878f0e0212d404f40038006001c38280aa800f000c014801b0002004c017800b000e027c3df83b507620ecc1d480890dee1bbc2fa80f10f52288c2b385770e8602f48d887cb0bca04ec247849700320f4432880e3001200443398163006a12a4023879e802300bc1578095010e016a004c02f054a074c070805a800f000c009800700561c22003c02b000e000c014801b0cfe1eac00980090046014402d84cd007900260aa809d00160174081891102a6256c59d840110ba225c87a91d10eaa161c54a4007800605540098a230f161e4c014801b00020274008802b0e120cac196816f0102133400c862f0e0e001c22086f70f5604fc00480150046048402e8017025605740e4802c802f39840398dfc802b027400580a880130064013809d0026002c0e88579011a08b477b84d70046038c090805d00c9001e0408007001100462fb803680133c5c0e8847122be0442003c013010a166c04040038052006c000809d01161e443c787930f1602940198009005603c405986f70dde1eac0038003013a31b4009802f0266005408381390602213c8c14003813a03c447e8c6d002600bc76c8af10022005401180970242040c001862f0722024459d83070125000e04e8015005e02ec33b8301041a000a008c1330139001e04587ab0dde1bdc3c5809d00521e3c05280330f2600243c880f1016631b400d8001005e002c348868b00223b6457880bb0e1615cc39b8017023a001c1bd83370242049c7434017813a31b447e802b0026005401180970242000c01c820d01aa047c0958dde80231a4404587ab0f1e0024014879101e200ac3c587930036028c82180f1013a000c051811704ee027405280330166013c47e8c6d0026010c03c8023007e0c344188f3d1676005c73f80111cf1010e04e821b00b1003e40986e912da003c61080ba801300a4045878f0036023c37b809d01fe00ac63681610cfe010c1ec8013005e027400583fb00460bbc02e8065024204e459d80090091010e015809d0026025c0118042812f0174081858c811f) (ReplayFast.packedGroup 0 0xd8003000200146478001000a002c6468001000a0102000c06f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30939 : (runProg 6 (evenMask 217) (s30939,get4 s30939 0) p30939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z4632,Z724,Z724⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5411,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7238,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z161,Z3688,Z161,Z161⟩,⟨Z994,(R Z4905 u78 78),Z994,Z994⟩,⟨Z1887,(R (R Z5661 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u60 Z2636 60),Z7451,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z331,(R (R Z4001 u27 27) u91 91),Z331,Z331⟩,⟨(R (R u87 Z1197 87) u88 88),Z5056,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2079,Z5830,Z2079,Z2079⟩,(R u113 Z2921 113)⟩,⟨⟨Z499,Z4312,Z499,Z499⟩,⟨(R u60 Z1429 60),(R Z5192 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6800,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4742,Z811,Z811⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5455 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3762,Z190,Z190⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z1953,(R (R Z5686 u27 27) u91 91),Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z7644 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z4079,Z360,Z360⟩,⟨Z1279,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1279,Z1279⟩,⟨(R u120 Z2095 120),(R Z6273 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2965⟩,⟨⟨(R u107 Z547 107),Z4445,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,Z5238,Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z6871,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R Z4784 u22 22),Z883,Z883⟩,⟨Z1781,(R (R Z5592 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2522,(R Z7356 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨(R (R Z1065 u22 22) u23 23),Z4985,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1990,Z5730,Z1990,Z1990⟩,⟨(R u120 Z2772 120),Z7745,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z394,(R Z4149 u78 78),Z394,Z394⟩,⟨Z1317,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1317,Z1317⟩,⟨Z2203,Z6562,Z2203,Z2203⟩,(R u43 Z3011 43)⟩,⟨⟨Z602,(R (R Z4480 u27 27) u91 91),Z602,Z602⟩,⟨(R u94 Z1550 94),Z5268,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2326 109),(R Z6972 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,(R (R Z4841 u27 27) u91 91),Z932,Z932⟩,⟨Z1850,Z5624,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z7424 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1139 94),Z5010,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨(R u94 Z1344 94),(R Z5152 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2226 107),(R Z6769 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u45 Z628 45),(R (R Z4512 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1588,Z5351,Z1588,Z1588⟩,⟨(R u109 Z2360 109),Z7152,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),Z4675,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u94 Z1652 94),(R Z5433 u22 22),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u128 Z2478 128),Z7246,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z999,(R Z4910 u78 78),Z999,Z999⟩,⟨(R u45 Z1892 45),(R (R Z5665 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2660 120),(R Z7502 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z335,Z4005,Z335,Z335⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5063 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u120 Z2083 120),Z5855,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z506 u78 78),(R Z4338 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1433 60),Z5206,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2249 43),(R Z6823 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),(R Z4751 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1755,(R Z5473 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z7305 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1030,(R (R Z4940 u27 27) u91 91),Z1030,Z1030⟩,⟨Z1961,(R (R Z5692 u27 27) u91 91),Z1961,Z1961⟩,⟨(R u113 Z2726 113),Z7689,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,Z4100,Z369,Z369⟩,⟨Z1299,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6306,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2989⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨(R u94 Z1493 94),(R (R Z5247 u27 27) u91 91),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2309 45),Z6891,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z4802 u22 22),Z907,Z907⟩,⟨(R u43 Z1801 43),Z5600,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),(R Z7360 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R u87 Z1072 87),(R (R Z4991 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1994,Z5742,Z1994,Z1994⟩,⟨(R u120 Z2776 120),Z7750,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4156 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1327,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R Z6719 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u60 Z3054 60)⟩,⟨⟨Z609,(R (R Z4490 u27 27) u91 91),Z609,Z609⟩,⟨(R u94 Z1558 94),Z5275,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2331 45),Z6993,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4847 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1861,Z5637,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z7436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1185 87),Z5015,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2051,Z5778,Z2051,Z2051⟩,(R u87 Z2831 87)⟩,⟨⟨Z470,Z4249,Z470,Z470⟩,⟨Z1349,(R Z5158 u78 78),Z1349,Z1349⟩,⟨(R u107 Z2230 107),(R Z6775 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z637 45),Z4554,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5355 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7190 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z772,Z4701,Z772,Z772⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u49 Z2490 49),Z7253,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3733,Z179,Z179⟩,⟨Z1004,(R Z4914 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R Z5671 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2673 120),Z7526,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u87 Z345 87),Z4032,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5068 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2087 120),Z6008,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z511 u78 78),(R Z4368 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1456,(R Z5214 u22 22),Z1456,Z1456⟩,⟨(R u107 Z2269 107),Z6837,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z5487 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),(R Z4955 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1968,(R (R Z5700 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2751,Z7694,Z2751,Z2751⟩⟩,⟨⟨Z380,Z4119,Z380,Z380⟩,⟨Z1305,(R Z5120 u78 78),Z1305,Z1305⟩,⟨Z2155,Z6342,Z2155,Z2155⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z4470 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1497 94),(R (R Z5252 u27 27) u91 91),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2313 109),Z6915,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R Z4812 u22 22),Z922,Z922⟩,⟨(R u107 Z1819 107),Z5607,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z7399 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3861,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1093,(R (R Z4996 u27 27) u91 91),Z1093,Z1093⟩,⟨Z2018,Z5755,Z2018,Z2018⟩,⟨Z2801,Z7761,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5142 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2216 43),Z6738,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z614,(R (R Z4494 u27 27) u91 91),Z614,Z614⟩,⟨(R u94 Z1567 94),Z5290,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u45 Z2335 45),Z6999,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),Z4867,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1873,Z5646,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z7440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z307,Z3884,Z307,Z307⟩,⟨(R u87 Z1189 87),Z5024,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2058,Z5801,Z2058,Z2058⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z476,(R (R Z4268 u27 27) u91 91),Z476,Z476⟩,⟨Z1353,(R Z5166 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2237 107),(R Z6781 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z663 109),Z4572,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1608,(R (R Z5362 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7196,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4732,Z776,Z776⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),Z7270,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1008,(R Z4920 u78 78),Z1008,Z1008⟩,⟨Z1939,(R (R Z5679 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u49 Z2687 49),Z7589,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z354,Z4072,Z354,Z354⟩,⟨Z1261,(R Z5078 u78 78),Z1261,Z1261⟩,⟨(R u120 Z2091 120),(R (R Z6245 u16 16) u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u43 Z525 43),(R (R Z4424 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5221 u22 22),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2275 107),Z6857,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,(R (R Z5588 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R Z7345 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z4980,Z1042,Z1042⟩,⟨Z1982,Z5711,Z1982,Z1982⟩,⟨(R Z2759 u22 22),Z7721,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z386,(R (R (R Z4141 u27 27) u78 78) u91 91),Z386,Z386⟩,⟨Z1310,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1310,Z1310⟩,⟨Z2178,Z6494,Z2178,Z2178⟩,Z2999⟩,⟨⟨Z593,(R (R Z4474 u27 27) u91 91),Z593,Z593⟩,⟨Z1518,Z5258,Z1518,Z1518⟩,⟨(R u109 Z2322 109),(R Z6930 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z4837,Z926,Z926⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7412,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨(R u94 Z1129 94),Z5002,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2038,Z5763,Z2038,Z2038⟩,(R u120 Z2816 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4205 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1339 94),(R Z5148 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2222 43),Z6754,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105⟩,⟨⟨Z618,(R (R Z4508 u27 27) u91 91),Z618,Z618⟩,⟨Z1572,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1572,Z1572⟩,⟨(R u45 Z2339 45),(R Z7108 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3353⟩⟩,⟨⟨⟨Z150,Z3680,Z150,Z150⟩,⟨Z990,Z4893,Z990,Z990⟩,⟨Z1879,(R (R Z5655 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7446,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3942,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),Z5041,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,Z5816,Z2067,Z2067⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z484,Z4284,Z484,Z484⟩,⟨Z1425,(R Z5177 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z6788,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4615,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z5373,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,Z7225,Z2435,Z2435⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4644,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5417,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7240,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z995,(R (R Z4906 u22 22) u78 78),Z995,Z995⟩,⟨Z1888,(R (R Z5662 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u60 Z2642 60),Z7462,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4002 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5057 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2080,Z5837,Z2080,Z2080⟩,(R u113 Z2924 113)⟩,⟨⟨Z500,(R Z4320 u22 22),Z500,Z500⟩,⟨Z1430,(R (R Z5196 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u43 Z2246 43),Z6801,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4745,Z812,Z812⟩,⟨Z1731,(R Z5458 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z7296 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1024,Z4935,Z1024,Z1024⟩,⟨Z1955,(R (R Z5687 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7646 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,⟨(R Z1280 u27 27),(R (R Z5091 u22 22) u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2097,(R Z6285 u16 16),Z2097,Z2097⟩,Z2971⟩,⟨⟨(R u107 Z551 107),Z4448,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1489 u30 30),Z5241,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2306 45),Z6872,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z904 u22 22),(R (R Z4787 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1782,(R (R Z5593 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z7357 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z251,Z3825,Z251,Z251⟩,⟨(R Z1067 u22 22),Z4986,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1991,Z5736,Z1991,Z1991⟩,⟨(R u120 Z2773 120),Z7746,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4150 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1321,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1321,Z1321⟩,⟨Z2204,Z6564,Z2204,Z2204⟩,(R u107 Z3037 107)⟩,⟨⟨Z603,(R (R Z4484 u27 27) u91 91),Z603,Z603⟩,⟨(R u94 Z1552 94),Z5269,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2327 109),(R Z6976 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,(R (R Z4842 u27 27) u91 91),Z933,Z933⟩,⟨Z1853,Z5630,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7429 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1140,Z5011,Z1140,Z1140⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,(R u120 Z2821 120)⟩,⟨⟨Z460,Z4232,Z460,Z460⟩,⟨(R u94 Z1345 94),(R Z5155 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2227 107),(R Z6771 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 Z631 45),Z4514,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5352 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2361 109),(R Z7173 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z755,Z4676,Z755,Z755⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5435 u22 22),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u128 Z2480 128),Z7249,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1000,(R Z4911 u78 78),Z1000,Z1000⟩,⟨(R u45 Z1904 45),(R (R Z5666 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2661 120),(R Z7507 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4010,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5064 u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2084,Z5856,Z2084,Z2084⟩,Z2942⟩,⟨⟨(R Z508 u78 78),(R Z4340 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1434 u27 27),Z5207,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6824 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z826 u78 78),(R (R Z4753 u22 22) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1756,(R Z5476 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z7322 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1962,(R (R Z5693 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2731,Z7690,Z2731,Z2731⟩⟩,⟨⟨Z372,Z4104,Z372,Z372⟩,⟨(R Z1301 u91 91),(R Z5116 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6308,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2991⟩,⟨⟨Z573,Z4464,Z573,Z573⟩,⟨(R u94 Z1494 94),(R (R Z5248 u27 27) u91 91),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2310 45),Z6895,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z908 u22 22),(R Z4804 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1802 43),Z5601,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R Z7375 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z265,Z3858,Z265,Z265⟩,⟨Z1077,(R (R Z4992 u27 27) u91 91),Z1077,Z1077⟩,⟨Z1995,Z5745,Z1995,Z1995⟩,⟨Z2780,Z7752,Z2780,Z2780⟩⟩,⟨⟨(R Z404 u88 88),(R Z4166 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1330 u30 30),(R Z5138 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2212 43),Z6725,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 Z3061 60)⟩,⟨⟨Z610,(R (R Z4491 u27 27) u91 91),Z610,Z610⟩,⟨(R u94 Z1560 94),Z5276,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2332 45),Z6994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4848 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨Z2574,Z7437,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1186 87),Z5016,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2053,Z5782,Z2053,Z2053⟩,(R u87 Z2833 87)⟩,⟨⟨Z471,Z4251,Z471,Z471⟩,⟨(R u94 Z1350 94),(R Z5159 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2232 107),(R Z6776 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z657 109),Z4558,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1600 87),(R (R Z5357 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7191,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z773,Z4703,Z773,Z773⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u49 Z2491 49),Z7254,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z1005,(R Z4915 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z5674 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),Z7529,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4044,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5071 u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2088,(R Z6037 u16 16),Z2088,Z2088⟩,Z2953⟩,⟨⟨Z512,(R (R Z4421 u27 27) u91 91),Z512,Z512⟩,⟨(R Z1460 u91 91),(R Z5215 u22 22),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u107 Z2270 107),Z6840,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨⟨Z35,Z3548,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5498 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),(R Z4960 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R (R Z5701 u27 27) u91 91),Z1975,Z1975⟩,⟨(R (R Z2756 u22 22) u56 56),Z7695,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z381,Z4120,Z381,Z381⟩,⟨(R Z1306 u91 91),(R Z5121 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2175,Z6344,Z2175,Z2175⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z4471 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1498 94),(R (R Z5253 u27 27) u91 91),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2315 109),(R Z6922 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,(R (R Z4826 u27 27) u91 91),Z923,Z923⟩,⟨(R u107 Z1827 107),Z5608,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z7400,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3862,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u94 Z1126 94),(R (R Z4997 u27 27) u91 91),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2020,Z5756,Z2020,Z2020⟩,⟨Z2804,Z7764,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),(R Z4185 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,(R Z5143 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2217 43),Z6742,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z615,(R (R Z4495 u27 27) u91 91),Z615,Z615⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5301,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u45 Z2336 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),Z4868,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1875,Z5652,Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7441,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u87 Z1190 87),Z5027,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2060,Z5802,Z2060,Z2060⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z477,Z4269,Z477,Z477⟩,⟨Z1357,(R Z5170 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2238 107),Z6782,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z664 109),Z4582,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),Z5367,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7200,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z4733 u78 78),Z808,Z808⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),Z7276,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z1943,(R (R Z5681 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7595,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,(R (R Z4074 u27 27) u91 91),Z356,Z356⟩,⟨(R Z1275 u27 27),(R Z5082 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u120 Z2092 120),(R Z6256 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u43 Z530 43),Z4430,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5235 u27 27) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4769 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,(R (R Z5589 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2519 113),(R Z7351 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1062,Z4981,Z1062,Z1062⟩,⟨Z1986,Z5712,Z1986,Z1986⟩,⟨(R (R Z2760 u22 22) u56 56),Z7728,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z388,(R (R (R Z4142 u27 27) u78 78) u91 91),Z388,Z388⟩,⟨Z1311,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1311,Z1311⟩,⟨Z2199,Z6496,Z2199,Z2199⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z594,(R (R Z4475 u27 27) u91 91),Z594,Z594⟩,⟨(R u94 Z1546 94),Z5263,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u109 Z2323 109),Z6935,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨Z927,(R (R Z4838 u27 27) u91 91),Z927,Z927⟩,⟨Z1840,Z5612,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7413,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R u94 Z1130 94),Z5004,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2043,Z5766,Z2043,Z2043⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨(R u65 Z446 65),(R (R Z4206 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1340 94),(R Z5149 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2223 43),Z6758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 Z622 45),(R (R Z4509 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1575,(R (R Z5340 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 Z2356 109),(R Z7112 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩⟩,⟨⟨⟨Z158,Z3682,Z158,Z158⟩,⟨Z991,Z4896,Z991,Z991⟩,⟨Z1884,(R (R Z5656 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z7447,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z3980 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),Z5042,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,Z5822,Z2076,Z2076⟩,Z2893⟩,⟨⟨Z488,Z4296,Z488,Z488⟩,⟨(R u60 Z1426 60),(R Z5178 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z6791,Z2242,Z2242⟩,Z3153⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4620,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1621 u91 91),Z5376,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2456 u64 64),(R Z7227 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4648,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5431 u22 22) u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u128 Z2475 128),Z7242,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z996,(R Z4908 u78 78),Z996,Z996⟩,⟨Z1889,(R (R Z5663 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u60 Z2648 60),Z7466,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z333,(R (R Z4003 u27 27) u91 91),Z333,Z333⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5061 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2081 120),Z5842,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u113 Z2928 113)⟩,⟨⟨Z501,(R (R (R Z4322 u22 22) u27 27) u91 91),Z501,Z501⟩,⟨(R u60 Z1431 60),Z5197,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z820,Z4749,Z820,Z820⟩,⟨Z1742,(R Z5459 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z7297 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,Z4936,Z1025,Z1025⟩,⟨Z1956,(R (R Z5688 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7647 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z4089,Z365,Z365⟩,⟨Z1286,(R (R Z5093 u22 22) u78 78),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6288 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2978⟩,⟨⟨(R u107 Z556 107),Z4449,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1490 u30 30),Z5245,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2307 45),(R Z6885 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z905 u22 22),(R Z4800 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1784,(R (R Z5596 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R Z7358 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨(R u87 Z1070 87),Z4989,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1992,Z5738,Z1992,Z1992⟩,⟨(R u120 Z2774 120),Z7748,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z401,(R Z4151 u78 78),Z401,Z401⟩,⟨Z1322,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1322,Z1322⟩,⟨Z2205,Z6713,Z2205,Z2205⟩,(R u107 Z3042 107)⟩,⟨⟨Z605,(R (R Z4488 u27 27) u91 91),Z605,Z605⟩,⟨(R u94 Z1554 94),Z5271,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2328 109),Z6982,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z4843 u27 27) u91 91),Z934,Z934⟩,⟨Z1858,Z5631,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R Z7432 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R u94 Z1141 94),Z5012,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2049,Z5774,Z2049,Z2049⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨Z465,Z4236,Z465,Z465⟩,⟨(R u94 Z1346 94),(R Z5156 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2228 107),(R Z6773 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 Z633 45),Z4529,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5353 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2363 109),(R Z7178 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨(R u128 Z1658 128),(R Z5442 u22 22),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u128 Z2481 128),Z7250,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1001,(R Z4912 u78 78),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R (R Z5667 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2666 120),Z7512,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4012,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5065 u78 78),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u120 Z2085 120),Z5862,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2946⟩,⟨⟨Z509,(R Z4348 u22 22),Z509,Z509⟩,⟨Z1451,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1451,Z1451⟩,⟨(R u43 Z2251 43),Z6829,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z827 u78 78),(R Z4755 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1768,(R Z5480 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,Z4947,Z1035,Z1035⟩,⟨Z1964,(R (R Z5696 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2734,Z7691,Z2734,Z2734⟩⟩,⟨⟨(R Z375 u16 16),Z4116,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1302 u91 91),(R Z5117 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6310,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2992⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨(R u94 Z1495 94),(R (R Z5249 u27 27) u91 91),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2311 45),Z6906,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,(R Z4805 u22 22),Z920,Z920⟩,⟨(R u107 Z1815 107),Z5602,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z7377 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3859,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1082 87),(R (R Z4993 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2006,Z5752,Z2006,Z2006⟩,⟨Z2785,Z7755,Z2785,Z2785⟩⟩,⟨⟨(R Z405 u88 88),(R Z4168 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1333 u30 30),(R Z5139 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2213 43),(R Z6732 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 Z3067 60)⟩,⟨⟨Z612,(R (R Z4492 u27 27) u91 91),Z612,Z612⟩,⟨(R u94 Z1563 94),Z5278,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2333 45),Z6995,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u23 23),Z4857,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,Z5642,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z7438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u87 Z1187 87),Z5020,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2054,Z5788,Z2054,Z2054⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨(R u94 Z1351 94),(R Z5160 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2235 107),(R Z6777 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z659 109),Z4562,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,(R (R Z5358 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7192,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,Z4704,Z774,Z774⟩,⟨Z1678,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1678,Z1678⟩,⟨(R u49 Z2492 49),Z7255,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z184,Z3739,Z184,Z184⟩,⟨Z1006,(R Z4916 u78 78),Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R (R Z5675 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z7578,Z2681,Z2681⟩⟩,⟨⟨Z348,Z4048,Z348,Z348⟩,⟨Z1254,(R Z5072 u78 78),Z1254,Z1254⟩,⟨(R u120 Z2089 120),Z6077,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u43 Z519 43),(R (R Z4422 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5216 u22 22),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2272 107),Z6842,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z5502 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1040 u88 88),(R Z4965 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,(R (R Z5707 u27 27) u91 91),Z1976,Z1976⟩,⟨(R (R Z2757 u22 22) u56 56),Z7710,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z383,(R Z4124 u78 78),Z383,Z383⟩,⟨Z1307,(R Z5122 u78 78),Z1307,Z1307⟩,⟨Z2176,(R Z6401 u88 88),Z2176,Z2176⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z4472 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1499 94),(R (R Z5256 u27 27) u91 91),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2316 109),(R Z6926 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4827,Z924,Z924⟩,⟨(R u107 Z1828 107),Z5609,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z7401,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3863,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1127,(R (R Z5000 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2021,Z5759,Z2021,Z2021⟩,⟨(R (R Z2809 u23 23) u56 56),Z7766,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4187 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z5146 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2218 43),Z6749,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z616,(R (R Z4496 u27 27) u91 91),Z616,Z616⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5302,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2337 45),(R Z7062 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R Z986 u91 91),Z4875,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1876,(R (R Z5653 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7442,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R u87 Z1191 87),Z5028,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,Z5806,Z2062,Z2062⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z478,Z4271,Z478,Z478⟩,⟨Z1413,(R Z5171 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2239 107),Z6783,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4586,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1613 87),Z5371,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7216,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4738,Z809,Z809⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z7281,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z188,Z3759,Z188,Z188⟩,⟨Z1017,(R (R Z4925 u27 27) u91 91),Z1017,Z1017⟩,⟨Z1949,(R (R Z5682 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R Z7633 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,(R (R Z4076 u27 27) u91 91),Z357,Z357⟩,⟨(R Z1276 u27 27),(R Z5083 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2093,(R Z6265 u16 16),Z2093,Z2093⟩,(R u60 Z2962 60)⟩,⟨⟨(R u107 Z542 107),Z4437,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1465 u124 124),Z5236,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4772 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,(R (R Z5590 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R Z7354 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3820,Z244,Z244⟩,⟨(R (R Z1063 u22 22) u23 23),Z4982,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1988,Z5716,Z1988,Z1988⟩,⟨(R u120 Z2763 120),Z7741,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z390,(R (R (R Z4143 u27 27) u78 78) u91 91),Z390,Z390⟩,⟨Z1315,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1315,Z1315⟩,⟨Z2201,Z6526,Z2201,Z2201⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z596,(R (R Z4476 u27 27) u91 91),Z596,Z596⟩,⟨(R u94 Z1547 94),Z5266,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2324 109),Z6936,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z930,(R (R Z4839 u27 27) u91 91),Z930,Z930⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z7421,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨Z1131,Z5006,Z1131,Z1131⟩,⟨Z2044,Z5767,Z2044,Z2044⟩,(R u120 Z2818 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z4207 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5150 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z6762,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u45 Z625 45),(R (R Z4510 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1576,Z5342,Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z7126,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨Z992,Z4903,Z992,Z992⟩,⟨Z1885,(R (R Z5657 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7448,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z5045,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2077,Z5826,Z2077,Z2077⟩,(R u49 Z2902 49)⟩,⟨⟨Z489,Z4309,Z489,Z489⟩,⟨Z1427,(R Z5182 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R Z6794 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3158⟩,⟨⟨(R Z696 u30 30),Z4626,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1625,Z5377,Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R Z7228 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z4673,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5432 u22 22),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),Z7244,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z173,Z3712,Z173,Z173⟩,⟨Z998,(R (R (R Z4909 u27 27) u78 78) u91 91),Z998,Z998⟩,⟨Z1890,(R (R Z5664 u27 27) u91 91),Z1890,Z1890⟩,⟨(R Z2651 u56 56),Z7477,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4004 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R Z5062 u78 78),Z1218,Z1218⟩,⟨Z2082,Z5852,Z2082,Z2082⟩,(R u113 Z2934 113)⟩,⟨⟨Z505,(R (R (R Z4324 u22 22) u27 27) u91 91),Z505,Z505⟩,⟨(R u60 Z1432 60),Z5198,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6819 u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z821,Z4750,Z821,Z821⟩,⟨Z1754,(R Z5463 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z7299 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1029,Z4939,Z1029,Z1029⟩,⟨Z1959,(R (R Z5691 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R Z7650 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨Z1287,(R (R Z5101 u22 22) u78 78),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6301 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2982⟩,⟨⟨(R Z559 u91 91),Z4451,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1491 u30 30),Z5246,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2308 45),(R Z6889 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z906 u22 22),(R (R (R Z4801 u22 22) u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1789 43),(R (R Z5597 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z7359 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z260,Z3847,Z260,Z260⟩,⟨(R u87 Z1071 87),Z4990,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1993,Z5741,Z1993,Z1993⟩,⟨(R u120 Z2775 120),Z7749,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4152 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1323,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1323,Z1323⟩,⟨Z2206,(R Z6715 u16 16),Z2206,Z2206⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z607,(R (R Z4489 u27 27) u91 91),Z607,Z607⟩,⟨(R u94 Z1556 94),Z5272,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2330 45),Z6990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z4844 u27 27) u91 91),Z936,Z936⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z7434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1144 u88 88),Z5013,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,Z5777,Z2050,Z2050⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨Z466,Z4248,Z466,Z466⟩,⟨Z1347,(R Z5157 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2229 107),(R Z6774 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u45 Z634 45),Z4536,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R Z5354 u27 27) u91 91),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R Z2381 u78 78),(R Z7186 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z764,Z4692,Z764,Z764⟩,⟨(R u94 Z1663 94),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨Z2483,Z7251,Z2483,Z2483⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨Z1002,(R Z4913 u78 78),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R (R Z5670 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2667 120),Z7520,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4016,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5067 u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2086,Z6006,Z2086,Z2086⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z510 u78 78),(R Z4366 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1453,(R Z5213 u22 22),Z1453,Z1453⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6833,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1769,(R Z5486 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4954 u22 22) u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1965,(R (R Z5697 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2742,Z7693,Z2742,Z2742⟩⟩,⟨⟨(R Z378 u16 16),Z4117,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1304 u91 91),(R Z5119 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6312,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z586 u16 16),(R (R Z4469 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 Z1496 94),(R (R Z5250 u27 27) u91 91),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2312 45),Z6907,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,(R Z4811 u22 22),Z921,Z921⟩,⟨(R u107 Z1818 107),Z5606,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z7386 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3860,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1083 87),(R (R Z4994 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2017,Z5754,Z2017,Z2017⟩,⟨Z2787,Z7757,Z2787,Z2787⟩⟩,⟨⟨Z406,(R Z4172 u78 78),Z406,Z406⟩,⟨(R u94 Z1334 94),(R Z5140 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2214 43),(R Z6736 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z613,(R (R Z4493 u27 27) u91 91),Z613,Z613⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5287,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 Z2334 45),Z6997,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u27 27),Z4858,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1866,Z5645,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7439,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,⟨(R u87 Z1188 87),Z5023,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,Z5795,Z2056,Z2056⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z475,(R (R Z4266 u27 27) u91 91),Z475,Z475⟩,⟨(R u94 Z1352 94),(R Z5164 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2236 107),Z6779,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 Z660 109),Z4570,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1606 87),(R (R Z5361 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7194,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z775,Z4708,Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2493 49),Z7266,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z185,Z3741,Z185,Z185⟩,⟨Z1007,(R Z4919 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1936 109),(R (R Z5678 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),Z7586,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,(R Z4050 u78 78),Z353,Z353⟩,⟨Z1260,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1260,Z1260⟩,⟨Z2090,(R Z6236 u16 16),Z2090,Z2090⟩,(R u60 Z2958 60)⟩,⟨⟨(R u43 Z521 43),(R (R Z4423 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5217 u22 22),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2273 107),Z6846,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R (R Z5587 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z7343 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),(R (R Z4979 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1979,Z5708,Z1979,Z1979⟩,⟨(R (R Z2758 u22 22) u56 56),Z7716,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z384,(R Z4140 u78 78),Z384,Z384⟩,⟨Z1309,(R Z5126 u78 78),Z1309,Z1309⟩,⟨Z2177,(R Z6465 u88 88),Z2177,Z2177⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z4473 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1501 94),(R (R Z5257 u27 27) u91 91),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2317 109),(R Z6929 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,Z4836,Z925,Z925⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z7406,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3864,Z276,Z276⟩,⟨Z1128,(R (R Z5001 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2035,Z5760,Z2035,Z2035⟩,⟨(R u120 Z2815 120),Z7806,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4188 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1338 94),(R Z5147 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2221 43),Z6753,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z617,(R (R Z4506 u27 27) u91 91),Z617,Z617⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5312,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u45 Z2338 45),Z7071,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z989,Z4882,Z989,Z989⟩,⟨Z1877,(R (R Z5654 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7445,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,(R (R Z3926 u27 27) u91 91),Z318,Z318⟩,⟨(R u87 Z1192 87),Z5035,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2064,Z5810,Z2064,Z2064⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z483,Z4274,Z483,Z483⟩,⟨Z1424,(R Z5172 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z6787,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z693 u16 16),Z4613,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1614,Z5372,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7217,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,(R (R Z4739 u27 27) u91 91),Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2500 49),Z7288,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨Z1018,Z4926,Z1018,Z1018⟩,⟨Z1950,(R (R Z5685 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z7641 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z359,Z4077,Z359,Z359⟩,⟨(R Z1278 u27 27),(R Z5087 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u120 Z2094 120),(R Z6269 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2964⟩,⟨⟨(R u107 Z545 107),Z4440,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z5237,Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z6870,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4774,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R (R Z5591 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z7355 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R (R Z1064 u22 22) u23 23),Z4983,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1989,Z5724,Z1989,Z1989⟩,⟨(R u120 Z2764 120),Z7742,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z392,(R (R (R Z4144 u27 27) u78 78) u91 91),Z392,Z392⟩,⟨Z1316,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1316,Z1316⟩,⟨Z2202,Z6528,Z2202,Z2202⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z597,(R (R Z4478 u27 27) u91 91),Z597,Z597⟩,⟨(R u94 Z1549 94),Z5267,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2325 109),Z6944,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,(R (R Z4840 u27 27) u91 91),Z931,Z931⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z7423 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R u94 Z1138 94),Z5007,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2046,Z5769,Z2046,Z2046⟩,(R u120 Z2819 120)⟩,⟨⟨Z455,(R (R Z4208 u27 27) u91 91),Z455,Z455⟩,⟨Z1343,(R Z5151 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u45 Z627 45),(R (R Z4511 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1582,Z5347,Z1582,Z1582⟩,⟨(R u109 Z2358 109),Z7131,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3378⟩⟩,⟨⟨⟨Z160,Z3684,Z160,Z160⟩,⟨Z993,(R Z4904 u78 78),Z993,Z993⟩,⟨Z1886,(R (R Z5658 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2628,Z7449,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),Z3988,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5049,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2078 120),Z5827,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u49 Z2908 49)⟩,⟨⟨Z495,Z4311,Z495,Z495⟩,⟨(R u60 Z1428 60),(R Z5186 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2244 43),Z6796,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3163⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4628,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1630,Z5381,Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7236 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30939 ok30939)
