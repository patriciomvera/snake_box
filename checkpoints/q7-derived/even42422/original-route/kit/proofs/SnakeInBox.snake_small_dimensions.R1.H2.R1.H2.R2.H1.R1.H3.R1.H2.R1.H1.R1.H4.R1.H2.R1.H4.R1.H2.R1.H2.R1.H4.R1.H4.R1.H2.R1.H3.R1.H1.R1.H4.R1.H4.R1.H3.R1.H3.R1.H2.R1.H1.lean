import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28612 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 24470383632) (lf 3589) (lf 3589)) (node (lf 16015915) (lf 8742237385056280) (lf 16015915) (lf 16015915)) (node (lf 11759152057322510) (lf 6905775927597064) (lf 11759152057322510) (lf 11759152057322510)) (lf 32409244369)) (node (node (lf 40704651) (lf 13218609922102) (lf 40704651) (lf 40704651)) (node (lf 64320165) (lf 8953347645694006) (lf 64320165) (lf 64320165)) (node (lf 114375) (lf 22048950286) (lf 114375) (lf 114375)) (lf 130811)) (node (node (lf 109205) (lf 16521179750484) (lf 109205) (lf 109205)) (node (lf 33324599) (lf 8953900622737486) (lf 33324599) (lf 33324599)) (node (lf 47270116444) (lf 27960309796) (lf 47270116444) (lf 47270116444)) (lf 198949)) (node (node (lf 7821947101064334) (lf 16520084232208) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 20745735) (lf 16247770109988) (lf 20745735) (lf 20745735)) (node (lf 33481411273) (lf 31186800696) (lf 33481411273) (lf 33481411273)) (lf 207763))) (node (node (node (lf 68101) (lf 30089971216) (lf 68101) (lf 68101)) (node (lf 28604965) (lf 8457464676646942) (lf 28604965) (lf 28604965)) (node (lf 30253882057) (lf 23657996296) (lf 30253882057) (lf 30253882057)) (lf 25579378755668)) (node (node (lf 53811845) (lf 13770118172736) (lf 53811845) (lf 53811845)) (node (lf 8668024526163094) (lf 8458431312731200) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23368217) (lf 22855832596) (lf 23368217) (lf 23368217)) (lf 6885977045520137278)) (node (node (lf 41758343) (lf 17488066179139) (lf 41758343) (lf 41758343)) (node (lf 8740698673) (lf 14522126453772) (lf 8740698673) (lf 8740698673)) (node (lf 118467) (lf 31182082086) (lf 118467) (lf 118467)) (lf 205113)) (node (node (lf 18979) (lf 6766277536267288) (lf 18979) (lf 18979)) (node (lf 31327621831) (lf 15349185540144) (lf 31327621831) (lf 31327621831)) (node (lf 65920747) (lf 54623294) (lf 65920747) (lf 65920747)) (lf 209257))) (node (node (node (lf 51714693) (lf 13216056901656) (lf 51714693) (lf 51714693)) (node (lf 44912271) (lf 8741138678726686) (lf 44912271) (lf 44912271)) (node (lf 124627) (lf 6696319497816076) (lf 124627) (lf 124627)) (lf 33353319)) (node (node (lf 54345359) (lf 17068653080640) (lf 54345359) (lf 54345359)) (node (lf 65368759) (lf 8950876160432200) (lf 65368759) (lf 65368759)) (node (lf 47643) (lf 27961933866) (lf 47643) (lf 47643)) (lf 198921)) (node (node (lf 7610840062175368) (lf 14039999593488) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25952346272) (lf 15347297571854) (lf 25952346272) (lf 25952346272)) (node (lf 62247653) (lf 16245758416938) (lf 62247653) (lf 62247653)) (lf 209221)) (node (node (lf 10351222038742022) (lf 8949357889481752) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 28089931) (lf 28368205880) (lf 28089931) (lf 28089931)) (lf 122479) (lf 205173))) (node (node (node (lf 9804452357) (lf 12528863702046) (lf 9804452357) (lf 9804452357)) (node (lf 15183667729) (lf 8739492632498230) (lf 15183667729) (lf 15183667729)) (node (lf 42567) (lf 36730892) (lf 42567) (lf 42567)) (lf 13237654830239800)) (node (node (lf 76309) (lf 14595952257100) (lf 76309) (lf 76309)) (node (lf 32274995) (lf 8739907902151756) (lf 32274995) (lf 32274995)) (node (lf 17209720673434) (lf 51462212) (lf 17209720673434) (lf 17209720673434)) (lf 198933)) (node (node (lf 40708749) (lf 14044563013648) (lf 40708749) (lf 40708749)) (node (lf 5840189336398889988) (lf 29978869816) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64869095) (lf 14320004007984) (lf 64869095) (lf 64869095)) (lf 215375)) (node (node (lf 61170341) (lf 7895338547451928) (lf 61170341) (lf 61170341)) (node (lf 27567950477) (lf 48700) (lf 27567950477) (lf 27567950477)) (lf 34288291535) (lf 215423)))) (node (node (node (node (lf 71301) (lf 25812566032) (lf 71301) (lf 71301)) (node (lf 11291149) (lf 7049402587835422) (lf 11291149) (lf 11291149)) (node (lf 32132404879) (lf 11703821554696) (lf 32132404879) (lf 32132404879)) (lf 32408707761)) (node (node (lf 44899979) (lf 14044993460278) (lf 44899979) (lf 44899979)) (node (lf 32797451428) (lf 7472856570040384) (lf 32797451428) (lf 32797451428)) (node (lf 102039) (lf 37255182) (lf 102039) (lf 102039)) (lf 66975467)) (node (node (lf 8139287) (lf 17483234322499) (lf 8139287) (lf 8139287)) (node (lf 25954184863) (lf 8742245438120020) (lf 25954184863) (lf 25954184863)) (node (lf 15491735330976) (lf 16245756844068) (lf 15491735330976) (lf 15491735330976)) (lf 197927)) (node (node (lf 7824008685366414) (lf 17070110579728) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 52792967) (lf 28363487270) (lf 52792967) (lf 52792967)) (node (lf 65397481) (lf 49839164) (lf 65397481) (lf 65397481)) (lf 217441))) (node (node (node (lf 18092549) (lf 32263430160) (lf 18092549) (lf 18092549)) (node (lf 10562741395805196) (lf 7472852006637598) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 8459670569720008) (lf 15970871595016) (lf 8459670569720008) (lf 8459670569720008)) (lf 65399525)) (node (node (lf 4165213703) (lf 14182435036224) (lf 4165213703) (lf 4165213703)) (node (lf 8739122713) (lf 8458843629594688) (lf 8739122713) (lf 8739122713)) (node (lf 65385173) (lf 54601748) (lf 65385173) (lf 65385173)) (lf 17556546632894)) (node (node (lf 78361) (lf 13214557417488) (lf 78361) (lf 78361)) (node (lf 11263474171670576) (lf 14524542382092) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124611) (lf 23666909226) (lf 124611) (lf 124611)) (lf 209815)) (node (node (lf 84643) (lf 7892177451498520) (lf 84643) (lf 84643)) (node (lf 31329723081) (lf 14526162438192) (lf 31329723081) (lf 31329723081)) (node (lf 61707947) (lf 54626372) (lf 61707947) (lf 61707947)) (lf 201071))) (node (node (node (lf 3936775) (lf 13770107686936) (lf 3936775) (lf 3936775)) (node (lf 50155151) (lf 8953894180286494) (lf 50155151) (lf 50155151)) (node (lf 6128983214411523140) (lf 6696456936770572) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65400551)) (node (node (lf 6581132809) (lf 14183098522696) (lf 6581132809) (lf 6581132809)) (node (lf 65372857) (lf 8739907365280840) (lf 65372857) (lf 65372857)) (node (lf 63051) (lf 16241460828208) (lf 63051) (lf 63051)) (lf 208137)) (node (node (lf 7612490269927560) (lf 16513910193168) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 38467) (lf 29985152014) (lf 38467) (lf 38467)) (node (lf 62245573) (lf 31720003626) (lf 62245573) (lf 62245573)) (lf 211273)) (node (node (lf 48057991) (lf 7472301445513240) (lf 48057991) (lf 48057991)) (node (lf 61710027) (lf 58552376) (lf 61710027) (lf 61710027)) (lf 12885191691914318) (lf 213369))) (node (node (node (lf 27017941639) (lf 13765814292510) (lf 27017941639) (lf 27017941639)) (node (lf 63275697) (lf 8458292531599414) (lf 63275697) (lf 63275697)) (node (lf 60999) (lf 25538100236) (lf 60999) (lf 60999)) (lf 13237654558650424)) (node (node (lf 9716662359303172) (lf 17069861826636) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 11056284949308442) (lf 8740320219015244) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 49759) (lf 16386415975528) (lf 49759) (lf 49759)) (lf 208149)) (node (node (lf 42022028) (lf 16518473613328) (lf 42022028) (lf 42022028)) (node (lf 28641168005) (lf 55419040) (lf 28641168005) (lf 28641168005)) (node (lf 16270021223) (lf 31721576496) (lf 16270021223) (lf 16270021223)) (lf 211285)) (node (node (lf 48587401) (lf 7473263518194712) (lf 48587401) (lf 48587401)) (node (lf 31864494733) (lf 16247776925758) (lf 31864494733) (lf 31864494733)) (lf 8953355324476622) (lf 42763792)))) (node (node (node (node (lf 71303) (lf 26894700560) (lf 71303) (lf 71303)) (node (lf 28595725) (lf 8456777481874462) (lf 28595725) (lf 28595725)) (node (lf 8389164252630158) (lf 6696318960945160) (lf 8389164252630158) (lf 8389164252630158)) (lf 30729779)) (node (node (lf 7118946179815563) (lf 15417633194038) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 93751) (lf 8950600208781376) (lf 93751) (lf 93751)) (node (lf 25473621) (lf 15970873167886) (lf 25473621) (lf 25473621)) (lf 128236)) (node (node (lf 8138247) (lf 17072546181216) (lf 8138247) (lf 8138247)) (node (lf 34276212383) (lf 8953353282838624) (lf 34276212383) (lf 34276212383)) (node (lf 58983) (lf 32792176676) (lf 58983) (lf 58983)) (lf 208167)) (node (node (lf 25946308249) (lf 17070915889168) (lf 25946308249) (lf 25946308249)) (node (lf 102985) (lf 15349989276714) (lf 102985) (lf 102985)) (node (lf 120427) (lf 31193092156) (lf 120427) (lf 120427)) (lf 197987))) (node (node (node (lf 18098693) (lf 34124350992) (lf 18098693) (lf 18098693)) (node (lf 62743211) (lf 8950595645378590) (lf 62743211) (lf 62743211)) (node (lf 16522794081480) (lf 31711090696) (lf 16522794081480) (lf 16522794081480)) (lf 125669)) (node (node (lf 9505142734590982) (lf 15418975371328) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 21456599675446) (lf 8741143242129472) (lf 21456599675446) (lf 21456599675446)) (node (lf 59093657) (lf 27960360996) (lf 59093657) (lf 59093657)) (lf 203659)) (node (node (lf 9857674860046344) (lf 14588952195088) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 21998972465200) (lf 15349981412364) (lf 21998972465200) (lf 21998972465200)) (node (lf 30724709) (lf 27961882666) (lf 30724709) (lf 30724709)) (lf 219457)) (node (node (lf 84517) (lf 6767926803721240) (lf 84517) (lf 84517)) (node (lf 8177095005538440) (lf 16246162642992) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29678157) (lf 16248989603944) (lf 29678157) (lf 29678157)) (lf 211313))) (node (node (node (lf 18619911) (lf 15415080173592) (lf 18619911) (lf 18619911)) (node (lf 16380783056038) (lf 7472305472045110) (lf 16380783056038) (lf 16380783056038)) (node (lf 16796599297220) (lf 8315212942824460) (lf 16796599297220) (lf 16796599297220)) (lf 66973415)) (node (node (lf 18698144586760) (lf 15420031537219) (lf 18698144586760) (lf 18698144586760)) (node (lf 50688665) (lf 8740319682144328) (lf 50688665) (lf 50688665)) (node (lf 128735) (lf 25543343164) (lf 128735) (lf 128735)) (lf 197903)) (node (node (lf 13835) (lf 13768341875728) (lf 13835) (lf 13835)) (node (lf 100933) (lf 28358768660) (lf 100933) (lf 100933)) (node (lf 60132005) (lf 14318393389104) (lf 60132005) (lf 60132005)) (lf 211277)) (node (node (lf 46485157) (lf 8950045084254232) (lf 46485157) (lf 46485157)) (node (lf 14649955909) (lf 55418940) (lf 14649955909) (lf 14649955909)) (lf 34288819943) (lf 219513))) (node (node (node (lf 52761221) (lf 14594742986782) (lf 52761221) (lf 52761221)) (node (lf 48064147) (lf 8951011183467574) (lf 48064147) (lf 48064147)) (node (lf 111315) (lf 54597644) (lf 111315) (lf 111315)) (lf 17144231342264)) (node (node (lf 76435) (lf 17482178690124) (lf 76435) (lf 76435)) (node (lf 97855) (lf 8952251086848076) (lf 97855) (lf 97855)) (node (lf 115423) (lf 11704338502692) (lf 115423) (lf 115423)) (lf 218393)) (node (node (lf 10069194215795726) (lf 14183076237328) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 7473132551373956) (lf 15347303339044) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12674084653025352) (lf 13493731358776) (lf 12674084653025352) (lf 12674084653025352)) (lf 210263)) (node (node (lf 15966584522888) (lf 8951007156935704) (lf 15966584522888) (lf 15966584522888)) (node (lf 16245767640204) (lf 31730802796) (lf 16245767640204) (lf 16245767640204)) (lf 15195755057) (lf 30115938339)))) (node (node (node (node (lf 83595) (lf 27669333520) (lf 83595) (lf 83595)) (node (lf 16015885) (lf 7190827272011806) (lf 16015885) (lf 16015885)) (node (lf 32401366733) (lf 6696731277808648) (lf 32401366733) (lf 32401366733)) (lf 125557)) (node (node (lf 20193805) (lf 16518894641206) (lf 20193805) (lf 20193805)) (node (lf 5588619561984085014) (lf 8739768852584512) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25473609) (lf 32786409486) (lf 25473609) (lf 25473609)) (lf 13449173917031518)) (node (node (lf 40185479) (lf 17486992433187) (lf 40185479) (lf 40185479)) (node (lf 66944671) (lf 28355622920) (lf 66944671) (lf 66944671)) (node (lf 124645) (lf 12116923801638) (lf 124645) (lf 124645)) (lf 214327)) (node (node (lf 59064985) (lf 17484844941328) (lf 59064985) (lf 59064985)) (node (lf 11547632701049924) (lf 55399466) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 62773995) (lf 61921340) (lf 62773995) (lf 62773995)) (lf 199017))) (node (node (node (lf 43324037) (lf 13421544225816) (lf 43324037) (lf 43324037)) (node (lf 50160271) (lf 8739901728136222) (lf 50160271) (lf 50160271)) (node (lf 58963) (lf 27959302156) (lf 58963) (lf 58963)) (lf 33354359)) (node (node (lf 54337163) (lf 16518487007296) (lf 54337163) (lf 54337163)) (node (lf 65368759) (lf 8953898743689280) (lf 65368759) (lf 65368759)) (node (lf 8741146621743256) (lf 12254925841450) (lf 8741146621743256) (lf 8741146621743256)) (lf 208131)) (node (node (lf 9857679021582344) (lf 17475181228048) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25953923248) (lf 16795909023756) (lf 25953923248) (lf 25953923248)) (node (lf 28625445) (lf 8175853869497386) (lf 28625445) (lf 28625445)) (lf 200005)) (node (node (lf 85543) (lf 7471614250740760) (lf 85543) (lf 85543)) (node (lf 104011) (lf 58548272) (lf 104011) (lf 104011)) (node (lf 63298277) (lf 64069748) (lf 63298277) (lf 63298277)) (lf 218023))) (node (node (node (lf 6977933276680327) (lf 16513104905752) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 90673) (lf 8950049110786102) (lf 90673) (lf 90673)) (node (lf 45651) (lf 23659044876) (lf 45651) (lf 45651)) (lf 127609)) (node (node (lf 4938833749578622995) (lf 17069316567112) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16546355) (lf 8742243827507272) (lf 16546355) (lf 16546355)) (node (lf 108187) (lf 27967176766) (lf 108187) (lf 108187)) (lf 215313)) (node (node (lf 41760403) (lf 16517131430928) (lf 41760403) (lf 41760403)) (node (lf 11427678725) (lf 29975199786) (lf 11427678725) (lf 11427678725)) (node (lf 27577895) (lf 27963455536) (lf 27577895) (lf 27577895)) (lf 218445)) (node (node (lf 61170343) (lf 8458013627158552) (lf 61170343) (lf 61170343)) (node (lf 11687544079550476) (lf 31999188028) (lf 11687544079550476) (lf 11687544079550476)) (lf 66970351) (lf 213919))) (node (node (node (lf 3938827) (lf 16518888349726) (lf 3938827) (lf 3938827)) (node (lf 47008405) (lf 8459666921144374) (lf 47008405) (lf 47008405)) (node (lf 111255) (lf 32785885196) (lf 111255) (lf 111255)) (lf 128635)) (node (node (lf 55915157) (lf 17482429013027) (lf 55915157) (lf 55915157)) (node (lf 8740695583) (lf 8740320487450702) (lf 8740695583) (lf 8740695583)) (node (lf 115297) (lf 12116655366180) (lf 115297) (lf 115297)) (lf 215327)) (node (node (lf 5155429569463331854) (lf 17069305270288) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 20746823) (lf 29973575716) (lf 20746823) (lf 20746823)) (node (lf 63296231) (lf 14320006105144) (lf 63296231) (lf 63296231)) (lf 210267)) (node (node (lf 87595) (lf 8951419473799192) (lf 87595) (lf 87595)) (node (lf 14918915655) (lf 62504558) (lf 14918915655) (lf 14918915655)) (lf 25303962406960) (lf 26212315152))))) (node (node (node (node (node (lf 9735) (lf 24445217808) (lf 9735) (lf 9735)) (node (lf 12867085) (lf 8953343619162136) (lf 12867085) (lf 12867085)) (node (lf 6020685853350202382) (lf 14312477300744) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 32409232049)) (node (node (lf 44898955) (lf 13426115510326) (lf 44898955) (lf 44898955)) (node (lf 64320149) (lf 8953897401511990) (lf 64320149) (lf 64320149)) (node (lf 126687) (lf 14316505420814) (lf 126687) (lf 126687)) (lf 128755)) (node (node (lf 55913093) (lf 17070935568468) (lf 55913093) (lf 55913093)) (node (lf 33324575) (lf 8459670947676244) (lf 33324575) (lf 33324575)) (node (lf 47270116440) (lf 16239836559396) (lf 47270116440) (lf 47270116440)) (lf 199973)) (node (node (lf 7824008820896918) (lf 17069842143248) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5876288089845695494) (lf 55396388) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65393381) (lf 31723673656) (lf 65393381) (lf 65393381)) (lf 211297))) (node (node (node (lf 3412485) (lf 30115938320) (lf 3412485) (lf 3412485)) (node (lf 28592653) (lf 8738939655454750) (lf 28592653) (lf 28592653)) (node (lf 32401365705) (lf 35682312) (lf 32401365705) (lf 32401365705)) (lf 25579782195284)) (node (node (lf 27417449604) (lf 14044585826368) (lf 27417449604) (lf 27417449604)) (node (lf 8668436978551958) (lf 8739906291539008) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31765017) (lf 23661142036) (lf 31765017) (lf 31765017)) (lf 17557085609182)) (node (node (lf 48053911) (lf 17488084270200) (lf 48053911) (lf 48053911)) (node (lf 8740696625) (lf 14523468636172) (lf 8740696625) (lf 8740696625)) (node (lf 118435) (lf 12117460672554) (lf 118435) (lf 118435)) (lf 210235)) (node (node (lf 20003) (lf 7047752515075096) (lf 20003) (lf 20003)) (node (lf 28104298121) (lf 28366108720) (lf 28104298121) (lf 28104298121)) (node (lf 62772939) (lf 31725246526) (lf 62772939) (lf 62772939)) (lf 199021))) (node (node (node (lf 43330181) (lf 13214558224408) (lf 43330181) (lf 43330181)) (node (lf 50157199) (lf 8952244912832542) (lf 50157199) (lf 50157199)) (node (lf 108179) (lf 6907425731921932) (lf 108179) (lf 108179)) (lf 33353271)) (node (node (lf 14177456166022) (lf 17480559688768) (lf 14177456166022) (lf 14177456166022)) (node (lf 33468804761) (lf 7473269960645704) (lf 33468804761) (lf 33468804761)) (node (lf 42571) (lf 16240655521834) (lf 42571) (lf 42571)) (lf 200969)) (node (node (lf 7612490269928596) (lf 14177439071248) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 99907) (lf 28357195790) (lf 99907) (lf 99907)) (node (lf 64344805) (lf 16795514234922) (lf 64344805) (lf 64344805)) (lf 201031)) (node (node (lf 93863) (lf 7050088977301528) (lf 93863) (lf 93863)) (node (lf 20747787) (lf 29978818616) (lf 20747787) (lf 20747787)) (lf 17075330639) (lf 207221))) (node (node (node (lf 9804456457) (lf 13424767036446) (lf 9804456457) (lf 9804456457)) (node (lf 98993) (lf 8950598866604086) (lf 98993) (lf 98993)) (node (lf 42519) (lf 6909212438330380) (lf 42519) (lf 42519)) (lf 13237654830231608)) (node (node (lf 11415071251) (lf 14595960645708) (lf 11415071251) (lf 11415071251)) (node (lf 16541227) (lf 8951014136257612) (lf 16541227) (lf 16541227)) (node (lf 25475669) (lf 31193120872) (lf 25475669) (lf 25475669)) (lf 199957)) (node (node (lf 42281613) (lf 14182002491408) (lf 42281613) (lf 42281613)) (node (lf 5840189336935760900) (lf 55394364) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62770855) (lf 26352846896) (lf 62770855) (lf 62770855)) (lf 216399)) (node (node (lf 48581257) (lf 8458288505067544) (lf 48581257) (lf 48581257)) (node (lf 31863445133) (lf 114236) (lf 31863445133) (lf 31863445133)) (lf 66969319) (lf 217471)))) (node (node (node (node (lf 75397) (lf 25787400208) (lf 75397) (lf 75397)) (node (lf 28595749) (lf 7190140077239326) (lf 28595749) (lf 28595749)) (node (lf 8389164252632262) (lf 21510518792) (lf 8389164252632262) (lf 8389164252632262)) (lf 32407659185)) (node (node (lf 53288587) (lf 14182432414774) (lf 53288587) (lf 53288587)) (node (lf 32797451412) (lf 7895069038252096) (lf 32797451412) (lf 32797451412)) (node (lf 126615) (lf 25538624526) (lf 126615) (lf 126615)) (lf 65923821)) (node (node (lf 6565383) (lf 17483252431956) (lf 6565383) (lf 6565383)) (node (lf 34276212407) (lf 8953351672225876) (lf 34276212407) (lf 34276212407)) (node (lf 30257295520) (lf 54609956) (lf 30257295520) (lf 30257295520)) (lf 200999)) (node (node (lf 42286745) (lf 17482429013008) (lf 42286745) (lf 42286745)) (node (lf 60661447) (lf 16246160021542) (lf 60661447) (lf 60661447)) (node (lf 63296201) (lf 27968702524) (lf 63296201) (lf 63296201)) (lf 218465))) (node (node (node (lf 9705989) (lf 33328787472) (lf 9705989) (lf 9705989)) (node (lf 46487207) (lf 7895064474849310) (lf 46487207) (lf 46487207)) (node (lf 15421268400328) (lf 16245749504008) (lf 15421268400328) (lf 15421268400328)) (lf 65399509)) (node (node (lf 10611335695) (lf 14594341644352) (lf 10611335695) (lf 10611335695)) (node (lf 16257413687) (lf 8740318608402496) (lf 16257413687) (lf 16257413687)) (node (lf 56994457) (lf 11704364717092) (lf 56994457) (lf 56994457)) (lf 8989227831901374)) (node (node (lf 3361483273) (lf 13764315328528) (lf 3361483273) (lf 3361483273)) (node (lf 21998972991544) (lf 28356671500) (lf 21998972991544) (lf 21998972991544)) (node (lf 100003) (lf 23935345706) (lf 100003) (lf 100003)) (lf 211265)) (node (node (lf 85667) (lf 8455127409114136) (lf 85667) (lf 85667)) (node (lf 31327621769) (lf 28374556720) (lf 31327621769) (lf 31327621769)) (node (lf 121453) (lf 31189946436) (lf 121453) (lf 121453)) (lf 203119))) (node (node (node (lf 10228231) (lf 14044985595928) (lf 10228231) (lf 10228231)) (node (lf 62738063) (lf 7050093003833398) (lf 62738063) (lf 62738063)) (node (lf 6128138514200037396) (lf 22316862476) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65400503)) (node (node (lf 6581131785) (lf 14595423774792) (lf 6581131785) (lf 6581131785)) (node (lf 94873) (lf 8951013599386696) (lf 94873) (lf 94873)) (node (lf 38427) (lf 46219312) (lf 38427) (lf 38427)) (lf 198925)) (node (node (lf 79387) (lf 17063668104208) (lf 79387) (lf 79387)) (node (lf 101059) (lf 16247764342798) (lf 101059) (lf 101059)) (node (lf 62245541) (lf 31988440106) (lf 62245541) (lf 62245541)) (lf 213321)) (node (node (lf 60649127) (lf 7894513913724952) (lf 60649127) (lf 60649127)) (node (lf 54367883) (lf 28369779772) (lf 54367883) (lf 54367883)) (lf 12886153764588622) (lf 214393))) (node (node (node (lf 52761223) (lf 13770109259806) (lf 52761223) (lf 52761223)) (node (lf 91699) (lf 8950873744513078) (lf 91699) (lf 91699)) (node (lf 36375) (lf 14319994570764) (lf 36375) (lf 36375)) (lf 33485089465)) (node (node (lf 18977855382532) (lf 17482160576547) (lf 18977855382532) (lf 18977855382532)) (node (lf 11056284949304346) (lf 8951426453121100) (lf 11056284949304346) (lf 11056284949304346)) (node (lf 48719) (lf 60899432) (lf 48719) (lf 48719)) (lf 211225)) (node (node (lf 40446092) (lf 17068231524368) (lf 40446092) (lf 40446092)) (node (lf 30791801541) (lf 31733923948) (lf 30791801541) (lf 30791801541)) (node (lf 16270021221) (lf 32795322416) (lf 16270021221) (lf 16270021221)) (lf 212309)) (node (node (lf 61170313) (lf 7895475986406424) (lf 61170313) (lf 61170313)) (node (lf 31863442061) (lf 58555454) (lf 31863442061) (lf 31863442061)) (lf 123505) (lf 26212320792)))) (node (node (node (node (lf 83591) (lf 27423184912) (lf 83591) (lf 83591)) (node (lf 16015909) (lf 8738252460682270) (lf 16015909) (lf 16015909)) (node (lf 8389164117101710) (lf 6907425195051016) (lf 8389164117101710) (lf 8389164117101710)) (lf 6669628066400871474)) (node (node (lf 72205) (lf 15417615615542) (lf 72205) (lf 72205)) (node (lf 7664854567) (lf 7473131447949376) (lf 7664854567) (lf 7664854567)) (node (lf 23374409) (lf 54598670) (lf 23374409) (lf 23374409)) (lf 65661164)) (node (node (lf 14433815) (lf 17484854656096) (lf 14433815) (lf 14433815)) (node (lf 50163359) (lf 8953903038656608) (lf 50163359) (lf 50163359)) (node (lf 6381115388755739682) (lf 6204154091426854) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 212269)) (node (node (lf 30241275545) (lf 17483234322448) (lf 30241275545) (lf 30241275545)) (node (lf 9816541705) (lf 28374553642) (lf 9816541705) (lf 9816541705)) (node (lf 29153899) (lf 31729965116) (lf 29153899) (lf 29153899)) (lf 200035))) (node (node (node (lf 18106885) (lf 34134096912) (lf 18106885) (lf 18106885)) (node (lf 50160295) (lf 7473126884546590) (lf 50160295) (lf 50160295)) (node (lf 16522794080456) (lf 31979527176) (lf 16522794080456) (lf 16522794080456)) (lf 125653)) (node (node (lf 9505144613639174) (lf 15418957792832) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 50688695) (lf 8952249476235328) (lf 50688695) (lf 50688695)) (node (lf 65385161) (lf 16239850215460) (lf 65385161) (lf 65385161)) (lf 204035)) (node (node (lf 9857679021583380) (lf 15413589061648) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25954185889) (lf 14526153000972) (lf 25954185889) (lf 25954185889)) (node (lf 27576901) (lf 16240641865770) (lf 27576901) (lf 27576901)) (lf 220481)) (node (node (lf 20079518696452) (lf 7049401782529048) (lf 20079518696452) (lf 20079518696452)) (node (lf 8177644761352328) (lf 16247773255728) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12814822679300172) (lf 60924008) (lf 12814822679300172) (lf 12814822679300172)) (lf 213361))) (node (node (node (lf 18632199) (lf 15419375140888) (lf 18632199) (lf 18632199)) (node (lf 16378902432910) (lf 7894517940256822) (lf 16378902432910) (lf 16378902432910)) (node (lf 14872050501780) (lf 22853735436) (lf 14872050501780) (lf 14872050501780)) (lf 66973367)) (node (node (lf 18698144585736) (lf 15420057501768) (lf 18698144585736) (lf 18698144585736)) (node (lf 65372857) (lf 8951425916250184) (lf 65372857) (lf 65372857)) (node (lf 114331) (lf 54607932) (lf 114331) (lf 114331)) (lf 206095)) (node (node (lf 81563) (lf 14043220831248) (lf 81563) (lf 81563)) (node (lf 11428729413) (lf 15349983509524) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 24742228016) (lf 118375) (lf 118375)) (lf 212301)) (node (node (lf 43862665) (lf 7261744967225368) (lf 43862665) (lf 43862665)) (node (lf 14654151237) (lf 31193878588) (lf 14654151237) (lf 14654151237)) (lf 32409243343) (lf 221561))) (node (node (node (lf 52769417) (lf 15415081746462) (lf 52769417) (lf 52769417)) (node (lf 63794867) (lf 7895892329801782) (lf 63794867) (lf 63794867)) (node (lf 114393) (lf 31175266316) (lf 114393) (lf 114393)) (lf 8777846451450040)) (node (node (lf 55913107) (lf 14596229081166) (lf 55913107) (lf 55913107)) (node (lf 17071671) (lf 8953350598484044) (lf 17071671) (lf 17071671)) (node (lf 114383) (lf 14316511188004) (lf 114383) (lf 114383)) (lf 220441)) (node (node (lf 10069198377858070) (lf 14595394670608) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8036082504795268) (lf 14523474927652) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12674634408839240) (lf 27965552696) (lf 12674634408839240) (lf 12674634408839240)) (lf 214359)) (node (node (lf 15967658264712) (lf 7895888303269912) (lf 15967658264712) (lf 15967658264712)) (node (lf 16245364197516) (lf 31999238254) (lf 16245364197516) (lf 16245364197516)) (lf 25303962933352) (lf 34142485539)))) (node (node (node (node (lf 99979) (lf 28496930832) (lf 99979) (lf 99979)) (node (lf 28604977) (lf 7261196016713758) (lf 28604977) (lf 28604977)) (node (lf 30253883081) (lf 14316503847944) (lf 30253883081) (lf 30253883081)) (lf 16271074901)) (node (node (lf 20191749) (lf 17068650459190) (lf 20191749) (lf 20191749)) (node (lf 6697699689188502) (lf 8950875086690368) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 31769177) (lf 11703824700436) (lf 31769177) (lf 31769177)) (lf 13449173917023294)) (node (node (lf 48050839) (lf 17487002139760) (lf 48050839) (lf 48050839)) (node (lf 17480567057566) (lf 14518905216012) (lf 17480567057566) (lf 17480567057566)) (node (lf 117443) (lf 27960834086) (lf 117443) (lf 117443)) (lf 219447)) (node (node (lf 59081377) (lf 17074673999888) (lf 59081377) (lf 59081377)) (node (lf 11546531175368712) (lf 58545194) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 65919723) (lf 62446652) (lf 65919723) (lf 65919723)) (lf 201065))) (node (node (node (lf 51712645) (lf 12528862129176) (lf 51712645) (lf 51712645)) (node (lf 62750385) (lf 7895889108576286) (lf 62750385) (lf 62750385)) (node (lf 42515) (lf 5992632050796556) (lf 42515) (lf 42515)) (lf 31780455)) (node (node (lf 41754247) (lf 16518473614912) (lf 41754247) (lf 41754247)) (node (lf 50688695) (lf 7262026287585352) (lf 50688695) (lf 50688695)) (node (lf 48733) (lf 12667242704938) (lf 48733) (lf 48733)) (lf 209815)) (node (node (lf 21649239701) (lf 12528165338128) (lf 21649239701) (lf 21649239701)) (node (lf 25953923232) (lf 55384076) (lf 25953923232) (lf 25953923232)) (node (lf 30722629) (lf 14320002435114) (lf 30722629) (lf 30722629)) (lf 202053)) (node (node (lf 20210784158726) (lf 7893826718952472) (lf 20210784158726) (lf 20210784158726)) (node (lf 20748875) (lf 28366633010) (lf 20748875) (lf 20748875)) (node (lf 63298253) (lf 31736256616) (lf 63298253) (lf 63298253)) (lf 219505))) (node (node (node (lf 70153) (lf 16518886776856) (lf 70153) (lf 70153)) (node (lf 17064465) (lf 7261748993757238) (lf 17064465) (lf 17064465)) (node (lf 45639) (lf 23927481356) (lf 45639) (lf 45639)) (lf 16271600233)) (node (node (lf 39660179) (lf 17069324955720) (lf 39660179) (lf 39660179)) (node (lf 16546347) (lf 8953350061613128) (lf 16546347) (lf 16546347)) (node (lf 128715) (lf 49889342) (lf 128715) (lf 128715)) (lf 216337)) (node (node (lf 41760395) (lf 17066889341968) (lf 41760395) (lf 41760395)) (node (lf 13578312261) (lf 28366159920) (lf 13578312261) (lf 13578312261)) (node (lf 29150759) (lf 16241447172144) (lf 29150759) (lf 29150759)) (lf 221517)) (node (node (lf 61165193) (lf 8739488605966360) (lf 61165193) (lf 61165193)) (node (lf 11688643591178252) (lf 32804497468) (lf 11688643591178252) (lf 11688643591178252)) (lf 63299279) (lf 210303))) (node (node (node (lf 11278859) (lf 17064349200414) (lf 11278859) (lf 11278859)) (node (lf 64317093) (lf 8741141899952182) (lf 64317093) (lf 64317093)) (node (lf 108231) (lf 12665895809038) (lf 108231) (lf 108231)) (lf 65147)) (node (node (lf 40184453) (lf 17482447125582) (lf 40184453) (lf 40184453)) (node (lf 17062723127) (lf 8951426721556558) (lf 17062723127) (lf 17062723127)) (node (lf 24202299619416) (lf 8315628480913444) (lf 24202299619416) (lf 24202299619416)) (lf 217375)) (node (node (lf 25677872791) (lf 17481623703568) (lf 25677872791) (lf 25677872791)) (node (lf 27038279) (lf 14525353983012) (lf 27038279) (lf 27038279)) (node (lf 65393383) (lf 26354944056) (lf 65393383) (lf 65393383)) (lf 212315)) (node (node (lf 22027) (lf 8459662894612504) (lf 22027) (lf 22027)) (node (lf 11759152057324614) (lf 64077428) (lf 11759152057324614) (lf 11759152057324614)) (lf 32409246441) (lf 21918923792))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26220194832) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 28598827) (lf 8953893374980120) (lf 28598827) (lf 28598827)) (node (lf 32132931275) (lf 18826139656) (lf 32132931275) (lf 32132931275)) (lf 32408720081)) (node (node (lf 53287563) (lf 13768365740086) (lf 53287563) (lf 53287563)) (node (lf 64309909) (lf 7191381591232576) (lf 64309909) (lf 64309909)) (node (lf 114327) (lf 23659569166) (lf 114327) (lf 114327)) (lf 128747)) (node (node (lf 77335) (lf 17483234322467) (lf 77335) (lf 77335)) (node (lf 17062194719) (lf 8741145926484052) (lf 17062194719) (lf 17062194719)) (node (lf 30255981217) (lf 43022372) (lf 30255981217) (lf 30255981217)) (lf 204069)) (node (node (lf 7824008820896910) (lf 17482160576528) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 54366919) (lf 58542116) (lf 54366919) (lf 54366919)) (node (lf 61197001) (lf 31992110136) (lf 61197001) (lf 61197001)) (lf 213345))) (node (node (node (lf 5509637) (lf 32255041552) (lf 5509637) (lf 5509637)) (node (lf 28604941) (lf 8950045889560606) (lf 28604941) (lf 28604941)) (node (lf 32405562061) (lf 25537051656) (lf 32405562061) (lf 32405562061)) (lf 65399539)) (node (node (lf 73231) (lf 14044996081728) (lf 73231) (lf 73231)) (node (lf 8668436843023510) (lf 8951012525644864) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59093717) (lf 24734887956) (lf 59093717) (lf 59093717)) (lf 17557085600958)) (node (node (lf 48049799) (lf 10878086295568) (lf 48049799) (lf 48049799)) (node (lf 8740172337) (lf 15348102357004) (lf 8740172337) (lf 8740172337)) (node (lf 124651) (lf 14317318070314) (lf 124651) (lf 124651)) (lf 212283)) (node (node (lf 22051) (lf 7188490004479000) (lf 22051) (lf 22051)) (node (lf 28104297097) (lf 29976721456) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 15970887323716) (lf 62772907) (lf 62772907)) (lf 200045))) (node (node (node (lf 51718789) (lf 13426107645976) (lf 51718789) (lf 51718789)) (node (lf 62750379) (lf 8742238190362654) (lf 62750379) (lf 62750379)) (node (lf 109141) (lf 8314800625960972) (lf 109141) (lf 109141)) (lf 65400563)) (node (node (lf 2285640201) (lf 17480969944128) (lf 2285640201) (lf 2285640201)) (node (lf 99001) (lf 7895482428857416) (lf 99001) (lf 99001)) (node (lf 63059) (lf 44646442) (lf 63059) (lf 63059)) (lf 201993)) (node (node (lf 7612489329617032) (lf 14589757504528) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 35395) (lf 29967808526) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 54613034) (lf 61196997) (lf 61196997)) (lf 206151)) (node (node (lf 85639) (lf 7190826466705432) (lf 85639) (lf 85639)) (node (lf 54368971) (lf 15349992946744) (lf 54368971) (lf 54368971)) (lf 17074804303) (lf 203659))) (node (node (node (lf 9293624183622660) (lf 13216058474526) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 123569) (lf 7473130105772086) (lf 123569) (lf 123569)) (node (lf 48711) (lf 8175849842965516) (lf 48711) (lf 48711)) (lf 6777679273082794040)) (node (node (lf 11415071237) (lf 15420594372684) (lf 11415071237) (lf 11415071237)) (node (lf 16541211) (lf 7895895282591820) (lf 16541211) (lf 16541211)) (node (lf 25475661) (lf 31998427246) (lf 25475661) (lf 25475661)) (lf 205077)) (node (node (lf 21515282572) (lf 14594320924688) (lf 21515282572) (lf 21515282572)) (node (lf 28642218693) (lf 58540092) (lf 28642218693) (lf 28642218693)) (node (lf 8671741968485542) (lf 54616112) (lf 8671741968485542) (lf 8671741968485542)) (lf 218447)) (node (node (lf 61174437) (lf 8739763483875352) (lf 61174437) (lf 61174437)) (node (lf 31864494789) (lf 28374563902) (lf 31864494789) (lf 31864494789)) (lf 62770895) (lf 219519)))) (node (node (node (node (lf 83589) (lf 26222821392) (lf 83589) (lf 83589)) (node (lf 16012813) (lf 7471615056047134) (lf 16012813) (lf 16012813)) (node (lf 7825252091006094) (lf 16376746007560) (lf 7825252091006094) (lf 7825252091006094)) (lf 8495820645179568)) (node (node (lf 44906123) (lf 14594749278262) (lf 44906123) (lf 44906123)) (node (lf 32795871380) (lf 8458018995867712) (lf 32795871380) (lf 32795871380)) (node (lf 8670640303869078) (lf 14319995095054) (lf 8670640303869078) (lf 8670640303869078)) (lf 65661164)) (node (node (lf 14430743) (lf 16522781974624) (lf 14430743) (lf 14430743)) (node (lf 50691743) (lf 8953901428043860) (lf 50691743) (lf 50691743)) (node (lf 30257291424) (lf 31181557796) (lf 30257291424) (lf 30257291424)) (lf 202023)) (node (node (lf 50676383) (lf 15421642156048) (lf 50676383) (lf 50676383)) (node (lf 54365831) (lf 15348110221354) (lf 54365831) (lf 54365831)) (node (lf 65393353) (lf 15969252575292) (lf 65393353) (lf 65393353)) (lf 220075))) (node (node (node (lf 18094597) (lf 33317488144) (lf 18094597) (lf 18094597)) (node (lf 50160299) (lf 8458014432464926) (lf 50160299) (lf 50160299)) (node (lf 16520780028104) (lf 54595592) (lf 16520780028104) (lf 16520780028104)) (lf 127733)) (node (node (lf 10611334667) (lf 14594751899712) (lf 10611334667) (lf 10611334667)) (node (lf 16255315481) (lf 8951424842508352) (lf 16255315481) (lf 16255315481)) (node (lf 59093705) (lf 12116681580580) (lf 59093705) (lf 59093705)) (lf 197891)) (node (node (lf 7656974857) (lf 14039194284048) (lf 7656974857) (lf 7656974857)) (node (lf 21998972991536) (lf 29967284236) (lf 21998972991536) (lf 21998972991536)) (node (lf 8530729332999330) (lf 14318391816234) (lf 8530729332999330) (lf 8530729332999330)) (lf 215361)) (node (node (lf 87715) (lf 8736602387921944) (lf 87715) (lf 87715)) (node (lf 8177645701663940) (lf 29985169456) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15195231821) (lf 31726819396) (lf 15195231821) (lf 15195231821)) (lf 205711))) (node (node (node (lf 18616839) (lf 14182424550424) (lf 18616839) (lf 18616839)) (node (lf 62750351) (lf 7190830493237302) (lf 62750351) (lf 62750351)) (node (lf 6128983214411523092) (lf 6204150601765900) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66973427)) (node (node (lf 18693983049736) (lf 15420031537187) (lf 18693983049736) (lf 18693983049736)) (node (lf 127673) (lf 7895894745720904) (lf 127673) (lf 127673)) (node (lf 63003) (lf 23932729394) (lf 63003) (lf 63003)) (lf 199949)) (node (node (lf 15899) (lf 17475986537488) (lf 15899) (lf 15899)) (node (lf 102083) (lf 58530830) (lf 102083) (lf 102083)) (node (lf 64342725) (lf 12255704933424) (lf 64342725) (lf 64342725)) (lf 214345)) (node (node (lf 48057991) (lf 8457463871340568) (lf 48057991) (lf 48057991)) (node (lf 8247326714725514) (lf 29980392508) (lf 8247326714725514) (lf 8247326714725514)) (lf 34288819947) (lf 215971))) (node (node (node (lf 40178309) (lf 14044987168798) (lf 40178309) (lf 40178309)) (node (lf 30174771) (lf 8458429970553910) (lf 30174771) (lf 30174771)) (node (lf 60951) (lf 26343409676) (lf 60951) (lf 60951)) (lf 17144231350488)) (node (node (lf 18977856170500) (lf 17482170301516) (lf 18977856170500) (lf 18977856170500)) (node (lf 11056284946682906) (lf 8459669873934412) (lf 11056284946682906) (lf 11056284946682906)) (node (lf 65119) (lf 62472302) (lf 65119) (lf 65119)) (lf 214297)) (node (node (lf 42018956) (lf 17480549957648) (lf 42018956) (lf 42018956)) (node (lf 28642216581) (lf 114336) (lf 28642216581) (lf 28642216581)) (node (lf 16270021193) (lf 46692402) (lf 16270021193) (lf 16270021193)) (lf 214357)) (node (node (lf 12668049639560) (lf 8458425944022040) (lf 12668049639560) (lf 12668049639560)) (node (lf 16245767640260) (lf 28374566980) (lf 16245767640260) (lf 16245767640260)) (lf 15195757161) (lf 26213893662)))) (node (node (node (node (lf 99975) (lf 27400373776) (lf 99975) (lf 99975)) (node (lf 12864013) (lf 8949358694788126) (lf 12864013) (lf 12864013)) (node (lf 28105874121) (lf 22047377416) (lf 28105874121) (lf 28105874121)) (lf 64349875)) (node (node (lf 10339228171) (lf 15419383005238) (lf 10339228171) (lf 10339228171)) (node (lf 5588619561984091158) (lf 7895343916161088) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765077) (lf 8389842563551246) (lf 31765077) (lf 31765077)) (lf 125164)) (node (node (lf 40185491) (lf 17484863044704) (lf 40185491) (lf 40185491)) (node (lf 66944695) (lf 8953905186140272) (lf 66944695) (lf 66944695)) (node (lf 118501) (lf 14316511712294) (lf 118501) (lf 118501)) (lf 197939)) (node (node (lf 30249665183) (lf 16522768597008) (lf 30249665183) (lf 30249665183)) (node (lf 14112034313) (lf 29985166378) (lf 14112034313) (lf 14112034313)) (node (lf 28628523) (lf 106556) (lf 28628523) (lf 28628523)) (lf 207203))) (node (node (node (lf 37032581) (lf 34124367376) (lf 37032581) (lf 37032581)) (node (lf 46485135) (lf 8739764289181726) (lf 46485135) (lf 46485135)) (node (lf 43603) (lf 6694807669316620) (lf 43603) (lf 43603)) (lf 126583)) (node (node (lf 41754251) (lf 15419385626688) (lf 41754251) (lf 41754251)) (node (lf 94903) (lf 8742242753765440) (lf 94903) (lf 94903)) (node (lf 56988313) (lf 43073572) (lf 56988313) (lf 56988313)) (lf 206083)) (node (node (lf 5047131659050690568) (lf 16513104883728) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25954181793) (lf 15971275296780) (lf 25954181793) (lf 25954181793)) (node (lf 27576869) (lf 44595242) (lf 27576869) (lf 27576869)) (lf 222127)) (node (node (lf 84613) (lf 7190139271932952) (lf 84613) (lf 84613)) (node (lf 8177645701663880) (lf 16795918460976) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 63298283) (lf 61972588) (lf 63298283) (lf 63298283)) (lf 215409))) (node (node (node (lf 37556871) (lf 16513104889368) (lf 37556871) (lf 37556871)) (node (lf 16380783056014) (lf 8457467897872438) (lf 16380783056014) (lf 16380783056014)) (node (lf 16796599297172) (lf 12113434140684) (lf 16796599297172) (lf 16796599297172)) (lf 64868023)) (node (node (lf 75283) (lf 16519560749128) (lf 75283) (lf 75283)) (node (lf 33470902937) (lf 8741144315871304) (lf 33470902937) (lf 33470902937)) (node (lf 108235) (lf 31717382204) (lf 108235) (lf 108235)) (lf 211217)) (node (node (lf 79507) (lf 14592978742288) (lf 79507) (lf 79507)) (node (lf 10353936901) (lf 28363014180) (lf 10353936901) (lf 10353936901)) (node (lf 29151847) (lf 13080339183664) (lf 29151847) (lf 29151847)) (lf 215373)) (node (node (lf 61165221) (lf 7472851201331224) (lf 61165221) (lf 61165221)) (node (lf 14649952781) (lf 31730751548) (lf 14649952781) (lf 14649952781)) (lf 63299303) (lf 199555))) (node (node (node (lf 13764332424324) (lf 15419376713758) (lf 13764332424324) (lf 13764332424324)) (node (lf 16654588003474) (lf 8458842287417398) (lf 16654588003474) (lf 16654588003474)) (node (lf 111303) (lf 31712139276) (lf 111303) (lf 111303)) (lf 17144228196536)) (node (node (lf 40184453) (lf 15420862808142) (lf 40184453) (lf 40184453)) (node (lf 17071647) (lf 8953900354302028) (lf 17071647) (lf 17071647)) (node (lf 130783) (lf 8315216164049956) (lf 130783) (lf 130783)) (lf 210207)) (node (node (lf 10069198377858062) (lf 15420031537168) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8036632260609156) (lf 15348108648484) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33483510503) (lf 48265272) (lf 33483510503) (lf 33483510503)) (lf 217431)) (node (node (lf 15967660887176) (lf 8458838260885528) (lf 15967660887176) (lf 15967660887176)) (node (lf 16245767637132) (lf 108240) (lf 16245767637132) (lf 16245767637132)) (lf 25303962933296) (lf 21917347856)))) (node (node (node (node (lf 99987) (lf 28505319440) (lf 99987) (lf 99987)) (node (lf 28598797) (lf 7472302250819614) (lf 28598797) (lf 28598797)) (node (lf 32401366729) (lf 22852686856) (lf 32401366729) (lf 32401366729)) (lf 16271067733)) (node (node (lf 9434636550935556) (lf 17480967322678) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8668436978558118) (lf 7473268886903872) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473561) (lf 11427313110036) (lf 25473561) (lf 25473561)) (lf 13449173914926142)) (node (node (lf 41758355) (lf 17487010528368) (lf 41758355) (lf 41758355)) (node (lf 98881) (lf 29972568076) (lf 98881) (lf 98881)) (node (lf 120551) (lf 43546662) (lf 120551) (lf 120551)) (lf 198969)) (node (node (lf 30249665177) (lf 17486992433168) (lf 30249665177) (lf 30249665177)) (node (lf 11547632701049864) (lf 14523746509872) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 62248651) (lf 64022588) (lf 62248651) (lf 62248651)) (lf 202089))) (node (node (node (lf 39131781) (lf 13424765463576) (lf 39131781) (lf 39131781)) (node (lf 62743183) (lf 8740314044999710) (lf 62743183) (lf 62743183)) (node (lf 109267) (lf 6203738284902412) (lf 109267) (lf 109267)) (lf 31780407)) (node (node (lf 27824823943) (lf 16518897262656) (lf 27824823943) (lf 27824823943)) (node (lf 33470902967) (lf 7473132521691208) (lf 33470902967) (lf 33470902967)) (node (lf 47691) (lf 22858987562) (lf 47691) (lf 47691)) (lf 220075)) (node (node (lf 21649238665) (lf 13215362726928) (lf 21649238665) (lf 21649238665)) (node (lf 25953919136) (lf 58529804) (lf 25953919136) (lf 25953919136)) (node (lf 30722597) (lf 26351274026) (lf 30722597) (lf 30722597)) (lf 204101)) (node (node (lf 20217230544418) (lf 8456776676568088) (lf 20217230544418) (lf 20217230544418)) (node (lf 28088907) (lf 15349991373874) (lf 28088907) (lf 28088907)) (node (lf 62245581) (lf 32004693096) (lf 62245581) (lf 62245581)) (lf 210291))) (node (node (node (lf 9802355207) (lf 17068642594840) (lf 9802355207) (lf 9802355207)) (node (lf 29655601) (lf 7895067696074806) (lf 29655601) (lf 29655601)) (node (lf 61017) (lf 24732790796) (lf 61017) (lf 61017)) (lf 16271069753)) (node (node (lf 47000211) (lf 17481633430600) (lf 47000211) (lf 47000211)) (node (lf 16016939) (lf 8953899817431112) (lf 16016939) (lf 16016939)) (node (lf 104091) (lf 27968749636) (lf 104091) (lf 104091)) (lf 220433)) (node (node (lf 42284693) (lf 17479207775248) (lf 42284693) (lf 42284693)) (node (lf 11428727301) (lf 29976772656) (lf 11428727301) (lf 11428727301)) (node (lf 27037223) (lf 16378886649904) (lf 27037223) (lf 27037223)) (lf 210255)) (node (node (lf 48587429) (lf 8950594840072216) (lf 48587429) (lf 48587429)) (node (lf 11688645605233676) (lf 42556) (lf 11688645605233676) (lf 11688645605233676)) (lf 34288293583) (lf 211867))) (node (node (node (lf 11279883) (lf 17068644167710) (lf 11279883) (lf 11279883)) (node (lf 64317077) (lf 8952248134058038) (lf 64317077) (lf 64317077)) (node (lf 126675) (lf 15964430716942) (lf 126675) (lf 126675)) (lf 63091)) (node (node (lf 76421) (lf 15421659725908) (lf 76421) (lf 76421)) (node (lf 17062723103) (lf 8741145121177678) (lf 17062723103) (lf 17062723103)) (node (lf 24202299619416) (lf 23665336356) (lf 24202299619416) (lf 24202299619416)) (lf 218399)) (node (node (lf 25677872783) (lf 14595931543568) (lf 25677872783) (lf 25677872783)) (node (lf 19172871) (lf 15349987703844) (lf 19172871) (lf 19172871)) (node (lf 61198025) (lf 15970884177976) (lf 61198025) (lf 61198025)) (lf 218459)) (node (node (lf 31451858058) (lf 8741137873420312) (lf 31451858058) (lf 31451858058)) (node (lf 11758050531118094) (lf 6202088480577544) (lf 11758050531118094) (lf 11758050531118094)) (lf 32409246417) (lf 21223980048))))) (node (node (node (node (node (lf 69253) (lf 25786598928) (lf 69253) (lf 69253)) (node (lf 16012837) (lf 6767927609027614) (lf 16012837) (lf 16012837)) (node (lf 32132931215) (lf 19094576136) (lf 32132931215) (lf 32132931215)) (lf 32408720049)) (node (node (lf 40705675) (lf 13770115551286) (lf 40705675) (lf 40705675)) (node (lf 24742807700) (lf 7261750335934528) (lf 24742807700) (lf 24742807700)) (node (lf 126663) (lf 27954542606) (lf 126663) (lf 126663)) (lf 66975475)) (node (node (lf 6565395) (lf 17483244043348) (lf 6565395) (lf 6565395)) (node (lf 50691767) (lf 8952252160589908) (lf 50691767) (lf 50691767)) (node (lf 30257295568) (lf 26349701156) (lf 30257295568) (lf 30257295568)) (lf 208165)) (node (node (lf 7824008820894862) (lf 14596199980048) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 60658375) (lf 14523475451942) (lf 60658375) (lf 60658375)) (node (lf 33483510473) (lf 32797419576) (lf 33483510473) (lf 33483510473)) (lf 215393))) (node (node (node (lf 9703941) (lf 32241649168) (lf 9703941) (lf 9703941)) (node (lf 10562739783616524) (lf 7261745772531742) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 32405562057) (lf 26342361096) (lf 32405562057) (lf 32405562057)) (lf 125683)) (node (node (lf 4165213707) (lf 14182024780864) (lf 4165213707) (lf 4165213707)) (node (lf 94777) (lf 7895893671979072) (lf 94777) (lf 94777)) (node (lf 56994505) (lf 38828052) (lf 56994505) (lf 56994505)) (lf 17557083503806)) (node (node (lf 6414433838244998) (lf 12527360028688) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 11263474171670576) (lf 14523737072652) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 120515) (lf 8315629286219818) (lf 120515) (lf 120515)) (lf 219451)) (node (node (lf 26147) (lf 7469964983286808) (lf 26147) (lf 26147)) (node (lf 31325522569) (lf 15349990849584) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 16245765232708) (lf 65918635) (lf 65918635)) (lf 197999))) (node (node (node (lf 51726981) (lf 13765812719640) (lf 51726981) (lf 51726981)) (node (lf 62740111) (lf 8953344424468510) (lf 62740111) (lf 62740111)) (node (lf 15725791765) (lf 22048425996) (lf 15725791765) (lf 15725791765)) (lf 66974455)) (node (node (lf 6581132813) (lf 14045667956808) (lf 6581132813) (lf 6581132813)) (node (lf 50688665) (lf 8458432386473032) (lf 50688665) (lf 50688665)) (node (lf 42523) (lf 23664293936) (lf 42523) (lf 42523)) (lf 206089)) (node (node (lf 7612490269928584) (lf 15414394371088) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 36419) (lf 15349981936654) (lf 36419) (lf 36419)) (node (lf 64346853) (lf 31183130666) (lf 64346853) (lf 64346853)) (lf 209223)) (node (node (lf 118439) (lf 7261195211407384) (lf 118439) (lf 118439)) (node (lf 53843595) (lf 16246164740152) (lf 53843595) (lf 53843595)) (lf 17074802255) (lf 211321))) (node (node (node (lf 40178311) (lf 13426109218846) (lf 40178311) (lf 40178311)) (node (lf 63275697) (lf 7895342573983798) (lf 63275697) (lf 63275697)) (node (lf 48663) (lf 8386956077071372) (lf 48663) (lf 48663)) (lf 13237654827085880)) (node (node (lf 18969802318852) (lf 16520106008652) (lf 18969802318852) (lf 18969802318852)) (node (lf 32276019) (lf 8458845240207436) (lf 32276019) (lf 32276019)) (node (lf 24422989) (lf 106656) (lf 24422989) (lf 24422989)) (lf 206101)) (node (node (lf 42022036) (lf 15418957791248) (lf 42022036) (lf 42022036)) (node (lf 30791799493) (lf 29980442686) (lf 30791799493) (lf 30791799493)) (node (lf 119401) (lf 31184703536) (lf 119401) (lf 119401)) (lf 221519)) (node (node (lf 61164169) (lf 8950869717981208) (lf 61164169) (lf 61164169)) (node (lf 28105345677) (lf 15972899016766) (lf 28105345677) (lf 28105345677)) (lf 66969295) (lf 221567)))) (node (node (node (node (lf 99973) (lf 26862454288) (lf 99973) (lf 99973)) (node (lf 28604971) (lf 7893827524258846) (lf 28604971) (lf 28604971)) (node (lf 8389164252632206) (lf 42012680) (lf 8389164252632206) (lf 8389164252632206)) (lf 16593398636720)) (node (node (lf 53302923) (lf 15417615608867) (lf 53302923) (lf 53302923)) (node (lf 32797444244) (lf 8739493974675520) (lf 32797444244) (lf 32797444244)) (node (lf 111193) (lf 26343933966) (lf 111193) (lf 111193)) (lf 128244)) (node (node (lf 8138259) (lf 16522790363232) (lf 8138259) (lf 8138259)) (node (lf 66945727) (lf 8742247048732768) (lf 66945727) (lf 66945727)) (node (lf 52837) (lf 31718430756) (lf 52837) (lf 52837)) (lf 207143)) (node (node (lf 59064991) (lf 16521157978128) (lf 59064991) (lf 59064991)) (node (lf 60657287) (lf 29975148586) (lf 60657287) (lf 60657287)) (node (lf 8742248285587656) (lf 51415100) (lf 8742248285587656) (lf 8742248285587656)) (lf 221537))) (node (node (node (lf 9710085) (lf 33337176080) (lf 9710085) (lf 9710085)) (node (lf 46487183) (lf 8739489411272734) (lf 46487183) (lf 46487183)) (node (lf 16522794081484) (lf 31174217736) (lf 16522794081484) (lf 16522794081484)) (lf 65399525)) (node (node (lf 10611334663) (lf 15418957791267) (lf 10611334663) (lf 10611334663)) (node (lf 16257413657) (lf 8459668263321664) (lf 16257413657) (lf 16257413657)) (node (lf 65389273) (lf 22053681188) (lf 65389273) (lf 65389273)) (lf 199939)) (node (node (lf 9855475836790792) (lf 14176633761808) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 21998972989488) (lf 14525347691532) (lf 21998972989488) (lf 21998972989488)) (node (lf 28627557) (lf 24740655146) (lf 28627557) (lf 28627557)) (lf 217409)) (node (node (lf 91811) (lf 8947708622027800) (lf 91811) (lf 91811)) (node (lf 7614145052117128) (lf 15971284734000) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195228749) (lf 31995255876) (lf 15195228749) (lf 15195228749)) (lf 209263))) (node (node (node (lf 10231303) (lf 14594741413912) (lf 10231303) (lf 10231303)) (node (lf 13080367549582) (lf 7261199237939254) (lf 13080367549582) (lf 13080367549582)) (node (lf 32939281045) (lf 11701117277196) (lf 32939281045) (lf 32939281045)) (lf 64874167)) (node (node (lf 18698144586764) (lf 15420049113160) (lf 18698144586764) (lf 18698144586764)) (node (lf 65368729) (lf 8458844703336520) (lf 65368729) (lf 65368729)) (node (lf 6237280849675981850) (lf 13080633310258) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 203021)) (node (node (lf 13843) (lf 13218583964688) (lf 13843) (lf 13843)) (node (lf 104131) (lf 14523470733332) (lf 104131) (lf 104131)) (node (lf 64342693) (lf 23936918576) (lf 64342693) (lf 64342693)) (lf 216393)) (node (node (lf 60649127) (lf 8738938850148376) (lf 60649127) (lf 60649127)) (node (lf 105037) (lf 28371355708) (lf 105037) (lf 105037)) (lf 63299307) (lf 217465))) (node (node (node (lf 27017941637) (lf 14182426123294) (lf 27017941637) (lf 27017941637)) (node (lf 10774259140674578) (lf 8739904949361718) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6165082517612825622) (lf 15970872643596) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17144231350456)) (node (node (lf 40184467) (lf 17482160576579) (lf 40184467) (lf 40184467)) (node (lf 33341) (lf 8741144852742220) (lf 33341) (lf 33341)) (node (lf 48671) (lf 6204153822991396) (lf 48671) (lf 48671)) (lf 217369)) (node (node (lf 81439) (lf 14045636759568) (lf 81439) (lf 81439)) (node (lf 8036632798268098) (lf 14522669618212) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12674635349150820) (lf 31185227826) (lf 12674635349150820) (lf 12674635349150820)) (lf 217429)) (node (node (lf 15967660887204) (lf 8739900922829848) (lf 15967660887204) (lf 15967660887204)) (node (lf 14321218848908) (lf 55412804) (lf 14321218848908) (lf 14321218848908)) (lf 15195757105) (lf 26220194851)))) (node (node (node (node (lf 75403) (lf 27431573520) (lf 75403) (lf 75403)) (node (lf 28598821) (lf 7050089782607902) (lf 28598821) (lf 28598821)) (node (lf 30253883085) (lf 22315813896) (lf 30253883085) (lf 30253883085)) (lf 8813030826419378)) (node (node (lf 10339228165) (lf 16517144830006) (lf 10339228165) (lf 10339228165)) (node (lf 5588619149531696150) (lf 8458293873776704) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 23374361) (lf 31175790606) (lf 23374361) (lf 23374361)) (lf 130687)) (node (node (lf 41759383) (lf 17074693664880) (lf 41759383) (lf 41759383)) (node (lf 34275683999) (lf 14523467587592) (lf 34275683999) (lf 34275683999)) (node (lf 120549) (lf 6274935152992294) (lf 120549) (lf 120549)) (lf 210231)) (node (node (lf 50676377) (lf 17072526508048) (lf 50676377) (lf 50676377)) (node (lf 14112033289) (lf 16246161070122) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 60870716) (lf 29152811) (lf 29152811)) (lf 209251))) (node (node (node (lf 39129733) (lf 34142485520) (lf 39129733) (lf 39129733)) (node (lf 62743207) (lf 8950870523287582) (lf 62743207) (lf 62743207)) (node (lf 42563) (lf 19095624716) (lf 42563) (lf 42563)) (lf 31780467)) (node (node (lf 27824823947) (lf 16518473613347) (lf 27824823947) (lf 27824823947)) (node (lf 48590489) (lf 8953348987871296) (lf 48590489) (lf 48590489)) (node (lf 65385113) (lf 12117486886954) (lf 65385113) (lf 65385113)) (lf 207763)) (node (node (lf 9857679021583368) (lf 17062862794768) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 13288408703136) (lf 16246153205772) (lf 13288408703136) (lf 13288408703136)) (node (lf 28625477) (lf 6909216464862250) (lf 28625477) (lf 28625477)) (lf 198981)) (node (node (lf 117413) (lf 7260508016634904) (lf 117413) (lf 117413)) (node (lf 8177645701662856) (lf 55402544) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248653) (lf 62496878) (lf 62248653) (lf 62248653)) (lf 216433))) (node (node (node (lf 52236935) (lf 16514591809560) (lf 52236935) (lf 52236935)) (node (lf 16380783053966) (lf 8738942876680246) (lf 16380783053966) (lf 16380783053966)) (node (lf 16796195850388) (lf 8315625259687948) (lf 16796195850388) (lf 16796195850388)) (lf 8953906156129462)) (node (node (lf 13380115) (lf 16519569137736) (lf 13380115) (lf 13380115)) (node (lf 65368729) (lf 8952250549977160) (lf 65368729) (lf 65368729)) (node (lf 128723) (lf 81980) (lf 128723) (lf 128723)) (lf 213265)) (node (node (lf 79499) (lf 15417615608848) (lf 79499) (lf 79499)) (node (lf 13578310213) (lf 29973626916) (lf 13578310213) (lf 13578310213)) (node (lf 27577927) (lf 13492657616944) (lf 27577927) (lf 27577927)) (lf 216397)) (node (node (lf 46485129) (lf 7895063669542936) (lf 46485129) (lf 46485129)) (node (lf 11688645605233732) (lf 31733897276) (lf 11688645605233732) (lf 11688645605233732)) (lf 34288819919) (lf 201607))) (node (node (node (lf 71179) (lf 16514593382430) (lf 71179) (lf 71179)) (node (lf 48588453) (lf 8951423500331062) (lf 48588453) (lf 48588453)) (node (lf 126681) (lf 31980575756) (lf 126681) (lf 126681)) (lf 17143959761080)) (node (node (lf 78485) (lf 17070130262094) (lf 78485) (lf 78485)) (node (lf 33325631) (lf 7895895551027278) (lf 33325631) (lf 33325631)) (node (lf 114335) (lf 22860026916) (lf 114335) (lf 114335)) (lf 213279)) (node (node (lf 10069198377856014) (lf 16519547359248) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8036632797480068) (lf 28362962980) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407670473) (lf 6909218343910456) (lf 32407670473) (lf 32407670473)) (lf 218455)) (node (node (lf 15967660886152) (lf 8740313239693336) (lf 15967660886152) (lf 15967660886152)) (node (lf 106063) (lf 60931688) (lf 106063) (lf 106063)) (lf 25303962931248) (lf 20418670608)))) (node (node (node (node (lf 6836920372497540) (lf 30107549712) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 16009741) (lf 7894514719031326) (lf 16009741) (lf 16009741)) (node (lf 32405562063) (lf 12112897269768) (lf 32405562063) (lf 32405562063)) (lf 25579782202468)) (node (node (lf 53811851) (lf 13769707917376) (lf 53811851) (lf 53811851)) (node (lf 8668436978558102) (lf 7895481355115584) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 31765065) (lf 22318959636) (lf 31765065) (lf 31765065)) (lf 13449173378055230)) (node (node (lf 48049811) (lf 17488066179107) (lf 48049811) (lf 48049811)) (node (lf 8740698681) (lf 15346491738124) (lf 8740698681) (lf 8740698681)) (node (lf 124647) (lf 26350225446) (lf 124647) (lf 124647)) (lf 201017)) (node (node (lf 15418974878872) (lf 17488066179088) (lf 15418974878872) (lf 15418974878872)) (node (lf 11547632701048840) (lf 14524551819312) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 62248619) (lf 26356516926) (lf 62248619) (lf 62248619)) (lf 207209))) (node (node (node (lf 43326085) (lf 13214557423128) (lf 43326085) (lf 43326085)) (node (lf 50157223) (lf 8459663699918878) (lf 50157223) (lf 50157223)) (node (lf 108227) (lf 11288800413708) (lf 108227) (lf 108227)) (lf 33353331)) (node (node (lf 54337159) (lf 17068242825280) (lf 54337159) (lf 54337159)) (node (lf 48590489) (lf 8739769926326344) (lf 48590489) (lf 48590489)) (node (lf 63069) (lf 13079559568426) (lf 63069) (lf 63069)) (lf 222127)) (node (node (lf 6484940155332744) (lf 13765120637968) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 13288408703136) (lf 29972569102) (lf 13288408703136) (lf 13288408703136)) (node (lf 26511909) (lf 15970880507946) (lf 26511909) (lf 26511909)) (lf 206149)) (node (node (lf 20217226609670) (lf 8738251655375896) (lf 20217226609670) (lf 20217226609670)) (node (lf 20223499) (lf 16246163167282) (lf 20223499) (lf 20223499)) (lf 16524545476812) (lf 200053))) (node (node (node (lf 9802355205) (lf 17480959458328) (lf 9802355205) (lf 9802355205)) (node (lf 29647377) (lf 8458017653690422) (lf 29647377) (lf 29647377)) (node (lf 45591) (lf 16236615333900) (lf 45591) (lf 45591)) (lf 13237654830239832)) (node (node (lf 7400970914441363) (lf 17481641819208) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16016923) (lf 7473270497516620) (lf 16016923) (lf 16016923)) (node (lf 128667) (lf 16381584137284) (lf 128667) (lf 128667)) (lf 210195)) (node (node (lf 42284685) (lf 13769684058128) (lf 42284685) (lf 42284685)) (node (lf 5840188786643076100) (lf 28368257080) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62771943) (lf 46168112) (lf 62771943) (lf 62771943)) (lf 213327)) (node (node (lf 46484105) (lf 7473126079240216) (lf 46484105) (lf 46484105)) (node (lf 11688645605230604) (lf 108092) (lf 11688645605230604) (lf 11688645605230604)) (lf 66969323) (lf 213375))) (node (node (node (lf 37558923) (lf 17480961031198) (lf 37558923) (lf 37558923)) (node (lf 48581269) (lf 8742241411588150) (lf 48581269) (lf 48581269)) (node (lf 108183) (lf 6696319766251534) (lf 108183) (lf 108183)) (lf 63083)) (node (node (lf 55913093) (lf 15421668114516) (lf 55913093) (lf 55913093)) (node (lf 16543263) (lf 8953350866919502) (lf 16543263) (lf 16543263)) (node (lf 24202299619416) (lf 24739082276) (lf 24202299619416) (lf 24202299619416)) (lf 220447)) (node (node (lf 25677344399) (lf 15420568410128) (lf 25677344399) (lf 25677344399)) (node (lf 27041351) (lf 16246159497252) (lf 27041351) (lf 27041351)) (node (lf 33483510501) (lf 54620216) (lf 33483510501) (lf 33483510501)) (lf 221531)) (node (node (lf 12867109) (lf 8952244107526168) (lf 12867109) (lf 12867109)) (node (lf 11759152057324558) (lf 6694669693491208) (lf 11759152057324558) (lf 11759152057324558)) (lf 32409246385) (lf 26213891088))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399866178ecbb23534f6f3dc8f6d78dc8f22458ce178ccb763465e2f3248aea3365e2b27a8c8e35248ab31588a9789ce561975d2321e9d216f0c83a6f05c672779c65716c56e7165e2317a82121959c627255e1f2f39bc5786c6060a4c9da0a4453b2518539785ddda3315ca72769ca5081cc3234741e708181e5784c4ce19c5e0f1e289c1782cada1cc5e071dc89c1780c1420b5453b0998e0a331453714d891614e42930a482e577fcca67685dfb07c82362558285768c9ea7685df731988a977cc96275cc23615b9d7177bcc7217b9ca577ac2e6779dc621975de32768c7217b8cf61308d36777dc5e1965ddb6f38f91705c87a7054e4b3ec8e49775c86a1a98891774c06a0514e2f3ee8e2d773c9ee2588a15772cbbe3265dc714182cd770dcca3e35dbf1bc8ee33ee8ee22374c9b3268ca22965dbb2a38b7d76ddcde1975caf2669cad76cc87a07c895622a5daf278884e2568a0d76acdea30c8fba3e38cc5399ce6a3995cbf3759cbe0995da73f18ec73dc8ec5768cd023525d9f031826d766cc663475d97163827d764c58e1a05d8f2748c7a33d860234d9cce27f5d8b24f9d872b68ccd75fc9e20c79d7d184c2a61845d83621803d75fc2461899b8d75ec60e19d5d072ba9d0675dcd063475d7307b828575bcc963385d6b2128a0d741cafe7418a59759c8d60985d630318261741cb6a3428d1927ec93227e4f173958e623ee8f1a37a8f1674182e5757c9f60848f1e0b98dff39a8dfd756c9be3474e333e68e31755c266754cf0e753cf9a3765c8b3ee9c89079c1e600f5c6771982e5752ce563988fba3c68dea3c582e626089fd728c5f67289cc1717dc5e3ed5d472eb8815750c9ea188830626f8d4973adcea37a5d3f3448d0e2965d3b37e9cda1965d3721e88a974cc6ca2285d2f0899c9574ac87a2285d273c68f15748c1f222a5d1f15c8ce1746dbb20995d170849c95744c9ea18c8bb23545d0f27a86323525c7f2bf9c7d742cb822fb5d0722f89fd740c54e33a5cff2ef8bc62965cfb2ec8d4573dcc8e27a8c4a3148d023519cf32e68ba22965cef25b8285739c9da7395ceb3ee8f05722c9da722461327b86120918305739c9fe3c18fba722cdea3ed9c8971ec96e71e5ce36e48656737cf16736cf1a3985bef27883326fb5cd72598b0e33a5cd308c803d72ac9e22579ca9733cf06732cfba3ed5cc72dd8d21730c9da32185f634d5cbf07082cd72ecf066e45cb707b82cd72cc1f20b35caf2768c861828d3572ac3362855ca734d9ca33ed8fba3958655727c1ea077803d726c9e22855c9727785ea0a682e53b5ced63a5cfb23a54edb3e68ed9724c86a248889a723dbd26e45c8b0b988da34d5c8708b8285720cabe3515c7f32389ea2ba8a5a3448b9a3515c7b08d828571dc1560685c733128c522965c6f3c68df971acf163c68fa1719c656718cdea717cfba3955c5b08d8ca614f5c5725388a5390c6ca2294e13157894609b4d830328e123ea8d8138ecca63524e0b3e88de33c68de10deca822df43670d683790d0c3420d94a1f01e803d0dec1060fe411b04689c1000c34238e8e423ea8f5a3848e0a0de837628780020d95bf723a88ee6fd5c533728f5a3825c4f2598b1a3394e7f3c08e7d380ce1a3805c4b1f189c1711c70e1da4cef1c4803d1b0c68a22386c1337ccde23b8ced3cecf8a3ce4d9b3eb8d99356cd5a0024d5f357800970bc10670b4f871a789c138acf7e3eb8f351bbc6961f586ed1b1c68a29d888e1b14de73ea8e2935fc26e35bcd7e3794c4331081d635b8f85710c6961bb4f8339e8f2f3d68f81386cfaa3844d633588e1935dca2635d8f2d70fcb362ce89c170ec24a1515c371a5808e2a886e570cc6960238aa21ba5c2f2cf83f9373c3460de4d6f35b8dcd70acb3e2df5c2723c8545708c78e1f85c1f25a8769706dbda0b55c1725388a939dcd9e2d4cf8a39d411f2d4811e0fe5c130d2809e0df4dab36a9c0f3ee8de9702c8de37c8f9a3b95c070258ab20df5c030cd858a1a04ba72968ba62df5bff1979bfb3e58f9a3965bf72788a0a35189b62054e9f3dc8e9d6fcc9e26fbc95e2855beb278882e1e288196f9c2a60c05bc32799bc11dbd65e59889190adc2b600f47631db88ea1d84b471a587ce2a882021bb4b432d18b422705be31e489c22d088256f7c96a0a25bdb0aa82ae00f5bd725a828d6f4cf0a6f3cfb23b54ecb1dd87b11e5c7962094d7b35e8ec9233c8da2338d356f2c9e61c2878a20a88196f1c9e220d9bc31c288216efc70a27888362065bbb27888422835bb71e287d96eccdea3ee8dd56ebc9de0a68cf60ba829334d8dfa3c68fc909fc29223c827d2cbcaaa2cb8b910acc23a0ac83112a1ca862c75bab2db8b7a2965ba703987656e8c9461568cc56e7c5f26e25b9b24588ee03981ee6e5c5960a25b93274892227189fd6e3c2a60c15b8b08982e56e1c9ca1ec5b83274893a2815b7f27289d227dc93a27d5887040810a270582760980560139801609d8860119825) (ReplayFast.packedGroup 6 0x7dfc94a2835f7b31c8d317dddf463829e697c5c06e03a4ed71cf8ed6224423f08f9f151e3c13e1e35f7337c8ec23dc5f6f2358cba09b5f6b3268d457d9c9527908c560709d2a09886a223587357d8c06a051802203a5f5f2d58be97d6ccf67d5cc7234d48132d088121e65e6b1569e697d4cc323465f4f2539df57d2de96347478f1e387dd7d1c21a156826d7d0c6f21fe5f3f2b79f3b3bb8f353dec24a3de5f372578a0d7ccdc422a48a9a3495f2f2ed881d6f4dbd22245ccf73389fd7cadda634e5f272259bce3c289fd3baceea3f24d7b1fd8be635e8f757c8c23a00f5f1f18c9e297c6c8f26f95f1713881bd7c4ca9a1b95ddb77688917c3c78a2055f0b33d85fe0a45f071dd87f97c0c9961fe5eff22b9c361475efb1708e517bdcd023535ef335a8ef1773c3861515c3b0e49c39763ddce32f5be33b99be276386a230c88ad7bbc3860fa5eeb0568d5a3705ecb2d283f9752c26e7539d4979bdc6a2815dcf2348731763cada3345d4b3c38a05751dc0e724cf062815be33a68ee62b687322348ccd6ebcd023514fbb1dd87f53ecc4f20ea85413ebc08a1b94fab0e185353e6ca8a1b74f970db836a7104d8701281c60328d5e3614f8b01b80762294f7f09280ae2464f7b08f803d3dcc9d67b246cf21e86cd2e9cb322e94f5f2749d493c5c9d23c54f5b0a69e6d3d3c9c67244f4b24d9d8d3d0c32e7734f2b2799be12d1c07e2d14f271819bad3c6c83a75142eb27782e90ddc3460dd4a072748a05137c34e137437f0d1837d1afc68a1af47fb27587f9226c86a226489321a8891280c9d22804d372768d350bcc9de0bc42e327782e10bbc9de0bb4d3b2768d3934cc9da34c4d432768d41201c9d6201480327588011fdc9d61fd47ff27587fd3bacf1a3ba4e873c68e85362cf8a3624eef3eb8eed357cfae3574f233eb8f7d39ccfae39c4dc73eb8dc5381cfae3814f033eb8f493abcf723ab4db73dc8db53a2cf9a3a24ee73e68f953a3cfb23a34ea73ec8ea5389cfb23894c273ee8c25394cfba3b941b33ee81b1391cfba3914d733948d713bfce523d74efb3948f413a0ce523a047073c08705369cf023694d8f3c08d8d372cf5a3724a273ea8a25356cfaa3564ef73ea8f4d368cfaa3684c273de8c25289cf222894ef33ca8a253bbcf26289499f3bf899d3bacefa2674ee73bc899d3a3cef626748df3ba88dd3a2cee62374e873bb88dd1c1ce8a1c14dbf3a1870535cce8e1c141b336f81b1002cd720024d6735980097b9cc72786ccf60a69e190e0c3460e049fb27489f97b8c2260b9c9de0b95edf0a9831608b830534fc9da34f5ba331e9ba16e7c9de6e74ca327a8ca179cc96e79c5e3b3409e3977cc33277c5c7b1619c79715c87a7154a1727a8a151b1c0621b15be727b9be51e5c9e61e546df1a586dd1bac6961ba4c2f2208c2d06fc88606f4a1b2788a19284c9e22844a0f2788a0d22bc87a22b48a721e88a51e6c69e1e646e31a586e11b9c6961b9481b27988190fec35a0fe481f279881d205c9e620548232798821209c9e62094d5727a8d55351c9ea3514d4f27a8d4d13ac35e13a430f27b830d6e3c9ee6e3430327b83010c1c9ee0c1430b27b8309352c9ea3524d5327a8d517abc95a7ab5edb0c6861178acd0278a5dff1859dfd70bc35a70b411f0d6811d6eec95a6ee42b327b82b17b5c2a67b4c246189831327b8311741cc5a7418cdd22ac95222a4b032598c5a3388cde3478c922c09e9522ac87a08088a97b3c70e2465ecb0b889961fe49f724e89d209b9d5227d4d7f24e9b9235f8f1d78bcc5a78b8d1e7ae9e95720c21a14c4ca33289c8138ecd0238e5ec77ae9ebe3485ec33139cf177dc87a0809df57afcb6a3265ebb2dc8c6234a5eb7279870a2465eb322397697abc9e22108a113accf1a3ac5d6b2789d693a5c6f23b287363a58ea527fc9d227f5eab20b87d977ec56e77e5ea727782120b95ea36fe86517a7dc5e1974deb22f8de97a6ce561965e973428d062965e9326f8d253a6cf9a3a65e8b754825d736cb727a24ddb3768f9a396865537ecdfa736864d7a3cb821285e8b2da8a5977bc9da77b5cfb3409cf97a1cd0218c9e3977bccf677b5e833338f8e3edcfba2768fb634d5cfb27a9cf979fcd0227a8c8e73e5d1f3258c5a7475e7b33d89da1808c8634d5ce77399e7722f88ba0a45e73325858633a5e6f24d8cf61819ce579acc7a3335e672b38cc9794c9567944e3b27b862e38e5d3304987b9228ceba3a4489721a88950c9c9ee258832628546cf2289d321b38b7d792de4a1985deb2779de937ac9de1978e563968fba3e68dea3e582e62368ccd6d5c6a66d55e631bc8739790c9527905e5f0d48511796cc8e3385e571a9873135ac00a3c08d69757c9de7575e533199d216e2c9de1829b89751c70a7514e6b2448281377ce9e3774dbb39a8db93aecfba3ae5e4f3168d1d09ccc32332425f09c88be0975e3b27a9e39792c266791dd4e3965e4321e88a974cc87a74c4e4321e8e4178fcf1e)) (q (ReplayFast.packedGroup 6 0x10f98b1897e25e682842a630625f1098432623625b2de8d2188ce23267b98a610f9a6988ce232106840e623623388c9a09895c51e06e84e9889e256889989e105987d889c422889625762f9a061049a65894e252106843e67a6253628840e622624f162a0c1892cd0234862470db8c6214462434888ada469623f1f4885d88ecdba3c7623720b8a0d88cd8c288bc41269a622b2b69b2d0cec33a726622711199e1826e09a3336223036a21f033803d886c94a72662170c69dc9884c93627f620f1ffa20b25e89fd744c8ee744620723c861a6e3620327289fd05ec17a05b803d754c93a0318a067549f457cedf3a2b86163021808e22961070898c7a24d860a8589e6f84189fd14bc93679b9d850d3c3460d3852d862cf6e2fa4ddf8628f091cfc9462b680c609b8dde1cf61ff251826587ec9921fd60b31dd8b861eea0b234c453b31e853987dcb161da61f32bca1ef0e38ac9390c94e39061eb2b38ccd879c07a02088a5772c2a60b442b708e830e0c282420ad5d3f3268d513bcdd3e1c1cd4a7728d4d026c9861dd877a3b88ef2026870583fe0fe2b861e333da149877c8f22448765876e0fa7b861d70c6a1d17ffc9c62489ffd08ec23a6e361d30a982cd873cae2032a1cb3638f3d871c80e21761c31dd87fd823e08e37c61bf26d8d4d85ac21a85a5f230909f2186ec92a24f93a986ddc9a23b88f27504e873a18ccd86ccb823515dbf2759dbd237c7323a788dd86bcee633361ab0608309785c6a67858891869ca4a2df611384482f1866e19a86aa1a6691843e62661ab0ff842a109989d869c40e10498a9866e19a67c987a10699dd866e19a61d843267861a30ff842e1099a65867c40e1059ab5866c406100987d84fe13e09953e724d93e5746c2127469ea5865c97e27f53e724a89464f9475327388991d0c7521d08919863e18e206619358293ee24d894624f93ad582c92224b89264eb53ef4fb893a582618f1268815862cea61ee6187103842669461832dd814585fcc86852e14a27f5d577559b7d85ec21a09961771a9889585ccc7231e94f985bc9463b99d4e33388da099616b0849425859c83e2866163260897e0a4453b0868539857c84a286615b2569c99855dba2854ddc279e46d3039857e08d9bd507fc6d207f9c55853cb766ed614b3ed8f05851cb761f661430609bc984fdd4e3c39b9184ec57683061373478d222db8a8e326613300480e975bc57a75b4c4b2578c4984bc4c67bb612b3a08009849c11200f61232b384b22fc611f1889e29846c83e2ed8c1d845cca684061137ed8801784c5661839e11843cc323b99ba1842db92841dcae3c15ec37b08d4573cdebe73c8d45840cbb235460ff3be800983edcea6e44c4b3408c8e78a8d461999e5a33a8d223148c4a2afa0d183dcaf67a560f31879e2983bc61e2f38d5183ac9160c460e76e4a0e317f829a3c19c0e7b85b8b3f09b89837c29a1818cf673960db0e183dd2c2cafa2c28a59835cd0234760d32cc8a59833c01204f9c19806c15680687fd2c6cb1a33a60cb05582e1831cf0e7538f0638b821a099826e07080b614583ea135837214b60c313186717fec29a7fe60bf1838671383ce823834bc32c48cdd2eecbc22ee8a5982eca921b95f0b0899f0982dc1567d060b33ac8fc90a3cee63a68e8a333873a082854e0a360af2368cbd82acece37f82e93a1ce863e860a73218e8a3f0602b80a82e1828c5e2773609f37f8fa5826cfa2825dd2627f6093165827d823cee6331608b7fc82d50a3c0b60a360871c28815820c0ce08c828181fdd362298c321a89d8d81ec9921ee60777498a017afcb727af607302086e181bc9160a1606b26e87e1819c0822a686e9818c1560ba605f1bc8fb9816c96e2c485ae33a605727189221a99f25814c6ea2a487e1813c312812c16a05d803d7a4de920b35f2f05288321e29f2d811dbda0b34f731bc8f716edc8326ed6043340a03f3238d4580ec8020648bed80dc8ea24482892c1cb06296603305281927428825708cb76211813e708602f3b18f1180ac8d61fe602717f829a7b860231ea8bf1807cb8620087fe235a01b26582e1805c70a21760132f18bbe71c600f2cc8b7d802c90e209430718b8305801c6a21ec60030558f257ffdd5627f5ffb1819ea57fddc4a0b45ff302086e57fbc7f67698d317facf8a0fb5f737539f717f9c17a6f95fe303f81457f7c84e2568a117f6c2a609186260c15fd71bc81567dc8e9a1ce5fd33a68735759c73e1ce888e7595fcf08082d57dbc94230c88ae1a8873e7db87350e5c39632a8ac97f2c36a0515fc70528311743cd027435f0b0a69f097f0cc5a3375fbf02a80e93dcc1563dc5fbb3528d461788b820bb87fe7edcec637d5fb37a589c17ebc7d20515fab2368cc57e9c56a7735fa32b387657e7cb767319eba26d87e21f680821ba5f9b1899dcd30bcc9e1398c2d7e5c99234c5f932668d357e3d8860515caf7039cca6e2dcae6e25f8b2529df57e1cd027e0cca618a8d49) (ReplayFast.packedGroup 6 0x867c5e617b92b97ddc5e617b9429761c9327615f472519f757aac9467aa5e6b0ffa19d4fbd3e64fb4c272519e6921dc9467d141b321d81b121cc8723094d731a38d7136fc68e36f5ceb27a9ce9227ca9a22761bb251a1b90c1c2460c14f1b27a8f197c9c9222719f25887c94a22961b70cca2950cec9620ce61530caa1b5851ccf617b9f55312cc4a6fc57432e1a1fa34e4e4f1748e4e3929c6e3ef974183edd3a0ba60630a983160b35f0b27e8f123db8bf1204c6f21fd411727081162045c870c59c857aacc7a1568cc97a4c696796c2022295d5f1dd9f4173ac87e1a6896e323891971ec61e8935c073168d296e9d22a5e1912964ac93a24b91fd5fdc1ee71e57f31a5869e7aa57ef2529d295f5c6965ba57cf0808c667a457af07b82d95e6cc728785793347978b26f82cd5decb8605599295dcc9be348576742e8ada424574f890921d5d2c9c685257430a697231818d365c7c8da0b944d313486810d8c3628898442894571b25a86961a68b166e9570b27a887e1a696c332996c15c0c60681856fb1a5869e85156f325e87fd5bac95689b56e334089ea5b5c69e21f82a62704ddf27287763779b915b3c96e74756cb25b887e1a68c965b0c23624656bb16a9ced5ace0fa0b95697316896e1679e595a3d14a1a991592c1c55e87f489f22786e92bdcaf62c1568b73a82e95a0c97e2669d5d598c9468549e69592d64a598971e10996e1598c4025eb564b5d296ea103971958fc00e008814558ed70a58e8426110976558ed6ea10d97011bbc0822a486ed14fd65a14f963e58e974a5ba840e110971a70b976558ed65a14f963e58e96f210084365b89c2e5c0563b596853e58f84260ff970a70b971d14fc9e227b963a592966214f84f65a04b9f2ea8b9e296566358e96628a9836a26989ea27b81065a286365a3823e5f4568b598a2a670b965a5d096895a3c9e224289ee239833e0338289598e2d658e453f241890a5a3969614fa2e25e696625c8569724189ea24289ee18d96930e185415a3d65a24189ea24289ee5a2968e150863558ed65a5ae96ca58e840210d96b270b96d55a3d65a27a89ee5a2838618d568b241890a14fa2e25d3978a5e6563b5ae96ca10c96395a0c9a2347565b5a2845a5b3968a11d97f213184ca59683c25a596925a096c212c96a6279968e5fb8cba5fd84f65dc569724188e633a56935e4965b131968a116965a0ee97cd5a3d56a2e195455a2d6c25f5566310696615a0d6c25f59f0a5b096a65be96821169c065a356835be96825a989ea279954a27b944a4b6a2de59f56835be96a670196821329c065a296921079c525a556fb5b089a211c845e5c8979a10396fa16e977a13d8d1d714c9e6278a23d701c9e627a89ee512954a05592d95b0c5e2241890a13196c15abd6ba5b284265ab43470d19c055cdc1ae0128c2231056db3d7865d5a9c63a27a89e227b96a618d973615b833e5b657d30d683fa293803d5ebc3fe5bc57375cda2da5eb96d95f3d6ca5ac840e5ab57af18e89e224289ee239a2d60cf828a0ef96cd5d0c4f68be573727b89ea18e96a618d890a241838615084e20d7a2f2041845a0fea2d2293a2f218e89e224289ee239a2d60cf828a01aa21d5c2d7ae5d2842e5bc56cf5f1973610397095a9c63a241890a5a9979a5b0e2e25d09dcd5a9d6a65f396c25b357cf5a9863a5d096cd5a9c63a27889ee59296a55e2c43610097d15d0c56a8b856a718e8906278890a27b88e65d0833e8b582520a296a68b883af0eb85455a9d742241890a0eb83d615197ce0ef96a65be851e143805e30a84ea29a81aa0d09c5207357435d097895dcd7d68b197718c1de3e6e457d35f49c2e5c8565b27889ee592c5960cf563f8c1964a596842658f63078c196ea10c96f18c1c42a10f97498c0c29a7a962f38c0a2f18b1c90627a890a27ba2c55e2d74e5e2864a5e6630318ea2dd8bfca3a2df62fb2688d258bdc50234762f326982d18b6e2da5f162ef27a89ee462860643362e717a929959fc15659f62e327a89ee8b8a2e6180a2eb17f94498b9e2e227a89ee503860652c5f0b19a96d95e1cc867c24e03380a2b95d0d7865d2863e5d056c318f96c17bec5be7be62e317b89ea27b85e617a94298b7c9a68b582d58b6d79219297718b5c9e227b81ee0cf62d35b296ba19296c18b3c9c683762cb025a2b58b1c63611985410e0c0960e0578719086465e162c32f8a2bf2aa8ae18aec09e8adcab60df62b303f8185836c56a83662af027a2ab2ac837d8a9c9a60b562a32808a0625e88b61fe629f2b8a29b3be8e218a5c962726629325b8ce939dc05a1af8e7604e628f1d29c358a2c32e0b662870559d460ba62832548c5674a46d71b587d91d3c74e2a280761ba4cdb2a08a8e336627f24c8a0533ec8b623589fe73a82e5232c8c22328cfa0a68e5189ed8aa67c84466ad62772cfa2732a58b7d89bc1f2229626b2ff8b7d862c9368628a05899cf6e3c4618b8628f11898ca922a68d29897e25e6af99fa))) (q (q (ReplayFast.packedGroup 6 0x32e88d627d409b002815e55789364e684e252a855a02681c214e409b086855a31e872224d89ca274916e45d82a627f8f063c28f0e14e8ea63b989f63099ba22988c32705955221a8c362238ee22ab809a0b581266e144e3002815e0a9881207881fa091955e272917a45c84e281348cb5c997ca16d97a1204c00a05788127d39551204c00a091815e5578936272939a0a9879e0b5812627f92d23c78dba138831205280fe066856a2048c327f2851d204c0b6557893627f8f0e3b98f0a6f38f4e22486a20968cc63308c6a31c8ace55b8762340a1c635544e324d85e218b979a55b415f057921a487831a87581fa885861a06d415f057a1d613881c224d82024fa855a14ec21a75544e37b6820253a415f0578c3287581fa138a0d6070893627289fe3c19cca14e855a0869ffd14ede7a50144e324d89ca7b6831a44b9132835a2165408c7206d85e287841b70a981b66e3415f05784e106dc30a03f81b5138deda0c682a60b381c208093ea53a855a14e415f24d89ca87581c22269bce3c2a201056d12e44c803d002c4e25579442002815a20488ca30c815e138955e002944205688122328c3224d89ca54689fe3c38e9a1e786a681581c215b851e70d886657f9b166bc829a69d8cba16d8cfa1cc48cb24d89ca54682361e79bd204d9551204c4e25579442002815a173c1ee06c457f1d9a0161d841b325a823615b80e60a2415f76c9551056d4aa24d89ca48d413725581f27488f8a15f8289002c4e255794424e6a12e52a9b7e3c18eba7038f0a2728f5a55b8d02329a3021788d562e08bce550877600288125549f4e546400b3408ca6703a3021788d562f395421dd829a3a9821224d89ca2748cd2173815a30c8c3a3498b5637787ae04d888e06c8009056dbce272875222481c607286b6002ceba703821227289d245b91763408ca60a6a3020b885e23558b822f395421dd815a0578fba33488ca00286fe33f8d7584bc4e24e69442557a0e26df5eff7d386ee1d85d970cb81ee76543af0eb866d6f4c6a66f489fd774c81e209870a21950ef74d894e7bf477f70d88ad138c6fa138477b0d4850d1bec79e0cb81ee72d858e8a282ae774457715da12d138c77a4d5947e272879e1be894627f877e5089dfe5238c723c19cca33d8d322e08d3617890f243b9f4e13855ff89d8d2626f8d0a0d982d5138c566131838612884ae14d811213883da3de803e15180d605f88ee21787128c343db038836a0f6477f25189fe3c38ee66e88f4a30ca0d6523477b1de877e4fd89ca57f60db1dc881957fd3f624d937a48de0e227f477f1df877b1be877a0849dfe8dc9dfe2729b7e3c19c0e3d68566084923648e829a8c082e2178814a4ce815657f84c60e1853612b849e1398b4a2f28a5a2c2836e836477b77fa3611b3c94e1b346fb1be935651f945a1de942275492911dec6fa77f948e31c9356251947e272945a27f8f067328cf634c8b8234d85e23c78dba131838612b814a4a480c604c81991bec6fa1de877f1df94f25e1a0265888df2843a0d51dfdb7e89385e28de477b4fd93b2272893627f8f0a6f3a3628358d027668c3277593e91beddfe8d9a3611bdc89607281c63348e8a224877a1df86fa1bd8c3a30d9ef18e0c2023199efd8d9c21277fa3668dc82122519dfe15989ca6df8f063c39c0e3ae9d4e3d6923648e829a8c082e2178814a131838614d84ae12784e62d2933a0318f7209895fe0708bca296a37f318836e147637b3c1a377703a3018dcdee6588636f181a1e18dacb567d463677b995b58d8d3f650189ca3d6635f0849e198d6ccba19761b33968e5e3b98f6e3318bea31aa1b137ac29a17a8dea81e63571dd81560b89fb61fe53e34ee93e204c8eb18d2dc0e732a3498d4c5fa719899a729634f1779e2181ec29a17a9de93d9cf623d99cca3a98d3625fa0793edcc7217e865e77a8e562668fb58d2c5fa8d1df562669ea52d7cb5e2d68eed8d0c5ee7a7a1458cfc5ea084a3026ec8e118cedc0e73282ea2669f55796c94a7965bc7251855e3334eb32d89bbe6f187722e087ba3aca32183ec29a17a85de83e633704c8b621ef8bf23acceb23dd63331dd86f28b6632f2ec862a12b632b67d9e6a69362f307ba2f18c9c69a21f89198c8cb622fa631f8778f960fb5d235ba89567c49d218c6e146583606f23ba06d8c5c23202c63130d783561505b0f26f82d139ac8ea39a594b6c3994a2239af57ddc5ea7dd630f1da875e2a29c411b9c1ee5ba89567488a9a1b9a1e60b6630b0ab81ee1659dd3774827d334c86a2738e8d330ccc222e8cd18becc722e18d3e769a1c1776c9ce24a8ada1a99dda33450c718a8ca608d857e7734c2b147850e30a84e905cc1721e550c343090c600f428308c80d20a062f3039a0918b8dc9a23b9d0d287c2ce0788a1e0b462df08082cd8b6cc7233d8b867fb62d717784ba19462d3256883628462c70809d358a9c4b6177865189bc9da7328ee2890c98a7d5623f273a17506dc24206d803d) (ReplayFast.packedGroup 6 0x76b94a93e9cd02550914e4549ec13acdbf652a917a45c8e0b329a3dd1bddf8a08486f63829ee6719955a273829a3aca3fa5524eb355689ce0a68eb1382c2127b99c6655695222738bbb1a9a3c51cfc29a08489461cf8d027e28d1e30c8c623138fa68278bba2568a0e20d8f5245b81568d582e2234a08d2eecbd61e7a406382914244f9496329856a3519afe2ee8859901d2ca77692bd3e9cd023478c323488212251a09e45d8fa609b80c62c89dae7e194a93e9c9463758d6e7038fa68c08cc61788c6a7684b23450913e2c8951945dcd02404901a7b092d145bdf865274f537e1929d1cfc29a08489467e286f61cf9ee6719955a2738f521dd81568d582e22348dee37c8df63a98ee67538ec63338cc687fa1c22238bda1eb4f530849ee655689ce0a68eb25524b973d48b951cfc2127b99c6655695221a9873d1bdc2121bd9dae7b9956d1bdc29a084879e1bda3ba7b99c66556952290186a66708a0a6d446f745b917655b95521bd9519901ddae5488a0e6c1883e5526403396865d840cca618aa1017e4c55e2518c7217e9f918ffc15660363fb1dd81568fdc2e28fccdee8fbcea68fac1328f9cb621ee4eb304c84be3ac814a0b88daa06763c72b6a3c51bdc6a6273886a0a6821225189de31c86f56fdcbae20fa1666fd8a0d8cbc386132a32d8f7cbba3515ec72779ec5891cca63515ec71dd81568d582e22308e8e37b5c677b992d9382c9460318ada09b8e0a330553f2c58c19459d5422b6950d457cca618a8d513bbc3fe6824d673598dca0734c9f31e855633144db2a08b1d127c4da0a686fa8f79396177849e4dd86531558226719449f13686fa4e5a3de12785de0b7862a0cf99a1127c6fa13693964ffa1463f38e663f29c6e3f08e323ef8e4a33d8c720a6a3de0b785de17583f2327937618d8556089853219482f20dc84b2052849d327c4da1be93964ffa1463ef829a3928cf68f785de17583f217484d63f38e663f29c6e31c90a24299c9677b8f26196820a153814a12c84ba4fd838689185421298c9e2e74d831dd8cd135ec3460258d812c8debe78e44db1368537157a34d136c2121be84da15694a60a692ce7b99566340862a3298d562e08bce54f81560b89fb687044db1be916a459915e4588212251879e35e9ee68c0956637c8df6340809a3b99d4e38c8ec6002826609b81c214d94a631ea09e309853214a8c322b48ad6025837e13584da3498e16146836e3bb8b222df4537340862a32985363558cce2e08bce2348fba54f5ec37b19cf97aec9ba0b55e3b3409eba7b08d1d35ec6fa45a9162178a3e217f9e3a34094a60028ca63558b822f3953e1dd853635e8b56349a3473188c4e73f45373408ca63558bce78e800a45a91621e78ace2b695160e1856a151853623c89121399cfe3188d262a4885e1d661af35a8e1d3dadc0e732a3453baccf63baa14535ecbe635e8f6a234a1ad8f8c5ea18195658f7c5ea4e563db26f82d58f5dc0e0b94ac72b183e9246c9b224663d32908a5232ba3256ecca362908b1d1bec6fa6ec63cf1d98c0a1d7499326487b18f2c1f25ba832e168827e03980767485bb38f09bb18f1c4be8cd5b577328d3d1b8cada6d543ef1b886de70d80762a283ed8f0c4c670063bf2fe8d45607c0c660763bb89886dd1bdccf61819f563ef8fc26f386f58edc3361a05bb31629bb18eccc7233d86067a05bb31319bb271e93fe8ec97864dd63b31818cf67d5829a3ef8e4a31c860e3c9814a0e1853612784d60fc85d97e4ccc63e39c0e7329f927a95bb371e821282fa1728e49bb18ebc36a1475bb3786821253e9bb28c081c27f28df1895e25614463ab02082d5822c8ae705a12e8225bb36ec94f98e9c8ae70582da84b9ff143bc20243b63a30ab83f98e7c94a74d9f12887639b0cda219869c2c22704a3328ca1a51efcb3e0fe47b71ed897a1ef63977329f558e4c60617f94f9827dba2827a0258e3cada6d9638b7709d898e1c4c61a06383162a37b131866d1c4c71203587658dcc1561fe63674fc86a64ee636324a89464fa4f7b48d8ca63de803e0e68545832c212832477f140877d8c3c4be4ab5b0b6a99b0a2f89b01878c8e6270612f2a38a9222b611724a893e56660171c487696ecc55a089a0266eca1fd7ffc106051477f705877d6e2cdf26e25fcb1568c7a3b98e326e8852a30c9d671358515755da6a694842667b5cf31879b11709c71a209466719999ad6e1cc728d75b071bca355371c7763715a5f53ea1727864dc70559fb936fda5e1079b052aec11212b40a721a87522248ee206b86ba0298aba0738dc636f57cb0e184a15e6dffa531572723b9c2548dc2aa08f5077187a1013d6c9ca8374d771819f5933fc1067f24aaf185a11527dc5e2204c4ce19e453b41d907a026e0d63409eba3139cf2348400b002809a138c316057c2a672d409b002815e557939a026951a13894aa75492d1138d2d2546856a1e780c6138a38255444e324d89ca27f8f0e7538e9a6f486a67598736)) (q (ReplayFast.packedGroup 6 0x47f91fa3c98fc205281563b995ee32f83862b38ada58184ca2ed83ea0f784a601c80ce7ff9c19264cc7227386a62248ed23b789927039cca8ce8e9e0628d361cd899a23582e51d4e11631c919a468959a8518f2678689ce3ef8152053821e6f388921d486ba35949933b48ede7328eae2648d354e4d6ea74881f28ea538f62c984206299094d8c12e176812a17393624db94fa08984b681e536f04b8dea176536315385560399a5e07b932b0829bdd453e07a2369afd173c5ce04a508f0898fb541fccaa7b34f9b794960d3e2de525394f530e184ca0fa45db04a85da1be8f52559978617394a53d4c6fa04a853e07b916a45885da1e78d027b08f5230c80e61659bde14788fe08c836a7e39c193d4c6fa04a85da17394a631e9e5255389ce24a896a1e780e68098dee37c9bce3b9889232f86a22b3857d029c53214a815602945db1be916a458812e04a9516794954e17686a62738d027b0a3c600245db1be829a545812a794954e1a989ce07b812e24f95668f88c7233d9f563ef8fc23f28e4a3a99bce3a69c6e2248c32165851655084d6393841e1764b232559d223e2828904bc12a1be879e4b3812e2c88f524ab81ee4c6892a03985966f782261558c7a809a07a37c84b23b9a1ea8c74f5304a85ce04b4b2379481291b7ca921b7412f04b8d024ba904640f86fa4b3812a1e79e524c686a643192ae15585967b0932a2198ada6be8f9a6bc47a724f9b0504bc12a4cc81ee04b978606c92ad04bc12e04a9e524c689ce07b93324ba86a624a85fa0a68cf685197863ef92ae6f3856e2248c321e8c51613585de393453b851849f717a2d504bc6fa4b3412b1be849e1bd8f5204a9f8a1e8812e14e87a61558b227e193664de937225689ce2838836779936d1e9c53a3409f861e984c2768a07a0528156089936e78793651e9e3624de8d1e31e9daa809453b3409dae424908e7b0412f1e89f8a04a86f61c88d021e78cb21e9855614e9f864de9372347a3ba318812d3bacc623138a592c8c4c27e193791e9c7221e78b221e993ea1a9a3ba208c5de6c747a717a829a12d9dea089853b7e185391e8df8a04a86f61e885ea1e9882231ca1463c98fce0558e663ba84c27634eeb7b988c64ec93ea4f689ce6ef48234fc940627384c2208a0f937ac4b68d0482305281564f847a776b93ba4ea8c7221a89ce3c9a0aa05281561dc93a62ed883e20747a324f9f8a04a86f6277829a2088dea41fa1467b98fbe3f08fc623188d66f38e9a3db90864fa84c22b68bf21cc87a21e98ee9421c93e27386a62248cba1cc507f1c893f28d9940627384c22b6a33537ac93e2c894064fa8c728519ee68d086a63c98fc223581927f44b231308ada37a482304a85ea1c89f8a1bd879e208a3ba41f9b1e2c8908319284ca6b14b230b78b2141fc7221a9a3661b893d1208c5ea20f8a0e6d088ea2ed882211c8bbb12d9ac91b8cc72800412b1bd812a4e89f8a4e489ce1b893862569dae283939a20d938e1dd9f864d8a3f280946e31bd9f8a04a93a234090824229ec24e486a6273a3c64e6412f1b88ca22c7412b1bd908641f8c722ee938e1dd81567e29392273812a4e19dae4e68b861ffa3ee3af412b273892a21a877627786f21a9914e3af8ec23a99bce3a287b285d821e088812e04a8d652eec6f67e2939221a89ce2ee9bbe4e15ddb12f8bf16efcc72277829a1818cf63c99f560528fbe6ef87723a34bbb1bd9f8a4e489ce7768bba4e65ddb1e79dae20f93867df93921a99b5281c81326384f531be849e1bda08e7768d02836926a17a9f8a498892a3478d2230c8b5612e8f52155a0b5836cd023fc8fea7b060b77e1924d776c6f6776a0b649c4d633588d9d82dd25e1dd9f8a498886a273a0ab277829a3ba5e5712ea321776c6f682a926a79592723409f8a498a0b67769d3249560b73408ff23fa85564938d1e3298d222a38c4e8f75ddb0819dd9795c29a2778c7233da1463ef8fc23a69e1a3c988be235814a7e2926233487726ef92562b69e5582ac6f66fd883e49c9f7e283926223a886a2738c72277829a3c98eea052a0d9823c6fa12786f64945de71dd8e0b0558132382a3e9768c29a17a9de60ba5d8f177865974cc95a20d8a0d719c5ea055a0aa4535bff1779ded6c1c8923b79bce3a78f927635aff6ff8cc5550c7ae1ed89960a482ea235818a1cd51733a6873145bce66459c4b6196514f1dda0b53d4e1b21974ed72b68c253adc94a74d4cef1a68ced3acdd320b54e0b0678dba3ad4d730df8d723884dc7252a1e68e74b236bd9b3e15a86351bdc5361bd473f2a48a821d646f7084829a1cf855a7e286f63408d1e3188c4e2c88dc62568a0e20d8f527e1949e528877605589ce8fd4dc72f58d023488b563478c3215682121e78e0a3d4885a28388ee7688d461788b828c08df63db8be63719165382cd022518e0a7e194965288ada03186a62738ed5382d0124068e0a4a74b233408d1e3138c6234891763ac8fa61dd81566c19fba2c88ca6) (ReplayFast.packedGroup 6 0xcf9e525289b92271a0de52c8d023c48f6e3c29bce0a694aa440910607b893612f87520b59de63498b562de8b6e2fa9e463268b825258d5680085e28a1949d779cd0230c8c4e318889273f86a28238b6e7da475382d929e04b94aa12f82de27c833e79494a2271a0de52c8d026e48f1e36e9102441853e04982be04f81420678752055803e527888678347a317a91251d4d4aa4a794a212f9b923c78f1236e8f6e069819e0528156527878a1c69bca80c8ada525438b0e2a31504be0b624d89f20b79de67cb855617c87a21d48c32135812e0cf5f2f779a0b627c82de0cf89367949e1617aa1e64ae94ee6e4829a3c1a28670394e27cb82e9879e1e68b392a9879c5ea46891671779165779e1e682d89f20b7833e0899e52785a0e677961e782d82de27c833e79494a278589c683794b186cc0e66f7617735da13b3f29d2628160db2c58759807c9e67834dbf36f9ae9752c0c67525be3055a01d448c9362b68a063c391226f860c71f487c620550ef31990ed82ddc7a0cb893682d9fd22818f067039cca8098d764e060b716284c66e08f068dd85e219c60ab2e08be9822cc66822608f26e82be1f9608b08088ae766a08734a89be1f582d5820cb5634a6053159867180ace723cd6023055a01948dc1e248d601b80688d620060072b3a0c5800c78a20aa0857f4c60e84e5fab03181a17c4cdf67038ec63c1a20a1fe489f26d87e221189be26d889e0b55f0b3518d4a2e085e27b382ea260899627fa02e1ff5ee327289fe3c19c0e3ae9ee13acc1c23ac5ee31dd815680a5ecf37d9c0e3b18f068835ebb3478c32224889a1a881c27ae87dd7a0cc660809d9a34a89be8225e472b69f0976addaa3ef5e3b00f839a8c541f716581f5760c8fe08c9d8178ccc6a23688d231e82e652685e23558b822f38fba5275e1f340914244f9ec1785cd0273159b318a99b177acbc66c65de77b9955976ace4a1755da32a49c41455cd0245691567b05d8f002952d328c60617f94b12a1c95682088a61b6803d136cca21368a863465d0b7428d55759c5561579375227c7e6022889d449c5de449471f1c780b174ecf16196464b665864a66b5d233bf8e21746c8a67c49d356efc6f289f8f063ae8fb96e7e0963985b4331c9e816c6cc2e6c1dbaa3495afb3e3897e8e551a324d8e563989cca74991a16b8ce060d05aaf3198eb5697c14a6f2590b8989c41610cc66349560f103998957bcd0278c559b0808c668e997cd550c6f21cd4ecf3b38dfe0b853e305288193a1c9461568c7a3a153d31dda0054e8c1ee8a2539380994954dbdee654d536315a8c7547ec0aa00f51a38659f55466e0521f741f703681f609f517317c822677a514f1778655449c4ba1965123070a16d447c4c21964f9b0a697013e2de461984f7b130815683e4f5318a8f793b7d8861e64eaf74e82e538ddcfe8914c770e18ca618a854531bc93617e8c72084a34a5a08b973c185da0a44b5f1b296e92d6c55e74649931579e211e9c82e284475331e822614a8e367499c6e1d447a33278f8e3e89c0e74987536e785db26089fd173c8be7ea412b2f3a245029c0a604a833207b879e0b3a30a0b641372d58d25029c13602983df30ca0d504bc1ee1658515029c3de04d812e176812a094879e1738c7a15585f202987a224f9afe33184c23e387527039ee20a593911e8de5256640a717c855631e892a2739e1602945cf04a85ce3e285ce0f794ba448912a04d89ce1a987a62b6809a53c45cf04d90c604a43df04d85da04a879e17383de15587a20f7854e04a85da173855603981ee6f7820a80d9b9a448912a449911e25a813634b812e7258dee37c8df66f38ee636d8f6e7949e3a53994f224a8b2213086a226487660558ace32f8bee2fc8c7631b8b5a2d78b952c8c92a2738891264c6a21d98ace2c594f2808819d0f7c5ce04d812e176812a1e785ea0f787a231e8c3212d82261978e5638b81ee1659d6614a47a330c912a44880e607b9b9a1658d0278e9bde349851608a8a3213a475347f91fa02696050f7c12e0f785d9029c22631e89de24a89ce3318f8e3e49c0e38b9bce02982ed0f7c4b60f746fb89183ef30b851e3498a9673f43df0f788be81e43df17a914d04dc5da04a86fa1e782de4d8a3e20f795ae04d863653e8556089a07a12c9e523e686a616583ee6bb41374d8812a1e7823604d93620f795ae04b85da04a879e58389ce1a9875230c81ee15b851e70d87a232e84b61779b1a0f09aad1e8c5de6b8475324f87a62248ace2b68ed23b7856e5889c0e3a79c96235873602d8f510f7d362176812a0f7875230c9db284589924db855632e87a253949935e194b91d4c3de31c86fa8f8936204b85da04a82521e787524db854e2c8820a786475384597861d4899253947a31a98c728519e1a3f088d645c43df1e7812a4d882364db854e2c883de30c85da1bea3e20a68cf607b87a12c8c1f22c843df176936e1538c721bea3e24d8812e04a82521e7a11607b8752264a31a)))) (q (q (q (ReplayFast.packedGroup 6 0x21986fa1a5915a6ec91425a38f711becd021be8d028d1a2451ecc56e32982368c49e5234091567b086df25a970915fc93682d812e0e69d3a07b83ee27289fe3c38ee63c29bce3c18eba7039e5234092323d487b20b582960ab82aa78c8f1a1b7857e30c85961de8596039851e6f7836a734457f24d89f27da8cbe1a8857d1b7c9f2763893627289fe3c19c0e3d4939221986a66f4852e30c854e349851e2d586de57f9e466c5840269d4f1b26e82962f591563c691767b88fa51ece0b624d812e0e69d3a07b83ee27289fe3c19c0e48c8f0e3b98eba7948d0214f89f204982be6e587b24519d8e4c59e3215f8cce32f854e30c851e1458d2601f8a327e3888613a457f25a8ace039857d4c5c93627289fe3c28ea6265a3e5451cd027b08d2200c801a86047b327289fe3c19c0e3d48f0a3a98d0214f89f2455939221987b13d4e02652843ef7948d0245291465499b923c19c0e3d4a2468d1856e0fb52338099105455c9ca340915648c9e1d0e6e0b614f812e24d9d3a07b9e526c689ca27f8f067329de64f89bb608d856e4c589ae8f6839a25a907e8df9e953dccb226bc8cba6d2439b0499e526c689ca24d89fe3c19cca3dc8f0a3a9839a6f486a630ca0821ed5c5b01f9fe14c5de526c689ca6ed893627f8f0673281ee06c93156edc93627f8f06703a0de47c5b970209f314c5cf7224d93160e65b1b54da2ce54953e335d91894c5c9ca48cc2066f451f380994b1418c8e223f9b953e1c96a87782891ecc6a61ec97da7814f538099499174c55617c865d139db1a3138f5104bc5d204b80d282d89f20b784e60cf4e4725a9eb5139c56e32982368c48d0218aa2462ef8bce3919c5a2f189ba0af84e63d486965c287de25a88613d4ca5a3189b19391c56e32982368c481ee27a82d604f81423d48d6721f8f852f9c41a694489b084855e81e45d378580d378e8be674e80d204b85d222693264ce89c60a685ea3c59125226c56e07b879e24d8d666e48f0639185ea2268c3247c8d1d374c4c2791489b6e48f0e3b98f0a6f38f0670389c609489362269f6a1a280620a69c960ba88da088821e0538cbe0738a663708dd23568e8248c8ada1af4d677cb9615174c12e74e80d215b81ee78e8be609489362dd8d664c99b920a685ea3c18f0a7038e466f39c960ba8222087906230c8d261458cf213585d1418c9c6418906a2269f6a1a880626ed81ce7ba9315359cb7604b9d3a034856e07b923678e8be624d93e26e48f0639185ea3598c3234991f31458cf2135829a174c5de1744d6724d812e0349e3a74e8be648d8b764f89b923c29bce17a8f0670389c6094889a7da868a1a880626ed829a725a2860ba822208791f20538d654f8d216483829a17aa28657d878a20c87e204f814200f871a12d93e283e5e3b0349deb24d8a063c19cca8514be77949d391facada2f947e71f987ea1e28861779cd764615d0b2dd88461f64f7335d95590e6cd7654840d324d8a06034812e74e81ee82d89363c18f0a3c38f127039cca6f38ee63a68f6e35d839a3dc8ada81f9d0a406901224692da27182d63409de5742cada0a681ee24d9dea3298d028c588da23482e60b8873a17881927425deb2b68bd61c8893627c9186462955a27182d626e89be8c58d22347a25a7ae88da2348b6e3138a5a21882e21ce871680c4f7304b9d3a24da0b607b8f0a6f38f067328d760e69e524318f71779dde677aa2453dcd56e5568b76823439b3c19cca35d8f123db8f1e36e80d204b9d3a15b81ee82d812604f81420e68ada3dc901a4048f524b64f7315b823607b923612f819e0698bee05280b62e0a0360a288ee8c4915e4629e390e6cf067328d763c38ee63c29bce3ae9c0e794a33615b823607b92368d2856e55b9186462955a2dd803e0e68f7230c8d293dcc9367da86a203384ca6ed83ea5528ace82b8f71823c2d682389be1a88d2630c9f698cdd1764b6607f3a68ee6255a07d1dec35e1de40d324d80d2281491b79492c9034c12e74e856e08d81ee48da0b63c19cca35d80d28ce82d60ab891a8d8a0b604b9d3a3c19cca35d80d207b823615b82d626f92368ce829a3c29bce24d92be79495128918bce271a3368a1950d246c56e08d8ca68c489ea07b92368d9896a33b891a0b5633b07ba33a461918a008a0cd034c56e08d81ee48d813e050a33a329a3128d9896a6f7970a03463674508f518cee33a548a3630379bdd8d2cca6785a31245e8f518ced522461918a6f780d3034803d8cdc9be1788ca6355914244f8bc67799b198c7c55624d822617ca2d73d7a2d504bc12e8c6c936838e0e2281631732f8c328a2cd262d59dd974ee0b627c82de0cf57376e497351d4c2122c1412f0b789f282d833e04b9e521d49d3a4ac85ea4aa829a883d1262718f1574ec12e74e620b3728e7987acf1e399a1e717a91657dac9c62245d3b24d9e5212d9d3a7cbca063c78e661e85d3b53a85de0a685ea2719d39783c5de6c4510339991251d4e0b64a7812e0b789f2) (ReplayFast.packedGroup 6 0x1a88ace0a284be77680b60698b561f9481f0cb9186462896e527478b1e288322ed881e052a0a20ba54e3323a05952bdbca80084961268545527cce65278d063428af5527cace8a247e704987e54f8cfa60cb8f0670382e204ba02652b93e24fccbce45753e304b95fe55c4fa73c19c0e0b893f204b89f20b7833e030a0263e9937e329a0ed3e9cc8e83b42e30b88fa617a8a0622f9c967038e564594fa787a82e353882e24f8832e3e9949e3c19b92552549f703a026527862a78a54ef17a9615538d6163e982e21789e290b8d3e20cb8fa60b894e253b9b92569921257d55a70a68cf679d8a05552d21254e54ef4f8832e0b894e23c18f1e399916657f9549538c60617a95490b8d3e20cb8fa60b89b9253842e30558fa64f8832e3c19c0e0e685e20a6a0263e685ea0b894b20828c961619dcd538cf7218185ea22a9559176c2ee0ba88be17654df3ae9c0e80853e33e980c227c82de83c833d4c5cdf67b38ec622d880148cca02281897a48c50870559c0e3ae839a178908635451573269cf93e9d3e204b91563e99b924c54fa704b8fa63c19c0e8099f8653751573e98d024f896160cb812e17f85ea52b8ca68918b82455a02e4824fa74f894ee04b93e20cb94e20a695465808cf67398fa62718f064c5d5f289f931553bc12e0cb94e253b95a5585c39a569cf063dc54e318194e153bdc0e3e6839a538c5ea55c53e327c82de4f853f327c82de09493e30cf9c7a03053ab2489f694e4c9368455383249a23d0a0c96a0a0428f24f828d3ecc3ca3ec507732390754dce00a35452431c5882533ec6060a681565c08cfa7c4500324c900148fc8d235050030559001054e3da34740c30308152259923e49088aa4fc9b923c19c0e8099d1e4e05243030815248f89660a682126e08f06703a0260b8814a0559bca74794e148fc9665e1a0de57f89c63c19b820719d1e4dc415303082de27c833e054923e4eea27e3c19c0e8099fd24e0523f0b789f20cf80c2084893a2818f063c38f1e7039d4e36ea0268c085e248f826e098854e070867212c81a6049a3da793523f0319fd25e641535e1a0de57f89c63c1a27e38f93aa4d989520544e3f57f8d5f3c19b81071c6ca8a041533159d6d053c57a82f40c327ca08a0308f066e493ee28140c382282de27c833e18e812e70380c24f89a5e4e440c370389f286494ee2818f0e75395fe4e4a026502923e490961a053815208480c675280c209881c63578e3e15853e34f895a557fc29a7329c0e33d9721569d6027fe93dd53bd5ba7fe93b54e4c29a0ba82e218193914f8c1560a697020b8939308494094cae25a32647b308987b14c5cb5e5644f730558f72281898225e88b60ba9fb68dc523322f8ecd484c1f2790520b6e4a27e5558b5e54751772608a013b3c1563b387fd455c1565bc81563dc8a021788f063559c0e3ae90872e0a019352cd4a17881567c288be22d9fba265a111400c6f27c44fa717e9c893dcca020e68f053dac93224895853d6cb1233a4f537039cca34e8d3e266971d3c6c71605c4f1710e987d35ac38e0fa4b9734f88d25d04aff2c49eed182c78a709429324e82121828c8679b968226082911eccc860a441cb81d8fc9030c0c207282611becafe337439b3ae9c0e05583770bb82ea2359f01088dcde281421f5a0821224d8c723da8b95074c91215141b307e82d504bc1d20e6a0b604b89f20b7833e07b822206c822279481ee087a31a4aa9b923c19c0e3d4421f17a829a0dd89ca08746b3165a1b10ddc96a79481ee0dd9b923c19c0e1be9c95088d0c624d822227289fe3c19c0e72588da2358f0e3a68f0a6f3a31a7948d021ac92aa400900a4a89ec2421852e4ac46b30888936272a1ea27f46ab3c783ef3999165088d0c617a9e520dd89c6088a31a4a9437734087b247191c27b042230a6821f3c59165074c39a04b83ee74e81ee06c856e794825224d86b227289fe3c18f0a3c38f1e7039bce3a68e663d681d217a9c96235821e421914d087d1664bd41d324d89ca27f8f0e3a68f0670385224c995a648292120a685ea7258cfa0ba8222087814e0e18f1a1aa8d6a3568e1e3708376074993d3c6c7361cc80b62b38ada0fa84ca58546b314885ea77a930a47791d657595820a689c66e48f165ac8cfa3c182220879c0e0ba83860538f1a1ac8d6a3568e1e370837607385de64e4f1b6e48f0e3a68f0a6f389367da87361cc81928d6457f2c8a36a1eb43ef0e6812e82d89360fb81ee794857e27289fe3c19c0e3c68f53725859603993293c6c5ea24d9e5215f89ca27fa31a3c19cca3c68f0e3a68f0a6f381ee0b786363d486a66f48c32347a3da81c829a1658cfa4219aed3d4e1465314f1b85194ed15fc57e271a31a83794d50fbc5ea24da31a0fb89ca27f8f06732a37685193811ecd4ca8c795cd1bec596039820a0a2457f532a10657543ef5358c6e4da439b82d812e24d839a74e81ee79483ee15f8ca608d856e8c487b206c89f224d89ca27f8f0a6f38cb2)) (q (ReplayFast.packedGroup 6 0x18c9edd5aec96228454a308b91a307b859e73b51035288f05322d31a2b0932233d898e440931e2808c8a3c1510340e9036338c5727414ac324d9cce851498f4c6815f03492fa27292aa057926224e860b27f91023c1415f4aa815e0c59bc9057c0d24be89ca837815e4a240d32639326034931e18292ca12e8ac24c88ce2498855e8d04ce326393262b0932231c80d24c7860a4b284ba5ae91a20cc89627ab8a124b9882e2b6930e2e18ce22fb56bb17885fa74d51a3182898e0348ac24c9931e4b293224c685ee4689125338db563d84ac318292ca2b0926233892aa154898e4c985f6034849e4c751037329e79338cac23388f5f2579d1d338d262034931e18292ca26393264c6893a338928a17e82123d79125338c60a2639326034931e4b28cf617b91263958c8b7329d3a34e4af7189993d127c49e79e4ac3316859e25b898e4c980d24c7860a4b28ac23498cf23428d0617b8af63398c6a34d91023f34af740e90362bd4ac325b903a40d8b7a1fa489f27b82a67fd47eb3478cde3388ac27a5460b40e903622796ba182932216a931634a8c8a3249ba9182d6ba034931e2639326227833a4c6832e40e903631c81ee87582ce0b6928a26f82ae0aa814235d8d2600f8fc23f18b560a08ee63db92e6761854e1fa827e2e08b8602a860a4c356f31869edd5aec89e0cb97ae30c889e0ce931a0cb80d24c7898e4c9903a40d81425bc89a626f82a60aa82c26f69d824a2828218192e632f96ba4c856f3227832e72d4cbf24d8c722b696f26be8cbd227d2626f7898e4c98602181889d6f7c98e4c99d9e4c8894633d9bde7d58dd63f29c6e7fe928a7b6a1d64aa81c2099c21a1568265767c98e4c99caa4c69d4324e8a063c19bdf73295fe79e889f4a29eda4aa40d32638b762279bde4b2831a0cd928a4c680d270193216f7c89e26393266f785ee4c69d420c595a64a25d4326393261778cf64989d424aa9d8f1549ca1750c98e4c9889e6f785de17b863a0cf86266c4489f2dd889e34a5cc731c855e729489f2dd889e04f9d420b3850a7318b4e75b85de4b285061345d6f6cc9a0a751c41669a5d4326f9cc5227cb762278d2174ecb86189993e4c355a756995fe3c15d377b79289263c98e734dc7a4b2498f7348d0240e90362639322739e012347498f263928a7398e3a4aa5ce7263928a18c9ede4988e864c689467348bb24c78a063c38ee62e08d023278c323498b5612ea1893a1c31e8b8498f7348bb24c78bce4c389d6739931a6eea1b67e192e649892aa1bc8ada08685f23098e863e3898e8f55ce724d8a068c68f064aa9c0e4319d164985cd3340903640ea1366eb5c8b3269bad71ae0ea35547e323f888626a83121f687e2020a049709c55e77b5bdf0c783320cd928a4b29c2649889926f79321709c33617792c96f7d03a40d895e78b467b0cd9c9a28688ee2fe8c126eb932619e860e18692aa6f2d7864a24c5f3178a82337596b3238d513e0e12e22b9d361f5894e7fc4c4729d8c452a2ca8a1ba4c4722386c23e08c45310cc2206b8c41583d96a58399ad16cd97e66885b2171997965fc5b216e997d380c442664434338083416edc8262165877889a252112841e61d4a7b29e805e0d05b8f29a83410e0c5260e05b1b8d1a0d56bbc55285e5ae32509d9d697c61a86a4623188a24d64fc246060993b0a98311622c6267b7587f340811635141cf06b81cd61ed8461cb9b1d5e6c70e1d9574300d801e051401b00c801a05157232a69ff15c7c966257886539cc06639c8b621af47931e488255c0cb865284de724da099288c13223084df88e819d0e0ce1a379838228884dd5bcc9362b689fa71a8cbd5b5c32208b8c8e750467f186867d5a0dace32e9ad5586c29a08985fe0bc41b70b181b5580c092011818a03255f729983461af8e723854f1729f9ae110ac42a3c555f3045a0e9556c8be23587392aecaba0fe554b0a9a2dd2d3cb4e0fe54df27b96d552bc93628154a33ae9cca26646e7251855e33146db5ba895607c832e1b9858e4e882ce1b68286527c9be0aa9d811becc923228a5a71c86f94f8cbae810531725b8ce10c2c2a60c2442b4c593e2109842a62f53e34c598ae10fa2794c5c442111842e62a4f174c58f1661e844a89e4f1710d8f154c5d9f66228432681523332185313dde3da34848c32728a0122dcf623dd8eba7498a02281897a22d87f51fcc8c21fc8e8d45dcca6355499b20087fe2349f95265c31e7f748075378f0645d92310bbc2ee0ba88d6236899626688067698d41482c39a4c585db3c185d947cc33672651870c79b8d3e9c72e1af483316aa291207c5ea0a689361e2dd467a942e30a685ea0ba40c304b82e21e280c2207832e89f9b9220c978648494a25448236325858652b48335488b5e556481f0cb92091e2c2e24f8878a1f9cd022f3a03d1e2cf06703829a3e993e225b832e3c48f6e3c78dba3c29bce0b889f257f91f208d8c9616194ae1e2956e484955a2078c323d393aa79c81c2) (ReplayFast.packedGroup 6 0x6f39d4e3998dba19785e273e94ea2719d3a52f9b963408d562e0815a052819e068812602d82d60708b0685b88962358ace1a888021d8880e536415b34094ea03794aa68194fe6c6937a157889e53c8f4250882a627b83120ac88f208288fe244824287f8d7e07080b60b5879a62181420565b9703794aa68194fe6c6937a157a342540479b3408d5627098866e5879a1d75d3b7529faa0829fc573edcd23c78dba6c6937a3d094220a99fce7d3812652f9ce703181a5734c89e53c9b9289f94ea7d394bd6c6cf421389421528c3165285a0722a94ea6c68f1e3999a05733cc5a34a8d1e317a0f63375b5f316a0d56c6c89e6e494f16bed2b203784b652a5a074ac8c5a03794aa3478d0254099f317b91653d0d9f253a8f425408d027664f4322794f267c94ea794937a03794aa31b8f4253f59f3227987253c59bb794937961cc0de4ac94aa5afe1ea6e4516f0ea84a53d0c89e53c8c8b22aa2ce53a489f227a1b64de489f3228c5a53f80de52a855e61c916e50882a677196be2278f42540489f3408e4e2278d2145bcc8a31694fe30c80de52a912e44c916d61ccc8a31694fe30c80de52a912e44c831e508916f7e495023409b1a3514fb7084855e3ed4c8b756a0d654080de52a85ee322937a3d0831e4ac94220a6821212d85de3ab4f437e294ea322937a24b80de52a912e44c82d20b39bf201e81e253fa1461578fca7329c6e7fe94228129be60829cbd322c33272d46db753a401187c9fe45b8f1d037d2b21b69422037937a18795027fe8df275380de4de8c8a53c833685694be1b694220849ae2153a385322c61e5408c8a17886da50880de4de82120a69ffa7b98df270394fe3a69d4e3c19b7e5348f4252f81c65ac94e93d0c93a0319b927d994e9187c61e322c6da508863a8e0833653c812e53f99f283046db186831a44b913232240df1b694d203794f26818f4250840df6be94ea1b694d203794be1a989f221992b20cb99ba81c813261c40df07b912e44c832e16380dd6bee3ca1b6d12e44c9afa1b69b5e53c46db2d789e21b65b5f6be81f281894222d794be44b913224c8a063c195fe54089ea1b65afb53a96f2508833a53c9b923c195fe71e9501681d4f272a80a653f59f316085a652a4fa72998fa52b7c3166f9437f0dfa29a2b758676199b7a1cb9b5d34fcc7234f583769d872e60d58270149825678c12e029587f18c818235589b626f882624483115b0c0e66f5549f73a91894cac2327f953277a289fd046c11e2cf811a0fe5323316859a2f0531f7018cde1a08b5684842870cb82854c6c55672847af1eb8bda1cc530f12d90514bec0a655a52e749e80a64b052cb07ba0914aac9ea5b0528b0a990ce4329bd9043c10e0a981850d5c3560d684a5202c22a760479b2d0880a1e65263498a1a279a9a45498d9f2681840a67843af25487e90a1c2361639d7276588ee0eb40df25a827e0a182da0b380de242949d468c1ee76583be143503b6ce8cba6cb503724591a13acc6f2055a111300cc026be4e4f34082a627b831e28588e223b88f235181166f948133ae9cca3ee88d234c467b14b9cd1057c61a20440d3057931a14b92ca0349caa4c840d3057931a14b92ca0cd815e4c680d22479c99034c15e03492fa19e80a64a2467b057931a14b92ca85692e60ce926218886124c992aa33d860279e855a3f09b423b98ada6e8931e30c867a34a41b707e861a06d415f14b92ca893815e4c9852e18792c9322c2a60b3a216263c1fa06d415f057898e08d852e4b285660cb81ee765a06e18383ad263d26214b9d424b2473f33d829a1818e4d14bcc8a61f852e263932514bd03a40d8d0214b9322739a03d14bc52e3408c8a4aa9cce61f931a24d89fe3c28f0e3a98ee6753a31a327928a30c86323558bce4c380d20a99ede4be8d2649887762d58eb26bb452f32292aa61f931a32393228c6928a32292aa32393221559cfa4c7987e4c69cce24d89fe3c38ee63278c3231a852e4b9890e23b8d0240e903618c8d4e1c18bce2ef8d2a4ca885e1cf5cfb3408c8a4aa9cce61f931a40e903673e8c8e7af932224d89fe3c38ee67d48c9d322cc8a7e19325322dd3a3c185ee733987e57f8c8a4a25d3b733987e2809319733d87e4c689ca7335d376e7865973dc8ba8255b57340a03e7cd9b56323895e8048bbe3468cda2df587f61f928a27c9cf64c997864aa80d24be80a63d7932173dcd0261f928a27c80d24be80a6793932173bc83e7cd5ccf03492f961fdcce61f92e5733dc7e4c89cce4c7831e7ab895a8b492fa4c38a164c9a1462e18fc63db9e5561fc0d271f932275f92aa0c79cce4c7855631e9d8a3e39cca85193260a989e228588e223b88f261f9be5733dc7e4c8831e7f792e624f82a675f92aa31e89e20349c9a85992fa23888ee23c89624c391866f9926227586f21dd85e2052987e08687fa4c98ec23b18e8a3f1a24171fc95e6f25bdf33d9d8d6f2c31e7265b573408c8e8ef9cf63465afb71f8d0e80f593f))) (q (q (ReplayFast.packedGroup 6 0x5b249a32689c7a47d49a3621911626891ea47c88f2461978643749a3621911626891ee6b791f68418f4a43789c64799a065525adf6219116188a24e34090de1789d9a0a6a1da4795887621909a26891ee7b690de0849ee677f91f5621d88647a9e5277f91e647d89c67b69a3383790dd621c5660cd9d79268c8aa4798a5200e859272a91ea6d791f6268911613aa10a437831a62149a33168d1e2689b5e47d9caa47a88aa4799eda5b290de426829a18182125ac5a2f3259a2727b82468c95a0782d831a43759bb24c9e61664ca621cb86c1661c18e644531f1648c5a4c7554380e9e61228c6f21a9877655088a21fe58873168cde144868161cdade6c0852669056bb2e18f41579ccf673155c72b69b41556c8f2461c61a46146db08686d954dc5f60869ae289b8dd5540cc563474fa376b9d6a212894a7e746db031894215486da09b4f9f13085f62e59e253a7c55a8d044db34084d9378c6f22e1a1fa7de4cc70318ada7628f9e3e88e9e3788cc5288cc4e2884f5b32585823d64ceb3258b121608ce934fcc72157a38a34f54ff0918c75255c1f276c89560c582a67719c8553cd2b272e54eb04b99cd3d6c95e3d654db57f9e992e5dcca3ae8b862e546171858285266c22e2b742ef2e1899a05582ed535ddde34e54d330e8c367ce54bf186830952ac2463259f99400c9427584c9305586f20849f726b8435700980320618355176c156400839a1764aeb3248aea33a467f133867d144c3c21444fa70148fa5093c02a00e824e8c9477b07b87793a5c6a63a5546f6899a3216e9a2d508c21a6b853cf02da33d4dec1c26bb53270e68dd5477e1ae8ad507f2cca2693cbcab22b8a29a7044ef73bd8b910d1cab21cb805229b95f60d18b628a74c470188c45303ce7a3cb8c3d1b0c0621b0438306b83812a6c6c6018888e2a6437f2ac809e0df437b30383793c5cf163cd4a9b88281d9231cb7e34298851d4d98a66b840266546d31b48752661840266a475310d840a65e46d365b9992107998d174ca9a51b930a12d85d241f889a4f345d317495e247595e64c284b62a6946e27786d205595c68b495822b685ea0a685de22691663ab93ce39688c623588da258828d1b4d30a12d8a9a83e946d174d1d64c284b62a6946e18e89f224d812e2818f1e1d499ce39993ce21985d21b494d5475d30a12d8a9a51b91d6578893617a829a83e91668a1814a39895c67498bb689f9bc256051d74c2a1b647593cd476c0ce4b251d72a6946e207a33e57880c676b958141fc12e0cc95e1356c0c61578ada1978e5a3a69d4e331d55a6b84a9b13893ce4c2894618e8a9a0c795e21d48a052a6dfda53584e24f3930a0a9894615785e60b381c26bb9d4e396a2a51d4cf0e7538a9a07082021d495d52a6d07e5358f0e7538e9a3b98f0670395361578d5a33195d62a695820319ae27db85cd41fcf1e39995361799165356d07e54d4cc732c8cc51d4d5362518cb21d49aee51b94d6331c56a3314a9b0808f0e3b98f0670395367059c5630c8a9a6e886e65358c6a2348d5a41fdd1651b4d5b253887a3c18eba47891da27b82a6091862641f9eb60c495c605287fa1dc9fb1331d53657a8cc64de94d5331d5ea54d9b923c39d4e3c29bce271855e24d91e247591da477923633181c207e8b064c9a16e225820e0858ace1a880521cb8fa65608e6e356862603b803e70e88ee1c44cc73c78e663c38ee657a95361578cc631a82467e64cc709192360a98cc630c851e4c282d650885e2459542301f91e2476a04d4dedb923c39d4e3b9888a4c282a624d8c9e0869d5230988766bb8c325608ace02d81c214782d67f28f960da85e2051a1de03f83114dccc9677352b317e8f5144cc3325ae499b37f8fce37d8ec60558b862664ebf3ef8dee33d88ce72543773af8dee0dd512f7c580ea01a82c9440c1e67904dfb17a855637ea0253d0d1026e44dbb36e8e6619781a215380b66f54c8b2718ac131bc9ee7f6a3d130bc31608b81826f94a233418c2d227cc6608088ae766a0867a0480f86f93711e6c0ea616464f20b87dd137c32a72642b31378a01090e012810415b056a1b653c82425089e5261c94e9090c19e64f815b067815a23b824250882b20c78a150acc15a0678c8e53f80de52a94f24de855e2518d0231a88ee77d94ea6e48f0e3b98206331424303794aa4de92b2056819e32394fe15784b617a85de071c64e7189d15067d5020679422071824232294fd090c0de52a81c661c8c6e66e94e9071c1c605294f2056890e4ac81565369bea5348c6a02994fe6fba35e4de41c70568c6a3c9419f056891644b91320a9819e53c831e6f982ce07e81e2812419f540815a31a80de52a819e53f824217b8cf634d8fca7499b9289f94ea07194bd090d4d22728a023c19cca53492b20a9815a31a891633d8d3617883120529afa288419f54080de77a94a9056c0de52a92b212d80de52a9a0653f9b1a4de855e22794f224d8f4250882a67348f063c28f0e3c78eba) (ReplayFast.packedGroup 6 0x2b38cdd377c592320cc5a2f04aff268819e16080c20c2836245a85927018c5a2bf8c822f0921d320c9a22938a422f58b862f4885e6db4aff2688a4e00d8a422dd83fa2f4921e2e19b6e6cd9a961f4841a63b46af668997e667467f33d86ad0d8d18a0d890bd16ac29a832436348a88aa4859b923c48f6e1649c063168d1e2d58cde33c8ace0d891e23208dde43f812688543632d58b7677692390c2c3620c29c7a41b43630c2819e6d791890c2c19e40683623ff831a0c2859219f430b0d885aa3ff861a0c6830a05289a24148b863d0878b22a80d116ac58241143630d8858238f90450ddc29a24e87890d8c0c23fc43230d89875030c322030837607b832e16a803a294852213a827e0f3850d0ddc3760c848b30a685225e1954920cd052487961643c43770cb903620c4323030858206789a21a5916a4068322433822e5278cf632186025ba915a2489749072c1ca79e432345a85fe58540c325b858206789a221f869a00d802a0c8916a406910608d92aa5b29a2e527a2ee433818633d967e0dd80c24524323160832218385e2268801e00e803600a912a2bf90090c8c5aa16089a2007803a00d802a3a3912a4028322538971a22c913a44390c218185d90c8c9a21608e8e44a900a16a801e293803a00d8a4200a815a3b390c25b5832208b913a2f496c22e188626724e8f16a82364dc48b30c8867d0ddc9ca1dd89d60a681560dd9ee222c8e8d3b3d61620186062e0996a44e4d6f007803a00d802a40296164304aff585861a43045836fb819e1609caa2bf4cb34448b0e4784aff71f90cd160c19e268858272a908a40686968a0915a27382121dd829a2bf8ece33c8cf62e0a03e4624c831dd829a27589ce3348afe37b9ffa41b4aff0849ec5160c19e1609caa40645830b7819e268803600a81861609caa4524583007802a6ee80ea160815672a9142031980d1abcdfe3f38df63b18b86181923e200458372a9089067c19e160895e1ab8afe74790792bfdbee16046af1608afe1ab819e6fb852225789e20938c8e5e190bd160c58206790a62bf86ae46196966e94aff160819e5289c7e42948cf2498e891abc58243a819e86d9071160c9a216086ae1a588ce8a090e26e48f067328afe43c8c7e5a590fd31fc5ee4464aff007803a00d802a79f90fe79e96ce43048cf17a89a21ab8a262339cea0829c967038f063dc9b921a596ea0344a2717a95a5233c29a17a89f21a5a28246195491abc19e16090720a685ea1a5a282569909e42f96b278a822618a9079160df1e06789a21a586868a094a23f590be4278cf617b89222719b9285fa14a3c1907a3208c7e7329a2e4468d3a25990b62e290921899b3e1a986ae4258a262dd8f462d99b45067d1ee17b8cf644589a232c86961a1801e00e803600aa2820678fda438892e35b90ea6e48f063c39cca3a69d4e34e8d3679e911a2e38b8a31f90c243c88ce43591ea02d85821328afd35bccf6007803a00d802a3d790c215485de728419f47b819e3f38f1e79e86968a09c7e64a8a0671f8d6d067ce6647b85ee067914e3f791f745990213f7c9a252a8fdd47ac6f247d4fdf17b8cf61a5a28271f992a2818f067328d3631f8d3a2e28b8e4469e7a3c38e9a1bc8cb21a18fde47a91f766e87362999f3d47ac0c6402514f47b819e1a5a2822689c7e64a89d647a91a621a86f22c38d6f52a91292c3c21a8299e79067cd6e39986968a09c7e64a85ee2599a2e067912a154914d067c5ee33d89a26d788ce84e9e7a446819d233c9661a5869a2c38a061d98f0602d9cca34d88ce31a826e1539cd547bd1166d790fe47d9c7e48a9b923c78e6647b916641b51ef17994aa44e51172689b5e17a9d167038dfe3c18fce22a91ee445911a48a9b92485511b33d8b8634e51176d785ea7459c0e3c188aa47b911664a8a064878c5a15c8bc1445c29a55297864459119552d22a485a1da44e51ef17a82de2689b5e18e803600a895e47b818641b9d1e055863664551ef25789e27458dfe3f382de0948cf65e191ee747824d47dc6968a0921547ac69647a51ef31a8c9644e85ee34d51eb8a091fd479c29a876515318b9e29445db9244a48a303188a1437c6961a787d9426c5de73849a343791f62689b5e47b49a343791f6600954a42689a214d9151437d54a42691ea43782124459ee647b5117479895e47a90de5e19d1e44551eb47991ea71f91ed47ad54a42689a245491e66219116154821a47a89460c782a672f588775f91e547ad1e6268915273295fe4378cf617ba14679e8d3647b911631a895e68951e7268915247a988647d9a3247989c62b091ee83790de6e48f067329e7a44594ab15c94a968cc9a2454988647d85ee33d954a42686968a091ee681c5de73158875b89b5e47b91ea437954a42689a22079151600d6e243756fb21296f95a9c0c6600554b552a1b647a554b26891521a596ea479954a47d89ea5b88d024378d660a585ea87690c6445554b1a596ea47989c61389a31461d6a6)) (q (ReplayFast.packedGroup 6 0xd8c19e08396e286d802a03089a200d81860d841a37458df636d82120a685ea03181563aca33e7f581a22f8922d0d8c01e00a80ea2789bb21a7887e34089c20a583623fc907242d81565d9992d0d8c6f21a589420d885ea7458df23b98e9a15f905e414855e2d68ada0708732330a21e223852d15fc0c68ff436343e8ffe43c80c62b6985d083c19e03089a2007869e21f803600a820e27886c61e6a1b603a83625be8d0205189c20a5884a204855e228857e3ff80c612d81325fe9806304a24915fc77625089e21a7887e34089c20a586f21a585ea0c29d162d68dee0708ea66f3a21e19e89ce1a9857d212cff241c9c66425479b007802a86d80ea5be80c2268879a86d86f227c909642e90be1dda1460298fc641c8ec60c79bca1fe88f20529be51e6c0c2268879a204855e21288a340b8c92436484b27c884a0298ffd212c6f21a580c60c2984e1a99e5a43848131bc91d2417830a43e479b25080c2268831e7f69bca88688f26f9814a1e691d241788a2481479b25086f2275879a1fe89861dd8cb11e6c55e3b08ec67538fc6851906e50891391b8c22e31b46c7083819e03091b627c86c643580a65be918d1b1c0c246d831e7f6910e17986c618c99b51b1d4de33c91be1779319083c19e03089a208391b646984ae43596e246f85ee8518fce39991f512bc93617a829a8a19021083c20e12b89a21e7819e030885624ca2023c18eba7579cca1b1814a41786e25b8924679e9ed644d473b09199391b1c9328808f06732a1461b1906e5b894ea3ff46c71328bb912bc9a2083819e030803600a84ae474902e2159dea47596e24368186055992512bc19e2dd84ca29380360fe85de0edda6a6af82eb1029b31085c20222b420f0ed91ca030922224f89a2067904608382163958e5a7328ee6851922a431912a3278c3257b42172689046030922208584ae43a85ea0a682ea8a98dfe1558fce44aa146431922912bd2221ce85ee622912a155a2a5085c14a055899a43a420f4888fe21a190a6031a33e43a82163958e5a0839cca753814a851887648aa32e44a421748890a6157a2a617b9e8648a420f031855e24f86f23958e5a3ae8ee63a69d4e1fe87366b8825e1e1821608385ce1b1806284a43b7030922226886f206786961e7904621583b612b80c61cb90a61e681921329ac11e6c9a21dd80c2488869600d802a1fe991a3b181863f1a1461ced93e48a44af26880c2488879e2159046007802a1e687761bc873a8dc84ae43a473b24f86963b08e9a1cd86a65ba91fd12bc22e1dd86f21fe814a2b743b7411877624f86f2204884a1ce8e923ae9cca81787fa8dca1462e0814a43a922a132863261683b612b484b41180b603190a602990ea0c592c9204d0461a59b4a1a991fe20480c65ba90a5204c6966d286a647f801e00a98525ba80e91b8d22243e91b617a85d9128c94e7a4419f406819e12886e234084a227a869e21f89c227c917a0309182268801e2908a3600a884a4a2810e2048156452992e6ee8b1d212c9ea1a7887e27089f22b691426ee914a204c01e00a80a64a246e3067916a12889a21a5881245696ea4229b823c19c0e1b8481345a9b923c19c0e204908a1b8c5aa1b84813431993e44190ce05596191b8d6e243344a3268917a03091824628cf62e19f7a3f29d2612894ae45a44a345e89a203091824628b8633d9f7a3f08e9a3f18ec63db85824508fca71b86e223584a20a6860605582f1128c9a203091824628b8633d9f7a3f08e9a3f18ec63db858245090ce0c79eae12891491b8cfba200914a0559eae0c790cd160c93e2b686f255044a38cca15a450419f0309182268819e46284a215c86e24508696007803600a90ce0c79c9a5be8326252914a051908a03a968e04c96a5128d1824628c7233d8696293803645a89360fe84a245086f2160897a2719fee4568b825ba84ca4229d528d7910643386265f244a324d8c7233d86961a7971a742908a4529b7e2728f4a3c1a14a441881217883862e084ca128458333da14a27e85e21808f064419cca13283867a38d3115cc6961a68581067c19e15c9169160c95a213a0d915cc01e00aa1b64229dae45080ea0318572452884a61645732689dae45086f286d908a0c290ce0d8dd126f2430b0a682128d5419f030918224d819e27f8f06703a102441a0267a190cd067c9ca7859149037c9661698b19030c0de32389ea0c280c2160819e2689e2a81085e22e0836245a90a677fa11e44a90ea093821a0a689663ac91a50d8c0de0c2819e268a0422e08d023239c7a3529f1e43340df15c85920c28afe0308696037a2827018c5a377909e2d58cde42d9b922b38f123db9dd9037c57216489a20c28afe0678582030836224e8a063c18f1273295fe3db9e7a0379c063168dde2d58cde43c8ace77640df3779eda037831a4c745732bf80c2067908a24e830a26885820d886968a08c5a45689c66e48cfa3c18f0e4339cca3a69e7a441857268b896645080c666e8e3f) (ReplayFast.packedGroup 5 0x417922e130895a26884a24819bba6f291d243e87762738e09043c19e03089a208381a212b852e043922246d89325f590ba2818f067039cca7458c7e43e96e2491410f12b97d6067820e06884ae082810d160d0ea02991c9082c93628180c214b8f063c39c0e7328ee6851858242490be19e820a2369d86153855631d907919edc965b89071160c55e74591221b190d514bd1ae48b921e24f97d642d9dea281923a3c19c0e74596e243c44af068820e12b8852067852e4e480c26ec89a2275869616091ae487920247386f221a9b92271a0561a99bd23c18f0e6d28cb632e8e9a3b89af21cd825616590b5160c1a208384ae067852e03088526ec9b665d38ada465918e6e48f123db9e566d98a4e28d8bda2df9b6912bc19e08381a214b80c26ec89a22938a4212b91964808ada19e8bd2160921519ec9a206781a2083852e4e484ae5b891fe43885ea0a6a28603444af067820e068852e268867a469873212b90d51ccdb923c19cca85186c75b891bd19ec1a2067820e14b9392030810e27189fe3c19cca85186c619e46e35b892391b1dbb221896e28e3923919ec19e08381a214b89a2043939227f8f1e39986961a788621f68b5619e85ea449883119ed0f23748ffd043c1a2030820e6ec974e19e96e227a8d0243a8d66268802a411810e2188156648467b2938a4248789a248a8bd2160cb866de452f03089a2488922e4819b923c18f1e7328e6631f852e491457f6e48f0e3a68f0a3a989c624c86f21dd86a61eb9bbd14bd6e21e890f90d8c86246641a3083819e0d881a215f85820c780c226891b649186f231f8b863f08fc67538ec6200814a6f99fda417852e082913642e85526b8458315f831e03089a27f6852e19e85ee8518b863f08fc63a68ec63db86c63fc858242446c72e1855e34f910e3e7902119ed1be41b913a42f84c21798d5914bc31e14b457f03091ae48b923a31c893e26886f20c79fda414815a155953642d852f25886e1068c362083819e03089a206890f248b923a8518fca71b8f9a41441a30d8819e03089a206891b649190fa1bc8c7e2e18fc63b18802055905d068c36206789a206890d643fa1462e18fc23f18e9a3b18f6e1608ffd068c19e293820e29083622f480c26ec89a214b893e2b6857e15781a28ec906d15fcada268803600a818615f90be5de8ff115fcada0cc99d263e8b86055906d14bd1be8518fc63f28ec671b9be2408436306780c286d836246d909215796e28d390d5))))) (q (q (q (ReplayFast.packedGroup 4 0x8808f063c28f0e3ae8ee6753862664e814a1ff87fa23588d21bf87021fc8b063848cce1b9829e0a8804a298a0fd14dc19e068853612b819e06885be77a86c77e190fd12bc1a206784ae0438572429855e1b19bfe48a46c704384ae15c85be38e867b06790a641181a215789a200d802a43a833e061815615a98f516fc1a2043819e268867a5c685bd08bc9ee08b9ede18ca3d116fc57244a90a675989d61a5869e74291ca1dd821a1798c7a02990ea5b894de48a8cf28519dee3ef8fc238c9f4e14a91fe16f8cd119ec1a2043819e268801e00e803600a893612b867a41e8a0677a8f0644e9c0e74596e2430467b2f58722170c5e61558c7a24d89d61a18a0677a8f063c38f1e7038e2e3b99d4e399a0263278cce1958a6214b821a21d9aee0d3853214a804a2ac85c216f8c42534886a2718782394452f41c96e242f44af5c6810d083c0b67e841a3030819e068922204384a24819b923c78e66083924617b9166417420f030819e0689222268810e12b90ba12892066e48f067039d1608344af128920625a84ae5c6922d0c0c2a608b9ede0c58302178814a36e44af4889b923c19cca31f92465c29136082820f5b890f9082c5e647941a306780c20439dae) (ReplayFast.packedGroup 3 0x738834e14a87027be8786361473343896e248546ff007803a00d802a17885e67b790c10c0c4ae068810e06789a21bf896a5c289362819dea3c7923a41b84c20c094ee43f46ff068819e2689dea1bf852e53b8ff11bfc1a224d819e2818f067039dea1579d1612b86fe1b8c6e243c46ff06889360678a063c78e661cc86fe3ff473306889360678a063c78e665b8906e1bfc4c216fc5de198453777a852d12bc10e5c689a206781a212b85363fc9dea53b852d14dc9a2067810e06885be12b8536091855e24d8bd61c889d61a586861a78e3a74294de77a8cf23f991d61dd89ca)) (q (ReplayFast.packedGroup 2 0xd39d1680990790d3c9362818f1e3999dea1c8834e14d855e12885e619784c217044a3007803a00d802a1e0434f1c88f06732a1460d384a21cc434f3c19cca8518686007803a00d802a14b834e1e0d0c25b891390d3c55e271886a3c39d4e3c18e2e24d89d631e85e608688766bb8ee2) (ReplayFast.packedGroup 1 0xe803600a89360c0834e25a822e2818f063c78e660e686fe43c90c23ff852f1308556197439b70385ea809839a402434f24d8a063c19c0e))) (ReplayFast.packedGroup 0 0xc0c4ae068810e06780c2268801e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,42024324645),(2,8459658733853248),(6,53560973),(38,34288796834),(41,16265550367),(48,65379523),(52,55617552),(55,33484804801),(67,27701380800),(69,4512023976262841487),(70,17211737089195),(71,104107),(74,34291162807),(75,21640823327),(77,65661037),(83,33470901936),(84,64039052),(86,32260022326),(87,32397148319),(92,31998184587),(94,3735817413582200452),(103,27700068416),(104,27700068472),(108,40441989),(109,6839052829272717),(111,12252775786643),(113,1173121464883232281),(114,17071126583),(115,18973426985476),(116,8669056259419814),(121,7507624615810182),(125,42021509),(127,55939717),(129,128117),(130,6677214817823),(131,7613663612555785),(133,64072388),(135,4476743347355161),(136,84197976),(139,8740593905254041),(142,25543392915),(143,24602290323),(144,17556951106722),(147,4439367833563511960),(151,19248976242696),(153,9859951067148820),(156,6782042341648674872),(159,12665898739848),(160,13834129844359),(161,25953922713),(163,521695769485215697453036638790),(164,8740407098905),(172,3419212731390988),(173,3501489495608204420),(184,38403325454),(185,19662099985430),(186,31691137579),(187,4476191175622161),(188,10066995192540174),(192,27700068449),(193,17548070436506),(194,2784866198106641),(195,13078217174158),(196,13078081645710),(200,31720032396),(201,59063961),(206,59081369),(208,3912342493732356),(209,7504533933577),(213,16382930536094),(216,1135437817539549638760580),(217,61429389),(221,13035388441),(222,16317984118961),(223,4229835351150095),(224,13690644608068105),(226,13627029000327),(229,16386434632887),(235,4494185912330711202),(237,31721608252),(246,13837357108357),(247,130677),(251,58133347345),(254,61429386),(266,31721605260),(295,4476189296586807),(296,13424758647838),(299,32400574144),(308,32397160608),(310,17556815598280),(311,30255710879),(312,81561),(313,4511848603484516002),(314,32528492178),(324,16798873380017),(331,5768872606098288145),(334,4476745495641144),(335,114368),(348,32405557955),(349,31189200520),(351,3982511264537161),(352,7895344335090272),(362,19664381686289),(364,25546014771),(367,42966741040),(371,25854794035223),(372,8950866227009601),(374,3418322745441809),(386,8740416827447),(388,25952075935),(389,34276208281),(391,1750639673706313745),(392,66945695),(402,23664296505),(403,7930736219359372),(404,2182033472508149274),(409,25954185788),(414,2069753176519723266144),(415,10106657350368782),(426,47395929105),(427,13080635981886),(428,27017948308),(431,11406618723912196),(432,11407790176242197),(433,13424901291038),(435,8601511335144137),(436,31721608352),(437,8319277216144074),(438,1317342343380087313),(439,17550495542937),(440,16518879961118),(441,13237654830219801),(442,15696547383940),(443,31865277069),(445,7929694120066585),(446,4494292361618747554),(449,8989225404431522),(452,15971962423431),(455,8139017555611783),(462,25549422222),(463,17061405727),(464,4439755275993715350),(467,31328406153),(468,46224544),(472,15970888681608),(475,2272847610726866517004),(478,48318105),(479,14664677542548),(482,65316880),(483,27971127435),(484,16386830994574),(485,16383070510219),(489,15490927663776),(492,4476807367376410),(493,22829382010892),(495,62215818),(504,1116428375678056000994970),(505,66974415),(506,4494185912733364386),(509,22967089927238),(510,22962927864846),(511,22967089927182),(513,7572182285841),(514,2309849042604114385540),(515,17555464748174),(516,2291078074262280245785),(517,16383207118022),(518,14321487285390),(519,8328092859929),(520,51415105),(521,16383071587470),(540,14539545317008946),(541,19257708261896),(548,11970670340647492),(549,11969020535539732),(550,8323793436185),(551,213),(553,29046966420),(554,127701),(555,32805062804),(556,4583553115474128415),(557,49555227215),(560,92324429),(561,2217886738612692785803),(562,28374564010),(563,3885168639723136388118),(567,558200172125780480395286),(582,13214696898576),(597,55918233),(611,6838846670842509),(612,8323796581913),(613,32405557919),(614,41759374),(615,7786519121491432474),(616,54101582),(637,32397148223),(639,47270115416),(640,92324444),(641,92324440),(643,59093200),(644,30255718560),(645,34284613792),(646,59089056),(647,6836922255742086),(648,124599),(649,17071112735),(652,32677944012),(670,39222266389),(673,1007758352622984467915914),(674,16040144767620),(678,8050397425685),(683,34288796343),(686,8389986462291622),(688,8743639365697),(689,8425038900453512),(698,17143556845752),(701,54357663),(704,17138178420898),(706,8530729728574626),(707,2291142000018746905),(712,11971017158466116),(715,12885191691639851),(720,16455554409626),(721,14388854860429),(723,65885834),(724,203589),(726,1117615574777223197204),(727,28642218649),(741,28398219206206),(743,8531211577296034),(745,2236369828554684335266),(752,33484300984),(761,12117460934669),(768,4602449121289536674),(771,22349966795876),(777,25854790888985),(778,12668854413458),(779,54345369),(785,8262059592213),(786,8989156282303138),(791,33482459832),(799,26267915427393),(800,65397432),(802,8743639362113),(804,2784589441151505),(806,8989020060222626),(807,13237654554444343),(808,8950049094532639),(815,2292093906378330686),(817,2183901750667260433),(822,17144229513944),(823,33484296376),(824,17143547129506),(826,33483501751),(827,7085755747341444),(830,2291247828820573713),(831,27425327757),(844,26267917806702),(845,26267917806654),(846,26267917802558),(848,13449173917031486),(849,34291182830),(851,34291178686),(852,34290130110),(853,17557085609150),(855,108053017),(856,151309),(858,15973971222664),(859,3519222135786339382),(860,3594175754554886),(861,51304526367),(862,3699312110342660),(863,3418732770896904),(864,7516303142908893722),(866,203529),(867,207625),(870,201485),(872,199439),(873,207631),(874,147217),(877,217873),(879,31723705400),(881,7931148401453197),(882,204565),(883,39486778407),(886,19318913398840),(888,6893260554543341129),(889,4265431905122360),(890,8743630958609),(894,4261783856242719),(895,221983),(896,8315627931721765),(897,201509),(899,166693),(902,199463),(905,213805),(906,191337),(907,211767),(908,215863),(909,4602484373706075810),(910,66940575),(911,33484271721),(912,28642218644),(913,8669814459806358),(914,213819),(915,34284607647),(921,222017),(922,13696690890888),(924,7083641952136104485),(925,1804118820294498826),(927,207685),(928,208709),(929,66962079),(930,7588219999861902358),(933,850138490570293909512),(935,4476739050561561),(937,213837),(939,1173121463805031446),(941,32808217236),(942,211791),(943,28604365044767),(946,11687544348772364),(949,13237654147853849),(950,215893),(951,2310066203854309004941),(952,7444104811786046486),(953,215929),(954,16867739141282),(955,22027461163),(956,8987851014896802),(957,13694432249957454),(958,208745),(959,208751),(960,201581),(965,48470706692),(966,32004480651),(968,201589),(969,17076600334),(970,8282786366043278),(971,2021313873753951759),(974,203625),(978,8743639365687),(979,15594727956),(980,28398218411039),(982,33483506359),(983,65389239),(985,6651789588668120076),(986,7473269964059214),(987,217969),(989,61941900),(990,7775921126929),(991,4439367835577029255),(992,16799417837709),(993,4186426006743361672),(994,19318912872496),(997,28507736741),(999,2291809882327772689),(1000,63292109),(1001,22279223282185),(1002,25549696690),(1003,15695473642133),(1004,8671391777107093),(1005,4476739048717849),(1024,9856644067895313),(1038,16798722586681),(1048,28360124552),(1053,34290918081),(1055,16455824414897),(1056,8492911834724921),(1057,14548702177541649),(1059,2292090394023583775),(1062,6677214821432),(1072,1681505132091699915806),(1079,31730014915),(1083,55941304),(1088,8775571979441286),(1095,11266773109733393),(1097,42979328574),(1099,7047890243490438),(1100,59089049),(1105,34288796813),(1108,34290888351),(1109,8988607743362210),(1111,66968759),(1113,42966744081),(1115,8389915862190734),(1116,2290839871045146),(1117,17557083487415),(1126,3826384948061870212),(1128,13287601824409),(1142,42021511),(1143,1024984620921898142724),(1148,59093185),(1150,3500503231390880388),(1154,1985002157303931406),(1156,65383065),(1164,5588936221332884502),(1165,93843),(1168,16386294125710),(1176,16241463478332),(1196,28398218412575),(1202,42021512),(1209,3681703569318248464),(1214,2291726483891187646495),(1219,16518876267057),(1221,17144231325849),(1222,4476815288858679),(1224,127729),(1225,19320792432145),(1226,14246448280199),(1240,66940566),(1243,2346418198381762461206),(1246,9861875215134233),(1248,23376050819604),(1251,6202226479489041),(1256,50672268),(1258,23380216818244),(1267,9430825713177),(1268,11694761639189004),(1272,34290918095),(1273,15421656855129),(1275,8741145934869076),(1276,66952887),(1307,6274935720271910),(1320,65355417),(1322,65367711),(1323,92336737),(1327,25946046094),(1333,2292128671981926448),(1334,4472890358521887),(1335,65635999),(1340,4475987439157791),(1343,34273848991),(1344,65663701),(1357,157511503089809271505358172689),(1359,8495820638884528),(1366,30255973023),(1382,55941280),(1393,1173570270384867277880),(1401,4476739052402713),(1404,1182874106877147323383450),(1405,1894190812847936004),(1407,108330527),(1408,18151609473545),(1410,15420046226005),(1411,44648608),(1413,6676408712721),(1422,31733932196),(1423,53549703),(1426,29976777892),(1430,114353),(1432,8743641181721),(1440,8600953362346544),(1442,24266304926734),(1444,16929735402646),(1445,66974361),(1451,29976774816),(1452,3418733577778198),(1454,4476193597595150),(1455,6677214805521),(1458,17140997254809),(1462,896254645896069791254),(1464,66946719),(1466,55937177),(1468,50675353),(1472,28398219206158),(1479,17143418954444),(1480,16863704746637),(1481,14937676148390),(1485,6345191731852225033),(1488,53577357),(1500,120987),(1505,33320479),(1506,65880212),(1508,64045204),(1510,8178677567555720),(1515,42021516),(1523,61975200),(1524,11770662554756),(1531,32808217284),(1532,16248049867459),(1533,33468268697),(1543,11013389038097),(1545,6907425749733893),(1549,3753902727493882410),(1552,65657045),(1561,8389849818127433),(1564,8175442642653239),(1566,13487298613820),(1567,17556546625183),(1570,48053913),(1602,28507736708),(1610,15421668110873),(1614,25543126158),(1615,66928281),(1618,8598480542018104),(1633,9766231613965),(1636,11407790846519817),(1644,17551431909438),(1656,21640813087),(1660,42982998545),(1665,4476815288859673),(1687,14250877730458),(1707,59091604),(1720,9856648229432337),(1723,9857680237408788),(1727,1118157802926763438128),(1729,4512201275197457570),(1730,8389848218001976),(1731,65880204),(1749,8989156284925090),(1751,130809),(1760,92324377),(1761,17077386777),(1762,56404766239),(1763,39219120644),(1764,92324437),(1766,64852633),(1767,43109365848),(1768,25854794034713),(1770,8530935485400226),(1771,66972910),(1772,17074703667395),(1773,2217904083270107237518),(1774,59087561),(1777,13237654827074073),(1778,59093151),(1779,213845),(1782,13353362459780),(1783,8736113454617),(1785,21516594318),(1787,65389209),(1788,65389216),(1789,34288812751),(1790,193345),(1791,17077404216),(1792,59081392),(1793,127724),(1794,5174290599591316502),(1795,211743),(1796,20217227660815),(1798,6836920641457284),(1799,8177095005516424),(1800,32400315019),(1801,8743630960665),(1802,16524543891627),(1803,62215821),(1804,28506688165),(1805,27432946341),(1807,16318115456154),(1808,15696548432516),(1809,8178677569393288),(1810,4511953607518925965),(1811,17144231334584),(1812,16524542583437),(1813,28641167508),(1814,27423743629),(1815,196417),(1818,4602484093718705294),(1819,219935),(1820,8777776389260450),(1821,9575584497410568),(1822,130753),(1823,65389215),(1824,5588619561984085017),(1826,8988401584932002),(1827,89440853),(1828,108053080),(1829,38403325462),(1830,59093152),(1831,6836921314907270),(1832,4476807771353143),(1833,2292129221737740344),(1834,65389249),(1835,55465242143),(1836,28630398105),(1837,42022041),(1839,7427572280066060822),(1840,26267917779511),(1841,2292129427896170521),(1842,211839),(1843,33471164578),(1845,17144230548152),(1846,8531211309384866),(1847,181057),(1849,9575172178977292),(1851,33483506383),(1852,34276146236),(1853,57610650204),(1855,8988677133927586),(1856,17144228196409),(1857,17143547130018),(1858,16588961583812),(1859,66972831),(1861,38403325465),(1862,7614489052653700),(1863,65384631),(1864,188199),(1865,220001),(1866,32805857988),(1867,38403337759),(1868,59088585),(1869,1750639673706313776),(1871,4602061611485199522),(1873,22845618213),(1875,215833),(1877,23666968618),(1878,125083),(1881,4041639283470139961),(1883,31720032316),(1884,29039083673),(1885,125171),(1887,59076255),(1891,4476807771352601),(1892,25950240921),(1893,50672264),(1894,128213),(1896,16315023723140),(1898,13484006623433754),(1899,63292105),(1900,64072345),(1901,24266715721776),(1902,16868546303180),(1903,7444104398663094806),(1904,196473),(1906,42024588),(1908,4331844943832257678),(1909,6128983214411520585),(1911,26328300025904),(1912,4476745495640081),(1914,17077420609),(1915,8743630960696),(1916,59076249),(1917,110805),(1918,28636430489),(1919,66945719),(1920,27555080325),(1921,17209720648779),(1922,5912987797264043076),(1923,49840702),(1924,63275703),(1925,66970317),(1926,17076600342),(1928,4474833747481),(1933,33484271767),(1935,24266715197488),(1936,65383060),(1938,812829790063401643028),(1940,109209),(1943,32797451427),(1945,6781620129186754616),(1950,100204087),(1951,66974449),(1953,66970271),(1957,17279518606498),(1959,26328300023856),(1960,13268983380734000),(1961,19662099985433),(1962,13237654558633497),(1963,30252831392),(1964,4402949244878872597),(1965,8670227180917398),(1967,8989021002106018),(1970,62740106),(1972,24603604110),(1974,50687647),(1975,49888921),(1977,17077386774),(1980,276136600307031751799606276),(1981,66968766),(1983,8354667073706632),(1985,22962928651278),(1987,16383207119558),(1989,13764335571590),(1990,29167271566),(1991,66974367),(1992,6836922120737924),(1993,13041436692),(1994,23038102395966),(1997,65389264),(2000,22962927866382),(2001,8329029759496),(2002,16798482269346),(2003,109257),(2006,51304526398),(2007,25320606719024),(2008,14045656717961),(2013,17479216169535),(2014,26267917808238),(2015,59091664),(2016,66974903),(2017,130743),(2018,115413),(2019,8811376985315972),(2025,33067462294),(2027,16314604524676),(2028,2125490676725617083546),(2030,2356472129819651091470),(2031,13764333998724),(2032,65392824),(2036,98999),(2038,48054431),(2040,27417975428),(2042,4186954940561836165),(2043,2292129227782001734),(2044,15695473642125),(2046,38419578393),(2047,27425315460),(2049,854655586344896292999687705),(2051,16524814698700),(2053,8177645701632135),(2055,17208109275802),(2057,75001375),(2058,185157),(2059,181071),(2061,13699912116360),(2064,66974446),(2065,6836922254167172),(2066,6836922119429764),(2067,1792762621682012202116),(2068,25953922736),(2072,41759380),(2073,16864778488461),(2074,16245767616140),(2077,112509532),(2078,4474294779414),(2087,8330640375321),(2090,25320875153456),(2092,600867924395233461967372),(2094,16313948932740),(2096,50691256),(2097,8390194910039181),(2098,10068163423646225),(2099,7226149638837894),(2100,4367909821669803170),(2101,130804),(2103,17071126559),(2104,13042216479),(2105,13041430047),(2112,66970295),(2113,8743639346719),(2115,28963814796825),(2118,16592591494832),(2121,3500820990655270020),(2124,13764332950150),(2127,1750498728841849876),(2128,27836912287),(2129,51304526401),(2130,2292129226040586302),(2131,32400841412),(2132,34284602015),(2133,8743644327449),(2134,59085472),(2135,32405559968),(2136,29046950533),(2137,32405560992),(2138,8738252460667415),(2140,8952248132759136),(2141,8743639363615),(2143,2292127782259424311),(2145,23666915877),(2147,14321487285439),(2149,47276933720),(2150,23666968716),(2151,17479191789072),(2152,31719973413),(2153,8811376984795789),(2155,5316572067735800836),(2157,115353),(2158,14595412521561),(2160,22967089928718),(2161,8460703375923343),(2162,185097),(2163,529875341137305143610372),(2164,42024596),(2165,50675348),(2166,3418733584072218),(2168,17209049584794),(2169,42966728209),(2171,16936996032198),(2172,16937400258246),(2173,8494305050463368),(2175,9859946764315668),(2176,47270113357),(2177,29175922847),(2179,2039045765560024602),(2180,47276409436),(2181,50675340),(2182,59091616),(2183,30254925972),(2184,6836921314120841),(2186,15959188607548),(2187,22832761357),(2188,44648588),(2189,30255718093),(2190,181009),(2193,34291178679),(2194,130796),(2195,99006),(2197,16800081341604),(2198,65653453),(2199,46221452),(2200,117445),(2201,189281),(2204,16524545464485),(2205,16524537583269),(2207,92324425),(2208,65383108),(2211,14389802781321),(2213,59064473),(2216,24234110000654),(2217,21998972989457),(2218,39487557126),(2219,39487557135),(2220,14177456167558),(2222,39489129999),(2223,12674085459118152),(2224,12674015933009969),(2225,64073941),(2226,39489129993),(2227,17071122975),(2228,30253355680),(2229,1043991537519855418902),(2230,4476745499317318),(2233,8947705116392976),(2234,4582423495455047223),(2236,52773017),(2237,65630885),(2238,2292093695651249166),(2239,16524544690380),(2240,38402539033),(2241,3418733988048944),(2242,14040288801421),(2243,7893821484461105),(2246,16265801247),(2248,25303962917424),(2250,8315629300930608),(2255,8323788976648),(2256,8743630958640),(2257,17556412662946),(2259,8738848281),(2260,2291984841444441622),(2263,17076600345),(2267,4476537196818463),(2270,25953923232),(2273,50688160),(2276,8952248126176799),(2278,59091649),(2280,61429403),(2283,32797436037),(2284,4476744293707807),(2285,30249676976),(2286,28507738309),(2288,115393),(2291,4349823607406954632),(2292,4584398230452530326),(2294,65874060),(2296,8952249468354079),(2298,11688989202617361)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28612,get4 s28612 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28612 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd68b072ed80c22e749d72758d81259c40610098c11bec96e2ba9c721be93150ade04a0ad42870a19c991abcf622fa45b31ab85b225985b665c45a3168a22209f4aff23e95f1045c1160c44adf09186268134ab73ba9f4929fd7ee3eb8eb5170c1c21704a1729b805a1af49fb0ef87ca70c83c21da49f728aa2fd268c04635e499f0308ef22f449834fb93e6248892e4fe46d726d86d525ecd0e3449cfe74f496716c9999125c49668e494b33d85ee1959ca673d8e6124cd7e22f797e5236c09e86b48d7149815922cc4325c448a710e97a9228c35a220887e2cf8a9629648531498ab6373484b049883101dc07676848132af8811210ce163819b8d1b7c72e1b7483326c82d5204c88221f8a82834480f0248192032480301a887e22180fe47e47f31fc96fe10796dd1fcc442103972d1f6d6a209696311ebd69e096962d1e8c8e2878479b2ada2ba7488b911e1ce1e36981611e0c7821e1879a10d840a627479b628840262f47871e0843a101843269947831e08786626841e62a47871128422691478362b9a4e1069ab50c8c50a0c8477f230a27e55e477b21e89c11ccc92677545d317495e91bfc72e61546e3301a1c51b7c05257d46c729f8e71099c946099438b03383891b0c156482403300d8031163c58e1de468702d982519ec3164ca466f29d86c1185d7f203045db0afa309170c9462d6403300ca0cd15cc2021df42231308eae19688be08845371309172197898281d8e6112bc8fe27044a32f3987d0e6c6322f38182203428723b9bad08bc95a47c41a33b08fc2378419f31e821a3b8418774a850a229410f89f92b23c140c3030810e061822e43e81a2488828606790b90a1c6224919b823c19cca79e9eda44d41a326880c206181a248b810e08b90fa18892462e18a4e2908bd20ce84de0ca895a6ec91b61a5801e00a99be674872e03a981908bc0c206181a248b89a208b924618182ee41741a306180c2268810e0a1839a42e81a248884a271e9245128c93a1a5869e1819ffa7038f0688091d2742905e17691b50e6c6960ce92220e6913677f92465ba920641789c62488cf90e6c33a488829a1a585fe08996b25ba92050a1c18603084a243e41a3043833606180c2268839a76ba15e20491b5061c53612b8286068810e029857242991ca785818515cc01e00a85720cda15e03a918e425981e40b4187068821204384ae14d82de293803600a922a33d8c721819ffa37c8dfe38c8fce3508b8213381860fe84a612a8372183912a156923114dc4ae068810e04b99ae29380360fe998a10084ce66544af12b8286068810e268853642982124119ee616a922a37ca0d677f8ee630c9ba244a45370a694ae3c19c0e57fa02689385e27a9907a77f90bd12bc10e71e810e0688336030a15a6ec99d60a189a22938a422f499da12b923a2b691bd12bcc722e1a35e42d4287068810e26884ae183828512bc4ae00e8a5213a832e1a596ea0b7858e0ce91a219b85e222c8d6e44a44af0cb803a18581ee7659d920ef858e30a41a304381a212b853608b90fe1a596ea438833a43a89c624a832e33d8c7227da14914dc10e71e84ae068810e43f853641c8946007803a00d802a70090ea2818f067329f5a79e85e281490c114dc4ce04344af06884a3043815f0c6815d0e6c10e0c0d55a6f241a3043a3c2068839a0c090710e6c1a243c810e030832e8bc90d66ec88622b699c50c0c9a206890ea43c822e43f8cf62e19f7a0bfcfca0b8dd266e0422f71e810d068d6e2043858a7b680c227b81a28f4831a08b82fe8de422f0c694bd068c10e0c6a205067d6f2043c30212b81a2043819e268822e0e684a20b781560b88dfe3f3a14614d867a1b7922914dc1560b88dfe3f3a1460a685ea27586961a6895a14d8332170923a42d8ca6251a33e0848b5a02d81c21d7a21e2109202473886a27387762678cf27ee45c313080a62269bba42545377ab80a647384c286d889a42544a30e6822e12b81a2043819e128895a14d9fda43c84c228590fe8d0855e75c907114dc4a20e6822e12b81a2067831e0cc90f241c84c2157a3421b144a30e6822e0c084ae068819e48790ea1309fda0c590a6157a34214d439b08b8302068810e067839a4119d7e3ff439b1a5869a0299046256902e7ab88420cc875e4f38ff108bc30212b81a2043819e268822e0e680a64119bba40b439b1a5869a05582e237c8dfe3b98fce8518f7a056921e48e8c7a155895a86d90b634089468cf8d1e02d8c32799876508bc30212b81a2043819e030801e00e803600a839a05690c244a895a08b900a41e84c2157a342128439b0c084ae068810e06780c2155839a43c921e0a9895a0c7822e42d89460869cbe732a1461b8439b030819e04381a212b83020e685e615589a23e7834e3968ee675385c214d895a0c7822e53796e242f978a2519379170c6961a690ea256a1b641c8c2608388750e6d0523ff839a3959cca85196e241b45375b892290e6c5e6449434f130865d) (ReplayFast.packedGroup 6 0x39190ea439948650786020a39b2a2c08865391d9ae3918ece58997861818ec53b3d9e25789b864f04e474d494823739fd25074dcf156858a6ba4bef86d8bee2138dce25b8e468f89b127478635391cdce50f948617b9b1218d82363258e45373d9ae3b38dce678952a5788eee35b4dcf5588dce5874eef54a95da13092fd3b3d43e51f94865209de24a34e475ef9b2a2198e462174bef86d96962138d025ef97c63488d1e30c8a8e2dfa00e70f8d4e89185e22fb99ae0af98c23b395de04c932d3b3d9e254a95da53384ba37e4bef50f947e520941e12e889e2fb892a51d4ec76c4860e53d45ff53385fe137c55a1374ec36c78ebf4d2934e1a993453adc65619684c24a5855e4924eb33ac860617a956d3acd44217b948d3a7d3061a992f13a6c33666b4e8f0cf99ad39cd3c24d48e5302993f9199cd262d38bb9137daea0a3c6666c441a331c8b8606886f213741a331c89da2b681a21bc828d045c9ee0454de331e8556333461315586111d0c7422c74baf2b68bad327cc7a1559afd2fbc5567a88c9d2ebcb862fb8f623ae9cca3784ba37e18159285c6566fe86e51eac7aa285403300880312e6cba22e68bae0308a59384e0422e68ba24f880c271c43af31583ad017c05e3c5490b1669ccd202c90a202419f251819d382c6063af4e07063980d37dc14a7c14ddf18c8391376ccf610185d5374c1c27464dcf58994824cb897b1308d6d1c1c69a1a785650e4c97a1c1424b09283921504dbb18d9f766c44d1317d8d11361ce664474d83870a02e280481b20680c135ec83e4c44d6f17e94d9359c7922164d5b17b91250cac5520ca4b972e18b961ab4d4320b9f0d346c45e69a49171a9945d191cd028968d223478b6e8d19c89128db121919ae90f8c5523e29aed038c0e20f8430f18c830e08e80c20ad430f18c84a206089160c34cdb2599abd314ccda3148d1934fcbce0309cfd337c5f20898ead331c5523769aed324c5f61b64c4b0f8a2f60fa498b3d98be9066cdf636d8199261ddd2217497f26d8d1d22fc5fe73c461324d86111dfd5fe3c18a0622f88ba78646c3485920e00f42b312f82b1159c8260304547211953d14dc5663169e3614d432b17d893a195877e76341b71b0832a519831a06d45371598c963168cde19c83b215141b70ca94660a991c6470a1d606d82d10cac97e0cb897e26194ca14d95d60ca95ca5fd95d224d95fe724498714d9786575497f14d95d6181832a57293be08795d247191c21629ccd1dfc97e6e745371df946614d9c7a549484f0cb99ad1dfc6221b0d526177877d184ca06737834d16bc31e28644df26289850cac32a51986c254985ae4ef884e5759b8672a95d10cacd4216b93be21395d62518c720ca84de5739dae034957a03183025498d3e5329f4617d95362b386da1bc84b284695bd0cac5ae4ef855e1569526532832a18444df034884e5758c7216b93be331957a25684de5498d3e1308e9e53245af0ce952616b8326519484f213a1b64ef484f47191c2213a1523129dfe51995d253283de827484f54985ae39394651dfc0d21df95d616b946664f93be21395ca7c79e8657495ce15794ae300c4c278f484f16b94661df8e86575481f0c599ad1dfc5ae51991c647085ee33d884e56f881e5328d3e5729dea574877e0c593be24e8a063c18ce22e595cd1dfccf6207877e532484f33d85ae519881e2bd94c9207c5ae519931a76395d252893bd1dfc5ae7f6946516bc6c2572853657585fa16b95ce177829a08880d116bc5ae53286c2572853657591c64708ce2574881e04b93be75c896a57f8f061df45af1b095ca14d95d672b8f0684195d20a493be89f957a16b9b9a3169c4d1b0d1c64708d5a57386c2574895e86d8c925758c8e7cd80d23009d022134c9386d93be35695ce1b095d234f9f3676b94ca20f957a15480d232495bd1b0cd5a5738d6657586c284094c9356cd6e5748d7a35693bd35ecd6e5748d6657586c277c94c935bcd6e575853703485367e194c935bcd3e53285fa72b8e566fb93be03485520d346c3034853714d93be1b095d22078d5a57346c314d93be15485f235b95ce21386c2572484f4ef9bf656f8c9255e884e7cd4d6f14d93be1548226130a07914de1b657285365a595d11b0e0424f88b821b095bd14dc5f247191c2155853602695cd359db864ef80d277c94ca12d85564234d5b0348d4b1308899207c55e0849d1637c9d4e20795ca76b957a6b880d134fc0d275f946612d8d3d350dc7e5744d3f3d795d23ed9df24ef4d1373085527a749872619fed343e1627fa4cd31089a69330c0962aca1cd32cc8ea23b8ac931dd6826a94be72599abe2f998b131bcbf612949672599a6a10c98a5310cc4231b840e109996d31bd95a1009955310d95e65e83fe6634bd37558bd23bb9abd2f4e18610099f9205c69a1a788160304bbb4988bba2f4840210d99e92f4d9f610799dd2eed26286884428ca4b9f0419c2e2e4cb4e3484b5b1649fc11ccc9ce1cc4b1b)) (q (ReplayFast.packedGroup 6 0x2198c0a2fe8bd66cb9b3617f8483065840669a80461cb8a668b08cc23cf9a3a3639602120991117fdb1e70da25d15ed8c21289abe10e9b31128c4ca02889f22199b290bec2da1429d5a0b440f703d80f20be430b2a49ff10becd1a64442f71119a090a3c25a076415f10b9abd053c46275140e31c88855037c06a0b540a3037814e03780a20a386260578af609182a60c4816a03884ca6af856a12840e354a92ce6ca885613283862c58132630814601f80e10a3c28e03780a20be82f60c292ae4cc9bde499430b1329abe12d82f71329abe057956652992ce180830a6c482f6644430b06499ae0c69566458916a529939679e8fc2753887617f42fb20780dd0bdc2fa66b428f0379e86028c0de028814f0c799ad028c28e037814e0e680a2557962217b9b12189962233d955e056830a72840a36ca839a05397be2198722060899a2bd80a215e971e66b87361cf9b120bd9eb631a87b233d9d8e34d92ae3618fcd1ecdb1253e933215484c26ba9abe335847625f9dd11cfc5ee1ec473742990a2242457b053839a21987221c280a2060899a2bd82a615e873e759873677b87b317994f91cfd4f66f796251cdc57a75986563969d4e3958e2e85c8a1630c97be77b94fa086826614a8d2a07084d63caa272146457b4fe93fe7599ded028c1822668af664487ee5ee97c2458916a52993965599e7a32186020868fc23b98e32227954e24b8e8a028857a17fc90a558457b086855a30992322b48d710c2c556154961e52893f50a3c85e6ca414f0c699ad037c0de053830a17f8f5a0c285fe15e87360a3a1b621385ea3b089924cfa302084829a7888f723828cf61cfa35e37f854e12c8e4a17584d631a8fce0fc824a5a48dda34e838623c98c22e08a0e129883e8ac428f3d69dae86d8ef20848eae0a3883e6ca473776ba1b61cd8f5a86d87b2213c4ca12d9abd1ecd24a4a59c264a647374d0927a50c942e031984604c9f6263045ff15e8dba2c08d4d15ec57a0c2428f54c92d6547828e551457b6fd84df2ec84ca0d59bf603080990c2ce8e137896e79f8cea0c244df3a384de0c2823617fa3e21cd857a0a687b235b8e0a33d873e57f84b239284d639585d619583f215383865a48c6a3c9814a06484a66ca98462ed80e621547b357880a658945ff137943e52194824a385ee7d683ef0fb8fcd137c4de1cd829a840857a17f84b633745ff53380a653d457b54a80a655844df43990ea026430b36e8b0250f428f1bc8309053c5fe03784de15e84ce66b832e0539caa8e4828e2c48bc230c87b23bb95fe5e18dd63b494ce52e92ae4dd873225080c608494e609889523438dd11ecdcd631a8eee5e1a35e4dd457b72a90ea4399486741857a0a3860250744df3a685fe137829a66b832e3b396261818cf61ec8ec5137c5fe521948266b832e4d49fd2507860213745ff03790763a680de2138ba23918aae17f88be53d45ff02985fd2e8c84e4d494822ab8dce50747374cb82ef02992fd037cbee0378e8e0bb87366d78ba11cdc7366d78f5e2c0c6363289b111cdc7362c08ba33d78db92c0c95e3408c8e810a24a314a00d1cdc7363d78d4d1cdd0ca4339b550bbcbee0378e8e2e88db60bb87363ac8b0258a933612d8d6d2c0cf7a2c084ba35b4eb31cd8ec2500897a502473702985d231c8736084855e8d447373b0897a4f142ef3bc8f620848eae54c95724b595fe1819e1a3a48dd60bb88ba234954674c951e03190021cd81c21a99aae5554eaf029936d36dceae36d8eb25239356579948936dcf664a5935a51a949217b84c233d8eb65358e5e2e1813236d94720699d32031945d3d9cdba3d9855e15a9ae93d9d35e17ba1467178eb5245d46a24594793abd34251094325128cf649e84be51094466af8eae6cd8b8650d9d3250b8ada0319b2e3d0c3d66114eaf2e09f7a3f18f6e8c84d4f512863650386026c44ba32fb80de3a38d4e3d082123d98ba217a89920a68eae12e93352e8cf7a78885522e84f7b08484c23dcc5ea0a68ead3d9cbee0378f423a38d4e66b8f623d992d667892c13d9cd02348a0d62a38c327e18f663dc84be6af4f73460917e0e4847611c9bae644890e32681561e495453d9d9e282794993d8d2fa54b4f433a38d4e66b8ec23bc9f863d084c24f180a65004f433d0937e3d1c29a3374f436788dfa4da4ef34e280a64e74ec349b80a64964d4f8358c323b08f427e18f46353815a3bc94893d1d29649d8ef315785e631e8a15353d9ae3d08d02348a0d62a38c325ef97c68039bae3538c6a1788eb63968ee61b9946a43d90fa3bc8c993d0e0d630c9446510943249e8f4274c94361dd9f865039ba23e48ea6227943a273a3e93d0d44251184da88a942d3c5d27e4a58ada4a44ec33408d228358a8e5ef97c64d28ec24928b7e3bcc13270f82be6304ec3886a15a8ee8ec1394ce564494e4739493c1037ce9a0374b034cf80a64c240df71e8bee7f48e462c08eee5e193768d78c6a6ca80de2194eef489922a2424b03) (ReplayFast.packedGroup 6 0x19805e02480c9027da0a019805e02780cb69a841202898c1027c05e01d9a0a0ec9a3a6cd879e117991202798c203d8056057818a3d0409f70b80676cd80760179b32027806669a84160a340670ef9b326828446630845668e845e6448a7201981626c740670198341027db366cc8076017879e03280e269a842263083c26cb8a5e058809d038d8466cc8076017879e1159a3a04e9b2e297809e05898c201180e2644818a03c815d04ec3c201d40cb6119a0a032813a68e41631f39b2904edb366cc841669a804e29c80e20d09911038c45e01d40cb6cc9a0a105809269a409f61180ca6c7409311580776ca809201d9abe017879e1f287d26c798c2016809e25983ce6cb83a668e80e26cd848e64480f2063813a8ab40e301d809e02483a668e805e1f498c21f29b1e0169abe1e780e264480f2063815f8ae813b3588139038c09201787d26af8786259409f024805e1f4a25d024db326af815e05940776af984602780e26ca8a960d4805e1e787ca1f49b1e630896601481962cf80766cd8bfa123991202480f204e8d9e3658b523688fa66cb8abe05887ee122899d01dc05e1f498c206587ca6c780521e780766cb83aa68ea2ca3858d9a04e80ee1ef40e36af9b32038816710e98c1038db320279abe0ed9b2a041805e1f380e27b29b35038db1e29b9846017879e0389b2e032d87a3e9a02a03240e32c98bde29b805e1e783aa68ea2ca3858f022d9409f017809e89780a31f49b29025dd9a3e540772f88481017c0a201d805e02580e2059828f0ef9a09059db2a038809601a814603f99120429ffe69a89f25ef97c630481660a3885e6cba2627749b1e11b806668e8ab22109c11038c0960d183ce6cb83a668e8a9601a89f25ef97c67ff814669a80fe23199122f5a2ae3888efe6ca83ce6cb8a968a382f66c79b362998b2e3cb87ee0384347025806a05cdffe2f440975ef97c6025817201f8a966ca828f30488c605141736ca9846682809612c8b5627c8c12219885e1c8870a05c9a6a0d19b2e29a828e2e086e241f99128989b1e1d9891e11b9a3a3cb86de2faa266880428f61183466cb828e2a3a2626ce8d1e6c789b677480fe051807a6538a7a38399910a3d7be5f1828e2df43475ef97c60de828f70f82be66b409727c80960a342f72fea00d025ca9601f83526af97be5f19ffe5d0814669a80fe231991202582f63078b322ea8ab50bdc07e7ff814603f83aa31b409761181922f58bfa3029b366cb80961c882f60be9b1d0bdc052299880e872a2c1025d84670d88566c7987a1fb805229980963d58b2d0a3dc2e2f4405f01d805e0a383be6829b3201a9ffe75141673058756219409f6cc9abe10b9a09017c076028805e0a3984627c9b3202787220f09b2e297807e7ff814669a80fe64480920e89a3a2ac8f2e7048bd60d18e1e3889b1e3698efa2b99b2a01f81460ab80ee27c885e1fb8b46059812e0b3409f70d9b1e0f09b2e297807e7ff9a6a2ca9b2a21988562f58c0602787ee6cd8f322aa8ef50a3c076057cb9e0ed405f6cc80760289a0a0579b32682841669a84626cd8a7261189f20a387226ca9ffe01e80826539b1e0bd9b2e01780c90bddffe0209b1e1c884626cd8c1621787ee2c9845e115991268e879a8ae86c6385428f6cc8a7227c9b2a7ff886601e80826539b1e017809d032cbda8af409f2f58c163019b2e6cd872e8af407702780ca6c7828e0bd9f4e01d42f70329b1e02782f60bedf4e3e542f70329b1e0a3809e89798c22a487226829846104907e69a9b362cf845e70a837a6448bd66cb8a6a2aa96028728ae10a3c0ca6c7809e0a3874a6ca428f6cc98c20a3843a6af428f02780ca6c798c20bd8f96253984601183a20eea2c6080828e68e9aea13d994e37083826b6428f22285720809aea0a3994d032c09e1c898c203282fa0d4807211a9abe10e9b326ca87566cb8a66336a27603583a60f1883a2fe9a3a6ba80c26cd9c1a8b084f23cc9ada386885111ac2fa0ef80c90bee25e630809e03282f66cc9a0a02889f21049a6a6ca8c121d1885e05cc46205c87bd032c6a202798c261182fa6afa25e10e9b32336a2762f5873e2cf8a960d487622bb8bf62058ab5025cf3a362a2c2032880e6cd809612599110bed846630805a02780a227c97be5f184a215e8a9641f87363048b7e0be8b362ce9c3e347885e0ae850213d9dd2653846a6ba9ada68e825a0e08dc207347371a885ff0f0876115ec4a261198c202787226cc8a6e1ea8e7e3a08f3e364842269a845668e83c26cb8ab25808ae26448bda1239b35128d846630809e1c89a0a0bd9b326ca8c121049a6a1179c2a11599122a09a3a06289a26cb409f17f84a202889f215e87361ec8cda0f383a66cb9a3a20798c26ca88561fb809e644878704487bd027c0f28ab809e1e1481f2cf9abe630818e6ca99122fe84862ae47b3128a25d1cfcc0a2fe9b2e1209b351cdd8c21289abe10e9b32897a27625945ff1289abe630984602889f215e9b2a))) (q (q (ReplayFast.packedGroup 6 0xa38b7e2058be50a3ddca0c5831a082802a00e803600797d20ec832234a420b0a9831e0b440cb03080ca20b85ad032c0c20a985361a580c285380ca0a3820a0498b6629c429717780550a3e142030420b01d864e88580561778b5901dcd020309c7a1a5801e00e803600a820a85397d2032807666580c2279869e21f80662f940770308a562f3828e01d420b0d196e21259c7a0078a5200e8a5600d8a3600a820a0a58b9a1c19ef65f4814611c8be5082c152030920643e918208293f244d42970d196e21259c7a030801e00e803600a82963ff90ce43c8a023c78e6614b93f243042970d196e2125893606d8d0203089e621f869e27082962958bce01d9ef605285e25a289fd125c15216092210d1cd020308a4e28d9bf63488b7e0308a52295869a28d8d3e35041534c880c2293869a28d9c062df83461f4a0c6125847a05480ca6b243472938a367018b7e193869e1a587de030882a6d78c5a22a81520328b121668b5a0d1861e0348ff241b89c624b85ee2e8c5de74d461f2e8909e42f89c6582861d2e8d92a2e8923a48089c6187c5ee177861d0d1c5de0d14ba32d58a063c48f6e38f8bf12d6c0c2456916a46289c683790ce0728af64414a7301585de406908a45a914229c9b810d1c01e00a80ea03280c2429904648a91a6324834644a8a0f2bd833d205cc122ff881514dc31a6974153030869e1a681525d084c670187d2164a18e19c41532e8802a00e803600797d229485923168b5a05484ea1448be5054cc5a054859278d8b5a325853619a8fb22834ba30b48c5a7564a0f00d8a0d2c4c0c227996ca294803a2e8464f03086961a7864d032c0ca12f84ba40643b72c483b6694841e6b44ba313a859e07b8c5a1454b67007803a2958a122664a0306d8a012d4cbb62054b473009b8114bc5e614b4b435c882d92cbcd02540430f01e830d01bc56a091862681383860da806e0f94b2b24485410ebc69689883ad1f6c6061f69f592c9ce563988eba749a2a12c4c3b610084366a44b0f75b8b0e687841e67b4b0f10384426a4425b65d993609698112c0cb021098e012c0d95a10d99652bfc44a6b44abb2ae94012bbca1a231e15a21641ff75da255065c1fe72c41934e388c6064819661b4ad3035a01529bcc7a3c3a10e29b41b727289c606d42ef0bb928d07fc1f207f8ad12b8c2020b64ad30a09bd92aec00a4f1471b49d80a64a9438b30c8cbd05fca760d0407728d807501cc17e0e2406f01c806e14746b71ad8c3a4ea438b1c683892acc35e797423b18682392abcbd22e7a25d2aacada3794a93166851d2a0d8e662e8cba63c4a7b40e9ae929ce23a7394a6f3c38ee6156a00630947b317b87b11d5c55a1d5456722185650c2c7d60c247e321f87e1297c9ee2bf4a172728d8127ec9fa3e54a1306080c28124a0f86687be10a43e324e83e1268caf64b1499f7538e32749852a259e1fe5cd88751d1c2461d149532c18c191cfc24631a873d0b2c1fa0b2494f15785390b2c1420b2492718b9edd195c5e61558655247c4b637e48cf0958cb63a241c718b8739017c5ea071404b012805d1c2c9261c248c7381980922fc9de0898c7a702a025219c4ba3ed485364c818e6b5479b7dd8799213c2461cf40e32f380e116ac5aa36a9c75175ccf617548432f2a1ed1d2c4ba1d2400f0a9800e00a912d003c2a644b8482003802602a814d209dd7e4a7481f2768b0d206d39a15681591fbd2e64b547db33d9da91e6c79a8ba94b119fc7b24b642f30a6867e0bc47b318192791e6c6061e647871e193590adc93e571423b08e82b51eac86a233479b180940d1e1c606502475731e9c81194c5f2194474b12d93011d1dcca1898d3631a9fa514ec5ee14e473f1899fa51b8c5ee1b847370848f711c2c9ce3a546e3777a1451b1e14677086e515ec31e7c68a1115ccec249244ab223951106cc1b2466439f0e7863612a45670aa89c1128c2a618d44971a6869e2064483008a13111be3a20b4446b03f9fad0ecc3b20b6428b23f8289111debe6eb442304f9c9e81143b30b582a60cf434703198150a3c4727bd41cf1f6978101dca521a78d3e01d41630589b25059d7a201999a5058da621059a01057c2be2d08139053df226f9413b3b7806503ce21a0b18dc5011c0f201140e335088ea88d40cb4c39179028c5723e5409f2129655024c8ea20940771a68565019c2be270405f09681cd015c06601780a2017879e01d805602483be61183c26cb846e0329a39024db2a682806601787d2630809288b406701780760159b320199b2e038809e63040f711198c1038c14e68280e20ef9845038c46e68e9b2a1e787ce032c6de6c74067015806601d409f1188cd1024c0761188055019db320f0814e682405701d805e1e7806601583be61180926cb809e68e86de6c780a31f29b29011c046062815d027c0760e88055024c0760f0805701980760179a0a015991211780c9015da0a0279b2e0249a3a29a80666cd805e02898c20158341024da0a) (ReplayFast.packedGroup 6 0x4a686f64cf40df7c580de03a459f07e81e200f44d707881fa030449b2bc8395124caf235a428b238828901bcabe01b44873168a91104c78e07943f712d84ba4a443ef34086327438a027bd8b7a29742cb06f803d08ed67610c976d072caf22b141bb299872e33041ab69e98da1049a0d02fdc8e4ea400f02f9356003940634081aa393820a34887d216b41ab002800e50180be4d586224e681aa7c7926a50084b624d8a063c78e66198865615394fe05641ab02f9356003940618885de4e640bf42b800e50180be1e0a0d502fc00e50180be6d794024e68d02891815a177891e49a40bf0039c7a501400f00393565e195fe0568f0616783ee6e48f5e00240bb07e81420ec400f08e939a33d85ee00393c602e89ca23081ca3c1815a3ae9cca0918d362348af618993da37d993902ec00a75f815a34b800a09a831e08e939a17b9e7a3f38e668a985566fc9401003cd2e08e939a42b90b242a82ca002826a0c780ca0829eae1b0807a04f93b200385de12d814e1218472691983e0fd80ba02f8a12124849a06a81ba51b91de6ae42cb135926a08e939a17b86aa6e4423b0b286ba1b3870a056940208ea1064d5470b1b39eda0fb93551b3d0ae24246bb42b890a0b289f218e8ab908ed0ae08e43ef16783ee4e6a2ce0b243ef49a940235d85fa0fb459f34b802a135c89e4fa402b00a84d5143e2ce03444d786d8056002889e13885de55b95528b39441022df7e7908c568a08d1e34a808a34287ca1b3a0b90b9cc568a0a26229f425731c825509ac00a0b982690d7c35e0d481ee167850d0b9d33a71f92925e18f5e056426b0b2800a4ce93360b9a2964b4933a8518fc23b98c7249a9bc61b98a624b4933a8518fca71b926a745929203281c215789463f08e327538fbe6f385ee7e280d21359302273938222586ba75f815a1d5821a3308269135d2d24cea1463f29c6e49a9d164a480ca0789dca01e904a04f8aed0b9c00a0c783324a49b8649a42571a989ce21a870a3b28ea23aa9dbe3b682564e042cb8f0800909cc6c2875400b4868ade09c95da18e800a242961d09ccade09c921a0cb9d964e880ce10842732b7921a09c823b0a9831a0b2823909ccade16293f651f82120a68b022b7867217882e637c8ee67538e3209c860e05642732c08ade19c85e24fd889e581892e486890a587887609987561568c7a02d81c20dc852a0fa84d62b382721454b031318add2bbca120534adf0a5955d2adc4b61778f71108c142108402b0cb802916fc4b616f41df07a81de2844a871778d6d29cc5de50b43ff5cc8a7210083fe5bb4a735d1840e5b9466719981062ee4a5b032879928dddae28d4a57611983a1069809294d80a63698961b798e5293c7be2e44a43584962a8b3948928ddbba2df47db0a687d9287cb0266a995e10b998d01bcb4a14d401f007806d065c01e0654a1b0079b0505ec01e05e423b0078239111c01e11144230078421053c01e0534a030078ddd191c01e19146fb00786f9263c01e2ad497b0078add25cc01e81343930078391259c01e736490b007890921fc01e3ba48530079f2120fc01e455482b0079101202c01e20248170078ce11fac01e38d44e700784e51f7c01e4514783007a3451c1c01e2a1409b00780991b0c01e263469f0078a1d1a6c01e7ec46970078b09090c01e090464f0079e95187c01e72741e700781e5185c01e32645a30078ba5163c01e70645830079bd915dc01e6ea45370078a5900fc01e00f452f15384b28ed44975d49eb25a740f703d9a0a623844a68740f712580f66cc4497110843e63a409347c83360248aed0d1cc0228143230d68352866424f0cd8a19066c156066a0c9054c31e082830e032c31e87440c3007835a84940770078d2a317895e1fa403b086855a259402b0079cb607b858e0ab82aa168401f00786963198215007c0c2007802a20f8b5100ac02a00789f2093807605480c200e9246462906e48e80a613091e2226882e44c90bd00ec02a00789f20938152030803a4608c72029a35e452908a20b913100ec02a007803a27c8152030905e35d80a63f2902e71b882e74591323fc403b00a803757f8e56879402b09380ca01d815243e90ce43fa14617b8fce39991663ff401f09380ca01d815200790fa43390e243f8c8a43a401f0938076007803a00d802a0c8922a46286c25af906d0c8c24e0c8915a8b391690c8c07603086960d1a14e0c88a2641185de25e4347032849606da0dd093c0ca01d815203089e61a5801e294803a00d8a4228d802a5f48346853852e18590de20a8b1e14d832e093453700a803a00d801e5f484c61b4452f14b80c21a7802a00e803600797d20d1869a1f4a18e893452f032807600a803a00d801e5f483461a580c28538152279869e2948a4228d864e1f7882a2c793a2093c0ea25c857632b824d0d1c01e293803628d81460d18b7e1338be50d1c4c61e04323054922e4879dea48e428f21498f1032c0ca00d801e051802a00e97d22938a36)) (q (ReplayFast.packedGroup 6 0x5d1409f001809e0ef8a9e016835223d88fa23883ce0e9875a0bd8aca22897320668802129409f01883be5d19762102844a0579645018c00613d809e10197321248352200834a10083ce0e996a25e797a65dd96865c480621a281ae03e88da8ab4493101973212c8199101c9b205782d5063c2f62b2409f212805a23d88e21d9875e063815e027828a10d966d0a2cc0a89d418f23888f61d7876621284b20d4818e595840a204846a45b40070a2800620c815e5cc976a10097b50a2c8f623881db0f081d70ef8765001c7220a284965a7975219b806239b8e7a3868dca5a781da075800606b973a13b973e1eb83ce0e9975e8aa970d0a2c83205797320a284025e7428b20c87220a296a219b80623a08d925e8815e01f805a1c8840a7f88a960bd968620384a60e996310a2c832057818f1009731057ccfe016c9b201682d605789ae1f48d2103bc28a5ea974607397b22f7800d016c50a26b8d2613c84fe142815e0d4888223d88e21f4805a1d986961448b3e0669731016c8fa14284fe713815e1f484f2021879e1c8835222183ce0e980d60ef803e03b819a5cc84d60e0818e5d4976a5cf973a5d78a760168c2232e8c0e1af418f10c979e5ed968629d818e39d438323e88fe15096725999652591964e590966a58d8a761498cba0df84be4ad419b06696561009645066c41a1019745057c8f6238875e0f38759024c4c68974013131815e2cf835a024858a885a3b671e846e0cb83822a5a27619c860e1ef8022004858e080898e32081c21428a3e2bc8b1a1248c1e02d848220e819a134ca8229e843231d419b260819a06d89fe3c39d4e0ff935a502926e33e93dd0ffe16a098419b4fe948257795fa4cb829a04c81990e0c09289741cb8f682d626c8119057c4c60248be5012c382370804903aca7a2a0843e67f9a2232e9a19024c58a83080ea0248ab227d8d1e1938a9618381fd03ac09203a851e0b184d103ac0923478d0601f8146134802e0b1851678484e9024ca8e34580921a0a3b60cb831a0af963e0069c2e0ff8b6a1988bfa2fd85a205788e6240964a01f8096263875a03a81c9168c01a2208b05057c6622a38d160248682006815e31385a1198c09270b86820c682be0068a8e345a3b60ff866219a9f8e01f8bd119acb6a2a38906240a1f2263466323e88f6220a1f225943ff58fa00e2df870a198a2b27f889e601f83fe27046631c289866ca84cf1339c3e5d684025ca44cf5cc84025d54093024866a89341d332a81d22b240932a380921338b7d024c7260b389ba26c965a19d9c2e2a3907e3458b6a7e384721988092261878d1c9c50a01e965a70b8d167e387265ef47ab08098423198f820ec478f66099a61039961198c08601f82d9110c8fe23d888619840b323a88f202c4163058878e1078442679478f6a0840e68447275cc840e5aa46fb10886f91c6c6c2032470b2ce9dba25f46fb16082d11b6c33616284d1005c02e00581451b1c06a01e827d161dabe2bf98b114ac5861b140df34780de34a403b086865e3278e563968e6238b8ee67539d2614a8cce29880391b3c5f61978e563989cca749a19673046c725b86fa2ba8a2e2928719181c55276d43af3408e123474243340824234741bb0eba281014c05206e427309ca21501bc35a01b446b01f8469126c30a7d386ed0bcc6060bc41ab26c87e1037cd0625940af0b980d1009c70a76ba1b60c980264d1863a33d85ee4c8945e29c9cc5009c89e1c2a1b63e8832676b80268ee8ebe20840271c286ce76b832686d8fa227880c64c8889e8ee80263488d1e12d8c321b197de6139ac60469f620ef81a9009ddae3e886ce03186da227870a4c8832686d89be341872600985de611402712080de7d887be00980ae2f989662ff84991c9cd0a26f89ae8ee80c686d89e234a8c321b1984e67080de0099b522828f7e32a887d1b1c91631c86c51c6c9661938d211b6c89e1b38fa20c9870a1b694164c8942615780c676ba3ba50686a66c7984e6bd83c60f49a0e1099ac51b6c5f612d86d91c2c0361b3ddae0c98fa227c86ce49f92de02993224bc46cf1b386f322780d11b3d3221b39dae3e8878e1bc9b863a746f31b3932221a9dae3e8888a8ee878e1bc832627c9b1e1c2855e1c6856a6bd470b4ad856a4209af51bcc21225085526e2870a3b99d4e1bc826e1c9872a3788d7a6d4478f76b8fa2222a3ba4c886ce0c98d2e18e89f24a092961a9855e6bd856a1c685f618d9b3d1c2c9da3218e8a6e246cf76b832686d89da3e889f215c92564929cee2578cea0b9925e49380d21bc8c8608987aa6e246cb0e18b291aec1760534327032820a01e831e3e89c9a23c9fe26f9425708281260c79bf22658fa24b092d64af893e0c9a166393a21a49492c64b68256034440b5cc840a100841e5d8440b5d1840a5ea44131b2841239046ab12d8d11198c0b200f442f10b96e65bf84365bb442f10b8426110976110bd7aa10b9745105c7f25cc97aa10596ed195c0a617445af) (ReplayFast.packedGroup 6 0x6b41bb49e99e24b541af0a98979067c7b28b9867d04edc3e7128139066c3263e889f203087ee00985ae174418f6ca9a1610f98e1057d6f61528799013c04e0d041371c6820903ec2a677286c20b340c303092723408fea03e926e04d92667e0924e8c6924a0a983ee892413703e80c249c8fea27c86463a1857103ec0c249c8fea09040c3030924a3fa8136057812e49b80fa06e850d03ec0fa4948136030924a057812e164926d057c18e057926d063c0fa49485a68e1415f04d8936030a176492413703e9252030924a4999caa8e6824e08b926e15c925686e86da20b800e4978ada2eb852e8ec40fb030924a03e9266009800e12e8a8503ec5de18e80c227c8e8d030c0fa49980c20c0925103ecfea03e9252186827103ec0fa03489c62488ac2182926e52a924d03ec0fa22a926d03ec5de33d931a4939df623b884d030cd2e499802609a80c24939c7e49b855614e40c30309d7e49940c30a98fea2bd9ed205d925e052816a5ae97020348f0620a94ae49b40ab02a803d027d88a4a5406f3168ab2242406301880c241a806e027905a22a850d027c0c241a809e01b80628c6812e4019dfa14340c3027806e0188fd2030905a8c6812e40181ee72d856e5eb827e1b180ef0338581030cfd2090409f027906a018806e3fb893a21b868e030900603b901689385e222f829a416a1da2cb80d1030c0c240580ef3fb806e01885ea0dd40c30279dfe41a409f3fb806e57f8d5e018406f01b8d0202790323fe80620a9868e1a480ee3fb893a2818f063ae87fa1fd814a2e0863271a406f030901602790320188fd221b868e41a80ee3fb893a03e905a17b8cf6207900601b881641340fb03b8fee03090161579bfe41a40ef1388ff9030cffa03096f23fb40c3018893a7b6900621b868e188881e41a409f3fe839a3fe906a0278c2e3fb409f018893a21b868e2bd881e4014063018905a3f4890901bc68e1a48b867ca87f5018c06240590421a3869201b9006155809e41a802617d904e0308fee44c8cf68b682b640c883640740c3027906a01b900621b868e251881d027c06e4018062405904286da0d63fb894630c8c7a1a2886e1a38c6603486e63e38f920679bce25d889101bc06e7e1906901bd04201b9df23fb406f41080624058026413886675f8ff9018d0421a2886e1a380624019caa7b6905a3fe86da277904e0cea39a77f822e3fba1ba41a901e0848c722b688dd018d0421a2886e1a39caa41686da413a39a034892a018906a854833a3fe8fee08b89de067901e3a49e09018d04272a905a8e680d224a86da4138c7a0cd886e1a389da0188ffa08980a63b8902a3e39eae0ce901e3b58fed018dcaa416a39a034892a21b868e5bc881e3fb405b01680625fa8a9600189aa23d87d211a8c1241f9bb5018c832016808601882c623e83c20e88a96001835222088f601b907e2b2896623d81467f8879621696d101bc7d25b4406301683a202183be0d4806e018847a0d4805a0ef80860e8806e018847223e805a0e888fe0d4808601b97320ee84f215089ae355809e13189b222188fe25c8799027c8f623e88fe2389796106876d018c9b226a806101bc3a20f088f623e88a21188ac9018c122110405b01684f6018405b0278832027806e5cc80c25df85ba01640c3107805901bc07e0d48456041845e0ef8441016c3c20ee887a0019c3223e88fe5e0979e5dd97a60ef83a2418963207385425c4872e1499365001c0c203e800621e874e1408aa2220850a06384f62c583c2057806e03b8136016976104dc43604d40fb0308006023887a3e5835214280f9030c0c20f2800602380c221e8f960d484fe03e418f23d887a238800627e815e2be88a1030c00621e80c22208f960d489ae2be8a19057c87a5cc840a1bb8199030c0c213c8006023887a3e5835203ec9b222188e20b580321f38ad200f40c303084b2001887a3e5815e03e813610d96561f397a1057c00614581c223e80c212c808e21e8f961a8835222188f623f88e21bb87ca06697322288afa1da8ad20e9803e150818e06b9c2205785265dd843259341af5e08432594418f22c9641057c15a12e84be034929e0939f268c3413700184b2023887a3e58aa20d4888222188fa238978e5df840a03e966e1f3810600f824a2b48b160ea806e5c5893223540c300189ae21e88f623880c227e8d25030c006030872221e976a5cf973a5d88c221bb819a5cc88a22a98afa5d78cba2988ae638a8c3d030c9ae04d405b0018b5621e8f9603e96461f39755001c00613c850a13f88f6238805a14481d5027c50a018c9ae349405b23e88e200184fe142809e33988f61d68766018819a5cc84f2021805a221836e1c483a6030838203e818e22840fb03e88a65d140fb10c844a5d8409f018819a5cc8006142805a26b88f623883ce1d7828a349406323d88e2076800601682c633f8751001c8f6238800613d8062027876603e883205783c25cc85ba5ce40fb02788e223d876601883c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e8824634aa24a30c804206780264bd930a4a6a3020a68dee6f3873203482e603c933e1708f75091c24a01083260098fa227c9322091424b0c99bf62ec84461328355091d33e1959299068de520344173142a25e2a38172068822f0598b7d068cd1614287c60b181a105ccb7601e850a05c41eb2fe924221541b71328a462ea883e0e784a5059c1262928b362da8b3e2cc8b3a2db816608b824626c89a60a982aa0b09f8e01a807e07a959a12181b60a1824e0048249093c38615a9726726424b29699b506dd2ca261814a06d85b213a856a66b825a16d99b506dc00e0308e7206d82b107acb6e08b82460b0824a23a89b22698b367e3806a39a890e244807e05980122ce8b322cf8b6a28e8a2e07a8472119848626187420a183e615a84a107ac2a672681e9092c24626c89a62cd8b6e7e3807e08b81662cf8c422db8b3a2cc8b6a11c89861e488c5091c22e0b3807a2cd8b3a1e881662db8b322da9fe2726898508bc1662db8b3e2da82be7149c3e5cc822e5c1840e5ef422f23d8b3211a800635941672db80122ce8b3614f81662cd8b6e004822e14f824601f89b27e342472cf9c3e01684cd08bcb3e07c421f240856633b41f36859b2a1039a8907ac33e3104177132817503fc06628740ab01a80fe02a41e727b82a612b8311076c18a64041d76b99aa21009a59057c15e16141bb10c98e506bc7b61ee877654e86a654341a35aba1a65aa96b610996c5066c982003800a0568a4229b94ad065c0c24f593fe12f8b9500bc4ea00b87bd05dc66610a416b2dd8011057c15e63a8436630415f10e84326cc4067041811e2d3806503ec8fe05740bb15a84e902bda6e60c872e69c406312f84ba010c06203488aa01880d240492d6010827272c81f206582ae0aa8705018c0ba018822d022c2724b5406303e808a27c80ae01840fb1e29bee076408b3e880626fb808a06b40bb010878a076804302e80d201080f902ec06206692ce4b592da02e92c205a89ca3d2929d02ec06206692d602e81a205d8c6608082161f383b105dc9ee0a9877a2dd86d621e82a627b901205d8699068c06206689b61ea417728f90122dd8af2132895103ed2d603e9fda02e40af4b382561fb406340480624b081a202b817609f80d2065ddb207c96ea0658b4102bc0624b081a24b5811602b80fa1bc41a34b5827206e831e04540634b5806209c81d5018d2d6018817609f8919018d2d24b680c20459eae4af8ada018927a598882505dd2d24b592da404827205d81a24b3988a07981ee0a0979219f838a4af41e710886fa07a82d9068c27206841774b080ae4b592da31c92ce62289ca24da36e49e416b4b5816a86d92ce24d92c2272988a49e92da31ca36d05ad2d602e819a26892ce4b089ca7f6a2123c28ea63c19cca3ae804203482464b3877627292da4049f5a178993a052817605a9f4207992be0ec9c5604993d106bc1da03440af27c81ae4b4825686d9dae1fb81da02b41af27c8bd675f87ee6fc808a6fb804203441a325887a67ab92c606892bd045d2d206b92da045929e31e80c2156821a34092ce1ea80d22718aaa4af821e0ec81266e48d7e3c28f0e02d8ea63b99d4e3099ba20998ace30c888e3498b567bf87d21ed92c1087d2ce34087aa03480c2156821a25181c284f411706b92da0458a2234090120878c621fa421f34090122868a2a1fa411706b92da340821e0a9862e4578246045993a123a1c6232421f06b92da34089ea030901249e833e08785e245d8bc604a8bbe4d8878213988fe2178d2689c811a1e3421f0dd92cd06bd2ce0308d2e06b824a49e867e087424b7f681d701086f106bcc724b392d24a7821a1569e7a18096628558fc23f28ad626740bb030927a018db864b640434b681da4b58c7203080428d79279010c0c224b92da0c792ce2718042182929d010c1da4b5831e4b39b923c29bce030892e2718f0673280ba4b086b63ae92da31c90124038062091923633d9f5a34c85e264e8a0e06b814a4b180427c18b8e2e289d61c0829e0a885ca7bc8c3621c40bb4b39012092929e48d80ba06b40fb09f824e4a790120a2927a0a99dca0b3807a03e80221ae40fb0a2927a0a99dca4b5901203e869e04f81d503ec28a49e9dca049901203e85e24b580c215692da321819a4b48cf60ad92be7aba2d24b092c62d889ce82c428b4b580c2156892a4b682de0a492ce1fb819a7ab92d24af8ada8ec427f09392d624a929e222901209c91da13897ae10887ee06d824909cc3160cc927a04b92cd093c1da6fb822f4b38922271822d092c60a4b6422f4b692ce837860a49e988a4a741db08b81da0c79b5e49e92da5e18f5e4a741db08b833e0a9824a4b49b5e4b389c60cf80c224b92da182929e0769ed1092d2ce27180c224b90120eb92da18288164a7422f6fc92ce27180c224b9b5e4b390124b68cf6837927a03e9fda178a17e4a741db05296ba28392c5075d2c24b389368808f0673292da4048d767d6927a17880f9073d236) (ReplayFast.packedGroup 6 0x1548b4506adf8600981ae51892f606a94aa56e41ab06a803624d80267e181ae518806628184e23c793ba39982c106bc06606a80367e1802617a829a4bd85de08841ab7e1802601981aa13092f506ac1aa0099f8686d93ba019889a3d795b906ac0267e19d7e518417b1f993b5055c47a1239a4a16d9ab1053c2fe31f40270198026018c5de66b4027009932201982aa01880e31778065018c066018831e00d8cf617b865a3958e627329d26096406301880e286d877e00d40e3019806286d803617b80e251489222718ba1038c8aa00940773168ab201d40630198a86004806633d80260cf93463448f5e504402701980620ad80260aa85de1b840630048d2e01980e2009831e56c806205540e301980e256c84ba05381572a1945d053c06603895b200d83164ed9b8204ecf1e3998d59038c06600d85ee038945e0c592f24ed9166049c2e239840e301985de17b80360a68a868378e0a2728e4a55f85d601ecb760ba406700480e244f806654489564e1813a548807a00d9b823c19cca0808c660ec88ae79e80820739495019c01201e8036019951e04e952224889c6182949652a80e1019c01201e80366e48f0e75380e20a9913e0198f4e30c84e24e18266525923615a897a07ea3ad019c01207080e20a980665429e0201e803624889c604e952244f860a0ac9495019c01222280e2070a06201e83b204982a60b380366e48f0a3a98922271813a54889ee44f879e18294962bd9ed2213923621581ae28488fa2d5807e019816104ec01204e80e244f82a60b3830e0b4413b004913e04e8242547413b004814e038807a055886209d8d0200d83164e19b823c18eba0a989ee44f813a525862e071915e0528b8228587fe5428772270888206a8bc615d413b004807a00d80e20c593866e08f0e7538ee60a989ee6e8826630c81c234983b20c2813a3e084aa5f641570e680e1053de86038c01250b807a00d80e21df9521038c0124af942e01e803644f8d02090951e24da0e2525a24604a8b82201827501ec0120559522038807a3218f5e525407b004807a50ba1b64e181568d79521038c012038950a01e942e86d814e4e1415700480e2542807a50ba1b64e19b5e053c6f654740e3004814e20b807a50ba1b64e182127cd951e0389ee6548414f004807a50b92be3e8951a44f8276053952212fa24a2d58b7a2db86166eb90862e086ad053c01201e942e3e8951a4afa1b64e1827608481560bc407b71f80120c9951a4af913e082871a17880ca01e81260c7951e0788e865488c720a0950a05e857a6f9814e21689121e584be2d88b82262417b052817a8be82750a0c01244f82810adddea00d420712e86cd05bc99a19ea06205b861d00dd19e00d95ae081824256a4207004951617780120819456545803656b829a1949f8652e4207004951600d95ae4678d024ba84e20269b5e4eb800a56a894613082b652e85e60818c9d0adc03638e95ad00dd2ea00482b60b295aa54594a200d94550b2c0120ad95168518fce39984e287994550adc01233d951617b93ae0ad9a0656a42b74eb82b651582ca52a94b90b2c0125458cf61aa42b700495160848ab50aac4b612e92ed09dc2aa562a1b64e982b65649c7e09d944d0adc0120aa958a86d93a60ad944e54392e202995763e88d4a56342b700482aa562a1b64e9950e15792e2464832608280ca1c6958e07085e2130834e3969d4e09994b638ea34256542ab00482ca56192e20ad959254382aa4e9855e27c820231983b23e08d263408dea56542cb4b89b923c78e6600482b6564950e0aa93a60b0c55e16f42ab0aa84e251341df26681de81842b700488aa561950e6e48f1e39982aa51392e20ad94b645499f256542b722a95862718f6a1829b5e56542b348d89790aac2aa565a2ce22795850aac01254385ea27c91926d7809a564893604b886283899b252d427709d958a6d795965e18f5e52d4277004950e7459c0e3c19b9222a9585098c22624e85525b6419b690872e68f419716082c905cc23a5ef416b0d4835a0a140ff09d82d5024cd1627040138f0801101bd8925ff98c61b798c900bc42a2ee842e58e80fd004c4c60aa802e70b801200cc7d2091805500bc0562f982aa00480922a583520a4858a19c848a2db8a3e0da816a047889e1a087be3c683621a5870e87b8c6a11f83ea02d803205c8d1e33c81c2183802e71e806e0cb8982178831a2d5819a6c281960ac98f210c9ad5065c19609894f68c39681098c21a1568262520932e4c995f90acca063c18f0e7329d4e34d82b261c8cba0ff9409024c0921318bd1024c2aa70b80910acd50604b94290a8c2a20ed42ab0aa84c60ed42ab13182a32e7815d0a7dabe66198c10a4c64e0a28c4e347428b1938576348428788c8b0e1f481f102ec51e02e85190a0c13e0508aed09fc716210427325a80e61c386961d9425b34d88ba28142571068a51093d8da1069a79092da8e10698e5091daca1009a8903cc6da76ba1b60308326)) (q (ReplayFast.packedGroup 6 0x6b84ba019409f009905606b85e217e81364a540672a1929500bdb92068402741580264cd81ae026933e4cb85de00b92b60ca9e7a0308fca0779c6e74b929500bd056009933606b809a4cf8cf617b932e00b80d28b39b924a587463c1402f4cb81ae41580264cd809a4cf85de00b9306272894a15390ed00bd32e06b90560099336027809a4cf84b22dd806600b818623b8a262139295027c1ae02785ee179933e7e192b5027d32e06b809e03080e20498659027c0e202792b641581ae0778f464a5409f02781ae2a19f864cf40e317781ad009cbd6043814a0098d0203081ae4ad855212e932e17783e28c181c203480e2088402706b84ba05280c22f5810e4cb85de1cd92960a9915e18b81c63408b82123847a0099aaa5d19a464c1a01e17182864c49a9a13d88b67d78d25052d32e0528f1e39981ae44981ae1789ede17a9295052e27e6e48181043c14e03081a24cb933e05380c24159336043931205ba2ce4a5410f0439296266895605296ba034410f2e181ae17e8f5253c810e3c18183034800e2308b5e4c1414f4cf932e4cd81ae060814e4c44183094821a4cf81ae081825a17e81824a5425b0948206096821a4cb893a4cd81ae2bd9296084a2d5096d3364cb933e05282664c4825208681ae09d825a66d8472192427708681ae18f825a66b42675c08d5d060c1ae4cb933638e933e05381824c4421b06b92b608685e6783421b03092b64cb821a24e889e03489c618286324cf421b17880c206b92b64cb93360869295081d3364cb80c26e08f067329c0e09982824ad820617882760e69e7a4cf420703081ae4cb893a0aa839a081933d0aac1ae07e929617c99b50a0c0c24cb9b823c19c0e06b82821ce81fa4a585ea66d428303085e22bd8275099c0c24cb8d5e06b80c215492b609985e2703862603082778c09295099c73a07e99b618f99ad098c1ee0788a1207e41b727c826a6d79335004c01206d408b004808903ec01203e419f004819d010c01201041170048115096c01228342430048799089c012206422300483b1080c01240441fb004833d06bc0124b541ab004929d05ec0124b041770049279057c01218d41030049569023c01255440672dd84ca01989be040a06a10a88462a8808e61086e9040c06604087ce02084ca26f82be1b49eca30685466108a89019cb76019415732c9c45019c066041c4ca05740670418aa20d480660558af2193415713281062a8835201987d61f38c1a2ea864d041c0661f584ca2ee81062d340671f587c21f380821e8806623d888621e8156105835a041817600fa066035a1f5055c87a0019c31019c7c22708063004853d00ee0d68928a8e0e4403721f80dd009e32289988c1003c0260039e86003806200990d2026400f018802605e945a00d993e003403705e806251680263a1806605e81aa56c8946055815a1558c7a17980360aa8039055c17a019806251680260a98306071831e00d815605292ee0e682762c99165055c026329817a019806251682a60c1831e18b8d522e08036249800e071814a27a839a6e082762188f060558eba1908d021ff97a278141ab6d78025018c17a018806617a802634081aa6d7a1b656c800e136855e8cf821274580b637c8e3206b815a1d5837231284b281e41af7e1802506ac17a018802606a9b5e56c41ab018817a00d812e06a800e46a80ed06ac06600d817a01880263409d167038f066d79b9256c959e04b82022b880e33198f82610406300480e20b781aa0cf806201941ab01980e200d85de66b812e06a809a00941ab0d791b1038c0266fd82de1374027004817a00995b6038803686d8fa24ee958206a81ae1bd95b906ac0e200d802605e81aa56d40e3038802605e95b607e806646e932256e812e26480ee4ee41fb00992f6019802651884e24ee81ae56e855e07e8f1e39985bd07ec02606b94ae56e41af009817a4c895b506ac0260c9946105ec1ae05e81aa3a1803506ac06612e8222019817a06a85e613881fa18493b61819b8107ec06603092f2154893a31e803905ec06606a85e605e81ae49f81fa00d86126d7945d07ec06605e927e13081aa17981ae86d9b5e4d1945e25183de32741ab01985de06a81fa00d80664a8817a50481ae64f936624e83461579f1e53041fb06a817a504910a05481ad05ec1aa05e92a205e81fa8c692f2088db5e06b421b12e826107ec03686d806605e80c2154a34e019417b06b806613081fa086822605e803686d9b5e4ed855681e417b019821a17c961609d861207e81ae1f9817a794a0e6568421b07e81ae06a9366442a1b600d824253081f704b80ef72d92ca07d80ed07ec06613081ae06a9b5e07e94c20a6855245c41fb352806506bc0264bd802601981ae51881aa53182262ad41cf059a27106bc02601984ba06a94c606b803686d80ca71f93ba07095ba154821a25180e279241af01985de01982a600984ba06a94c606b82ce07083e213893b906bc02606a94c601983164bd93ba) (ReplayFast.packedGroup 6 0x132898615d87ca3c688622be870e32c87660e583d207f405b011804a03d404700e804a8f6850a34a803a341804a8f684f211684ca11584621178b4e34089be0d683be2a5a2760a283c20ee889e1e78cb23c6805a1f2979a0038862082808e01b986601e80760119849016c15606c403b348803a016805d00ec04a3488b3e11b845e00e835a11681e607e808a09e80ce036858d022c45e11681e6117800a01280a6022969a0629679022cd2200e804a2cf846e07e81ee072403b11680560d6803a012820a2788d223478b3e072846e0ae850a27088fa13e8506115808e03e843e597404b2e7804a02680ba05880c203283be027800e70d808902ec09a01281f2059837a0ef809e616800e70d9b661cb9b51026c0ba0b182be002804a1e78286018805a0f083be026985a00380c602f87d61f180926dc9b522a6995102fc00e0a180ca02f808b022805502ed9ce012c04a30487d208b8a9602e82c658340bb0128c121f4822e2a38a960058a3202e40830ee83c211d815e32a86ca0e5404b132977234a8d223428d060208b0e0d483c20ef83a20ee807e13d850a2a78dbe0b3864e22780d201288ee23c8cb209f81be11d886225c827207e40d31f39c41020cd2a03880d21f380823199909038c3be2c340d33488d2a5dc8b0e0d483c20e883ba13d850a2a78dbe0b3864e282804b015979a0038076012841e0349b75012d94260e804a69540d3618872e6d640cb69f9b621079b21030c3c2058402701580c2009841a60d40c36c898de1069a7d02fcd2a02ccc6670c409b050813e0d483c2026849a2a887c202c870e193821d02cc09a2a883be0e883521da88f234a850a13d819602c847a0558291029c056602843e60a409f0f082fa1d8409b0ef85fd009d8d660198de1d88025023c5e23ea8241022d83610786fe6d3407b603991e1cb992d01dc19a60b40671668075017c062046405312d84be023404312d84be040402b340802900bc8ee243a3cd009c72e003400b0028d0200b8026014804203080661389e52034892a01e808a027809a0bb812e6e492824a48f0e0178f163b9800e378857e49d812a4a1405f01080c207b805e1ac409f01e804203084e2014802e009903e04b8ff501ec04203081ee0b382da176806701080c2019802e0a58089019c042030816a03b405f01080c208a81ee08d805e1658c29017c00a01080c234083520da8232160880a03f82d1010c042014c02e009800a27c8e860148ff605a80a64094043002a24a3408d1e2a3825200b8026010855e0179aea140850608887de0599c2e0a18b7d017c2521778043002802e0098202026811500bdb5e002c02e009805e01980424c8807a002809e12e8a8652a928d027c0420178cf601e80664ab9cc23f38e6600b80264c88d5a002407b017804200b802622a80d24c889222719b921828f1e399807a356815901ec02e009805e33d804217b88aa0349b923c19cca34d8c6a4c8807a213809d01ec02622a80d204e9b9100bc07a017804233d85ee7d68fca74985de731802e030407b017804233d85ee01e9a06030407b019805e0109e5203484e20bb928e17b9f5a3f38e661778d5a2a187da01e809f0178066002a2ce4a4405f02793224ce8042019933222a80d26e48f1e399805e4a6912652aa19d027c6f202780c2010802615780664cc80be867909902fc09e03080420199332157805e4a6906602f800e15a92360a9838625e85de0f684b28c140bf0109b923c38ee6157893a02f873e33340bf0109b923c392367538ee6157893a0a990662b380be09b85ce30c801d02fc86a24e89d21cb872a02f88ce7c9409f017929a41981dd017c0664cc906601780c202781f6009409f019805e030809e4ae829a01085ea4cc9066484852a034a20e4ce405f0b7933209481fa0109d167038f066e4805e034409f010933274b9c0e3c19b921bc406701089f203ca1b609a80c201985ea7459c0e394406786d80c227c80f209a8042019809e0c7819e03280e249d40cb0328f5e00940cb019a1b603089f203c826a010855e14e8041027c04201989f203c826a86d80c26fc894e009406786d80c201090664a6813671f80ca1788026070894675f92ba1778cc5017cc665f38ae208587d6566405300e85e2009805218a8065014c05e3a180f20fd805e00985e218aa1b603082128cf9c9637b8df26f38ee638ca1b6030855e8358c32340894603c87821919f8a351874a12e80d231a815a2c88cca0148531017ce8617880f2009862a019805e4a4815a1778df9019e0d630c8e86340a1b6030817606a87821919f8a351817a03488ee243a30237b8df26f38ee675387322c89eaa21d800e1a8820d017e1b6030802615789468928b568358c326bf865e31a8e5e6eb8f6e82a4027019933e009862a019933e4158039009d2b6009a1b603081ae15480664cf80f206d905612e85de01781524a54067009a1b603080f206d81ae02780664ad80e3154849d019c02675f802603c81b6))) (q (ReplayFast.packedGroup 5 0x17401300180022f9400f00980020f38aad001dc2e000800a009800605a8b760a187d21f587c6003806a01883c60f3813e00487220358412039803e160859e08f8092242801612d84be01480420899949005dac66a99ad66519682311401300180021f480120919ab1004c0020028026001816a2dd82861f487d61f1800e0e980620f183ce12f8012009806a02a9fbe00a8565004c1d612f80121009a766419a2a69f8a660df998232e82be0249a85004d9a66c89b166439a360af8a660df809229e400f5cc975610097a1001c0022f4802601a8146073800686d9dae120400700980620738a9658f802e0f183ce0b1806a051810a00685820599fe200580020049f8e220800614d800e01697bd004cd06345864e14584ea007801100bc0021d440270008aae0098b9e009800a00081920448a4d009c0022f98026000836e0ed803208b4027000802600b8d2234283660ed402f04180270008aae00d83522dc8b7601580020118966012963e005807e33f9c5a009803e042804e016800e1c39efe00b82f687b405b1c881ea091404f2da8b720c98011012c0360d48046259800a0008be6064838e0448b4e31240370d48035011ca3e31380dd00dcb6a2bc803500edace06e9b2d009cf9602890ed000c002012a2320f083be012803a0b582ae26ea3da0008d1e00980460d4836a087402700983c20ef804a00ea3da013895a6ee80961d9404f012803a8f68d1e0f083be000804700380b2015824e092872e29540270d4804a00e82d60a982da07e84ca00080460ef83c279483ba80d804e0098f8621880720da8581013cf9670c87ca70740470128f7600ec50a34a804a00e9b0e26f89b6021835200083be2a583a219381ee078804609881fa04888521c7803d011c03a34284ca89c879e22783522a5864e0e883ba0f083be01584f23408002012820a28d808e020800e70c825602b403b1428d1d009c762009800d000c11e0128046063803a0168d16011804a3428456118845e00280020f5837a1f2804e6028686623986e63c98da625817e63b404f015843e07680a5000c05a00e804a0d68d068f68b4e11784621158046345806e019a1b6082800a2d581c21168d020fc84b2013852215a83e603a81d202d848215d800220d813201d400306998d236b8db21e18e267538452113825e625800218f856101dd3ca51a85aa570404f01281fe09083d201d988262498ce632986a5ff8a6a0134077015843e608818a63f406f) (ReplayFast.packedGroup 2 0x82a2009800a00080060c8800e0048b3e0fe802204481720a7a25e00e8a960f1805e0058062345864e0a38aa629881ca13c81ee7c587222b98f363c88c3e30898b610c9a9d005c0120038006000823a1348d16))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z637:=zu 12 0 [8,28,44] (by decide)
  have Z638:=zu 12 0 [4,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  intro h16 h22 h29 h40 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28612 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1097 22),(zp true [11,55,59] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2021 u40 40),(zp false [3,5,33] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u90 Z1348 90),(zp true [26,55,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [41,55] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u29 Z1585 29),(zp true [38,59,62] [] 0 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u40 40) u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z772,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z772,Z772⟩,⟨bk43.1.1.2.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2668,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2668,Z2668⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [7,47] [32] 0 0 (by decide)) u72 72),Z35,Z35⟩,⟨(R u22 Z1113 22),(zp true [14,31,55] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2086,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z2086,Z2086⟩,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R u78 Z291 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,(zp true [31,38,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [59,62] [32] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1627,(zp false [5,18] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1869,(zp false [23,27] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.2.1.1,(R (R (R (zp false [30,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,31] [16] 1 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z1186 87),(zp true [14,47,59] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,17,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.2.2⟩,⟨⟨(R u87 Z346 87),(zp true [31,59] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u84 Z1448 84),(zp true [35,37,62] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u40 40),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z613,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z613,Z613⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [6,20] [46] 0 1 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,39,53] [] 0 0 (by decide)) u40 40),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z960 u20 20),(zp true [11,26,62] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(m.sepC 54 (by decide)),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z156,(zp true [14,26] [16] 1 0 (by decide)),Z156,Z156⟩,⟨Z1221,(zp true [26,35,59] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z459,(zp true [37,41] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u29 Z1473 29),(zp true [37,38,59] [] 0 0 (by decide)),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1755,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,33,39] [] 0 0 (by decide)) u40 40),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u84 Z1028 84),(zp true [11,37,47] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1976,(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94) u128 128),Z1976,Z1976⟩,(zu 54 1 [50,62,38] (by decide)),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1101 22),(zp true [14,26,35] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2038,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [31,35,41] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,62] [32] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1604,(zp true [41,55,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R Z2483 u110 110),(R (zp false [17,39,53] [] 0 0 (by decide)) u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z776,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z776,Z776⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u84 Z2672 84),(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1119 22),(zp true [14,35,41] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2096,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),Z2096,Z2096⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨Z305,(zp true [31,38] [32] 0 1 (by decide)),Z305,Z305⟩,⟨Z1419,(zp true [31,41,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.1,(R (R (R (zp false [9,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z565,(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),Z565,Z565⟩,⟨(R Z1647 u64 64),(zp false [5,27] [40] 1 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1880,(zp false [23,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [33,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1191 87),(zp true [14,59,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,(zp false [5,18,30] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z359,(zp true [35,38] [16] 1 0 (by decide)),Z359,Z359⟩,⟨(R u90 Z1452 90),(zp true [35,38,59] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z617,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z617,Z617⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [6,39] [46] 0 1 (by decide)) u40 40),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u84 Z970 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u128 128),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,35] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u84 Z1245 84),(zp true [26,37,55] [] 0 0 (by decide)),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z483 u26 26),(zp true [37,59] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u29 Z1489 29),(zp true [37,41,59] [] 0 0 (by decide)),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 9 5 (by decide))⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1772,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u40 40),Z1772,Z1772⟩,⟨Z2633,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2633,Z2633⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u84 Z1032 84),(zp true [11,38,41] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1985,(zp false [30,53] [46] 0 1 (by decide)),Z1985,Z1985⟩,(zl 54 1 [55,52,50,62,38] (by decide)),(R (zp true [7] [16,32] 1 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1105 22),(zp true [14,26,55] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2047,(zp false [3,17,30] [] 0 0 (by decide)),Z2047,Z2047⟩,bk49.2.2.2.1.1⟩,⟨⟨Z244,(zp true [26,47] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1360,(zp true [31,35,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [6,39,51] [] 0 0 (by decide)) u40 40),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) 126) u128 128)⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [47,59] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1608,(zp true [47,55,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨Z809,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z809,Z809⟩,⟨Z1837,(zp false [20,30] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2681,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u40 40) u94 94),Z2681,Z2681⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1178 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2100 u72 72),(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u126 (R u90 (zu 57 1 [61,49,25] (by decide)) 90) 126)⟩,⟨⟨(R Z323 u23 23),(zp true [31,47] [16] 1 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [31,47,59] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u40 40),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp false [5,30] [46] 0 1 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨Z883,(zp true [11,26,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1886,(zp false [23,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u22 Z2750 22),(R (zp false [39,51,53] [] 0 0 (by decide)) u40 40),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1196 87),(zp true [26,31,41] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2202 u110 110),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z378 u16 16) u40 40),(zp true [35,47] [32] 0 0 (by decide)),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1456 84),(zp true [35,41,59] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1731,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,27,39] [] 0 0 (by decide)) u40 40),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u84 Z1016 84),(zp true [11,31,62] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1949,(R (R (zp false [29,39] [40] 1 0 (by decide)) u40 40) u94 94),Z1949,Z1949⟩,(zu 54 1 [55,50,62] (by decide)),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z183 84),(zp true [14,41] [32] 0 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1283 90),(zp true [26,38,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp false [5,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [37,62] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1572,(zp true [37,47,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 11 4 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(zp false [17,20] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨(R Z2651 u20 20),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u84 Z1038 84),(zp true [11,38,62] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1993 u110 110),(R (zp false [39,53] [40] 1 0 (by decide)) u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(zu 55 0 [54,51,23] (by decide)),(zp true [47] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [7,38] [32] 0 0 (by decide)) u72 72),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1109 22),(zp true [14,31,37] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2078,(zp false [3,20,30] [] 0 0 (by decide)),Z2078,Z2078⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u22 Z263 22),(zp true [26,55] [32] 0 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1385,(zp true [31,37,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [55,62] [16] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u87 Z1618 87),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u78 Z816 78),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1858 u40 40),(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1182 87),(zp true [14,38,59] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u40 40),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u87 Z342 87),(zp true [31,55] [16] 1 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1443 90),(zp true [31,59,62] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2294,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [5,57] [40] 1 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z936,(zp true [11,26,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1890,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1890,Z1890⟩,⟨(R u126 Z2771 126),(R (R (R (zp false [39,57,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,55] [32] 0 0 (by decide)),Z139,Z139⟩,⟨Z1201,(zp true [26,31,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z429,(zp true [35,59] [16] 1 0 (by decide)),Z429,Z429⟩,⟨(R u29 Z1467 29),(zp true [35,55,59] [] 0 0 (by decide)),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u40 40),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 7 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1746,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1746,Z1746⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 4 (by decide))⟩,⟨⟨(R u84 Z1022 84),(zp true [11,35,55] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1965 u40 40),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u87 (zu 54 1 [55,62,22] (by decide)) 87),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zp true [14,55] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u90 Z1341 90),(zp true [26,47,55] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [38,62] [16] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,(zp true [38,41,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨Z2435,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 14 2 (by decide))⟩,⟨⟨Z750,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z750,Z750⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u84 Z2661 84),(R (zp false [27,33,39] [] 0 0 (by decide)) u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1042,(zp true [11,41,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z2008,(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),Z2008,Z2008⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u40 40) u64 64),(R (zp true [7,11] [32] 0 1 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,26] [32] 0 0 (by decide)) u72 72),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1098 22),(zp true [11,55,62] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2022,(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),Z2022,Z2022⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u90 Z1349 90),(zp true [26,59,62] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [6,20,39] [] 0 0 (by decide)) u40 40),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R u90 Z505 90),(zp true [41,59] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 Z1588 29),(zp true [41,47,55] [] 0 0 (by decide)),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z773,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z773,Z773⟩,⟨Z1807,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1807,Z1807⟩,⟨(R u84 Z2669 84),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1114 22),(zp true [14,31,59] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2087,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2087,Z2087⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(zp true [31,37] [16] 1 0 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1411,(zp true [31,38,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1630,(zp false [5,23] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1870,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,31] [32] 0 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1188 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,17,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z348 u72 72),(zp true [31,62] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1449,(zp true [35,38,41] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z614,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z614,Z614⟩,⟨Z1678,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1678,Z1678⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,39,57] [] 0 0 (by decide)) u40 40),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 34 1 (by decide))⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(zp true [11,31,35] [] 0 0 (by decide)),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨bk45.1.2.1.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(zu 54 0 [55,62,38] (by decide)),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [14,26] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R u87 (R u84 Z1232 84) 87),(zp true [26,35,62] [] 0 0 (by decide)),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨bk43.1.2.2.1.1,(zp false [5,30,33] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z463,(zp true [37,41] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R u29 Z1477 29),(zp true [37,38,62] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u40 40),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u78 Z708 78),(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1756,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u84 Z1029 84),(zp true [11,37,55] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1979,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94) u128 128),Z1979,Z1979⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87),(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [7,31] [32] 0 0 (by decide)) u72 72),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1102 22),(zp true [14,26,37] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2043,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2043,Z2043⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [31,35,47] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1605,(zp true [41,55,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R (R (zp false [17,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u84 Z2673 84),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u40 40) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u87 Z1175 87),(zp true [14,35,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2097 u72 72),(R (zp false [3,39,53] [] 0 0 (by decide)) u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨Z309,(zp true [31,41] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1420,(zp true [31,41,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z567,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),Z567,Z567⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1882,(R (zp false [23,39] [40] 1 0 (by decide)) u40 40),Z1882,Z1882⟩,⟨Z2734,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2734,Z2734⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,37] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z1193 87),(zp true [26,31,35] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),Z2177,Z2177⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z365,(zp true [35,41] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [35,38,62] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z618,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z618,Z618⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨(R u84 Z971 84),(zp true [11,31,47] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (zl 54 0 [52,50,62,38,22] (by decide)) u23 23),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zp true [14,35] [32] 0 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1254,(zp true [26,37,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u40 40),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 59 1 [58,57,27] (by decide))⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [37,62] [16] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1490 29),(zp true [37,41,62] [] 0 0 (by decide)),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1774,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1774,Z1774⟩,⟨Z2639,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2639,Z2639⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u84 Z1034 84),(zp true [11,38,47] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1988,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1988,Z1988⟩,(m.sepC 55 (by decide)),(zp true [11] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [7,37] [16] 1 0 (by decide)) u72 72),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1106 22),(zp true [14,26,59] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2048,(zp false [3,17,33] [] 0 0 (by decide)),Z2048,Z2048⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨Z247,(zp true [26,47] [32] 0 0 (by decide)),Z247,Z247⟩,⟨Z1362,(zp true [31,37,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.1.2.1,(R (R (R (zp false [6,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [47,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u87 Z1615 87),(zp true [47,59,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2505 49),(zp false [18,20,23] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 21 1 (by decide))⟩,⟨⟨Z810,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z810,Z810⟩,⟨Z1841,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),Z1841,Z1841⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u40 40) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1179 87),(zp true [14,37,41] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2101 u72 72),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u126 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 126)⟩,⟨⟨(R Z326 u23 23),(zp true [31,47] [32] 0 0 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1440 90),(zp true [31,47,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 0 3 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1657,(zp false [5,33] [40] 1 0 (by decide)),Z1657,Z1657⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [11,26,35] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1887,(zp false [23,53] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R Z2755 u62 62),(R (R (R (zp false [39,51,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1197 87),(zp true [26,31,47] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2203 u110 110),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zp true [35,47] [32] 0 1 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u84 Z1457 84),(zp true [35,41,62] [] 0 0 (by decide)),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk109.2.1.1.1.2,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u40 40) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,(zp false [9,30] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2575,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2575,Z2575⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u84 Z1018 84),(zp true [11,35,38] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1960,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1960,Z1960⟩,(zu 54 1 [55,50,38] (by decide)),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(zp true [14,47] [16] 1 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1284 90),(zp true [26,41,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [38,41] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1573 29),(zp true [37,55,62] [] 0 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(zp false [17,23] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2652 u20 20),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u40 40) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u84 Z1039 84),(zp true [11,41,47] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1994 u110 110),(R (zp false [39,54] [40] 1 0 (by decide)) u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u64 64),(zp true [62] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1110 22),(zp true [14,31,38] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2080,(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),Z2080,Z2080⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R u22 Z266 22),(zp true [26,59] [32] 0 1 (by decide)),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1407,(zp true [31,37,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [55,62] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1621 u93 93),(zp false [5,6] [40] 1 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u78 Z819 78),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1859 u40 40),(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1183 87),(zp true [14,41,47] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,17,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R u87 Z343 87),(zp true [31,55] [32] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u84 Z1444 84),(zp true [35,37,38] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z592,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z592,Z592⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,33,39] [] 0 0 (by decide)) u40 40),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨(R (R Z957 u20 20) u23 23),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨bk45.1.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u126 Z2774 126),(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,55] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u22 Z1215 22),(zp true [26,35,38] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 59 0 [58,57,51] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u29 Z1468 29),(zp true [35,55,62] [] 0 0 (by decide)),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk109.1.2.1.2.1,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1748,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1748,Z1748⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 5 (by decide))⟩,⟨⟨(R u84 Z1025 84),(zp true [11,35,59] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1966 u40 40),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u87 (zu 54 1 [55,38,22] (by decide)) 87),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zp true [14,59] [16] 1 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u90 Z1342 90),(zp true [26,47,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u45 (R u29 (zu 60 0 [62,44,28] (by decide)) 29) 45)⟩,⟨⟨(R u90 Z499 90),(zp true [38,62] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1579,(zp true [38,41,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R (R Z2456 u40 40) u64 64),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z756,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z756,Z756⟩,⟨bk43.1.1.2.2.1.2,(zp false [17,30] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u84 Z2663 84),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 44 1 (by decide))⟩,⟨⟨(R u29 (R u22 Z1050 22) 29),(zp true [11,47,55] [] 0 0 (by decide)),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R Z2017 u40 40),(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(zu 55 1 [54,53,51] (by decide)),(R (zp true [7,14] [16] 1 0 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1099 22),(zp true [11,59,62] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2025,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Z2025,Z2025⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [26,35] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u90 Z1353 90),(zp true [31,35,37] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z512,(zp true [41,62] [16] 0 0 (by decide)),Z512,Z512⟩,⟨Z1591,(zp true [41,47,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2479,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2479,Z2479⟩,(zb 17 3 (by decide))⟩,⟨⟨Z774,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),Z774,Z774⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u84 Z2670 84),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1115 22),(zp true [14,31,62] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2089,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2089,Z2089⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨Z300,(zp true [31,37] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1412,(zp true [31,38,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1636,(zp false [5,23] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.1.1,(R (zp false [20,23,39] [] 0 0 (by decide)) u40 40),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1876,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [33,39,51] [] 0 0 (by decide)) u40 40),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1189 87),(zp true [14,55,59] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,(zp false [5,17,53] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z354,(zp true [31,62] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp true [35,38,47] [] 0 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk45.1.2.2.1.2.1,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z615,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z615,Z615⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(R (R (R (zp false [20,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 34 4 (by decide))⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(zp true [11,31,37] [] 0 0 (by decide)),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨bk109.1.1.2.1.1,(zp false [27,30] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 54 0 [52,62,38] (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [14,31] [16] 1 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 (R u84 Z1234 84) 87),(zp true [26,37,41] [] 0 0 (by decide)),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨bk43.2.1.1.1.2.2,(zp false [5,30,51] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z474,(zp true [37,47] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u29 Z1478 29),(zp true [37,41,47] [] 0 0 (by decide)),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u40 40),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1768,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1768,Z1768⟩,⟨Z2626,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),Z2626,Z2626⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u84 Z1030 84),(zp true [11,37,59] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1981,(R (zp false [30,39] [40] 1 0 (by decide)) u40 40),Z1981,Z1981⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87),(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1103 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2044,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [31,35,55] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2241 107),(R (zp false [6,33,39] [] 0 0 (by decide)) u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [47,55] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u87 Z1606 87),(zp true [41,59,62] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u78 Z806 78),(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u84 Z2674 84),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [7,59] [32] 0 0 (by decide)) u72 72),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u87 Z1176 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2098 u72 72),(R (R (R (zp false [3,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u126 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 126)⟩,⟨⟨Z315,(zp true [31,41] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1423,(zp true [31,41,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z579,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),Z579,Z579⟩,⟨(R (R Z1649 u16 16) u64 64),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (zp false [20,27,39] [] 0 0 (by decide)) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1884,(R (zp false [23,39] [46] 0 1 (by decide)) u40 40),Z1884,Z1884⟩,⟨Z2737,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2737,Z2737⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1194 87),(zp true [26,31,37] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(zp false [5,20,23] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [35,47] [16] 0 0 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp true [35,41,47] [] 0 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp true [11,31,55] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1939,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1939,Z1939⟩,(zu 54 1 [55,52,62] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zp true [14,37] [32] 0 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1267 29),(zp true [26,38,55] [] 0 0 (by decide)),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [37,62] [16] 1 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1492 29),(zp true [37,47,55] [] 0 0 (by decide)),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1775,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),Z1775,Z1775⟩,⟨Z2645,(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2645,Z2645⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u84 Z1036 84),(zp true [11,38,55] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1990 u110 110),(R (zp false [33,39] [40] 1 0 (by decide)) u40 40),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(zu 55 0 [54,53,51] (by decide)),(zp true [14] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [7,37] [32] 0 0 (by decide)) u72 72),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1107 22),(zp true [14,26,62] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2076,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),Z2076,Z2076⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z251,(zp true [26,47] [32] 0 1 (by decide)),Z251,Z251⟩,⟨Z1383,(zp true [31,37,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) 126) u128 128)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [47,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u87 Z1616 87),(zp true [55,59,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,20,39] [] 0 0 (by decide)) u40 40),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z813,(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),Z813,Z813⟩,⟨Z1847,(R (zp false [20,39] [46] 0 1 (by decide)) u40 40),Z1847,Z1847⟩,⟨bk49.2.1.2.2.2.2,(R (R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u40 40) u64 64) u94 94) u128 128),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1180 87),(zp true [14,37,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,6,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u87 Z340 87),(zp true [31,47] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [31,55,59] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk107.2.1.1.2.2.1,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z589,(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),Z589,Z589⟩,⟨Z1659,(zp false [5,51] [40] 1 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(zp true [11,26,37] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1888,(zp false [23,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u126 Z2762 126),(R (R (R (zp false [39,53,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,55] [16] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1198 87),(zp true [26,31,55] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2204 u110 110),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z406,(zp true [35,55] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1458,(zp true [35,47,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1744,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1744,Z1744⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u84 Z1019 84),(zp true [11,35,41] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1962,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1962,Z1962⟩,(R u87 (zu 54 1 [55,50,22] (by decide)) 87),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [14,47] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1306 u93 93),(zp true [26,41,55] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u78 Z496 78),(zp true [38,47] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1575 29),(zp true [37,59,62] [] 0 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(zp false [17,23] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2659,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2659,Z2659⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u84 Z1040 84),(zp true [11,41,55] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1995 u110 110),(R (R (R (zp false [39,63] [40] 1 0 (by decide)) u40 40) u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u40 40) u64 64),(R (zp true [7,11] [16] 1 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1111 22),(zp true [14,31,41] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2081,(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u128 128),Z2081,Z2081⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R Z269 u14 14),(zp true [26,62] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1408,(zp true [31,38,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [55,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1625,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.2,(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 27 0 (by decide))⟩,⟨⟨Z822,(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),Z822,Z822⟩,⟨(R Z1862 u40 40),(zp false [23,24] [40] 1 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z1184 87),(zp true [14,41,59] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z344,(zp true [31,55] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1446,(zp true [35,37,41] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z602,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z602,Z602⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨(R (R Z958 u20 20) u23 23),(zp true [11,26,55] [] 0 0 (by decide)),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨bk45.1.1.2.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u126 Z2777 126),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(zb 56 0 (by decide))⟩⟩,⟨⟨⟨Z148,(zp true [11,59] [32] 0 1 (by decide)),Z148,Z148⟩,⟨(R u22 Z1216 22),(zp true [26,35,47] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u29 Z1471 29),(zp true [35,59,62] [] 0 0 (by decide)),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u40 40),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R u78 Z698 78),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1749,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk49.2.1.1.1.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u84 Z1026 84),(zp true [11,35,62] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1967 u40 40),(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(zu 54 1 [52,62,38] (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1343 90),(zp true [26,47,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u45 (R u29 (zu 60 0 [56,44,28] (by decide)) 29) 45)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [41,47] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1582,(zp true [38,47,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z758,(R (zp true [7,37,41] [] 0 0 (by decide)) u72 72),Z758,Z758⟩,⟨bk43.1.1.2.2.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u84 Z2664 84),(R (zp false [27,39,51] [] 0 0 (by decide)) u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 44 4 (by decide))⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R Z2018 u40 40),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 55 1 [54,53,39] (by decide)),(R (zp true [7,14] [32] 0 0 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [7,31] [16] 0 0 (by decide)) u72 72),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1100 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2032,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Z2032,Z2032⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [31,35,38] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u40 40) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [41,62] [16] 1 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u87 Z1603 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z775,(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),Z775,Z775⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2671,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2671,Z2671⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,55] [32] 0 0 (by decide)) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1118 22),(zp true [14,35,38] [] 0 0 (by decide)),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2092,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2092,Z2092⟩,(R u126 (R u90 (zu 57 1 [56,61,25] (by decide)) 90) 126)⟩,⟨⟨Z302,(zp true [31,38] [16] 1 0 (by decide)),Z302,Z302⟩,⟨Z1413,(zp true [31,41,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.2.1.2.1,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z559,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),Z559,Z559⟩,⟨(R Z1646 u16 16),(zp false [5,24] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1879,(zp false [23,30] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [33,39,53] [] 0 0 (by decide)) u40 40),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,35] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1190 87),(zp true [14,55,62] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Z2175,Z2175⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z356,(zp true [35,37] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u90 Z1451 90),(zp true [35,38,55] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z616,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z616,Z616⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [6,30] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 34 5 (by decide))⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(zp true [11,31,38] [] 0 0 (by decide)),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨bk109.1.1.2.1.2,(zp false [27,53] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 54 0 [50,62,38] (by decide)),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [14,31] [32] 0 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1236 87),(zp true [26,37,47] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨bk43.2.1.1.1.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [37,55] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 Z1479 29),(zp true [37,41,55] [] 0 0 (by decide)),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨bk45.2.1.2.2.1,(R (R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u40 40) u64 64) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1771,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1771,Z1771⟩,⟨Z2628,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2628,Z2628⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u84 Z1031 84),(zp true [11,37,62] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1982,(zp false [30,51] [46] 0 1 (by decide)),Z1982,Z1982⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87),(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [7,35] [32] 0 0 (by decide)) u72 72),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1104 22),(zp true [14,26,47] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2046,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2046,Z2046⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [26,47] [16] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [31,35,59] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2242,(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2242,Z2242⟩,(R (R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) 126) u128 128)⟩,⟨⟨bk43.1.1.2.1.1,(zp true [47,55] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u87 Z1607 87),(zp true [47,55,59] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨bk107.1.2.1.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2675,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2675,Z2675⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1177 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2099 u72 72),(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z318,(zp true [31,47] [16] 0 0 (by decide)),Z318,Z318⟩,⟨Z1432,(zp true [31,47,55] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp false [5,30] [40] 1 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 31 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1885,(zp false [23,51] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2746,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2746,Z2746⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1195 87),(zp true [26,31,38] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2201,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zp true [35,47] [16] 1 0 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u90 Z1455 90),(zp true [35,41,55] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2312 45),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [9,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u87 Z980 87),(zp true [11,31,59] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1943,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1943,Z1943⟩,(R u87 (zu 54 1 [55,52,22] (by decide)) 87),(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [14,38] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R Z1278 u26 26),(zp true [26,38,59] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),(R (zp false [5,39,51] [] 0 0 (by decide)) u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨(R u78 Z486 78),(zp true [37,62] [32] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 (R u22 Z1521 22) 29),(zp true [37,47,59] [] 0 0 (by decide)),(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 11 3 (by decide))⟩,⟨⟨Z724,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨Z1778,(zp false [17,20] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2650 u20 20),(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u84 Z1037 84),(zp true [11,38,59] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1991 u110 110),(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(zu 55 0 [54,53,23] (by decide)),(zp true [26] [16,32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1108 22),(zp true [14,31,35] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2077,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),Z2077,Z2077⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z260,(zp true [26,55] [16] 1 0 (by decide)),Z260,Z260⟩,⟨Z1384,(zp true [31,37,55] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [55,59] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1617,(zp false [3,23] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u78 Z815 78),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1853,(zp false [20,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1181 87),(zp true [14,37,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,bk43.2.2.2.2.1.1⟩,⟨⟨Z341,(zp true [31,55] [16] 0 0 (by decide)),Z341,Z341⟩,⟨(R u90 Z1442 90),(zp true [31,55,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1672 u94 94),(zp false [5,53] [40] 1 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,30,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(zp true [11,26,38] [] 0 0 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1889,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1889,Z1889⟩,⟨(R u126 Z2768 126),(R (R (R (zp false [39,54,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,55] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1199 87),(zp true [26,31,59] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2206 u110 110),(zp false [5,23,53] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u84 Z1459 84),(zp true [35,47,62] [] 0 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk109.1.2.2.1.1,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 7 1 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1745,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1745,Z1745⟩,⟨bk49.2.1.2.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u84 Z1021 84),(zp true [11,35,47] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1964 u40 40),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(zu 54 1 [55,62,38] (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z194,(zp true [14,55] [16] 1 0 (by decide)),Z194,Z194⟩,⟨(R u90 Z1335 90),(zp true [26,41,62] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [38,59] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u29 Z1576 29),(zp true [38,41,47] [] 0 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨Z2660,(zp false [27,30,33] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u84 Z1041 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1996,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1996,Z1996⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u40 40) u64 64),(R (zp true [7,11] [32] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (zp true [7,47] [16] 1 0 (by decide)) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1112 22),(zp true [14,31,47] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2083,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2083,Z2083⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62)⟩,⟨⟨(R u78 Z282 78),(zp true [31,35] [16] 1 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1409,(zp true [31,38,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [9,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [59,62] [16] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1626,(zp false [5,17] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [18,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z828 u72 72),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1863 u40 40),(zp false [23,27] [40] 1 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,31] [16] 0 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1185 87),(zp true [14,47,55] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.1.1⟩,⟨⟨(R u87 Z345 87),(zp true [31,59] [16] 1 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u84 Z1447 84),(zp true [35,37,59] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z612,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z612,Z612⟩,⟨(R Z1676 u128 128),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [20,39,51] [] 0 0 (by decide)) u40 40),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨(R (R Z959 u20 20) u23 23),(zp true [11,26,59] [] 0 0 (by decide)),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨bk45.1.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86),(zb 57 1 (by decide))⟩⟩,⟨⟨⟨Z154,(zp true [11,62] [32] 0 1 (by decide)),Z154,Z154⟩,⟨(R u22 Z1217 22),(zp true [26,35,55] [] 0 0 (by decide)),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z455,(zp true [35,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u29 Z1472 29),(zp true [37,38,41] [] 0 0 (by decide)),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 8 0 (by decide))⟩,⟨⟨(R u78 Z699 78),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1754,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk113.2.1.2.1.2.2,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 1 (by decide))⟩,⟨⟨(R u84 Z1027 84),(zp true [11,37,41] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1969 u40 40),(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u90 Z1347 90),(zp true [26,55,59] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.1.2.2.1.1,(zp false [6,17,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u45 (R u29 (zu 60 0 [52,44,28] (by decide)) 29) 45)⟩,⟨⟨(R u78 Z503 78),(zp true [41,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1584 29),(zp true [38,55,62] [] 0 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z767,(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),Z767,Z767⟩,⟨bk43.1.1.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2665,(R (R (R (zp false [27,39,63] [] 0 0 (by decide)) u40 40) u64 64) u128 128),Z2665,Z2665⟩,(zb 44 5 (by decide))⟩,⟨⟨(R u22 Z1096 22),(zp true [11,47,62] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2020 u40 40),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(zu 55 1 [54,53,23] (by decide)),(R (zp true [7,14] [32] 0 1 (by decide)) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
