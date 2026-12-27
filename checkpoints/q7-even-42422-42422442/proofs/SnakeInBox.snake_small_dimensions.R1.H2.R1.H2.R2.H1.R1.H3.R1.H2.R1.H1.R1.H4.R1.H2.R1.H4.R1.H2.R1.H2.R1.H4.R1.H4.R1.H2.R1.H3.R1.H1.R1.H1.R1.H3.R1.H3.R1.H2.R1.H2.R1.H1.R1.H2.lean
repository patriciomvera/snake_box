import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 130854501072956) (lf 57349)) (node (lf 128104447402149) (lf 9371954874934276915216) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 9298113881832055013440) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 909327) (lf 109964048269376) (lf 909327) (lf 909327)) (node (lf 15101190345) (lf 1004403881503293454) (lf 15101190345) (lf 15101190345)) (node (lf 132507057823949) (lf 6936804515414115024916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 100066498166814) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1144006672784883740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 1099005866588143720) (lf 2023635) (lf 2023635)) (node (lf 139104933028053) (lf 1062952876890751036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014031999119) (lf 1117024662070427760) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 6272559594774731063308) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 134151559610406) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3408207) (lf 134155988795496) (lf 1335443)) (node (lf 15772000427) (lf 16107044892) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 8855446073854818779212) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 93468018163726) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 11476885643) (lf 11476885643)) (node (lf 3020234769) (lf 116561923440716) (lf 3020234769) (lf 3020234769)) (node (lf 1080987069697327304) (lf 116009483894820) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 69826572574799) (lf 8781695095570539806740) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 927847081589604380) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101272277) (lf 76974940848136) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 6936723459416915230756) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 131951059927056) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 9371900839435329765406) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 6125057699778824273932) (lf 843877) (lf 843877)) (node (lf 1148555360443678942) (lf 9002866885365735079978) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 4094009357) (lf 139648580960286) (lf 4094009357) (lf 4094009357)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 801728704534691860) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852204083) (lf 139652204838996) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726246480931749908) (lf 950362886474530852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788341966) (lf 1062939682751217700) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282159251) (lf 954870336271843392) (lf 12282159251) (lf 12282159251)) (node (lf 16845889707) (lf 1135019264605519900) (lf 16845889707) (lf 16845889707)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (node (lf 136905641238745) (lf 6936804524210208047140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026913085091496068) (lf 6198817656675055681552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 9371954888128416448552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 6789167508031340363788) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 104465550524466) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 116559775957036) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423038629232654) (lf 1004392886252634124) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1941613) (lf 6936723450620822208532) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 16913031292) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852040213) (lf 927828389891653660) (lf 7852040213) (lf 7852040213)) (node (lf 729111) (lf 950362887816708152) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 1062942981286101034) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478164998020038606868) (lf 1144026468625399884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 1144052852273938460) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 101164197019656) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 9003074047650059616292) (lf 17114816755) (lf 17114816755))) (node (node (lf 3825541159) (lf 7600923328666862616592) (lf 3825541159) (lf 3825541159)) (node (lf 15503794375) (lf 1135020368009855054) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9002839847275296391180) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 107764488110136) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 9003074061943710777406) (lf 1106053)) (node (lf 101716168319113) (lf 9372062961325334003728) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 9298167925027583557696) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 8707529813608332689422) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449436175) (lf 123158187999296) (lf 7449436175) (lf 7449436175)) (node (lf 15101190289) (lf 116009215361044) (lf 15101190289) (lf 15101190289)) (node (lf 132507057627309) (lf 101165002326036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956877) (lf 918841536971112478) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 1080958476085461020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 15973638254) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863588) (lf 1044942876427747396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8191210140627843072142) (lf 1144052856904466556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117023) (lf 9371810767442782191646) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703836) (lf 8707664936990316838954) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 4094009387) (lf 92369580261406) (lf 4094009387) (lf 4094009387)) (node (lf 59928551710733) (lf 9298113889528636407886) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 8560136005003482988558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143932939) (lf 1008913528579162128) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583670289) (lf 138552156323916) (lf 7583670289) (lf 7583670289)) (node (lf 1080987069697294480) (lf 116010826072120) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8523735119) (lf 9003074038853966594068) (lf 8523735119) (lf 8523735119))) (node (node (lf 1946329093) (lf 109964250497096) (lf 1946329093) (lf 1946329093)) (node (lf 12819341491) (lf 1116998268757737500) (lf 12819341491) (lf 12819341491)) (node (lf 16711950553) (lf 6272559592575707807752) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 6789167521225479897124) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 711647907975233552) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 9298275992726942973982) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 6936714439023520940044) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8707908131370195288106) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 112161460944936) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758931085) (lf 1004384089891045384) (lf 13758931085) (lf 13758931085)) (node (lf 7315742795) (lf 882793497827508244) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 3422855189) (lf 139653010145376) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771093) (lf 14161313828) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211053) (lf 828753601639153702) (lf 7584211053) (lf 7584211053))) (node (node (lf 819742003734659206) (lf 1135014321366990912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004373065187498) (lf 1008922871206674460) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 9002839860469435924516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127005875314855) (lf 9297870661063897497616) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 8855392013067104190508) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 8707628891700623392780) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 127555295051826) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 138550008840236) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040714443) (lf 950360685840629772) (lf 16040714443) (lf 16040714443)) (node (lf 68726792233005) (lf 6789167512429386874900) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 12215148572) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957927) (lf 1116979577059786780) (lf 101717107957927) (lf 101717107957927)) (node (lf 778311) (lf 1062972119954849848) (lf 778311) (lf 778311)) (node (lf 9224480056519836713138) (lf 846774597218435122) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696652828) (lf 8264898036627138740254) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 8389369941) (lf 107761266884616) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 8707628905994274553894) (lf 2056427) (lf 2056427))) (node (node (lf 3825541157) (lf 9371810759746200797200) (lf 3825541157) (lf 3825541157)) (node (lf 15503777927) (lf 1144050657008795768) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 8707709956493916209164) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 8781713129760258621496) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 134153170223166) (lf 1597573)) (node (lf 828755251310133384) (lf 11543085084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638012041) (lf 9372026958916594040896) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642281) (lf 765699907113009166) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 925741) (lf 139650862661696) (lf 925741) (lf 925741)) (node (lf 13758963857) (lf 1004410478975811604) (lf 13758963857) (lf 13758963857)) (node (lf 139104127393965) (lf 9002857866071852417044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417976457) (lf 1134996726899245086) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 112162400469020) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002143725928598) (lf 5460866824533992112136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982748884) (lf 1071984265401319528) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 123708011454623) (lf 94567664025616) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 8855355976573503766558) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 9002839863767970807850) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 109961766567966) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 9298167936022699835476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108474212521) (lf 127552879132686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217805837) (lf 1597468) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835160998084624) (lf 131955220676686) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1728707) (lf 116011631378500) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 747687708834709540) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14228299922) (lf 131954483052656) (lf 14228299922) (lf 14228299922)) (node (lf 12685041835) (lf 927851479636181020) (lf 12685041835) (lf 12685041835)) (node (lf 1007709) (lf 747685508200841224) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 8707628904894762926116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 900799095143366672) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1008906383364194344) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9002749775282748817420) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 9003083058147849257002) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 136350717116456) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 950362884595482632) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 10738630676) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 15033983072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094107669) (lf 138555109113976) (lf 4094107669) (lf 4094107669)) (node (lf 134704470204565) (lf 1004406082405629994) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1062940782262845478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579275) (lf 1008916280780783688) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372394033306) (lf 1117015860944044060) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (node (lf 1121530463204868280) (lf 8560136017098110894116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1035927981128999074) (lf 8855211853688846254096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172896167502018) (lf 927847088569040960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 7231925394598193938444) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 130853829984306) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516139) (lf 13691699276) (lf 516139) (lf 516139)) (node (lf 113813078204559) (lf 1004407179904008204) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 8707628896098669903892) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 927820697673220230) (lf 112163272884252) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 864783491727163420) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 1044951124644003900) (lf 974871) (lf 974871)) (node (lf 8389599349) (lf 846777895753318456) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777399822) (lf 1144030864524427348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139101174472877) (lf 9150359766565317345310) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389369885) (lf 134149546344456) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 8560118003799113007142) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999397) (lf 9150503874056812068880) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534404) (lf 9298077853035035983936) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 8707745985290935238668) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 134152767569976) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 130855037943876) (lf 1597575)) (node (lf 1044936279962452104) (lf 13690830876) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13893214411) (lf 8265096218100487585864) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 1071944681774759950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 532497) (lf 131954818023496) (lf 532497) (lf 532497)) (node (lf 16175079625) (lf 1062972117538930708) (lf 16175079625) (lf 16175079625)) (node (lf 9298240007368015970476) (lf 8707745989688981749780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 720655664502898824) (lf 107214598897704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184567) (lf 138550679928860) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 6567671468958578475016) (lf 8120901717) (lf 8120901717)) (node (lf 8523800679) (lf 15839002732) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188531870) (lf 112159850332176) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592313) (lf 9298086841542593069086) (lf 4362592313) (lf 4362592313)) (node (lf 193520556818520) (lf 846764700271607820) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902398014) (lf 8707709972986590625834) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 123155906297886) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980293) (lf 9372026969911710318676) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 134149948997646) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017453136398098442) (lf 11544059948) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1089971177395601554) (lf 123159530176596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1728672) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 846766900637040676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 138551552819324) (lf 1237015) (lf 1237015)) (node (lf 16845873323) (lf 927853678659469340) (lf 16845873323) (lf 16845873323)) (node (lf 614427) (lf 846764700003172360) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 6936777502612443775012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125905692598437) (lf 1080943082922541072) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 7231871351402665394188) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 101167015591986) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 950340894631034892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 6936714443421567451156) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (node (lf 7852204053) (lf 100066161573916) (lf 7852204053) (lf 7852204053)) (node (lf 9002984002601856041108) (lf 1062965522482430002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990184) (lf 828755800662409258) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 33537051025421) (lf 1008918479804039244) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389140541) (lf 1135039055815114780) (lf 8389140541) (lf 8389140541)) (node (lf 2056347) (lf 8781415865796572561416) (lf 2056347) (lf 2056347)) (node (lf 17114833147) (lf 8560145024297365651492) (lf 17114833147) (lf 17114833147))) (node (node (lf 1384489) (lf 1135007171320184848) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 1135012671428460608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 97865930522636) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 103366441533496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 319503) (lf 16107618416) (lf 319503) (lf 319503)) (node (lf 13893214409) (lf 14161117196) (lf 13893214409) (lf 13893214409)) (node (lf 139104127639757) (lf 6936777493816350752788) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 131954482479132) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1008898681950502940) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 1071979319612260414) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 12349341752) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282391) (lf 1135030259721961507) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523358271) (lf 1116992773750194206) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 8781289767206029213708) (lf 14832804045) (lf 14832804045)) (node (lf 14020088509751603462204) (lf 103365233573926) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7046766601) (lf 9150539902853831098384) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 9298086860234290741312) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 8781695117560772362300) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 134153036005436) (lf 90117)) (node (lf 101716168335497) (lf 9298239956233342550032) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 9371900858127027437632) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228210727) (lf 112163071557696) (lf 4228210727) (lf 4228210727)) (node (lf 16174932169) (lf 950362884998135822) (lf 16174932169) (lf 16174932169)) (node (lf 132507057823917) (lf 7010591491709087449108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1224988445433233416) (lf 107214598815774) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 900814488306286620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 15571083368) (lf 1728663) (lf 1728663)) (node (lf 136905641205973) (lf 1098981673909780540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8191075032088930599054) (lf 1135039060579942512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 8855301933377975222302) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 6567707499954620760076) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 6789203553321033809962) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3440975) (lf 130857722298476) (lf 1597587)) (node (lf 1053936882281627786) (lf 16643981340) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9298167931624653324364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 8707664921597154050062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 123158993305676) (lf 7583670313) (lf 7583670313)) (node (lf 1008919579920498832) (lf 122606553661476) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523751535) (lf 9003056024455457079316) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 1080971124496269356) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 954868679756480540) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 720654014831771656) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 8560036937906308562980) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 136349106503696) (lf 319523) (lf 319523)) (node (lf 106115691389089) (lf 9298167906335885885470) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 6272631652368769122316) (lf 876645) (lf 876645)) (node (lf 1148555360443547838) (lf 104465013653546) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 94569274638376) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 9298276037806919712880) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 828750302298963988) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835723) (lf 13423370312) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094058533) (lf 131956428636256) (lf 4094058533) (lf 4094058533)) (node (lf 121510599237829) (lf 1004406082002976804) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144045712696983758) (lf 1098968479770247204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 12013887643) (lf 1144026463994478620) (lf 12013887643) (lf 12013887643)) (node (lf 1810635) (lf 6272631650169745866760) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 7010591500505180471332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284114751620) (lf 819742003263946768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 954863188104085548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 6936741460621285212172) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 8707746006181656166450) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879339945998) (lf 950350790235832332) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930637) (lf 8707610881700160389140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301854223) (lf 17047249022) (lf 5301854223) (lf 5301854223)) (node (lf 11363716799950966112276) (lf 954849988058529820) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 680007) (lf 950367285863284792) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 1098971778305130538) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606860) (lf 1008922871206674467) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 819747501761691678) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 103363220307976) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 129753378816036) (lf 17114816747) (lf 17114816747))) (node (node (lf 2751782921) (lf 8265006115321614434320) (lf 2751782921) (lf 2751782921)) (node (lf 13490512007) (lf 1008922876978135124) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 101164465455116) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8707908139066776682552) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 129755123646526) (lf 1138821)) (node (lf 128105521160357) (lf 9372080975723843518480) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 9002677718788222386190) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294115631238) (lf 3539325) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 368681) (lf 131954281152576) (lf 368681) (lf 368681)) (node (lf 16174932113) (lf 122606285127700) (lf 16174932113) (lf 16174932113)) (node (lf 139104127590605) (lf 7010609506107596963860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520417992841) (lf 954870333990141982) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653868811560468630) (lf 1135001672419213340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 15973736558) (lf 2023623) (lf 2023623)) (node (lf 1135043461982863572) (lf 1098986071956291652) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 8855337962174994251806) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 8559955859918876213260) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703804) (lf 9002812842170206535722) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 3020251149) (lf 94568603549726) (lf 3020251149) (lf 3020251149)) (node (lf 59928551661581) (lf 9371900865823608832078) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 103363622961166) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362412049) (lf 139651667968076) (lf 4362412049) (lf 4362412049)) (node (lf 1080987069563076752) (lf 122607895838776) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 140203907735787) (lf 129752305074196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704491029) (lf 112163273752652) (lf 5704491029) (lf 5704491029)) (node (lf 12819341483) (lf 1135012667535654940) (lf 12819341483) (lf 12819341483)) (node (lf 16711885001) (lf 8707529810309797806088) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 6936741473815424745508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 756683904920027152) (lf 1368227) (lf 1368227)) (node (lf 106115624304800) (lf 9372062969021915398174) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 127554758180906) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 116559507521576) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 1004392885984198664) (lf 15906611405) (lf 15906611405)) (node (lf 7315742763) (lf 1044923084413141012) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 15033172003) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852154917) (lf 136355548954736) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206597) (lf 14966620196) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211049) (lf 846768000148668454) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 1126004373065187482) (lf 1080980466318344220) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056415) (lf 90169080578056) (lf 2056415) (lf 2056415)) (node (lf 1121531563521802424) (lf 101166076067876) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127004935774343) (lf 9371657637358869921808) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 9002776796880513089548) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8781713126461723738162) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197967) (lf 950362884863918092) (lf 13893197967) (lf 13893197967)) (node (lf 110016382146554406048989228) (lf 6936741465019331723284) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955783) (lf 13087719452) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957911) (lf 1134993975837704220) (lf 101717107957911) (lf 101717107957911)) (node (lf 778263) (lf 1098994319904112696) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 1044932980823097394) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870935) (lf 1135023662652096547) (lf 34636696870935) (lf 34636696870935)) (node (lf 12953559213) (lf 8855193846986918133790) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 127552476479496) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 93469628776486) (lf 2072701) (lf 2072701))) (node (node (lf 2751766537) (lf 9150485859658302554128) (lf 2751766537) (lf 2751766537)) (node (lf 8486430125394151096454) (lf 7822320312737077985344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 9002857861673805905932) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 9003074058645175894072) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 127556503011396) (lf 1138823)) (node (lf 1044936279962468516) (lf 1490972) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 9298276011418640646208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 801728704132038670) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 532521) (lf 112163608428616) (lf 532521) (lf 532521)) (node (lf 16175079629) (lf 1044951121959649300) (lf 16175079629) (lf 16175079629)) (node (lf 9298240007368016167116) (lf 103364025614356) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731940489) (lf 1135014319085289502) (lf 9731940489) (lf 9731940489)) (node (lf 8120639529) (lf 113261912113180) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 720652915320127496) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1099005863165591656) (lf 2023543) (lf 2023543))) (node (node (lf 123708011454609) (lf 12214992912) (lf 123708011454609) (lf 123708011454609)) (node (lf 1144019871287656606) (lf 9150503881753393463326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348696) (lf 738678309214519308) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139544861982818492) (lf 101166478721066) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 112160789856286) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601153036) (lf 9371954912317672259668) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136905372803273) (lf 129751902421006) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 10940039198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 129756533358700) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 765702107344224292) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558232961156) (lf 136351656992888) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685041819) (lf 1008916274136809500) (lf 12685041819) (lf 12685041819)) (node (lf 761883) (lf 765699906710355976) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 9002776810074652622884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3020234789) (lf 918813493921284112) (lf 3020234789) (lf 3020234789)) (node (lf 1614019) (lf 1144014372185554984) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 134151828045866) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 138549740404776) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1044957718224109576) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 6272631656766815633428) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852236857) (lf 139654620758136) (lf 7852236857) (lf 7852236857)) (node (lf 9003002018649834406084) (lf 1062972119015325738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194349) (lf 1098969579281874982) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302683) (lf 1117002671837872200) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1135030259721961500) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 6567806576947399835656) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 8707709969688055742500) (lf 2056315) (lf 2056315))) (node (node (lf 1035920284480454790) (lf 9371720687753653223440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7822338331541218279556) (lf 1008911881861857344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 8560090967907697573900) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 134152364916786) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205152083120300038) (lf 3408249) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 352271) (lf 13825917006) (lf 352271) (lf 352271)) (node (lf 131405532717199) (lf 1062972117002059788) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 9002776801278559600660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764490) (lf 116559171977244) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505339063) (lf 918826688060915740) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 1098994320172548156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131109) (lf 882806692772347960) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777367054) (lf 1144030866671910996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138551351550124) (lf 9371720695450234617886) (lf 138551351550124) (lf 138551351550124)) (node (lf 15101305045) (lf 720654015100207116) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347516) (lf 8707691956389057855526) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112224777) (lf 9298077826646756917264) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 9371864829330008408128) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449944167) (lf 9002893890470824935436) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 104466221613116) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 134153572876356) (lf 1204363)) (node (lf 1400875) (lf 13825064988) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9298113886230101524552) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487591464) (lf 10738581518) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 925761) (lf 136352864600136) (lf 925761) (lf 925761)) (node (lf 15101141137) (lf 1098994317488193556) (lf 15101141137) (lf 15101141137)) (node (lf 9298226494919463764140) (lf 9002893894868871446548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1080956280485314600) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 139650191573020) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288969) (lf 6936606350433440595976) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 15973220462) (lf 16712130803) (lf 16712130803))) (node (node (lf 1008911880453079184) (lf 113259361976336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362575929) (lf 8265096195010743402526) (lf 4362575929) (lf 4362575929)) (node (lf 15101304993) (lf 1044923083876270092) (lf 15101304993) (lf 15101304993)) (node (lf 14093884496544365527102) (lf 8781496949281563050026) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 4094009381) (lf 131951999451166) (lf 4094009381) (lf 4094009381)) (node (lf 15906480331) (lf 9372081013107238862932) (lf 15906480331) (lf 15906480331)) (node (lf 9150666052579048063176) (lf 738678309751390228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017453136196747268) (lf 1491107) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094107699) (lf 131955623329876) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632900) (lf 1826976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 855774099891798052) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 139651064447102) (lf 2080563219) (lf 2080563219)) (node (lf 12819259563) (lf 1008918473160097820) (lf 12819259563) (lf 12819259563)) (node (lf 1007643) (lf 1044923083607834632) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 8707664933691781955620) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 774711505958748292) (lf 1116971880478375952) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8560036924712169029644) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 9002857882564526833714) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 116009215295500) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 8707601874500905631764) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080514063) (lf 16644333688) (lf 2080514063) (lf 2080514063)) (node (lf 4093943829) (lf 864777994168942620) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 1062972119552196658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 846770199171924010) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 1144046255204073500) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956932425629850) (lf 93467615510536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599027) (lf 104464611000356) (lf 16980599027) (lf 16980599027))) (node (node (lf 2751782949) (lf 1144014370574942224) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1144019870683217984) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 6936804511016068513804) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8560145035292481929272) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 909351) (lf 16644489336) (lf 909351) (lf 909351)) (node (lf 15101190349) (lf 14966423564) (lf 15101190349) (lf 15101190349)) (node (lf 139104127639725) (lf 8707664924895688933396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 136352529055772) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1080956277062172700) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 1062965523690389572) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 855787294031331388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014166282383) (lf 1135030259721961539) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 7527136360068471586846) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 104464745218086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728185999369) (lf 9298113855443775946768) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 9371873836529263165504) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8781713105571002810380) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 127555966140476) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 9003056047545201262654) (lf 90119)) (node (lf 128105521160359) (lf 9372026932528314974224) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012101) (lf 8855446067257749012544) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 720657313769357326) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2886000655) (lf 113262583201856) (lf 2886000655) (lf 2886000655)) (node (lf 13893181585) (lf 1062965520066510862) (lf 13893181585) (lf 13893181585)) (node (lf 139104396091597) (lf 8707691946493453205524) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 878307491057238046) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 918828887084204060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 1099008065611399276) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 12617777212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 9150449838557864919070) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 6789068428839538032652) (lf 1040479) (lf 1040479)) (node (lf 139104664395965) (lf 7231925411090868355114) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 134156257230956) (lf 7158066364012550996100)) (node (lf 1417261) (lf 16912449564) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 8781478919489890746382) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 1008885487810928656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362444817) (lf 131955086458956) (lf 4362444817) (lf 4362444817)) (node (lf 1080977173958426768) (lf 116010423418930) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7584211023) (lf 127553281785876) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 1135014320024813612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 1008911876090232860) (lf 136351858475176) (lf 136351858475176)) (node (lf 16711885013) (lf 6936615357632695353352) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 106115557171361) (lf 9150666011339979096094) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 6567779557548658819084) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 8707746001783609655338) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 12215189544) (lf 7315234829) (lf 7315234829)) (node (lf 14832738501) (lf 9372063014101892137072) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052578913616040) (lf 846764700808478740) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743109) (lf 13691805772) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094058517) (lf 136354475212896) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771141) (lf 1044957720103157796) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 11007164452) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 1080971125838446656) (lf 12282224791) (lf 12282224791)) (node (lf 16845791403) (lf 1080977167783411740) (lf 16845791403) (lf 16845791403)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413)) (node (lf 136905641107641) (lf 8560118002699601379364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10847144904496058220550) (lf 7084261372214724771856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840344261) (lf 1008906383632629804) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 7231889365801174908940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 8707908135768241799218) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 131952938975276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339913230) (lf 1004393985764278284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 91269397528596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87420906365067) (lf 107212987154460) (lf 87420906365067) (lf 87420906365067)) (node (lf 11363716799950965997588) (lf 1008893184392282140) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 974931) (lf 1044957721445335096) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 11409817642) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 1008922871206674499) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 7084306415907579953182) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 8781505937789120135176) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 130852890460196) (lf 2089211) (lf 2089211))) (node (node (lf 7046766631) (lf 8855301925681393827856) (lf 7046766631) (lf 7046766631)) (node (lf 15503843527) (lf 1135023666544738388) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 7231970430594467725324) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8781695115361749106744) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 9003083069142965534782) (lf 1204357)) (node (lf 128104447385737) (lf 10603446300) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9150666030031676768320) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631236) (lf 3359103) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 532525) (lf 136352327729216) (lf 532525) (lf 532525)) (node (lf 15101173961) (lf 950360686377500692) (lf 15101173961) (lf 15101173961)) (node (lf 139104127590573) (lf 8707709960891962720276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956873) (lf 1008913529518686238) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 1144008871808172060) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 16376291444) (lf 1630359) (lf 1630359)) (node (lf 1117027414004498644) (lf 13154648132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 106113677910161) (lf 86871082516496) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325175) (lf 9150485867354883948574) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 8707529812508821061644) (lf 2089183) (lf 2089183)) (node (lf 1139548161054572732) (lf 97867943788586) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 7315234859) (lf 12215107614) (lf 7315234859) (lf 7315234859)) (node (lf 12249124504285601153092) (lf 9372081009808703979598) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835899593) (lf 104463134605326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583834153) (lf 116562057658446) (lf 7583834153) (lf 7583834153)) (node (lf 696403) (lf 116011094507580) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 130851816718356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10000416900) (lf 116561320263764) (lf 10000416900) (lf 10000416900)) (node (lf 12819341467) (lf 1144019866924613660) (lf 12819341467) (lf 12819341467)) (node (lf 1117015867454554312) (lf 81372987424776) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9372063017957968363702) (lf 7231889378995314442276) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 774698303697944592) (lf 1400995) (lf 1400995)) (node (lf 106115624272032) (lf 9372080983420424912926) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990885) (lf 8560027917512914272268) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 9003074050948594499626) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 123156577386536) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738445) (lf 1004400582565707784) (lf 14832738445) (lf 14832738445)) (node (lf 7449960491) (lf 1062937482922655764) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 15033720928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154901) (lf 138554572243056) (lf 7852154901) (lf 7852154901)) (node (lf 121510330671253) (lf 950360687585460262) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194665) (lf 882796797167697958) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080612379) (lf 1144021520621748288) (lf 2080612379) (lf 2080612379)) (node (lf 1126004373065121946) (lf 1135023662652096540) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826971) (lf 6789149491433807593480) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 7010609514903689986084) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 127005875298439) (lf 7084306408210998558736) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 9372062976718496792620) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 9003074055346641010738) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763625100) (lf 12886392896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714439) (lf 1004406080392364044) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630434348) (lf 7231889370199221420052) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 711647915559436422) (lf 107215269134364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669491) (lf 1144001175226662940) (lf 135802102669491) (lf 135802102669491)) (node (lf 974919) (lf 14966784056) (lf 974919) (lf 974919)) (node (lf 8121131123) (lf 1098976176351641650) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960965571011592206) (lf 1135023662652096579) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 9150341752166807830558) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 129751499767816) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 8707664934791293583398) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7046766629) (lf 9298059812248247402512) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 103363488743436) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 129754720993336) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 8781713136357328388164) (lf 1204359)) (node (lf 1044928033423917192) (lf 12885426204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 9372062987713613070400) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 828750301896310798) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 335889) (lf 116561655005256) (lf 335889) (lf 335889)) (node (lf 15101173905) (lf 1044957719029415956) (lf 15101173905) (lf 15101173905)) (node (lf 9298240007368016167084) (lf 8707718968091217477652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805715085) (lf 1144021518340046878) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 123157516910620) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 6124949611188743929864) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 15570567272) (lf 8523817079) (lf 8523817079))) (node (node (lf 105563922088080) (lf 105562780467216) (lf 105563922088080) (lf 105563922088080)) (node (lf 1581121) (lf 9371864810638310735902) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 747685508469276684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 7231970447087142141994) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898317) (lf 113260301500446) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939107644646129676) (lf 9150666041026793046100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803241) (lf 9003083042754686468110) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000833945388945089052676) (lf 13087522846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 138552290541646) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 129757338665068) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 801730904363253796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 136352529563768) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845873331) (lf 1080973869248479260) (lf 16845873331) (lf 16845873331)) (node (lf 1007699) (lf 801728703729385480) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164280) (lf 93469494558756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274378863047984037892) (lf 927820693310242832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 6789149493632830849036) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 8707691962986127622194) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059277) (lf 139649252048936) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1062965519663857672) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 16107462768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825508373) (lf 139654889193596) (lf 3825508373) (lf 3825508373)) (node (lf 8117540287063797563540) (lf 14161362986) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 11141382182) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1144037459110920220) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 7010528434717234380808) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 9002857874867945439268) (lf 8523849851) (lf 8523849851))) (node (node (lf 8486322021408760414342) (lf 864791193677463568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 1080969475899916352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 8707664920497642422284) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8707709980683172020280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152083120300036) (lf 3424633) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 909355) (lf 14228570196) (lf 909355) (lf 909355)) (node (lf 131405532684431) (lf 1098994316951322636) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 93468420816916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927828394321764486) (lf 116561319460892) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107859607) (lf 927833887449874460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 14161510460) (lf 1777875) (lf 1777875)) (node (lf 8121131093) (lf 1044936279357980728) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282395) (lf 1080987068958376032) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 864791194616987678) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 6789041407241773760524) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 101166210285606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825541129) (lf 9371864802941729341456) (lf 3825541129) (lf 3825541129)) (node (lf 12101532535098123517960) (lf 8265069192104676802624) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (node (lf 3195197) (lf 8707746011679214305340) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 129757942218856) (lf 1335435)) (node (lf 10994736873683535806474) (lf 14227767324) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980235) (lf 9150666034429723279432) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 91268994875406) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 107212047613968) (lf 11476787339) (lf 11476787339)) (node (lf 925713) (lf 138551887888456) (lf 925713) (lf 925713)) (node (lf 16174882961) (lf 14161182740) (lf 16174882961) (lf 16174882961)) (node (lf 9298240007367613317292) (lf 107762072190996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184553) (lf 900825483422728220) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967257) (lf 8559919828922833928200) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 16375873652) (lf 17114800375) (lf 17114800375))) (node (node (lf 1008911880453079184) (lf 116557896908816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047702584) (lf 9150539910550412492830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101272225) (lf 1062937482385784844) (lf 15101272225) (lf 15101272225)) (node (lf 14093884494345342271550) (lf 9002857878166480322602) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 136350046027806) (lf 3020201997) (lf 3020201997)) (node (lf 13758980237) (lf 9298240000213807661152) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052579048063144) (lf 747685509006147604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017453136398098436) (lf 1597622) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825623077) (lf 136353669906516) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 1004396186398179364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 882795697656070180) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563207) (lf 900827140743299136) (lf 2080563207) (lf 2080563207)) (node (lf 12819259547) (lf 1080976068271767580) (lf 12819259547) (lf 12819259547)) (node (lf 104576584825608356753915930) (lf 1098966279136378888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554793) (lf 9002812838871671652388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026915284316102818) (lf 1134986279256293392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681079912863791333380) (lf 9371810772940340330536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 103366038880306) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 122606285062156) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 16644595832) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852236837) (lf 900806791724777500) (lf 7852236837) (lf 7852236837)) (node (lf 729159) (lf 14161428530) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 882798996190953514) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478020865789331144716) (lf 1117004870861127756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723839311917) (lf 1135043453861691420) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 8707664918298619166728) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 107763145932836) (lf 16980599019) (lf 16980599019))) (node (node (lf 22542605918217) (lf 7379562399781945344016) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 1135017069474971720) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 8707691942095406694412) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 9002866893062316474424) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 516111) (lf 16912924796) (lf 516111) (lf 516111)) (node (lf 16174932173) (lf 950340894765252622) (lf 16174932173) (lf 16174932173)) (node (lf 130307900154029) (lf 9002812830075578630164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 138551552344092) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 1116985074618007580) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 14161576004) (lf 1777815) (lf 1777815)) (node (lf 139104664576213) (lf 882808891795603516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421577519247) (lf 1135030264486920288) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 7600923336363444011038) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 720657313635139596) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245757) (lf 9003074048749571244070) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101716168335525) (lf 8855446040869469945872) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 8265096213702441074752) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 9003074034455920082956) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 9003074060844199149628) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 127556100358206) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9298275985030361579536) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 7010429358823966933006) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449436199) (lf 116561118134336) (lf 7449436199) (lf 7449436199)) (node (lf 16175079631) (lf 1098994317085540366) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091565) (lf 9002839851673342902292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992845) (lf 900827138461597726) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076626847213796245654) (lf 954857684640038940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 15839518828) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618513108) (lf 12751994942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117047) (lf 9298023791147809767454) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 6936642381429482881036) (lf 778271) (lf 778271)) (node (lf 139104127525053) (lf 8560090984400371990570) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3490127) (lf 134156391448686) (lf 1089541)) (node (lf 3020251173) (lf 17046683676) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 8855392031758801862734) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 101164599672846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1155085) (lf 1008885487811190800) (lf 1155085) (lf 1155085)) (node (lf 7583834157) (lf 136353133035596) (lf 7583834157) (lf 7583834157)) (node (lf 1080987069697327248) (lf 122607493185586) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826438291535) (lf 8781713109969049321492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 107215270101056) (lf 1220629) (lf 1220629)) (node (lf 136352328261800) (lf 1080969471201902620) (lf 136352328261800) (lf 136352328261800)) (node (lf 15101272265) (lf 78074452492296) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 6567806592340562624548) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 9372026940224896368670) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148553160883421374) (lf 107763548586026) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 33538124849165) (lf 105564391079976) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 9372081028500401651824) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 855771900063236116) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 13826023502) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852236851) (lf 138553498501216) (lf 7852236851) (lf 7852236851)) (node (lf 119311307415701) (lf 1062972118612672548) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 765703206855852070) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 1144027563506122780) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 6936714436824497684488) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 8707691955289546227748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100616656707719) (lf 9150296708473952649232) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 8265060173910305767468) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8560054939110678544396) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8781695112063214223410) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 1004396184787566604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 6567806583544469602324) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 107213926793244) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015777091763) (lf 1080950779503951900) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 1062965522885083192) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 828760198708920370) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038557708) (lf 1008922877850550356) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723570745373) (lf 7379454321087469649950) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241820749) (lf 104462731952136) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 134151425392676) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1135030263614505056) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 8560136003903971360780) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 130854635290686) (lf 1335429)) (node (lf 128105521160329) (lf 11274616860) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638143177) (lf 9298239982621621616704) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 738678309348737038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 368657) (lf 138551351017536) (lf 368657) (lf 368657)) (node (lf 16174915785) (lf 950362885400789012) (lf 16174915785) (lf 16174915785)) (node (lf 130307497500845) (lf 8781496937186935144468) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10805715087) (lf 1080971123556745246) (lf 10805715087) (lf 10805715087)) (node (lf 4362543145) (lf 105565330604060) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 16376389748) (lf 2023575) (lf 2023575)) (node (lf 1135041812513980628) (lf 1062977066146562152) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 123705863954577) (lf 92368640737296) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325151) (lf 9298059819944828796958) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 9002677717688710758412) (lf 1826975) (lf 1826975)) (node (lf 1139548160517701820) (lf 8707691958588081111082) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 105563719991326) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052438445024641036) (lf 9150593983432754987092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835899561) (lf 107761669537806) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217707533) (lf 1335324) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834129) (lf 123159127523406) (lf 7583834129) (lf 7583834129)) (node (lf 1745107) (lf 122608164274236) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 134150351650836) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558232961156) (lf 123158390030432) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845889725) (lf 918844280247222300) (lf 16845889725) (lf 16845889725)) (node (lf 761931) (lf 738678308946083848) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 8560054952304818077732) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 864770297587531792) (lf 1466531) (lf 1466531)) (node (lf 106115490054304) (lf 900819992307105832) (lf 106115490054304) (lf 106115490054304)) (node (lf 1876163) (lf 8707601870102859120652) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 131952670539816) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480269) (lf 1004403881100640264) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 1098966279941685268) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 15033172035) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094107685) (lf 139654083887216) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206549) (lf 14966636582) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 1044926383753330726) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671579283) (lf 918844288233209928) (lf 10671579283) (lf 10671579283)) (node (lf 1126003272882405530) (lf 1144030862041055260) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1728715) (lf 8560036922513145774088) (lf 1728715) (lf 1728715)) (node (lf 1121531562716496056) (lf 7231970443788607258660) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 819747502366670982) (lf 8855193839290336739344) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125907840311429) (lf 918839889314283584) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 6789203536828359393292) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 129754318340146) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 352295) (lf 13423263816) (lf 352295) (lf 352295)) (node (lf 16040714383) (lf 950363984375562252) (lf 16040714383) (lf 16040714383)) (node (lf 110016824868412175078228012) (lf 8560054943508725055508) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600770206283894702214) (lf 109964249595932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015777091751) (lf 100066832744476) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 950367286131720252) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 11946688562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 1135023667417153620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 8855211861385427648542) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 130851011411976) (lf 6241755165) (lf 6241755165)) (node (lf 68726792364093) (lf 97867675353126) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31338833158153) (lf 8265060158517142978576) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 104463000387596) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 130854232637496) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 129755526299716) (lf 1335431)) (node (lf 1044936279962468488) (lf 13422362652) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 1044923084010487822) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 925737) (lf 123158724870216) (lf 925737) (lf 925737)) (node (lf 16174915729) (lf 1062965520469164052) (lf 16174915729) (lf 16174915729)) (node (lf 8855504637150434525356) (lf 104463537258516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805715081) (lf 100066833752104) (lf 10805715081) (lf 10805715081)) (node (lf 106115288719529) (lf 136351656640540) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 6272523563778688778248) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 1071986464424575084) (lf 8523800691) (lf 8523800691))) (node (node (lf 123156108132496) (lf 109960827043856) (lf 123156108132496) (lf 123156108132496)) (node (lf 4362592317) (lf 9150512888952648220702) (lf 4362592317) (lf 4362592317)) (node (lf 193520556818524) (lf 765699906978791436) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529118) (lf 8560136020396645777450) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 116558836432926) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285601103884) (lf 9298239993616737894484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789159081) (lf 130851414065166) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000834017446539126980612) (lf 13087604776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 139651802185806) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 134154579869812) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 828752502127525924) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14228299908) (lf 138550680248444) (lf 14228299908) (lf 14228299908)) (node (lf 12684976283) (lf 1135017065582231580) (lf 12684976283) (lf 12684976283)) (node (lf 1007691) (lf 828750301493657608) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466033208) (lf 6789203550022498926628) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95119098552453) (lf 1008885487810871312) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 6936723446222775697420) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 9002839868166017318962) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 12215222316) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629901) (lf 14966390792) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 6789140490831622602772) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852204069) (lf 756691601501437980) (lf 7852204069) (lf 7852204069)) (node (lf 9003002018649834406036) (lf 14966669354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 801734202898137130) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269899) (lf 954875284275494988) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1117024657037197340) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 8707628889501600137224) (lf 1663131) (lf 1663131)) (node (lf 8523833451) (lf 103365099356196) (lf 8523833451) (lf 8523833451))) (node (node (lf 1035927981061849222) (lf 918834389206007824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 1116998272918945856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 9002812825677532119052) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9002857885863061717048) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 516135) (lf 15033876576) (lf 516135) (lf 516135)) (node (lf 8781650092016033906830) (lf 1099000914021089292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 6789203541226405904404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 123158389325852) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 954855485616750620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 14966816828) (lf 1827033) (lf 1827033)) (node (lf 8389566549) (lf 1071957877122252856) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 1117015865977405536) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 954863187164561438) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 6936615359831718608908) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 8560136018197622521894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046897705) (lf 9298086833846011674640) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 8855365002464456196160) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 8707908114877520871436) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 130857453863016) (lf 1597579)) (node (lf 11611234443) (lf 15033171996) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 9372081006510169096264) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 6936741461720796839950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 139651399532616) (lf 4362444841) (lf 4362444841)) (node (lf 16175079569) (lf 14966489108) (lf 16175079569) (lf 16175079569)) (node (lf 1957999) (lf 8707908119275567382548) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 918839882200645660) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 9002641686692668473352) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 6789149506826970382372) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531856) (lf 123154966773776) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691421881) (lf 9298113863140357341214) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764448) (lf 10738565132) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 115457101795695841518534718) (lf 103365502009386) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 138549069316126) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 9298276029010826690656) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 765699907515662356) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623061) (lf 138552693194836) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 1004403882979688484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 1044925284241702948) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671546515) (lf 918841539252813888) (lf 10671546515) (lf 10671546515)) (node (lf 12819194011) (lf 1117004865827602460) (lf 12819194011) (lf 12819194011)) (node (lf 1827037) (lf 10738532360) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 97867541135396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8412490009117514285188) (lf 1143993478645252112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 8855446054063609479208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 6567806579146423091212) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8707718984583891894322) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 113261241024556) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 950349690724188172) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 16912769148) (lf 5301739535) (lf 5301739535)) (node (lf 7852236821) (lf 918821190502694940) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 14966734898) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 1044928582776586282) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 1135019269370642508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 68723839311901) (lf 1144050653250650140) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 127554355527716) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241189) (lf 7527136352371890192400) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 1135019268498227276) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 8781478918390379118604) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 104465953177656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 909375) (lf 17047142526) (lf 909375) (lf 909375)) (node (lf 13893214353) (lf 950360685974847502) (lf 13893214353) (lf 13893214353)) (node (lf 139104396091621) (lf 97866467393556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973577) (lf 139651063988252) (lf 1140973577) (lf 1140973577)) (node (lf 105015642742935) (lf 1134999473395925020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 14966882372) (lf 1728711) (lf 1728711)) (node (lf 139104933028069) (lf 1044938478381236284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105014032031895) (lf 1144037463741677664) (lf 105014032031895) (lf 105014032031895)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 1135030266232471756) (lf 6051198665889813790732) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139105067180221) (lf 129753513033766) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 92919941079177) (lf 9298167898639304491024) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 9150539929242110165056) (lf 13490512009) (lf 13490512009)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 129754989428796) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p38695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f48a9517b8ce61d743c451138bc606f2874c16121d2444a446c16121d222328a9c58f22a5164e28d8592a2f3141c2879153870240ea26bc57b09ad1f563fc87ff111e21243ea884722a605ba867c4af219d1f7640187dca2ef0b7479f51758cc640928b9c71f0e361712878d0f102dd0ff61fe8510a2e31d7c3c6516f8ff21ffc44788490faa211c0b785330b2945b62c68389030a15643d1514fa29e1f528b5c46f0d7945a63b187610b89459e021812d003603528b2c4b30ec21ba28b1c58d0eca0e3c3d45161895e15e426b515f895e135a1e1c3c309a5457620a8458a2b712bc26951599092211a046c14307c61442045c08b001202328abc5770f19440e3149102a15f17e42ee90aea2ab161c06d8172a2a713842ca5109895a44228a8c6ab0d5e171288fc359223d452e2c2914aa29f223c41f51138b0a444a8a6c58f070a05140c2514b8b2a20fc44791138faa2234889512b8b0a44aa88ac571222944ce2c4913282a305440728182a29340e41ce884710921ffa8a3c52b0c661d3a8a2c83f2243223c446482d8ad612b481c8841110620b489051438ebe45062be86850f1d44fe1af90eca27b054c2c7903b069604fc0a282b8a27704ac88e5139907e40e289bc38b028a40ea88ac37b222944d61bc839ca26714942b9859ea2631e64446888f0ff20e72897c6a30f3544b61bd85872257158c87691171102137c44188410b29442e2c4910aa253412c3ba512791062202892c885105e12fa891c833109222243ba480f905a220c4075121825612fa88fc775209640e2417c877105d44762b5911b895a145425f9119a0a640e288bc5850eaa43b43cc88811106224288ac5850eaa43b444088830fae2244889c16f09e21e62888c7650e3a443e2c683830f45443641688830fad442e29490f8a21312fc41788770f9a0582883c5f90f4144163ba85952097412c44051038e3a163430f85c50ec61aac3d051018a761dd287fc6eb0ee943f637c86ff0b891f6e42487daa1f71c843a547cb91061f2a87cc5770b3d43de287874aa1eb1cdc879c847109221e2878c39d0faa223c3fc50ef8b1a1c743d150ed8eaa1dd2875c7d521d3223c3e450e78a4a1d2a0dac039036943962bc83c309a9438e04c9066a1c318243038510a1bf196c35d50cb8eca42b639487a2a0af06ac30490ac864306ac19082f70a221824865432183560744190871f20ad437602180d4a1b717ac2688710a1b3177431e50d78bbe18f284cc2612131219643287dea15317fc85440d78f06179434d40d381a6002c06b50d58a56144283bc6050cb641dc0eb50d38bd61c22868c5f90d75433e2b984d6a19b1c8429586390e99432e03281d2a193027411150c7876210ac1e050998086035484c83728883156c819844101a943160d786e30571202e41e880aa187110c22b855aa1831e0c1b950bf823e42f6021812ca17717ec2e250b9876212e41df50b7812203f405950b58a461442859c5df0c7d42c602584d1026942be368863ea15b01940ea50578c1214423a8c04b20ad1d263a484fb0ea1215e4378856a157055c0aa8024a153017c0eb47bd90fa1ef2853c5bb0d75429602f82230b66075a851c155069542862f48694a13f0604076509d8be61b2c30b509b90de218284cc7870efe40ca84bd0850d350f661d9845507b142561d885d709720f02817c1a9205d1e4e228843f0ab51e2e3c585450f25424e1d983d8a1230194288508f8bf218fa846c1a9008a096c0dd508b80be074a432c87d0fd91ebe3d788648fcf21ec3f35089812610ac34e821c90bb06a402685ef038119be2e883b1006610ac1e086f70cdd1fa642e866a8f571eac3f448538b4e1ebc42950878d26421632886530ab507362e28025039a1714012872b2107051c1845081835217b437181c3001a0ae283fc6e30e111fae32a82228f771fac3dd507d876601342f783d4a0f70ecc02685ef07ad1fae43d87eaa0f3195434b50778026088a83ac4fd061141ce43187c1907a1f02838c7bf20df21bc404506d835201342f781bea0d721843f0c86f0fc141a604e90678cb6088a34ec66b0fd621ec42e46998d3216ac34e5065911e1f526b2c5e10c7503d62f3878881e703cc00980f4940f1b8c38649f993f21bdc5034d59a042409436390269aab355413a82711ac935566ac827f1aa9418e10b82110bc618ea5c6c0a30ab52e2e32783b70886171435b842296cf21d443b87fc8c8b19145b38b8d0c222e2a409c86b102541865188a3b0c1e28f2322c64516da183c5b546458c2618545d246438c8a16a4321505f8b1212bc29085109a9307940ed8d4888131624294859e87f310241fc8510a0bb196c35e505b8ed21d9c2e2505982a2009282bc3b309a217ac1ec46578cb2195c2ad505581be28d2829c8410c3b220c416461b8c3a168430d505182a20292827c82f10ee1f32826c7cb2097220c4204827882e10ba3d8c7b1104d13ae27884eb0f3141263b287a48d831d7c3c846bf8d8216cc35f50478f3241163ed8849112d410e288872b0b890d2632e855a868f0d242ac8346a08304fc0a7818aa07f177c31d468b8cf21a2c2e2503d8cf61a342e2503b82a6061281cc5810a2a157c2ca5037830a053c09650358ac210ba819c0970136156a818c5bf0b5640be02481c2a05b047c15c502b834206d2814c043019d) (ReplayFast.packedGroup 6 0x1e92003c007107549663ed889724af1a8c3ce52558e521e8a929c62b043149462f083d4a49f210430e91e6a107071c841524d81320352922d2450e65492e33186cea49301342f781c2a48f43cc2cc524589da0fc2921c7590f41490620b845ea46b14943a4915b22be18bc8c651ad8a161d3a8c6c04b07a945be21d855aa2bb1a8422f513f8eaa460a88fc5e107a1446e390874ca22b15cc2cf50c7807a010426a50a5828e422602d8510a0ef0f2c8ad50378dd6049c26c4f41809213626a4c14100492e2e2c1915c93a3160c91a43c7895e0f1a447c5d32111220e2b591ac90fb158c88f45818b0245ba3eac5810fa921ee04d8b8a90ef163c81b48758abe446a437c35f222921ae16f8f40853f0a7c4e841b58bb606d242fc571227d216e2c0918c811b163c0464851835a4292427c5d3218d21260d690769007078c6a441718b0e05c22ccc5810b3108760d2821c877b0ec41de43bf87620efa1e0c3b1078111862c18460897f12b425f44bb895a12ea260c4ad0981165e2c085968f3316143cc416d8b0e05b20b9c58702e51e6e2c2879a8f2f16143cb479f8b0a1e7a233c58308cd11962c1846488bf160c22f44638b06118a3f9c8030fe51f4642487d08f6b21bc3da483990fa20e2403c87d100d1fd643e87f48fbf21f43ef484d90fa217a40cc86b103113ce43b84f2907b21dc43a4837910620da40bc883102d14f6447853c8fef1fdc42d480d8fee20323dbc83d0f6d169e43d884d0b4d20ee42885a69073213c2d3453d907214f241bc83b0a7913ce41b84f2a47f17d40e2c1a30389164e2c0859282df161c0b7523d8dc6048417582b88787148c2bc83c28f3b16143ce51078b1a441a87cc58d21f1425601b9094a15306ac85450c9835a4322866c31b2199422e0d5908aa1c706b48714a078bda281a91dc60520b941262c69048838706a40e141c1835207021e8c3b307a10f5e1d983d68dd312cc3744125896a04920dec1a9037906fe0d481be837706a40dd41d5835607520ebc1ab03ad167e2c4859e83a706ac0e941d1835607420e7c1ab039d136e25784da89ab12bc26a44d9895e1362211c3b708450f4e1d983d287ab0ecc1ea43eb876a0faa111c1ad044511de2c584768f5316343d447a18b1a1e823d2c58d0f490ae60d782b8a05b06bc81641898b1e06220c1c58f030540ee2c7903a830b163c0c241878b1e061a3d1c58d0f451e9e2c687a6a39b0e2c8e652398eb243ba8dbc387236d45963919164a083163c820418b8b1e062a91bc3e10a2148d60b6853908c148ce3318f18a4630054099522f8a5648b63198746a457467c39b52298076020a913c117011548962da863ca20f1c9c88350ad8eb242b27a0c2d905c23d020a8c58f02a1488e1c581450609449637b9124a13719ac404d09b101148860a6921f8dee485290ec8891037212440d5125895a15c41b29124a43720cc44452198bc618fa892c7750256449290bc0e501ce009290ac57106ca46b22cac5810b290c0e38a87550ae20d9437883030ee9484e4398732a42312540ca51138352444a907c75d0eb61712408c8771021483633f920c8fa7200c3e9520d8ce61712905c58921f1452e8798738a25f16148975047a296138426f9046a2bb1b3c22f866122b942b62c78391215948260638024897b12b425e44d3815a058a1e3c4d307860f1c34b52078b12167c902c49f0329480e327919ca39315bc8e444d78a4a135a900d1b114d544262b59108a3ff1d3c2fe8510a3f747ec3a351fd8e3a1d2a8fdc6d106521e2a3d6c12b02c1001e003883d0f5946fe18791bea0cf06b483351f98bba17128fbc7050b8947d60938160a3e70c4c39c4833909220ca3e3c8030f8d47c62ad851108d6027c03080f0903f223c40f51ef8556290a4e8c2ad055627428f6c06b14b51fae0d687eaa3d71d1c8b29102a3d314ec298816089af12bc26b51e7895a146409586f50ad612fa1e1c4af0785439625790e4a197163c1c590ca908f1604423486990d621a287bc4fd21ed47962be86850f11478e38f861f0e8d47862be8788a0d31ca48349162a3bf0e2c8e691dda26e476e087819ea3af475c52c51d99e0e0e5c78244d78e02135a8ebc293148547562be878ea1e3161c87848818e2a1d541bc913086071cdc1818880a0d31d941c6815320d24732823c585208d474e8d48736a263161489851d1870e163486551cf8eaa472a8e6c58f028a054c0c551cb86ca1bc488251c9815a057a8e3c4190ab546c62c691b0a38b1bf42e251c38a3a40e437a90f4908f463442388490ffe470618891bf86ae0e728c5c5810ac61d548c551bd825615ac37a9108a3770dfc2c490ca8607220c43943018602143c18151b98fa221244445047a08e05ba8dbc729233316348cc51b58a8a151c1a551b3895a1bbc25f51b1871a432a8d7c46f01e544de2c79136a35b04ac88451ab86ee0e728d4c61d10e5469e18891a58dea1cda8d1c715222d44162c0851d0ac644128d0c4ad077612ea8cfd12110e1467639187270b8920064018800a3372254412c86b104946663ac87a2a32f15dc8b85195815a367a8c9c0ad1b3946463788736a31f0db41d5518d8a3a15942ca518b8f3245142ca5069a0d20d328c4c58f071e40ea8c3c51f230b183c39c51838b0a0df489751818966156a8bfc5ff0c7d45c61b69170a2fb)) (q (ReplayFast.packedGroup 6 0x1bbc78e53df8c1e3c529eec6870f15474e8e984baa7b716ec34b53d98846156a9a4c56707764d22891c70b1e391fc689184be8ec71d8c3d442e3897e1fc417153d78fc21efa9eac6690eed4f4e343826ca79f4f3c113823d0476370a9e7d3cf1b46090479553d1844e08fc11d8f98a79f08ac1148da8a79b046c0a45231801248c29e5c049279317b40e1440f8a3a103a9e3c48f01094f160259092a78714c42ca53c1a28a1652207c51915710ff620783fca77f17f42fd8510a77b157c25f539f8a2a145c54b53938bbe4e4a8bbd39f277a45dc7de53bd858e0b2c7ab539f9ece4e7c80153bb8bd2097c0e153b98abe4b729dbcd070eda343a9dac3bb09794ece90d90eca7631bc4915c75524561e62994d3290e6d4ebe38a8a7ea75b1b8c81653ab8016088a9d4c2590fd54dae04c936aa74f332c67b82c319bd4e7e1618fd2a70f08842e247f190661fc29aac5270b3d4cbe37a86f1157d47b61f78f0c9a4735cc0808d2287eb159428e932a826f29849c38a1114b215ac09b8193032229944c88a2b029a47b4534849914b6145c52b83f514ce1bd409591e7110620d41a987d302be1d7c05693a6a3db05344c8856b14ae0fd49978a6687eb14a49c483190e42124c37591470e9e297452d860d0c6a0eec28b8a4323da0fd209bca11270e29649cf8a6506da04da416c3190e42451a09bc1370dd64d544168a62826f298c2b5878b0cc21a1452e90391082205c9d4818d132202b421b84330776105c09b8a5aa75315ac9aa8a630f161a1452e9039108218740cb812b097a0eec24e8a5aa74f450452e41378906297a098c137001a04c29d2c31927194e8e1c083a6a7434be4232539fa6aa28449cf92b914d14e7e535939da362295a9cdc5ff03ad4e1e52c938703260a744c853898a5243ee18c90faa6f315dc9bc510d82de443425f53798a524de29c3ca61270e4e245085399a49e40e29cbc0450199214604e8850a72717743c55387a7264e1a9cac36d074d4e4e52b8a5927230c649c7c36d271b0dfc1d3538b825612fa9c3ca11270e29849c4ca632072210430e91e714cd4e1e5309355142229645349111257229aa9c2c46f0951428632a90a0a7074acc23253818132088a9bfc3b70ab54df618b83a6a2ab0df48aa537b8dc21b8c1a553798eb21c7491c87a107460e848fe874f0f1e1bfc37c85f926c54dde2fc9168a6eb143c0c553738f461e9c8fe874f0ec61d842fc85df0b894dc632e80a304454dbe02281c2a6db1c5439b536b8b56088a9b4c6270c6217129b3c5e50e194d962f293638c9e17129b0c76506954d7e890913ea5e703749798462a6bb18e43a7535b81ba040a9acc0dd02d94d5e3318b04a6ab298428a8a628d6f20343f246b58d6e1ad42e253538bce0f529a1c7a10f461a7c1ba934308c94d460a6816ea69f0fac288534d82563a4a9a5c0dd25194d2625d9279086d4d1e2b3882724f212ea40dc81b112d4d168d48732a68720a43ee8170a6831c2c37b812b06ca3a4299fc7c920ca207c99ed2f702d94cee0958d90a673036c0b8533780c20faa99ac5df207e4cce2da8708a66317ac1e8532f8a32487a996d319265741342ca532990f24c9e8ac8594a64b1b84384532399761442990c09501994c7e41e8736a4d71f2c893926aa63b14dc219531b907a20449225319829a058298bc4170a794c5638d86e8a627011c1e95311808e17ac1eb530f87ba4902986c05f03ad4c2e06f8460a61315543c847e98b4e1fa2983c71d0e9d4c163ac93038e3a1e8297fc58f0a1613fc97f5301856e1ba297fc7a902ea156a97ec62f0b891c461ee8710a5f717bc84952f9904a211297bc4ef08c14bd6350846508c613bc979c53902d94bc61ef84a6a5df448440f87550d421e5c2768464a5db193c34b51158a424452975c05904254ba61dc86eb22b54b9e290920aa5cb15d420452e387220612970c6350e914b7e2fc86bca5bb474c25f52db808e0f5296cc6e720594b5e94f8894a5ab117c8cd8796a5a7025406852d18a1e06122aac55508b14b3e0208084a59b1ca41c887a8a597037c08152c988664b1e40c87cea58b18e431783d4a5871d7c3c452c180aa0212955c7550e2a4aaa95fc38f256d4af604292bb802a04b295cc75522494ade3b287a2a56b1e8c3d083750d3e05cc23192b3904a1f62958c75f0ab54abe3aa8796a55b13c439b51ada35a104a955c6a10f2d4aa602180cca54b207c89092a4a54f479c37a91d2a54b117c951c5370f2d4a8629d8798909b191c2e486190cd6213442a529f904a118a94ec75525371c543cb5299868a156a94bc03d0109203e00d812c87eb0fd440784baa52b027483347b18f622222949c7150f314a46354879c88e7195c2398422a51f478c907878ca3171c548c5528d87ba118241cc61710722152945c5e50d294a2620d855aa50f025406a4d49828e3522942c7db02e54a0e38a91c2a5030dd493fc1530315414e82984ba8eff1dfc2ad527d8aca16540a6927b907e41940b65279903220c293bc46523361e6a93ac45f0d9e1ec44365273827e0092938c71524df1d543cc526d82a6060a935d1e90ee92e2e3528b8aa4d317ac1ea526787ba1192388c6a508c91c2e38885ad0e15219681588650561499620b8460a4c714e423052618b9e40aa92fc13f0249497630281d6a4b7195c35e483b8eb2) (q (ReplayFast.packedGroup 6 0x15940af54e58c0a1b0aa71c605211553862c5858f201b027402f80f69f633ec467281ed197d401616882d51ea93ec60f481f719893d667ac82d720093e867d8900d04ea3e827d8c27104fe3ec2a6fc52b01115376016902aa9b71754a6c906ba0d619aa8b5c64f0c0a1b4c8b554d9806240aaa6bd07d07aa010410c54d5880e41f22d2c605076606b4833920f0016028405194ab0ab516862d085a50cd5534e40687b8a9a31aa43cd4c1d8a3a146c60e42ff8a1e1e843d1860505fe075aa67c5b50df640fa0c0c18102ee0eb2a66c03b020a518aa65d4cb05aa0afc79d54cb9e8e0b247da54c98c9e1a4aa63c10d095553167288ec505aa3be2a61c5250af61c048ad53498a2e4d22a60c5dd0bca1d1aa5fc51b289952f628d8598a54b146c1ee86a90b324a9441f54bb95020f0c54154b980be491aa5bc4dd09de16548a7816ea96b1a84a58879709be13b42ca94b3a5f2117aa58c895112e20948ac845f09ba1652a57c62f0e99103602085e1081a0f52a53c6550bd2094c34b4f179e2e1b34788549384a2011406a536791f2183c477519f84a651f27b9c5310ac215945a189198e2a467a3f9d1990e4648e41b687f30f16529c7b985af0eb21e3c2bd870c8fe71fcc2be857b294e3dcc00885bd003e16bc1b68395231e246406a81372926088c0df93ce92331fcc2bd94a71ee615dc2ae836d23321c4c91c91b70d0e0e9c1869215123224ba3f9d4a71ee616f41b692390fe64d9aa56c869108952ae2bd857d212552a61f6863aa94f06b41b681af068d52862f385eb0f1535060f681e503f235027b9cf732941528ea518f57294b08f46f654a3847609046d954a186da0e9c90a9239236e0c927a8c00d019d3cbe7978f97044e3d42797c22904763cba6d6cdad1ea208f46f34dad848208ec6d64f738af63dcaa4fc3ed0779527669d8ecf03ba3afaa4dc03d01113caea4d8f2b1b8608cc6d44f2b84723caaa4dcde91ea608c47cc5499a93208d41238f30a93337241178daea8f3002ca3c53298a3a4ca2a4bc01f00220352a4ad1b50f1d452e4bb860f12a124d62f481be92332464498914b1269524e1b69491a42a0e9a3f9c7f32331523e2f681bc85cb1bd4172548d9b2e08bc6c949d7816202ac4eb4f2b84963caaa40c0450375480e90a83249ee70db48cc84fb0eb21e9491c93670f1e03d49014db59e3e3dcc9dd8db48fe713ec3ac857b01ea1fcaa3ac227045a08ac79b8fb52776373a07ac57b0e0a03d48ad4f618f9605723f9d481003e51d2172d1e7025620d43f982e49e673ccc1168f60a91736c41228f60a9130b2c75754879b6609147b15485857a3b12a41cfa3044e08b41158f5b20164eec6f754818af61d648ce870529021e228a5c51d0c22452c2ca547f9e7e08fc7e74f279e4e08b41138f3aa8f3006c09a4f279f1208fc793547589f651e4a3f919d003251d27dbd033284a033273bce771f6e3cf416c8e549f6f0b5c16a8e7c9cef3edc73b82e11e6d520627d943522b6179ca3f51bd8a3246f2a3fc02100464672a3ec5e9037951ee0218134a8f3003c008919ca8ef15bc0588164a61b18149864167a7ae40aa0aec15d0a66059a9d7c795275e29eaa3ac12d004a0ecc26a54738a3a1652a38c57b0cfe1c143c4546f88c651b62978594a8d71e943d3872722d151a62b08594a8cf011ca31546581fe386aa31c095019d518604c80cea8bf128ca2ec46f0db1516e0d581a90429516602484daa8af012402684d4a8ab16dc2de86bca8a716c400785c3025a1c248af54518b561af2923c1d70e4e18143d451858a3a491c8c2544f86ce058aa26c5630b29512e0d781ad068d512629b845ea88f44843cb481b882e1a84219881b0f2d50e62908573286e1b8c8169438a88b1b8ca21c5e50e1151062908573286b456ca1a915ea87f0e942cf543da07a1e3aa1dc153032d50e638485eb09a950de8af915b023e50d6025812ca86715142a3834ca33f1cdc8cf8796a863483c992542f8012033aa16d0e103ad439629190e4a85702b46f754298ca6108aa13c5b30c755096021804709a9508e307901ea42f503c90b52d9869a4b641a354218bba085290bd21720b3503c0c4818702864162a0fc07d00ee00929ddc0452775507604a80f0a21f1d94887541b8fee1f92a0cc18d2829505e0a98186a82b0e041d554138dea3c7290ad21527d550462dd870ca7731c549dc540f829e04fc0c2540d8d6e0ef292fc14f24bd502e1c08186a80f04fc8a95215a80e4854a04c31714ed501e2b29215280e103c18b8595108218748f38a74a80f0c7418b8a7aa80b15f4a01c6910f1d500630c806f27ff1edc42c53fd88de129a9fdc03b019d4fc620b8462a7c704ac7285215863a0c5c18693e3074a0e8c0c893eb145a29ec9fd93f1029a29d49978a7d0a3248529fdca7b275e29d4953c519254d4fe6343878ea7ef04ac74853f5815a2aaa9f9c6a10f394fc62bb9366a7db055415c5367a3321d64391878d26ce1e3a939c14324e5457620b83dd22b94f8e18b831d14f60c5c53a93eb025615ac28c93ed062e0c349f193af25b94f8e9f5812b27da04c418e876507061e8c27d920b27c54fbe28c851f15294fb63759197265d4fae18b8a12a7d306dc0124c2b8d4a30aa9f3d2d10b3e45b627d84fd22d94b462a3854507124b449f2c3890f454f8e3858e4ea7c3) (ReplayFast.packedGroup 6 0x587683e9570ac371b7c38485a90e5958660e781d100c64382b0bc521219e49a4a7d490386fa240a1f1c3e321694f6e2d693daac2b08ec7b1561380ee071c108560f835206b4131443784324da4b0741cd835e0ad40e64431886214bc21b5611858a3ee2b07c219042217fc81f55b3870656cc2cf560bac16179c2ad87690d2549462029250ac1b047c1a551b38a3246cab05c5e70ca61a4ab04c5e90381581e32a8692ac0b177431d96038b661a4aa32d4651a7d58063b6901cabff13ec27e8304abfb0f8c03d8412abf7122421155f98b5616ec38455f781ba1182afad5dd288557ce02a8082aae71d54ab955f195820eec54f5255870e49527f4c5ab0b761c1a7f1cfe30d963fa2af7c2132b5a0862af6c5eb008e424aaf5cf1b0d963c52af4c29d133d579e39487a6abcb3fbc3658fe6aae755cc93855e389ee156aaf0c6e32b61577e2f285e709b557762d685bb0d25576ea8988029833146428f8c18abb3105c35494b10f39575e2f481c2abab026406855d3843e0d32ae8c66906c61dcaae7c5ed03814ec638a93b0ab9b179438355cb9f3e08ec79a55c987463c12ae3c7590f1d0f7e2c583df216957167f883a51e39570e1c19048a1eb1bc487a52eba5d60862ae0c2db1d8943d638a90f4ab7f089c76255bd8cee171283ac4fb20e94bae9758084ab7708a477255b98cd202bc21955b787060e9a978d2f1082556d606e9342ab6713ec95b50538776414c2ca55b18bda1c223b1c5e529921d8c34955af8b1a1d945c6834cab5b01640eb55ab83663b12a08c5ab28210f1e29183c6ab531bac3c855a78a7605c2ad2c359073a43c43fd853b224e568e1ac86f10ee9568635293f0ab3f002400580ecab3b0a7c1528a42ab374acc2305599855a0a9c521559786f643c429d9130ab2b1ddc98ec5312639564e39583e520bd564637886630ee5563e832912102e214ec9494c018de21bd4600558d876a12c4288558b817e031401255898416101402755879c060b2c6ec51a59e963f9ca918de29e673f847f6842b1bc53206799823f044e3eb263fc71523a523d67f88e8909723f82479c519234923a66408c7f0a2101d647988f5004901ce47588e900490006039800100e91cd639a84df0e75240e38a86a10f3a466c9f849019202240c01249119222244c01251d38a3e159c1dd86f523a55616394872305714ed62b393b4ab070ee4ab854db8496536a9dcc51d2771134e2b784d290fb1bdc43e5561863a5582802c2d9200956062078abca633159498c486f829a21ba9b9c5eb26e50bfe03182fea9270264a49557f8a5247f2971c14525c506d60d081b4909f00cc427557d8dca16ec2da86bd0dce1ea2a7dc52129f54f9e0c893e6a6f34de4885557b8d4251243cd49838256260a823c75506f6411aabcc7270e4645a48a887a4a16b12bc85a557787ba117a239c55b013e11ca90fd21f0a764492996c1530b1e1d7c2be855a9307157c28a932c924b248c492895f0cce260aabac6f50de225ba3f8c6f70fe1248eaba86630cd2248aabac95b0cca247aab9c891224e1dc2ab8c5210ae6456aab7c0b1114555b644e88f511e223bc0579348aad739dc74382bd1cb955a635d8476aacf15643c7514b8d4a1aa44c24d41a29625d2401cd4110063c8c0f58d4eaacb1e64ab1c4f102dd558631a8216aabf0dc41d7555d8022007c066849701a9556e0d88f2b04925262aacc33f0ab5555e15e9555844e08fc7c755538fa60592aa8c6eb0a2e220aaa7c75f0f1d44362b5910caa9b0ecc1db857d0d0a1162aa5cddd045a3702aa4c52509a9551e17382b8a21b04ac0a6910caa8b39041658e3aaa8724fc1dd8940aa8325844aa83bb12e554fea6486930ca21e82a7dc57309a94dce26883d6a5fb189497e47798a521c749b947738ee614c43bc5291829a411a8a7c14d29f533462cb914f02e1330e3ee8899252132f66618cd1047632f2661c229198554f6a928c4a87b3011c2f383d8aa77002400580f69733036c06f8b98aa7306bc0d6834ea75302649d455378dd21712a9ac65f0b8954ce02c8082aa6315342a5858d0b1e549c1a5552fa836185a681ca43199e076c0f181e51996315c6728d029987089c661552d801e035249ac0451269334e2f18cb5808a06fa639cca3047e32d2633ccd318ce08cc6394cd38462092c669552b98c232f411c8cc6aa530914674552785de0e4aa92c5ff03a131b6a928c6d04763182a92c23d0482330aa91c1ed047a290aa90c0130445547e2ff82ef03a1545e63d822b19ad33962f1820d197f00fc0df4c4f840e545a0f7c1ef197e313c0f98ce4998b1edc3f14c538b661a5a625cc4b18a607ac6624c4b83da312aa8ec60503a952d620b87552969546e2088086aa3317fc0ea55178bfe545602c81d4989707e462555138c0a0742a88c05f039d07c6323866a83df07c40fd81ef198907c662981f11895543e02c81d2aa1b01640e7550b80b254262ff81d2a76f4edc67b55078a9614fc9fc550581f6540e028806c97672ecc1be8b62aa030fb425054ffa9621e6a5f5c51b17d54f5e9eb80b2a9fb1f0405954fb8eaa411aa7cc05918e318140e94c6598ca09dc63854f780a60712a7ac44f27f953ce2c5858d0d7d53c636594ef8be61862a76c0f9019d53ae2c5858d0da21afaa74c67d0b89539e2c5858d29cb196ca72415f829a)))) (q (q (ReplayFast.packedGroup 6 0x1bf498056b38dd61bd41e18ab8ad630a9c531558fad325acc1bb958f06225ac2ac7c7f90ffe5ad4ac7915901c6216c23c8a1aad631274b5856b58a3a1fe43ff912122b21654298856125262aaab59c377062212748d896b10ffe456442d8a12ad630e7414d96ad86ae2882b55c2791da9563e832958f02e20534513569ba942424ab4cca97142e29bc42391b106f62a7ab43c35b2cbd0fc605483f1151d2f5635f8f1a87e31cbc1f886ef096e448a5c5c15b1b3d0fc65ea80a9150e125405496871502147c5ea8579151228542b1814d289a20fc4208843108a207c3e5881110d25a6cb4c8a8b0c1e11fc54283dd07e20ee45c55699892e2f52b48c37d02e15a1e5ea80a921ca126c0938a89142a1474a2688410f965ac25eac0a915062f54b4880a9150e02a453686ef01525a64b4383bb09362a02b4cc82b224246c4b298a90ad2344545eac0a90e5e5aacb4c8bd52d5a5a445f656ad81521474a268841224e2a0c1b295909823179c2f2915a97ab5a64b5580a9180a472c3aa8c1123622f52b4cd6ad01522a24b4c96aaad630d9498c569981522a0cb4c96afa3961d5454856ad815229b2b55c0a914295a463318f192bea5a42b54c8290fba05b2b53c81f2b415a968d88bd2a58f5a8cb2f92c726395a8e2b883670cd2597cb50d1b90eed5a6e05380c92d355a7e8d88a6cad331474a26883f2242207cb4c87290f4e1a7c3598a852d3b038c9f8569b82c60d9c52c569986ea0e349388a90ad2f16cc34a5695907a1ccab49c661048a552ab38c3632b4959b602a8024a3eb1bbc40949fb8ade47d24f6c9fb13da0eec4f95667a7864a4ab30c2990536280ab2fc56f0162058ab27c3931e0d0386070839cab3b02c452b55998796136a57bd66d1081273e5a582ad15ed0a7e14f959d2b32273ab24c21f069d57ee0798e1aab4b19943b9559780be03b2acac3bb2c924c3aa59d425019d10b6216965f0ee1504e1e490c7284a515c027533f8cc615c405681630f9e1f4c40c888b2b294c7e1118350a5930a6414d89a0885f105c963842ea55b1474a2651b38ad246ca054c0a9255a2f9456a8ac706f6211c51252ada22a2f9455f8c3b144946ae104908ca21342ac2ad50d3879655c2054cbe5015246c45f38377108e2c625b3cb6707393106299859498370f74a5940a998362f940548495055e2692054cbe501522aa260dcbe50152306c2498acc983746c45ef4be586ee25e24bdc4952bf525e61ac86f106220e743fe883d12da569429990f092db138495640e181c243c2236c46d0a2125ae26a90d322bd1d5e1bb81708e7715b43bb853708591bce69f86ed83d63b12353c0dd082e4cfc0b140a981520ddc1ac86f10622593c1ce80e18ffa1384b3840a98152038409ec377108d038605485610a3a1654421883d0622212c40080e11df22c645b0871506f61cdc1ce8f07058e0b9c77740e1a3622c62054c0a9222a038209dc357029a148418891c121e21fec3fe84f10f9620f439b966102c104a6307851f107a1cec276918681c30c445a9897912f60d5c5f391b11882001c2709666815302a428e85610b2a212c40080e106220d648d540e1a82602a42b0851d0b2a212c4008b4d06ee4702054c72f0e165a44a0980e1183625b44b58b4d0a3e2f9435380078ade05341ab83110e2a0dec98f9667238244c437686f3027604f43fc87fb0ffa1d5c89087cb107a1e740b081630e7217cc09480a9000d30ee28c86f5221130a605692c909a50386b49941318622d342b78be501c21a9e8d88c3a81c30d5c0a6831112d625b438a837b263e565c1ce91310dda1bcc09d813d0ff21fec3ab91210902563c3e5879d1852058435380e10252001aa09c72f0e16504a884c14d02560d5c88456938e5e1c2cb48c6f11e395a3e3599680ad1b0c4cb3b5649ac925a1ab45c3bb2d0d204e2b383bb0c1e204ab44c3592b215a1e28c856709755a163959236ad070944aea56818e520e343d3567f8bce0f42409c51f102559f620b83dd2cf7038c230531f86f61c54acb839d09c24c7c3fe56799f823a5c1648f5aa48b1bc437a8c3090e7200c52148318cce3672409c4bb106218744098873248959de3088734aceb0d34b39c65d084559c641e92acaae71bbcab94435acbe10d29a5c4172695433e29090ceacdf13b4920566da24e1dca8c8c715232159ae29094252c2d59a60578dfeac97483cb2556678e2a565a974c7bd0f651cee41e88110e764ba41f856658cce10cab31c6630ee1598609386eb219d597e1dc86eb2ae159761dc842cacb7089c7ab56598bba18eab2bc6872b512efe149829b177d59563778774aca70df4938565186f61c54438906522421e7494982812b4d593e2b695a4ac9b1d649fc55a181c65682b25c78f0f1a1bf481e5649904a20c2b23c5b10b861c22b22c0452b9d4cce2d49332ac870c445444fd79fae0b6c7a456418b5e1704384563f8de21bd461b563d83ae0f943028476ac77181410b56038b52580a751cea90d9a3a8ab1cc5af0b6e18eab1bd3bf0c7555a610890a904313f6e2db83b50b7a0edcab44f599eb23f6a96ec51925b958d604a963380aa03b2b18ca4b00d62672b17d215075d58b6890879ca5f7013497d562b8da61e82b14d4a107a1589e02481c0ac4b104432156238092575ab10c09501d9587e3958725207901ee975807b0431) (q (ReplayFast.packedGroup 6 0x62aa09c52328253376b768cdcaea3207c8908462ae9f1acc982574da242207c354966facde1e5aba5c6550ca20d32ba4d0670026074aba3c70f2a921c22ba2c1ed29b15d0e04880b6ae8301640ff80889e8b3d140f28f1eae7f3adc0fb8ebeae7b0c4c5334e579cae0b347a44ddf847e08ec11e8de89b53377c1218da89bbf36bc1208f529aeb35d41408ddeae7707b40f48ef4ae730a0470b4ebd9d8638ec25c8ebca69f43849a757378eb2455a98bc31114f513762b0859688bf219c436881f22b2165c2cc852f09ba117a2c1c5830ac24c5ab9ac57b0eb21e22af8d5f115555cce7578ff105aa3d9ab98c11d02595aa625784b30e1d4bce1bc925689c70e541f8445d89c6117441b446388ca118c27692a28f3f51b441f96a925e505ce0b9817109de13c429c853b08ce466c3cf4c41a4c651bc41f8c40ae5f1d943d0572985de5ca2b96c3ef07795cae12995d6ae5307f40e75727863a0ebab92ce811d0e0b7472b57238af61c048b8511789be445ab90c65521915c7e2b2859489d70dec275571d86ea05c2b8dc62d0c4645a2275d12120ca13aa620c17302e21384620546d903e4194a36546f8fb251bc41284dd08c94bce2cb85990a5e4bcab8cc5630b2d4ace931883f256541de381852520ed539e9018322a8a70db48a153bd8a2a4ef2980c7252601306628e8c18a76b145c9da4f738a3a3dca7dbc4af1f6d4c6e0109452a08f158c82345a5a9ce169289ec51f2635223ea25913c834b069444757178c461d1ab8ac41b0cbd5c36292970cae271b8c3875711907e569e1be95a6ae1b1c0487d570786fa1a8cb8655f78c0a437aad3d0652b4e5c1a959c0dd2e221664299852f09ba05c495995f6ab2f0274acb52f389c24bcaad3c0db2b4d5aa62998596a5e70374b5484628f530374b88859706ea20fc3d49065103e1a7c97944eb82e205cc29d84eaae23165c931883eada3038cb6849d181ba146c2c983dd107e118440f89d0ae1f43141a5570d907e5c2e83291210f361e7429d9562a78717b4387458186f61fe43ff8581224245649e184eaae130c6c3a65707a24241941be84eb22a936a61228da8ae0b1c7c3a75703907e165ab80c0f31c55500e3af9402adff4bf410c56fd8bc640bab7dc5e50e1d56669e4959903855be63af834cadef0edc1d98458adeb1dc41698776839b0adc0e656f38cca5bc63aa8776add30df4b7456ef8dd643b2b76c4b509660ae2b75c79d09da55ea8fec71d23fa1d1c31a831eadbf038cb6f56e98eaa5344942889709c25b9e8ac944ca50b534444b80e325095b963328776adc714948b056e186fa5342931c81f20ca03740b9817109de498ab2ec6612cb9595e28e9656ad070114b4156df86ee05ca9bfc4b126fd5b76188839cadb7158c87656d98d221e42825d04b0eed5b5e3328ffea3df0a948f751c78b16471a99ec81f20ca14ec29b933cadab0f3426a49f781c627da97ac0dd25e95b4e4038854a8db0374979d2f309de1192230c7d920ca209441f946d08c15b463d087a30d3e0dd4a3781710a6614e42ca92f908c55b3e2b08595107e419440f96c8a303171482d9180ad93105c06e933ca8df1f648328825107e51ba8d4c5372aed1cd637a91e723521cd2092c2b502495a9e42087cb26570d840b1415f8aca4cac0af5345a68a12faa3bc3e50a2147ce1b094768c2b18548f955d98ac25762ad4d6a7107d1ce630686ce8a6b1a8459043f187e2125400383f10a6a0534544851d0aca165441f8841108641943e5883d2b522a2cb64860f0e7213c40b7827d02d95b262488a80ab53125c1f847398e721ccc16982d902c1204e007802102590fc600383f12d9215dc24f849b15062a2c5408813152256a4b66c489150956a638a851f0c1e105c1ee86a122ba49d496a88230cc2199c3a9883d14b21ccc1b795a8902715dc24d8a81093e2a2c307875921f2445427d8a8709121e844098a850d3e1bac20b83dd0f12198493a56c98a6a001c5418a890ade14742ca883f22425b24548871506fa1e743518a8b093a2a040038a910e2a4a942458a84ad93001cb4f56ada0660352b4cc6eb26d914d60038a1489e74574350841707ba208c96a853509e5590e8af84db0a4641f2abcd5790f45470e1898a4693f706cc52348cf9d8a076c76a48cba2625a641ce439b823e04f6024813482770e6c77c40078622001cb2191c313f60a6c1bb849f0a3e2b3cb568c3b0e2a44c409d8aba800f0a6cb2191c313f6147c09e8ac31196233c56480072d73125c551562da20e596481f8788a6e7012c9b951c38622590c8e189fb1442289c38a837b230e21c4b5e962cac871cbc1889642accf0a6c1468a64a3870c448e1439b87363c12b2bc8712cce21e2b28c5ef07ad470eb6483f1093e27ec50f875f0a3e0ddc51387152d720e741a991c306aa594450e8a110e6e15ecb2b56cb907e52f2b64c72f2c855b1e8d88322ad8b1354934915ead870f74a5e96c1907e207c92056bf809206eab5ec6a314415aee1428ee483bb34fc76281dd1da95ae628e87f90ffe599e89091592ccd5ace0d781ab06155a663fd87cb23d127ee4fd849b093e0a6c54c5643a362563a09dc5310275563e1918ef893f70fc4b4c958f143e0ddc0a69643238230ec1ab87fb0ffa2ae487887cb107a15ec291896d0dd65acc8af89fb15455ade8d88a76ad6b) (ReplayFast.packedGroup 6 0x20343dc807107de3b7cc22c5e326dd610e0ec81fd04163b1c76f85f507de1b3430c584180560894c1c8eb30cc26044c07804527923b8c2e890b907de3b7c2f181c29c2360e47598661044a00fcc08980f307e07fc76382791c220414990583f844a60f601f81bab077004c066407180e2000402880f926423842c1cc2331dc960de11285ed26de60d6c08980ea9ef1f9ca7b583389723c32c18c04126a560bec178eb3048e3b6ac17c23504623ae2c16c5bb0e1d60aec1580af0162262ac15c99901562862c14c4b91541609e3c195f90d3527c64f880ab015e2cfac12c7311db1608e37889bc93e327c405889ba9b2f608c6cb82271b25608e11e822b1d656086c0b981f9b3e08ac772581dada6186ac0dc5bb0d35606681793c90e1e5d1c2629456b02f0894069581587da0212c09c2253022034cc075811848a08ac770580f9b3a08b46cb580d8156378ac05c14d267141b683684d8b013063c89b580786f65c2ac02c7dd11321f6441280dd0d42118ac01d7c7208a460a8d6c52b23596006295872106364d72bffc5db077e1ade35b81b4affb017c07857f1afe24ed2a2cc04d28b15fee1b893f8aff312bc29283190a220c243a785fd0c6a422abfbd2730a2149de3549276ab73105cadc51eb8e3a47aa915c5190dde1c5491553d58ae20d9c9ea52a38b261aa441f881f22424a8cabb57f58af612bc26b870129861e24025879326a55fce0cc83f0afe320ac40f930eafdf1c7495b57ed83261022bf5c1932229487690e8776886b1f3c3e9881911161ddc3b9853708695fa60c683aeafcf054c2ad529986864a62bf2c7470e964bf418f559b8a76058a3e2c0ad2b361f149ad57e3833e3c12bf0c42509555f7e01d80852fbb004c06757db84fe1e5abecc19124155f5e2b780ad104d5d363aa974cafab15ec2ad5047829a411abe9d1b910bd5f468329350af9f137c2ca57cd8d523c6abe5c57d0d225e02be4c14d06f60d7c0b187c920ca44849a884f124dd5f1e06d96908d4f053405686a6af8b566c3e4544f8156513a99cc37726715f0e1bc95d88fe315a428b87f08cb3196421157c18a561d3abdfc5e10e8d5ef62d485f90e1e1d1aa7fc56129fd5eee1ab8982a61315f43489308a8cf1124a3357b988de1afabdbc5ed2c4d5ed60d781ab06015ece580837d15ae44dc577572d8b9a5cb2bd8c1530eca0e3c1a657af9ade407c1f79018af5b177434957ab8af645c2bd4c2bd1f995e9e0d781ad06a10a7e14f8a592f4e2edc15489ccaf4f0a8415189e4930f55d44c35697813e03c25d4cb9f17521bdc5ce4b9f8de21bd45cf563fa0e202ea621c5a92d2d27e64fc86f5133930066008c130dee2ffa4c3c9690dee261a61ad63f18861bdc61a57a58cae11a421148f38e2a23cabd1c37b029a1d541af913109e243c286ac0ad1af518f631f863d0e424352b00d60120415c9680187311ff53f5eb92886b1fad1fce1c187f2aba7009485595d28f5b15ac3d652a18daa4a82190c3212c315e862ea824b29b1502e0c8940aa5af1aa406f92d70f2d5d563509755255559be40f91212cdd43ce38a90f2af3f0c643908304979319a43318bc8af3b0d84b2f56e58ae20d9cb72579b86fa462abccc37f07515e5e1b3965ea25f1d5489754ff8d52105ca7f579586f2211a8c5c51d23154c9e26f9326af27038c0cd8e1a92f30dec4bc5791a5121712bc7c06503a55e3638e92beaf171c74b9752a1a2061d8498145818ff216043ea912109be4a82bc4c6a32e155e1e3c687490e9617ec90757859ffe3d5c1198f9eaf0715dc34397818ebe0dbc3c7567b8f92207cb3d577f8ae6431cb0b40cb8bba1d22061c0c301960092aefd44b0eca1ca41a6908321551e9e38e87a6a2bf577c26d915f08aa148c96d577d8bfe422aa9ac4b10966153c2a89534ac6358c454a54998c86177c91e86e30c7a4efc291870ca0af089434b4ec385920b34761432185ea0c827ddc0930c96087279ed05703aa018c2884f39a4da0e4a795c6c91e3539f6009800b010d39e61298ce49cab39547958e7905ba0b0c73e4e559caa3cf47aa82cd1e713cf616282df1e79395672a8e59058e397273ccf2b1cf20b2c7484f2b85c20b6c1648fba846f3caca4c824d046e368abbdc6c903e133160178cc500dd5b261c487f2a2bb0154a0e414f829e060a0acc663082e15c435087550b0a0f748ae92d51042139440b9127106e10cc0ac8776ab37207c832814d2d9110be2b790cf2ae2049c1dc842f02b952de071837702e252dcacd5779aef20b541648fb8aef33a2415e8e7eaeef39441648eeeaeeb5dd4bbb8e5f058a3cfabbbc2db058639fabbacf571d260b247de57739ac60fbc7fb577187c2104abb7c5df0e7a1c22bb6c015003603c2bb5c6cb0d9a408aaa9d55310694fde37b93f6a4f7053493d8596998b33140da57698ade15c461157678f9621042cb553daa7a5862bb2c85d0382178c209573f8a3a49f2668c14d19a143fe87f90ceae775cecb9f5763871e054c95b90490a1e4a540c55761ac1209a40dd50f38a3a183c2c990f30e655d7e7bd81e503c6076c8038d671eb65d7601f975b8bc60702bacc4b5095e04d23bfc7870efd5d5e13a8faaaeab466c23251c58af651c48e28788aea7014401480fb00dd377e8f3812b106a1f4c0ae4da99bbe36a29bac47326e9050e92394b90286))) (q (ReplayFast.packedGroup 6 0x16f43b29303092e1af2c2dc8c70b7a16dcc2d978d0d8644dcbe6893ab0b716f42db849730b61c7435e9162b0b7125c46383b709624cb4c2d810f239a24e2c2dd8bf0b22626c2cb883f11b222f4c2d92eeb17f24ecc5ec10f239962ee1af96f0b1571af4c55540b82a6502ac5cc2b906a162de00f8019316b03c48e658b38dde259ac58c0e31c6d2436008801f084a033c45488f7118e00640cb80ef30b2243226ac57b07660044011812d09a921ce9e78872b15f1a1c36c58ad92e61bbc4c454ffa29638624afc97d12be53fc4c458ab8d4a3862c54c97f314f123455558a5831e125488a95409c2f3c4470b86a101ba22b2ab5d56b2415628e06e8e38b0933e7c1168ffea617105c1ee930aaad713eca2a9242aab753ec9e59570a6bb16440cc52138eea449c90950538a560c749ae4ee78a2a414a73bc389309111861ee84609caf55ac73b82c10596395a11bd55b046d244616a8ee692170ecc0088023003e006448594c31221628679b82271f05626ec5088f70ae215acc4d58a18ac66282c2cc0dd30b15536aae954cb14315942af9898b13f15dcc4ec529240d47b68f68f14b1370ecc4be94c312cd62661d980110046007c00c8075298623f2c4bc391247162562bb937eb1171c84c45537f8ebe4dfaac6c5250e425632c49c199015162468d892bf308d4dfe2c7815326fd623e1b6875f076600442e080230b5e1e3409694fb0e1962360c8859eaad739dcab582bf05923d22c45c5890a525632baec20d2eb9621e3909886b1130ecc0088023025a53eac43c58f028a56328a7c37d229d62162a8854b0a2137066d38dc104663772ab3c5472acd52563af949497f71a945fd58838af6456ac40c36d06d61a62adec11501a527d605880ab13e9172e34195bc806f172c1f78036b0ff14a43a3587d8bda5c4ac3dc3a7075e042cb19c17b2c6561e610495ceb0ef03f46895875ab9e1d1aa17c095285e5072c39cda7044e3702c38d1592e3117de2fb83b3298561bea2684df24dd4a3e31a86d88bef149494743038a3e0c0a0d1c1a30bee214aa65d4cb1d0955f6abe82b8a73708449cd8218b0db075c831586b86da5062c34c59307ba4e82bfac6a12cdd50ae44a8825261d4bce3af97f4a30f1c043c64871a30e21c489092f2a403295ca159200ac5b1d64b1650a5a14a431c04157c582623a22a24c3dd0d42512494d48cb8e2a0c44465542b94d25f14c35986913222844c368a5930220dfca298a2b14ba034c1be942ab0db0a644c8586b893e61a6c34966714b161a653298690912604424a8a5f14562974481c0e3120561a638a8a1113222994351829b14b26044515837d029a1e74c31d0452f8d5f1653497c514ce442cc3183952e1a04dac31ca672216475c0ca986730c62992be2ca690aee03e453397ed14b25f14b3358678a526196390863506361d3ac31d1cd0d461b143ca986305362962807d7b9201d618e0c897b91e35232e1ab88cab0c30c9ca718308b0bf1c9415b8304b0a3614426e504d815a1374826815ca273601c89c585d85025c2ab75c6a12dd543c60a6835721e141a61b99068b0b703648e6523386f648cab28c6630eaa5bc4955c6a1253f59bc43f52338d42601406e8172a32b010cb284b0b9616296a40dd2ab082e1a8440d889501fa4a7a585d195091a2c14293920b1616123424c869924662c228cac48d14ba126c06991951321408e3319022a2fb45f4905538387ba1a8406e938326b15f1624f8990a3935f148e455e78722579ac2cc0ad1ae5615ea2b93c8b0ab06ac0d48212a69f05ec0795091a1224d3a875c00f1026585a0b7c14d263243ac0b758538e421442c28d04d09a50d261a48350b09f081ca85584d8d52119ac20c5693081612e38f861f0e9d35166a681db1a8961260c683aca57b00f495e579986da5e62581cb0307762c12b96c02f2e59611e00c802302925632c22c5250e9d610e0f68f70b083145c25f53778e3a1e9c9bb87a2b0730bbca895837807a04ca947d4c30e0215eca50928e830f06240c3850f0ab24f92c12c5b50c81604ea3e948f0f1560460c89136b01f523ca2c81ba8d4f15bc3535205a40a4452771c6fb22a13b7e90a83a322293b762ee86d10d293b6602883ef00de4ffc30d4ec7865a0cbc8614eb388924942220c04708811f9e1129844838b203c0664071823e04b2015c22d30263b64c128edd0ba601c4c1c8eb30cc20894c1b81c50412082c69998111dbe00acc078ec73085071677185d307da06ec0de800d009200fc2d685e31c7e34cc76f8037100a1f9c0e25813b0723acc3308225302660dc77181bb00920b6471f4ec790aa38fc0228ec6b02760e475998251dba174c03883ed03b219841129811301e01149e48ee326de178c76f86cd0e62186c42a8807006e38fcc208d330102604c85cc3c3026100de01b90b8b04b60e47598ed7844a4922763c807308107161668ed705720ba476380530bea079c0e24e118af25162038d8391d6619841129811301e01140dd822530723acc3309811301e01149e48ee30ba2384469981d900e240bc2f185ef1dbe3b741f786cd3082202c42c9843304a186ac20c02f07de0efcb9684b7084a594609a801b21b901c611298391d661984c08980f008a38446998e3f00563b7483e965108a65662015c02b03b20894c1c8eb30cc26044c0780453082) (q (ReplayFast.packedGroup 6 0x5a400f80193162043c077492f8aca038c1bb8cd0912724bc44988d0916b037c7154893916a007c00c88bd226e224c8e649578a1e4afa449c18f01e1208e4118893289124be45a8957125d2626b208985825a136a4afc4b91b21256e1d98011004604b4b2084d892af007c00c989b031a62d445e492f916a247c471892f129e04bc4638957107e4ab442d88fc92af44844ab8901122624e24abc591033e626a4a7c57b26fd24ee1bc918a925f247c097872f118e00442de85c10046007c2db85af003224bc38388e3129e255c47e893b00e9255e38a885b107e44843cec6a906f21e724a7c8c7025e247c49788e30b821cbc2d787070b7a16dc4a0894912771bbc36186a9204d24be097851d076e12c4996893b127e23b4497894092770edc258932d123e04bc49d894f11e24e644ab494f825e1c54be188c692770edc258932d0a3a25cc4b088ff125f493ca34491fa36222f2489c6a92539242e2de85b70d7a570a253c0ad1c0104be09788b511ba242c2948589094e244c48f894d0e3a624248fc8dd2222238c489c90b1226166c00f891f003204bc0778795118e1aa4463892f1263038c70c492f8b7a16dc361491f9216247c3ca88c70b7a16dc0c9849f0d725f32489c913123f129c46049139162242c46e89132fda226a489c0111216237400c812f003e5fb407788c701ba244c06790d51189244e463814d12162374249848d11b2230c9c18139311622f2253c4a7121f22f48d888e2894f2374485812f094e244c46c849f072a243c47049139216237445e88c70eaa0decc4581392509243e0ca910a894f231c1bd890b11ba22f4c458139094e5b7a484c589076e12c42bb92b0894f1f643ee882511325baa0b5c6bd2e5d04be097816b1212129c1ca98bf125d242646e8529310e22f2253c16b11ba242c2538529310e249a253c01f003203c4a05416b825e23740b584a71286054c0c6914d125d129e24a84a71212632c0c7910b0b5e16f424a849f0d26231c1d985b727ce1ae44c28989093662943528663202924264b093e7127d129e2949887092a231c495818f221614a424f9887093624c449c88eb02b224a20b5c12f11ba231c0b584a7121e242429498872216127c498893911d615b41af96509213243c0978908921f063c485c12f11a1129e253818f11a1129e2538909a26e24ba253c529092a621c495416b825e23740b584a712fe25842aec575031e10220b5c16b094f5e3446e416b884a04bc46e88c70b7a16dc2d7897f093e063c4c286b92216262434986a5204504be46e816b094e04bc2ae8901b17a44da2aed78d127504be46e812f02d6129c2ae88c70ac21aa447397c32bb20dd448080d9120f5d44b814901a39a505c0c6892691cf158426f84ed2d8216522aec55d2f1a25822aec8c70aba256c24e894f1202239c49f4901a97a20fc40f91210d520de48d494d08abb231c473893f0d421e541bc855d0b2e24ac41f91cd01b25d422aec5910aba14c42b1937f12bd239e0c691371255129e09788dd094e239c48088c7319251544b096811255240646e812f094e240448394552d0229e2483c8c711ce2404c6489849203231c2b088e72b52165a473c0230022006400f89010b7a16dc48788c71212239c48286bd2d022454a5a86a1121640e441f881f30b5239e48788c706320dfc8888915296a4e5448944a782d604bc46e88c7094e239c483978b0d522452483c8c711ba04bc0b584a72f16127448f851b120e51a441f881f2cf9241ec64896091cf241c4e8851b2d86632447349d1893a5e2c48fd8c912a9241e24e8906894f1274463869f094e241e48496c3120d129e24e84a7129e146c46385bd0b6e239c3ca86c291cf258438e87652da1129e46385bd0b6e129c88886c2894f1a7cb618561082e127425398c51279129eb6188ee82d704bc46e88c711364b2c25388e701be05ac34f88c7123e1c7495b83751882242448993f125f25c6248fc69f118e1e7c4848913122a1d5448f416b82d6244cbc598c9131105aea58816b2f1624520b5c5632f162584aa192b3127620b44aa851b13a205acb675543929a0ddc95954b1b1921d54484935b8d52247e2b08417296259bc3cb883f2f9d239e253889b0b22231c1d983b5094614ac319841300d2037c3b588e71212242c2b0851511ca1654056884b0f8e040a473c3b329861dac9ad903911ce20fc42588f128da1f1c34f8103015662bc48f535bb1321f144ab48e78f8a40e441f884b28da1f1c34f935b015e62bc47344a78b22129a965c8dd025e4b2cba698b70702054c2e08023003e00643af836d069662d415c52cb91ba04bcba688c7113616441d983b5319a24fc4a48561298625044768515015a1654420884b102e1f1cbeb9543127a14ac2538633082601a496558cd8532226ac5bd8b71271632ebc6894cae9b231cbc698b7125624ec2b185972e9a20fac64c0e30d520df4a378172b18b0534a5b58bf833e44daa5ac5612969616e92084ed2f8504be46e812f30b6226a097c8dd076e12c4c6188b111921454097932d243e2382c4dd137117904be46398c311920044011812f1162616c2c8801f003203bc45a819701ba04ac702585b918e1644c5f989b30b6165c41f98c511c5631e0719690b18b1aa41be970ab0b7616c45a58c387660044011812d318315e4aa458bf8b6e) (ReplayFast.packedGroup 6 0x15bc61485390a6e5a842694c298ade02b42198c29103214ec4438776983302b42b687cb224e134c0ae853b024e43fa4e8c14d289d25fe01d932092cf1d9c98049518076026408980cc9263082cae74927a91e41b2404c5cd0856213c36688090ce124862ed940d0369247e2ea902a92230ccc32b490f847e09146c9490d85920b347b3490b8af25b52484cf47048a369a478c8f1121207dc0fa8d4e921323c46a681f91ee123c60f081e303ca357a477c8ef03b607847a248ef91de07a4c2148ef9e3e07dc79148c98b1e156c2818184918f195406b48c58b5660b2461d4891cbd22b60d6800b003e027482c48ab9b0a363c1608d8291531754a6e48a38a06156a450cf170d921b2c7874893859224423d4ced504f63c6a3abc5ad24491cb68c4850f22c5139e1c080e9282d04be1bc912e80e714548924007918e04bc44980071162053403984e710b620fc832872d0b062522396c12f1162231c449807309ce216c41f9065029a1cb42c189268e5b231c0978893116201cc273885b107e41948d8872d2dd22532396c14d0b07038c3ab44e7800e238403988c1025e224c00388b109ce22f48d888e32aea21ba273c12f112622c4003807309ce0eccab886eb10de243a273c1693126250a039c8c71126001c039891f11a22384b7488e2894f1d54b5140efb16625f2039c007025e1cbc2e085af00e61c1cbf585c1000e16bc097872f00e60ecc38394fb024e1bac44988b1118e129c48588b111260534003812f118e03bc24684e7114222ac456851f0c1e208c38a969489cf238c46c88e101ba5d54c0284ef26b103be458889301de231a253c3b329f6049c24980ef829a226c8e488c480e7001c47088c7025e224c0038073094e00640b4801f0932126c07785af0dde139cae1848d2992628c45591751145139e273812f112601cc0b4872f0a4e16242e085b70e5a611a273c12f118e224c03984a7003205a400f8499093603bc2de85b723761ae447186ef1136037471a86a111b1129e1d99571119101ce4588007025e231c46183b32ae201ccaba88c509261cbcb1c88d90c1e4082039c3b32ae24fbcaba88c907660eec9a38f0b015a064c44d40079126231c03984a712121ea42538073000e1d7c449812f118e22a424b88ef06da1fcc273895912fe248434397fb0f1615ec37589670d521274aca895089cf231c0978893000e01cc25388a911de159428e87f3092e05342ca883f01c66324b9f933d12c2139c2c148ef892e250c49f851d082e51a441f881f01c64bdcb9f48a9912605343d484a700e604bc46388a912625f2c52c48a991260534003812f118e1fcca2988a90a3a15942ca883f11de5b3c931837d12c123be3f998c9115922a6008801f000e514c06787f30032224c0b480ef094e231c2de85b712b222a44bf80dd015a1b0c3548d788f53129c0398007112605a409788c7003e006411287a901de23c4aa688ef121a2562477c8ef029a14742b296a70b2924c64a1893f113e1474b6748f1926223b4a2988f092631ea41128011003e1094068889d01ba02bc6bd47a98f52242647687f311ee632447f47a9892e231424e87a8903b361c11d8d7e8f53053446087a90af6306446880b10ade105ca3488410f96205cb2f824308651ea61b680b10ade105c3af878f0cc210cc40e87d32f39129e003849f112605a43b580072f06480424c84930ebe15dc039812f118e007c00c80ef094e23b41b691710f1e622437586612ad9129ebc1955d0ed6480424988ef094e03746bd44a78aee1cbcc47889e80e7001c3b58893118e129c48484930932052c03987a92f06480415288a31142105cb4383dd2cf523be055956e8f53001c24f84a680e7126424988f111de01cc24f889c80e724240a580110046007c00c80dd269620a43ee807302e246c41bd88fe8f3f105ca5b44a7803e224c0b4801901ee0e5409788c72fe60e540b49792800f1d7c449812f118e129c4e889310fe61e7c4ba894511f2001c2b288ab0f521ca453c479f92621fcc4e884a7112604bc46383f11882250c44f879f0d3e5a044934c4192621fcc4e8889302d2129c09785bd07e2006400f80ef118e16dc62080dd3155310644988c7115224bc44e4931894e16f42db86b9112605a4463801f003203dc8a5893093a3129c4e88c41025e15dc397988f11813106449812f118e31041ca88f911fe0fc4919889c988316f42db86b9112605a409788c7003e006462084e301de22ac06e94fe9883224c1ca85bd0b6e1ae42c88169025e231c008801f00320fc40778c41091a033c70b88ad30b262a270bc6a1126131061ca83f10e5e58e470b860f12aa48cc45049d1aad6129e48f88d90b7a16dc35c84a718822744449812f118e408c350897f21aa126c15788aca1ab224c0b4812f0e5e231c1d9801f003258e44aa860f2026435407788ad01ba38c286ac49531125502811d02312fe05a480a872f2c72508c4aa50238e2a0dec9f988970fb6038c0b944a79882274409788c70b7a16dc4a289431c32253435c86a1094d405624d8194894f251439784a7127a58e4a1144a791da004400f848d093624fc06784a7113d38668d8892699a346c453c4c419882274444988c719a246c4493892f11d533464638893129a24bc47f4c419126632446349d18b7a16dc3f986b911b2238c46386a11126))))) (q (q (q (ReplayFast.packedGroup 6 0x62be11f8faeb107555479a504f8256479c82791f2aaa704ac2b5955323cd3cde79b823f1f693b86015988300563b82c41c2271d81243e4878ec1047a36727c5c03f19ca4f243a44f838af64924c2b98829ce715ec26d4e6982562b02733ce671cd23e441668f829ccf399c73982bf1f15399e16c82c11ccd62ae115822d1b195de6a4791130e915b46c2b915aaaab089c1168f62a1a3089c11e8dcc9e53193c36890d099d355546744e5b84e23d6a674cf29045a3d1a663ce53045a396a630ccc719d23182a94d7792da2397a674c23f19b60af46744cc7aa5262ac1228cc6b1570af41258cdab15308fc75558a58036003406653898dd64e22c51c09921b9626e6d9822b1e69626601e812cb1275cc42ad58918c3e43f2c47c2451e8d5cceb998fdd9fba0b5c16c8e5e9fbb3a241708f4a9d073f7474182e11e85622e2f6936eb0ff3e4c113822d04563d2c7f693bb1bc561e61009112a1ef43dcbcf4e539ce208fc72957c98156377aa43d487047e08f46ff57c18ae614842578589218e02142468481080e53ec9ecc80f2e624f62b6cc3830755558e38e97c0a50b34bc0ef8d30a14f0e041d44f5182a60d325e0c4810d7d20de00d8f508fd316d485347d78ebe15f4b6c471991121f440ae471796d20df45e046498bbe104a2c2d1b122220c92272c5790a4a456a214c37b24de1c5c38c84e50eaa16142b8814d10de558cbe487d7224e20dc94286490ba2091421487e8aac70534ab15873853629e2abcc7652af14ca6331921c88bf117c36749198e2a14749948531123161be0c7910ab0b7210426e5859a2424564c3758458ae202b4331921d09a5610e6ec8f3f04623e32c16c2bd05823d9ac01c22326e2055c2ad57ff9b8208e41258f28a6eb14049ba447388e6062abfec31d25fa1d22935c57124d55f5eab8918d219d5f461ab812b276b1eb482793b4a6bb0e3c9ae57cf80aa11bc08697be83e31b1c0f857cd8ba600cc1de484d8d8e2132bdfc09d01e140ae2e781f320555ea6004909298a716a4629579d8df21ba2bc9d6a90e8d54de0d6833b2a6d5dfe2bc91c6a13f1494288405d8a22017484f576f8402538abb4c5e904ba40baac0c5652ece057290ec5390a764874219440fab02103c28a8ac4aeab50d4098574d9eb60af47e057458a4250d2ba0d32100125072b7fc7c909c25f42b75c03910c95b7e71596d584f23de295dc00925755b467a582bf1e7d5b3e0e48308ad8304ac543480f8016203ab0ed5b12c395ad6848830aad4f4384185568b8a4a5a2ab50c3b5000e408c9f986b308ed5a2eb3e87030e8d5a1e1418ed4ab8b5714801567d8bc2177c8ad567b83323c12b39c71d0a5255fc2ef874eacdb0afc749566b8e16400ab28c52112d5590630183eaac73204cbba5635ac6a00540eb5635825a00240eb5633a61a3de2af1c0492eb556e613193cf14d150862f49420ab5f4244184556386f6558c9375327873a44c499387fea69b04c49a655a985a60b4443a559982f6043c0cd5595820202f2945c783251533ee64b8d05097233eaac4c6c90c8e10ac33551f9835a12cc258865523f155d60fe9838aadf084c4778a42aadb1724335556b85de54429b2c4b309624d92aaec1ff2a1d31f61398c7caab312cc257850109ea55362f690770e9e1c32aa5c80b10c621642d08618aa87082cbad413d895e12d409e5533840654caaa0c5cf03be17d430c551f8226099aa82c6d527f94d8e2fc9362a9ff0bbca8654b7896612bc2ef87430e194d8e25984b10bba4d8aa5ac64f0d7952c602880ff00dd500e3c19402a91312bc25a9836a8f700ec25884b5012a59b2a34c4af096a51eaa33c4f52bc551561148de8a8930894116902f1b01508eb49954b04563e3a6d7cdaf047a09141158f309b5f368c6d782271b91368e116823f1b45486e16b97a8a343468490d885ea81b05343aa9802a8071794b5453f98b5216ac35d53f38032007c07653c19f660a1c7c051a18a2e46829cad711207140167eb83291cad11c62c584ff08e2156a7ebcfd7272a401472c82d71d21443628b910ca72b3f5c80282cf05a639729c1c5750aee53221a0c3412ab142ee39290ba8b3316642b1904aa6ff61cc11e822b1e514d8675d83991d6d4d760a9936093ef036c4fb534787a24cc4bdf53458d6a4c12980c19707554bde2b1851d27824a72965c6ef2d150efe1f783be8b030254084846f2ff913a61bd858088bb13a422e527b8aca49ea490c03912414ace0149504a56315b4adc52858ae262ea931c09d2c65493e0b4935c830f0e240c3523380725ffa912c5212efd472611e97449e1715f47854ee78ac23b9a0d2c239034935e62ed8d78a143094c850517d832245f28e1c71d30fd3b763278edca3530424a33519b820a58d28a5c03f2e8144be102951ea24b1b7cbb750ff8aca5da270bc7671c2d02a63b580a89fb73f6c00350d58912001a83bc03f30f124d612f8934a0db028cb3950598af241da811c48b000d3dc623d80069e8b422c2d990c8886f5bfc21b44f38b0a13ca791c519268901ee004807a9e3f083cac44f178af25662785c36d2805185628f86149c6b055cad741a58c96069270bc7252d69363e18891c29b0b15dc9fc4d838ae659aa6bfc049025935e601c83c09abf1e5c8cd92669a9f16a42da871f0c4a3536c22870e98833be40f08ed49853) (q (ReplayFast.packedGroup 6 0x48c0bf83690fea08a408a8eb8972b0fb496d8b9504523d3c1f781131a8d2e5679683ef0226350a3fac6210146048c0bf8369044e08ec08a8eda8bef002400980d489ab014c2fa940086d3290c1b481ed03d6044c6b543699ebe07e40898d4a82ff21cc310817f242a2db4091849722ce5dd4c6582b882ff387c1d741238c42028c4398369279e048c3fa8b6d0bee40b46368b95101e45dc38284c909aa05fc3bd94311aea1b6408d86050ce7507c10a417f86d2028c9e7812310e618843fa8b6d205a31b49d39177099213544078b950af612bc24b878f0ce6122c906842327b2156c004800d00fa08548708149031a05fc1d54d758ef650c436c86030c026212636c8730c420da405193cf18da1fd42fb832498db0ebc70f8a43093a489c27ccc6d1ebe07e46a541239aea028c1b493cf0c4221cc3fa8b6d09f2048c70f91a52e7a290a70fc1170431048e1d197750572048cb7c44f986d2028c9e788730c42125c27c87f516da15ec33983ab2eea127415c833d003600343af96c50916108ca3347f5872a04dc1d792150fe935d60518369279e18841ca84d7026e5c9c3faca430a5b3b140f68f1489f3028c1b493cf0c4221cc1ca878b0db213e43808137075e0eacb939839277113e67038395026e480c1d74369814621cc296908106d2559c76c43698a5a17b40e18011302606a4310867306d20ebc90a81fd0da62db47c185c509f213ec30543698c4214b42f681c3007e604c004887321024f2c0ec80a30d8a03e43b583470746085c92e810f072a36ec15887ed0fea3c841b48e2b04e6387a1b4c36902b635d2790cead04ea39d26bacd750576376270fcf9b0502387a296d2490f16588c2964ed98ebe0d3a72ac02f1db114b6c09849d0f1618847399215075e1d240c9818d0a5a395479080092bad3c86051887303ae181c245875f22e214fc2a0854721220d3c09081489cab1e2cc098621042e01f4aeb4ddb845609047cb4dc98a8e0d3a6ddcdc91f3e09046e645f7972a17da6dbd5251b5b36b47bd82711ed536b613782771f4536866d08c6d189e07a40ed8f749b433d2c0fa81e11a96313c7924d1d98da3d2c0fa8d4a98db07ac0f48d60978b572c114965a8c43028c36b8bc5022a044c1d78c6d0c4262dc681d78527a208a41218f308c432f1408a83af0dae122c003849727264854310857b0f1e3e649074c6d8416334a5e2c6d70f16122c003849d014621cc6e18bc5075e1d0c636820b064931b63c583af272631b490a8f4d148617fc4674c6d8f161d0c9c9857b0f1e0c945ca8dba978b1b5c0518dc3072a381c09b40a39caa028c0c98d1c92a3254412082431bb925466ed82451fa9028e5e2849f01463954745887306da2e843c5853f0a8215ec90a94e71762604c3a187451a0658644a893b8978b0db41d740a39fae064c72a8e8b10e6028c257857b1789028e3398e8b0146088c0058c6d10e6004c33f81c3022e4e6a636c36d27523a2c1ca81370ce6088c005867f236d028e74586730cfe395443983952752088c1b6875f0026002c00d80a10146064c1d1834b218a1e342bd9215026e073c0df8bb118da1b5c6d64c6d98da07946db823d1e4131b611d824103ca36825e2cba10ce61d7c1b693a918da2f1272ac7f330d63952a4ad59d14e13f5e1b680a29f3b0264c624e59863a1d22051c3ab075e3a2c34286730446028c24e8fd7242a15ec72c877b1f394ee648798b4a36f06fca514fd784464ea41d1801300160274044811898db088c00598032bae31b27cec00b0142203ca3396c49e9b48543a186409d170dc4a0c97830fe6347472ac87314fe28b424598c914e534764398a769a07576c36c487390e64e3a5b6c57b0eb61bf43c648739a3a62ec1b683a3062e39543438b6d068e0ba408a81170dae21ca5b6cb6d0af662ec1b683a30ebe39543398687062e12bc68e822302ae02641a5980305d231b46814e59901e006c005857b286a39cc29193529cab2db4703c57b17430db4aa74b95835e58e25b6cd1d31760db41ca8b6d026e04549e94b6da72262ec0c98e071a3a06341b691b70262125c5b68ba10dd63f5c72a83a305d239641b08b9502560b8451b8e6186fa3d3272cca1d0dea288a5d0c6eb02623f5c72a83a305d22e845af86f5169d2e861b08e69172b3a2c13b8e6096db103c8db8b6d061a4e3a5b6cb9516da2e840a6836111060df455e965726d92e8650e928314452db60988a0d146e0d840958e812772396418b81b316d92e567ce8bab172a2bb45d083610162377a7ceca27029a0d844418ac09c0f122c68e98bb03260db41ca938f0632381c9e981371f3a287c0a68ac515720d848de4e0786fe62ec0c68193236e041c7038f9d06fa2b227ced8bb031a064c51c4e07947204c450f8ab9155e04ac0718e069f330074a964dcb9b9637ac1158f9c9b9709041148dca9b7718849074d1d9f321a1c1b6878b2c76525268acd1503ca078c68e4d159a2a07e46dd549586fe5252b1dd38f2f020c642bd8a06a8ab1b54b1d86c29f330db4c098317271d372611582291bd9370e6e18dc9045651526e4cdc31f3209046e44dc3848609141168dc2b1634eecc5895d6b19b3b941398e1ab197006c00680d4b18b00ec06a58bb86fe463abeac4af2fa962de3798a42b16b290c76a88cf03ca444c78a58b3a11a06ecc58c03f0231) (ReplayFast.packedGroup 6 0x391477e84b91e055a86921867b23395a5e1c79048acc34afc1c7850f24fd58c61c7815306a139f601d8e7d019d522e1328f3b04d14f8e132964504d1160e61585830a524f8c8d88357072a5fbc1ba91fd0dd6220a9f1c76526061a7c249848709325e345188a35291628ca2c1c4b702621c741ca92bf03324f8a230c0e308c2160aab3c3b72d4144a6894944caa7f0d5c441548b82565fc2441c14d11055186a60946091071eb4b7f8882a8c315dc37f8788a6bf16d49af5169a2d24c0aa06d21f2cc14e9e8dc8772a6bf16ec35e5343833212dc09893e2a56b1a94abb5267882e038c9a184ef256930de14d8a3a985746c4c394be585362b3255ec515243d298655e8c2b186e37ec5308ac1236229d2530ca370b0a2f9455f8a6103322ae4271956710b5496e3b5921baf064802615cabd186e37ec6158ab91e16216c41f881f2f2a2b0453a91cd2d02036434f86b327e22ab2530c49f2f0626741528a60985730ac53a519981be499a619d1b11865464e07380669bf737ec55d5015a02a4d5289fc1530ebe15dc2c4838f2332455482485010e4e11ec92d4dfb853630da61cc263044210da61bc585150d04be890812e9857602414c899c984f0dac1d34bc9a8c209925e1c66714d1240eb8884dc90371ddc3e2d35f10fd1de638a86630eaa15b440d4585943a486c2c2981114e9161651b87791542486c2c2849f029a126454a87c5090e2ab2414c7dd2735129e0a684a68fbb0024bee4585a4361614c088a790ef21f742c2921b03220e048be882910630dac1d54829933a2a84056869901a620c45e491928fbb486c2c2877927ce122435f87dd3022502c8be8aa1021250641b59881178602c44148dfa8b0b486c3bc8aa10b0a15dc51b8abb274e5a5c24497ed155a240c55e47dd8fba1aa43518c268b0b486c3bc8abf146e2aec2c2899d281a2b048dd8a748b0b28dc55d8aa1157e198c2b7858515821d5489f8891224e0d943bb458583261612414cbc90cce30da3eecc2b187116161c183ad242a16123e2c99d01ba1f14353934b2c620d4c41494910fba5c72418c69901a620c490052598e3a5304a9f521b943a522c1b692590146267490d8a7507024df414a8a4aa4371de45508ab929164964051899d09ba20fc83293a7243628da92ccabb24b229d489b818d2d2f0a744ce52599572522c92c93a6a917522c53a566586d65062a96c3651853198c614548ba91654b455c548b94ea522c55c53d5a24e1f2cbcb853b27a94fbe0589664973b1d2438d870e8ef31de45ce857527de1dac3af836d092a1e3cbe5899d089e48046cf80ab14394fbe50e8779173a4b9455e8779173a12349f784930aea56cc55f8abb15822a543aa860f0e2a484e2b883650de2484a5cec779092628743bc8575173a5f2c1b6875f0f1e0e5409b8193133a02ac1b0844f1bd92e7650e8abb2d2e1de40c9899d03220e54b568b9d055204dc5bb836b27495b0618c83a6ad5b29d43bc8abf2376064c4ce940d15815a5e53a8a1d0ef2064451b8abf029a46ec0c9899d2cde2b02b4ac87f2242594ab39c14d2cdf5f1c8229652acdb17e43a74779884a3c2c55c45b98a521de438e9673002e16e40d5800f03521d3c31f80850421596e3508d5eac8f15c4b7291b9289d25ce2b2859692e325cc4b880248e23038c388563b870e5fba3ebc36f0fad58e62f185ed0e99576ea5193a91789572e23b8006ab3b61c44444f0b9e162872aa7c6a92ea14dd6420971e9e1729d45508f0b0b22477c543937524b2553c55d5567907e569c4ce554f8532125c4ce4f0b954229d4785948b2a5b2afc9ba8365226e06344ce91cd028a0dfc2b2875523962af43908319061254b414e8abaaa5b451c54a94bd1082449c87686eb25c21d2430f908aa9172afc51b914f26eb46c4560514f8aca453a785d375274e496489b818d133a0aa47858a60a4b31a8c51b837d2e1620fcb8f84e109be49649a8520981824822a0fd44f0a765b92a00c44904d94f461b59762a77302ac0ae53a78fe62b029bad45315754cae055932aa4ef0df4bc4495792ae4622917c76522a9486e0a697c6a2ab054c2c7838f257e4dd482447db89c21f6c8aa520384da098c6089606a36f41b41a0481587ba1d5440a51a58a3e183cb4a88229faf15cc29093352cfa5f5a7dcc3dd102b0df40719276885b1a843aa856d0cc6105cb37881510fe10b27d1c6a30d4a30b27cdc3391ef70cdc836855a9eab16c4b2397d69e9f1484afa8c112fad3d360de85e3291e1d1a6bcc575238d11c603084ff0ab611c4b4b46b78d6e35e27a3c44929f51b9e2c782b92dda1b9cbf34f3b808a5d6a798d6c114293cb687e878a9e430ca4a944e8b9b4223ba6e4cd8f061e29426e0d7ff1f1e37041188f4689cf06342734d759b1e29ea6b5c75f1b9245c26a3cd47047608f46f54d479eaa09046d84d43895e5094b564c6d98da2ebc11f921a98db0af4160948a8c4318847dc8f3f05ae3f4a5d7cda5048a3cea5cacdaf2add21ce2d6982481473a2c05147f58fea0aecb3647f59f7a0b4473f40a386da028a342cf1d05c23942310d82d1e960b2c7f843698cfe1a14a619173009648bc9a94123aa22543408c40a38246028c022817fabae4f243c540a38246044c31080a3024605fc1b48f2f18da1fd46a181f9092e340c33f8b9510e612745d74c6d8c42))) (q (ReplayFast.packedGroup 6 0x10bc294858f06be4b242498499090e4684390814507165a2c84897d706121bac186885ea3431d54243849909260de45388a6f245a29ca525d76d20810aae880899d14ea619c1558a4aa2030a6c55d442fa34254fcbc68ad506ae15c41578acf092612645558487153e02b455b842f0dd64c2c41087cb224e4404269553faf1a269a8f8c1530b1e47c289dd13b23fd53461ed8395033e44dc14c8992a7730e540cf9343a26e29da81ac0ad09ba61444208539102e40d28f8c72123e14ca687092f9895e41642bc92f3a0b65e42944c71f22e6416c9444ebd9d7a4fc2937c6030a2147968e3876920b645cca3b5145815a4ca499f43db87b63d0624f980930e50f6e7a084bd07b6479289dc6eb226b0de489543dba2760d5c97985650a4a12bc2c791352e3a1c840a2838b239a1444bc780d901d20f6c184830d06f20e7499387f90a6e1d5440f984d156944d6292858f228a1c840a2838b239a0c6c84180e9226945161bc8a7d0eaa44ac14d86eb14f218d4993830d0e9a1c4c2cb914524dd4bce4808a76a22f1c8429284af222e0c128ffc7210636439a89dc94f227544d629284af0e42144418d980123fe0faa42fc85f1116200489a522d8d5250aca6851e5a3ca2a8455c8a75239a03a455686a911ce5f0a8f2c4251e1624045f151d7895e304484351a1af1a2b0289dc4d7223b204c5d2c4d70e0215ec257858f02a61d7c5d2878d0f120dbc8428369078d445e185831b06413d06bc6890114fd3af697c85969d070a147bc4baba4923d025d2c58f02a64bca2c1d0850d2912f675e876b174a160c25e829b17563a0a75ec4bd15a24ee475e41a383461f92741c2a524012e965d284bd13452e9625e8ebd0b062e941bd828d222e0a6c5338ad117575e0c5654ba5897a160c5d284bd14792e96c048a7a96df063cc0483231c85160e1ab8e830b0640e442087cb107e44841bc911d097a0a6414d8b6f174a04ac8f494d1172e122c4e34583a23a3a0c25e85832f762eaa88ec3571d063af481c88410f9620fc8908379097a0e5453d87ad226e473429d819f29a203a45594ebd8b0612f45694e83897a2b125b7d785227127be19583310609220e38f871b0b9512f65b784bd11060e54c4f9342910727bc1868b6f097a160c7418ebd029a0dec88e852909265e8c554913b0e420d5c44197d10dd648b454e513b861a5e8c53e511d96de12f44f78ebd06f60c341ab911722922b1a75eca3f157a4ae451c8517093228c2741ca4115aa0d7cb8849ef96de12f42c184b7072a27bc3af91a1313e0664098911d0e42451c89d837b23ae1baca4a91e527ba1d24889862907a23af416b90051d05475e1bd953ea2770e54c4f8199223a1c848a384b702621d7c89d86eb292a47949ee874923ae444c31483d11d7a06cc514513ba27628e288ed11d14ed46863af8a7f0e42451c520814d2f8e2a7c1ab955123c927be25e89ef234240e442087cb2f120a4c51451a18b062dbc25e89ef1c1a5f1439097d30a52124c24c874b0dd646840a6886f153a5f4455451a18ad628fc51991a114615f4e1498a4caf8b27bcb8ec293148938361498a54975b2af45d649ef8532160c4f78e0d207221043e583792e3a5e261ab97c4ae3b12f488b8a3ea43f411c53e4e0d8b2238324f7c4bd16de160c4f7921f30ce5c7437590cd273e4ae4563521f96de487c53b571d947249e64378ac6a43f127cbe949ef9592619c24f89da904f02c44f747f184963662000c61b27fe000225ecb6f243e1fc424384990ed6127c2499783240260ac41382a50979209e1528998897b15ac4cb899b0a2e0eec095882724f212f23f8cb6f243e127c24985832f12619cbff849906ae1fc4bf8971d1527265c28b92b88fe30d5c5548a930eaa04ac3f857ff934e0aac52a578996de487c24f97d32f115fc64d282ab14a55f4e2498a7106ae29f44c9971d82561bdc05697d302b9525618d92e0a43f2dbc90f8583096e5fc4bff8131223a0e2c095971ca23b04ac81c88410f961d7c88e86eb23ca4f741ab949502b95ffe1ca91df14ed5fc61ca91df14fd487e2c183951c1a487c1ab8a7d158e473489b812b2072067c41f884106f203a489087cb156a47a4a68521fa772383656a8abd15912dbe2c1921f16de5fc41ca910b032a122435f810f096e04c40958e0d05023ab2bf8c29b243e2dbc09584b7026261bc2bb85290b121d7c53c81530e4205148e68471193a1442807c38b201e4732bf6cc9d1d5a156c23486beafcf10f406951f1a3e247325b7d73d243e0a6c81c88410f9612dc1ca8a792fce0664098812b06ae391498c828d06de2dbabf3c39523bd5f761409806af8f2aacbe88a9eaf1f1444870978eae231bdcb88521f8b0661cc5f2921f27730de488b521f959e487c28b8a9f055a600452a435b86b64ee490056ff81561c64b72564982565bfa859c74b21661d3a108c1ab0352084288bc35f0ad61bdc88b92b8828f051c6a490ab2c915f160a687ac897f4ecc25f57958392084abc4c58314fd5e1614084eaae7b0a6c561572785362b3ab8ec3791d2d5c461bb8882a7bb0dbc9ee570bab0a4d72b7fc6f724d530fe37b8c3ea9d31a3ca74435b86b60d7c90056f9822a09b2315c5a90c5657ba1cccff307323f62141c2831b79160e8d8858302560e541919317096e5f12b76c29913455ab682082b89e07) (q (ReplayFast.packedGroup 6 0x3aca771c85b05f1005e39780169db71abc35586b3000e171275ed3050d561abcba7800721f9383639097f8886f084421b44358ada10d26bcc38d2bbd348e04e987a986f1d0ca4c4c338a865e92618c1d92ebd30aea349098901309144044be58bda60625f1c5e5304d21362f9884c93a315c44e8406180c2445246bcd2301fe61da440c5730a4209b41328099296521be397839506460c4477844298ae228ec8a28a32883b40cca59435f8f96513a030c35f00c221bc51f842d15a90d7e0c7806105322692181d1c105f1018617c86f105f221bc0308429083a0d7c1bb8881148101860308499031e21bc14c83028ffb15cc2908589095e50dcba2896721a605540a08bbe883b0d7c17c839d0ff21ff48329121107a49c44b6935114810f2e2b9858929f6433c46b83cb266657e420e4bbf90261cacb53441d82ae10748c048d78ae614842c484af219e594448587250dc63524b5a48d381fa349a437c86f00c1232e13c8e2a90df1d942498573072a4554902442d86f60be418888cb238243c409387fd09c2433c41e969888530c4417c416b8e4605aa030c299185601844d28c2b00c210a42408302885330ac03089a1185601842148999133610b44d34429934a1234181c2f9134e265c188830280c3063c24a849b09120be439785731fae3d3c03086bf159a3e8cbb5901e82534924aad406186be018446988d7147610a4567406185f201844378aab06222a7cb448129110901860308a40825315cc2908128972f037c5cb4b9b8d5250ac3ce4b77acfa18ea0e2d425038a3d1a437c35f0ae205341bd886f0eaa1bac867812721d10f9e6bc83e7215522ee90890f885f322ec17c8017093e5bb2560c0b124352afe354919888b7116c06f95fa9573162c395947694eb1aa44834a3788e2106c382904294031aa475e49ffa84a515c13349cb9c5612f61398f9e85f3005c1ca89ff097a06645628a3d15a6159482384e906f62b441ab839d02de29ec15f89cb06de3bec774833b05f23b6c1378eca93970a3453344bd802e163c25e8a61095e22ec1ca8153140215ec3af855b051a299c1b789cb226e0e2c8e6819f069a03a424b906c9403005c4ff8ad306f22b142b28ad106be1d54895932714f60b0416b82d907163f047ad8e97056a35fa4ffd1b11397005c53d49c1876a0edcae549638e0a1b0245dc01705362b2a452c2771ee90f6e38e84eb0df62702030ca33085a28d200bc4bd00c2005c1ed8529072a4814c4f89cb12c61c84452874b0dd622ec51b48a5914a28da4e5c395240a2b048d8896293834544bc54963872a481453a48bb90de2afa452c30d2f462afa1edc061002e0f6cc398c37053622943758701117646c456748bb90de2b32453d1b115a922368679571009614a444648a58e4215cc1ca9115202a5a2c0ca84952fad223688a8747032a12549284813a0b60d242e2479f8e3a14a4a609382802f005c3cf881311190da6a618701076614948f1857b22f60da426b4813a9860ecc292870123c615ec8bd84d710260da61b4875f2389223603084bd146e2ae42b28a75072a066409891b106ae2b041bd84e91e0a3c1c728839d06521f5615f8eee8f3f005c03084bd30e644043ea879f186d1f568808ac32d62135ca61804b0e0215ec3eb836f0d824d4c8668bbe8f3f159426b812706ae5d9c98c442fa9860ecc26b87010af6149438e9239260a1d64b9a968b0e8e1e34327910706525e7440985c4802f018425e8017085e1f5414c879f236222344d29047134d22363cf888d236215941ab89cb13921d544528963138122964e4913b13952236446879f8d8a28e48d8829906ae280445288a7085227fa314c1d90d6d10be25e8061002e61cc2178a2d072a2e6c45d85250b1a1c74bc591fd308e13ac771442f86ae2ddc0a6899d17c66144785401780c210bc00b87d489d7149438186290e8d1186003858b2b19005e00b8be518621184be985651c1a411c1bd84e9237e294a230d1ff0dd630cc2b284612e065f7427544618aca05342308491090a2aac3cf8ab688c3053454f851b08c2122c55b4c33a4f22b22618c01706ae30c451c8a41147e15943aa8963145130c600b8be523fe1bac51c8a41147e0d5c89a4be5945a2e6e53b921f14fd005e8d883952f161abc35990230e3a163429284af23fa1bec3819151002e00840a48511093a0faa55dc6b32f1524be1a393ed069923562bc971529d2615a3eac0610faa5cf461b8be5208e5c9a3eac061085e5adc55d8be506be0a6c46c88d514f25a043ea86fb0e061ad44978ab08fab29e4b40838d11aa23640a685650e3a1634292839512ce259455283770f3e1f54558839d05261ad418694af149d2aee8d88a2c92cb14942bc96e3286a50dc08d9116885f018425e83db111a10ba0b7d31902de1f2c270937492c70c3c1bc9326911b29d48d88a371582411c55f442f92c625946188b9b0d8a0d5c5f18c33085315c40a697a310de10a416c888c87b712f48804061897a0f6ca688061085e217e26b9889223910be53a899d085e5e0cc3391ee885f29d48568ac115760de4351900e80c312f41ed806129a10aae25790a480c30aac21798890ae612bc294858f072a29f4390814507164734b5991f120be445c1a2833500c250dc381905b2b264384078941d0612002c18d81c12b7110be1558573095e) (ReplayFast.packedGroup 6 0x2a3c2b886f121da21fc890929d12261a8c54284871515236646c8a7696df1bc44e94ac1aeba358a51bd34d0b09274e2b891a291c715c489390ed0dd6005c60c8a83297611ec55f8a8491b321bc1b58a2d1173064478248a795aa269c5678c291555226600b8b7490df005c5364847a43a5e5a415c72b2d9d209e6bf8f1688e7163c23948018d963d92315c1b90c551ffe1c78fde89c74004b198e2a86af5114a9443038bce136217cc0ab104d018606985791f6d005e03082f9072a005c18183570332138c1468a2a8f3b1d54b7243578f3a0a3400b806106ae298a3cec28d002e29ac3ce90ad002e22e41ca90688f3b005c52b430390021e7400b8303051a2642181c2a51dc620fc83283028f3b01841ca819f226e264c0308395033e44dc00b82a514ad0c0e00b980b1455005e00b830300c20e540cc82f914720fc43ff43038606005e00b835786f2211a181c2f9002e1c54030837910560d5c8e680e9155e1e741818898905701849dc43fd87fa18ea400c0610fff0a644cf435780c229da00bc29b002e01841ca816903320be41ab8ee3107e0fc483287ff2362053499c89928fff005c1ab8ee3107e419417c839500c205a40cc83f1029a4ce44d34357802e1ffc1b78061072a05a40cc82f9159246c41ab886e8fff0be4030839502d20664054814d158e3b8c41f83f120ca4ce44d240178ffe018417c8017072a20ac0cc8a4123622002415c36f0ebe018400b839502a654e441588d9159e4d741c797b1043e29e40a2872925c64b348e682b530c2067c07380e90216417401281b7247617e410a482b86de1d7c0a9953900c20e5441590ad071644dc8e688e30696067c08380e701ca0a4c15a93d327d22952415c36f05f2005c1ca8311064629fc1c78fdf072e3f623ffc3571056018417c87ff236229045678ad51592473442d91cb01b203a441f8537156e207c946849d153d1ffe17c8017072a0c441918a2d02a61ffc1ba8a7f0eca050c45247ff80c20e747ef87ff071e45647718ac8905701841ca819f05f2005c40091b1226e2902400c3950622563a39aca6f077629c21e2d86325250d6e41e882285cb0dbcbc0944b20790b8e0698dec836319949d389d080c301840d88c3b002e29820d8c2f906220d5c0308017072a0d6c40083c50d8a37ec28c856b02561bd417282e30e6a06c4159860f105615dc09888a7202a28c2453c8a7093629bc8568a9e914f229c85689a6914f539ca94482b80c2005c38582f910020f143628dfb23ce20bc44283110e6a183437a812b06ae04c44158ea30cc21dcc51f482b802e1b141ca82f900c21c2c6fd86f5025604c41888e8706461464c04940c90030be41888061002e20aa181c80106050f1645383c50ed60be4030801714c214642b5812b0dea0d5c18882e305660b940d8813106b6377c4e98a372362539c7408e8706de1e0c900824b299528de3b58aab15822e9a4e9c061002e298417c83571bbe15dc095813106220e549178b6f140a27d4bc189d2914f0f143b582f900c2005c530835706220b946ef97cb047a48021e2c2f900c2005c53091e7105e221441a87d30ad604ac37a8357062204c41ca870b1d0e0c8c8f495a3114d0d6e15782f90622018400b882b078a0be4188835700c2005c1ca813114c215ac09586f523ce46f46ef8835105e14ec05687d3110a2aacad1835b146e15dcbc1922f172128de38596c71d0d0f1617c831100c2005c1e2882b8e2a4a9c53043c585f20c441ab8061002e0e5453085190ad604ac37a91e705ca46f46ef82e3105620d4417814b0a7214ec05582b3103e1f4c44295a306b65f2c0d881310aea109407c85890e16395c7278c9b064e0c8c0ca81d912ce05141c591cd01b2307c0038b9b251a248451b8e9b0a4e0f1446f8bbe983f15d48e384930eca311a5cdd1b1185928de8d88c1e917710746cc442d8ebe37b46d987831bfe08cc7bd8dcc813f4e1c1a6406180c2126c45d406180c2027c3ca829b0859027e14d809f10e33344567406190e2027c45d806105360be438a8489154a2a645cd8ab080c30184290818f21f2027cb9348bb813e4b22438c48d10e228dc1ca852100c222ec24a8dc0885b027c51d842d159d37064c6842d134d21c617c8311002e0be42b98061013e28dc24a83951342265c3078871134e58b485683231fcd21c638a8870946f14841ca80f9146e06549058060946f37040a280f900c262242908573095e16240a9875f239a0e2c70b932d2f4e28dc3fe4dc181f20e546e0819525ce01826e0c017072a0c8c17c831100c21dac257932d2f9610f4c069200813f0be4188839500c24814852849f09261264c4490eb219a05142438521092615cc24c876b095e16240a9875f2f0647341c58e170ab651c49008f83013e2efc83684230b66194c6e082ed266e1442852c2f9062201841ca80172149434e95e9224a19b14842b99425019e203c6c150a58a4215cc243920b240a124c3b584af0b12054c3af97830ab60c8cade92011f0641b49bf4c338a9e30ca6e4c3951b9107c62e481f09b4709146d15099820e4c821dfc5cd077d249eb5f8926a08f1d94b18504384aa628a815c02d2055403e21597cc9f471c6cbce497f820a25fa463c257118d3d1e08592629de3017cb944ee98b9e472261dcc3b05f1211e42382f8964716145914eb3808e)))) (q (q (ReplayFast.packedGroup 6 0x8940c7842d132a1f4c055888b11b22a3c64e8d9101a610f499647c98ae6217c204818f002e26540558225151e0dcc3aa82e3002e2a3c2b984af0b120894249905915161994b23814b0b063ffa030c14700c206c22c3c017015602c44ef44f39b524f3c608907880c3005c5178a8d00c22a1c79891e7106a29b43e99137085b005c0c7815d01562652030c4f325ce08942908f83031e005c4ca80ab0a4212bc2bb8589044a054c3af80f500c2156c2c38a83085a2a2c3338dff210a1a5a216c5210ebe03d425785770b121264243842d2fad161e21d948689e7005c5468a8f0ae21d545b786f10eea0dd444487d11066479c54391150ae6005c5478571044a0dcc0c789950156513c0ae814b024e433c9bd96508363051c2c381b1159112b63348dfe8363311c25681b10a7a2b520d8cc4709e605342b881b10b0a39a437b81650f9a1f4c417888b30825744c538a9e89e702ac05889a7092a2aaa0d8cc47095a14a4112857303621bacab89437249213ca256cc47095a1f243fec36d146d1f262bb82250a425fac4d3836d015637b40e280d2895b2b4c6238ad50de206c43858e6902623aba0d8d7eb095a269c0d88ace886b19a421a45879592311c520981114fd14f61b68a3489e745dca1f8620898350dca1a81412f3d051e0a384c114c5137e7ec95c91fe51306260814709be0dac53b837f07970f2c56444c1828e058600b8a88828f137c0a3876b240205842608371146e0dc41bf8ff32f961d7c2bb85890a425fac20e8ded06fa4fd44d344c186e21d7cbe584c089a7064caaf44c18aee162451b85212fd610746f68a71015a264a0b0c86f02c2109e8858577029a05a400b888d202a06545438f31150212549da8a8282c31dac0b09200883b12bc20e43e78f922fba0b0c01702d22a340a68c4702c226548de8a87240a2a2c38a857706de125454183e715020df492b8895104a56842428a8487cf2a0c5458521095e2a3438a858907da147c3078ffb2cfa18ec9df813909e65b320b0c14d02d2005c07c8195237a2a1c9028a8b0a4212bc07c85770b12005c3af836f07ce058454143e78e2a1f5c246847b0dd62a048d28a8482c302b445d414789be14f42138017028e058453483e70b0a04dc95c851716150f9e294814d2fd6264452b90fb0dd6224444487d109a6297423d849314be13c45324161974e0f9c53e97eb02c2264c1f3c37f06d60f2e1be8ff282c30dac9d2814d079629c40b0933f14f10f2e23d849314e613c453c4147884e051c5348c2d14cd051e0a383cb0b0a1c2c098812b09822b44997836b1d210f2ebf589a3185a26920a3c147029a229c2c2858706d60f2c0b0829d15990f2e1bf836b0ae6148498d895b0ffa4cccafc8493159a1aec60f4147829a229c2c2858706d60dfc0a381612ce62a9c99f8aca82c303e424c90d3219a358c0808dec828f15c42b985212636256c25785890ffa1bac44888890fa20584093965121ca242c37086df056e0f2c0a383e6914f1eb44b2458794fa0534b378a7a8a7b137c2138ad514d614f44d397eb092a126c2c281311cd257c437b8eaf26623a7229ecba701f212b4453847b156e037407c816906d65c02260c36b27ed12b6bf589a70926121c55586a7156d109e623814d0b0e05a400b8a8f0ae21d546e08a871e6212b495c86f70a2e2244540887f1112123429e87d110662a0c0b284270981370600b8573222a481480a8195091212545458a811506056454247c989a6569c3e44cd1802e2a3c6168a8c988f005c54843e787ce14423d6c6f70f5a30ee8dc889089e36014350935925ea13c44128895255d30b61be8b6e985309cc715488d8e421c044464bf78d461aa45fb4c1f8d46400204fd05b013d30660c6913697eb12bc9944bbf86d64e325d3c36b146d2e6e23f8bf49723046ca1a48b9832a1022408c017179d1c9639282b72445137e26f88111472298c00b8a8906e228dc1c0875f06e2054c1a5857b2ff62b0c45c9153229a501c27e90c5286d22e60c695e890231dac900881111720dc451ad723146d22e600b8a2f002e22fc54888c10aee1624bc1875f02a62e9454581311e621a8cbf648118ed622e490043f38c1e147c38a965b10460f7440880ff07e522e600b88b9145e0dc452085772f065e0451d86a320021afc794848120c23fea45cca3506e222e251ac01715222a3438a978306de2a2c3518a35150e04c4798856b0dea3c8c747860f0d7e12045404a3586de054c3af8017117e23042bb85890a4229b48e6814530120e2c70b8471069a0d2c82f8221286e1cac8fb44df89be298c26f801714b228acc088a5692cb46f456848e38a3e183c90948d98dee22462b890ec89bf236426f801715122b245638a3906d6163c8e68153028a44dc0c6899f11222b1451b801715120dfcbcf82b706321c841848571119a234425785251c1a438456192f9228a2a8a448cac70ae21bc45b790ed10fe448413f929c89bf137c1bf981106d628fc52087972d8228f23cbc5710de243b443f9121253a244c3518a35090e28ea26fc589002e23045478a91117e28bc2b8875530120e2c8e68153028a265406c8b91151a14a45cd8a8b0d464514541857511221e5c26f92b9150e12bc4b2905923ca1bac54290ed2ea221fa448c01711222254b24882511c62a1a5cdc01730ce0a545234b91802e) (q (ReplayFast.packedGroup 6 0x26cc05389b913e60a5c41a89ab187a2fbc2bb85730fe2485413682190c624e0a61ec1011877272c25247bb8f7602ca4e5c9b913e620d42378c3b139520d680095c3106930ee2378e2b04f209f47bc8ff30c0a0e0c86f4c2d814e3ffc136842b178526d64da86a9137d308e2158c1e9843120445a4c1f880e3fda5f7c481116a48bc35f89e120022d143548b5a97974004be78e2a978f024407d80b2978741f47fb4ba79d0638aa5bec11129452dbe237905c968f1c7caf748d191a22872562c0cf013212f2560c6d714692abe0bd8f04954700ecaf94a9784f63de229ac53516592a4e06f8b20946b5dcc7fd49fb8aee571a4f9c29d053626ba4f0c6bf20022236351888c93a309d47cf4991946201ac5144965a0aa2632471c8e301b6038c4f048e3938a037c5be48d19446289c9158a24916b234445a428985123e7a46cc1e503b6078c7fd8ac11ead23460798e2b1177036c07189b4916b2b844d480f31169229e56f8add07762b8a446cb5b0d4a2d1a271c26f04e609d427147f1a5f63fdc21587f11ffd221e59486ef1645217e34c88191ffd211e2b696f0906b1a8c4df481b8d46289a40cc7fd16122cf43348b588ffb1ff4900866716811ff63329356884f109c61e8bc318451fc6a5385e91f3e53243e8c2752001109e2138bcb0cc62f1a3e7c0ab016227ca3e6ce3b047e39323e4c5ad0b761a523d6ccc7044e394a0b2c56b236620d441787d3110a059429d96548f2f0af47de4739825a5cc4b064719847a3ae22c1cf010fe23ae229ec225025214842b99115092a127c08a843089e700ec97544278cca19a461043cb8af250920e2c4cf210906c6608858282c3078c7924147847a623a030c3cb038a058403081b1028e13cc51b8a77183228e41bf872106321494b868ac70ae21d542138225149a06cc7309639037913ce1e581c502c201840d8814706da2b1c2b8875514ee306451c84f30b0a4ae446c939f10fe20b48909183158513ce60c8a3906da2b1c3aa852509e6109ec32842710362b0a279c525183228e41bf8225149a249c0d9837d1eb5109e33286692d722b0a1e5c42700c205840e28a77183228e41bf836d079510c611284f2884f05840e28739183201840d88ac5158e30b451c42e38b5a606a0e2c147044a07140698061133e02ac0b0843100c2071455181b1028e2b1c4cf8755015619a42b7921d2d450716030899f02c206c40a381c502d2065c53b82e3158a0c642139799158d109e53b83190e42053421687ad0dd6439c2c242e3933e05a40cb82e3158e0db478241c580c228e40e28061268507160308a39038a051c4cf80ab02c206c429e8ac7084e1614095871911b1109e0308a39038a41642bc8525095e163c46688d1133e05840a3943b07024a24213847d0e72051418c882d2b5d1ce60308a76838b01844cf8ac5038a2b1c0a38161133e514c213c2a9158507160d88147015601840b086f11122222441991e70b0a1bc444888890fa221fc40f87550ae21c540b1815d0a72049c8728a9711c62b0c53b847d239a2abc06c928c82c301840b040f586fa330cc6340618362051c03080f50f2e1ff424a8577044a04a41b68f57294a14840e240f581ea1f241128739084e5fac24f858502621a642c3812b1d55109e11280d3305637b43e68585026204ac21347cd98f214a42c482250ae604a4a1f8db31bc60af46ec94870666304484b47398a5211ec24a87cd0e720aa44d24739829a1d5433296e52c8e264c443899b0e420c6443486a10e721d3a3e6c49509262684566842d271229e23e4c4350f920894bf580d33056089409491151bda36cc1d28de305ae521c5f18e028f9305343e488a70b091f26bf584930f92123415489a3134a265c38a875511c51f2656689a115960b8e378842c81eb03d417187978ffa0894bf5982b01a610c61b68dec85c70b8c3fe84950a425f64154898c85c70b8c3fe4427844a60ac0698d9085c7089429097eb2fb20db44c68a3b0156124c17140f5844a03d42c28131086a10c43cb8699084e3c642c3c587159a19a455244278326109a3cbc431044a127c069982b267510c624692e5092612540c88431147e28ec09587552dfd161e3328667155110d62c2870b026204ac2148eae88632a4c4d244298dee4cbc56843e7a57228fa07ad7eb01ea44cc1f38191092626341548a3a884f064451f842913190f9ebf5982b222a064451f8a330ae219a421a884681eb14842b9988d147e1e5c51e40618362051c03087c901ea109c43740f58f9205343e6885f01ea37ec00b8a8d209e2a0a07ac3e7044a148442f85770b12005c5458a830cce02c43af8d431bda148424d80f51bfe1e0cbeb43e790be161c11280d31bda161c11280d3029a005c1f389df13ca199cb2f87cf103237fc3c1958308610f9e154814d002e0f9a42fc169240a005c543814d002e46f454647cd892a124c00b8a8b055226523e4c14d02d2089400b837319a21f3442f86990f92223400b81311e623a32446c22502d205341b9885f0d32005c3e481291ea62a3c4378a8313f602c421a831b23e60b547ea485f802e481454787ad150d1f3600b8493151e2a2c3aa96e524ee21fa216cc3b13a101860d88147085a01823e4c7c90cca199c5f847c9981e19a45f7442d844a005c51787c9150e04c4798842d22160dcc749442d802e) (ReplayFast.packedGroup 6 0x6d42ec8ff720060eccb3f9353231a533c262800d1d265dd416a873b05723f645218c530636359239dd4cf0bba583c13186552f5a1c043219637247a30e2028c0f91ac63d5c0f58b0702123fdc71580510e763fecbb98f47044a331239dc28904b212f2206cd631eae02542ce8591081a37b4a518101135a1cec1f68cc71fee0fb42028bc08e7716744d98561012a19842c889b10a36165425588410dae1a1c40b91271ff626f41f7873a881b358c04a859d01a6089420683ed1eae16445608bc19ff6394c815440d812a16746b1859115823a8c7fd4095881a025461d8d6296071b545f74095881a03e404a8ded1ffe09145818bc107da33447fb84051ff607e45e1c9cb1d0e38aa5e0c0951bda3ffc5e08bc2960737b40148fff048a3d5c0f597a1158b1f8c3e08bc71c56272e0878f04881b272c6b180951bda3ffc2ce8591081a09b4a6a8ff71bf630f4255440d9396358c04a8ded1ffe09142ce8591135a2c1407e842b184638ac7fb84ab09461034a2e49cb812a37b47ff8245005204044d989ad085630b41348ff707da10147fd86cd0b9207e426a89b91d0e3de42418e2b136b017cbdf4095812a26d404a94cd1c5600ec56240959396524c0228f9f160602527ead76f1f6d025604a80ce9397272c6b18fff1eae08fc0f588a90fca1fdc3f187b7005a16742c880d304ca02640678043008e3a4c7ea90011fce3fec36697732a8252c47bc85811c553f9e36a9505095638ac1f694b09fab358c11f81eb11521f943fb85d504f60a047bc8e2b1faa3fecbb98e8e9fab5df410282d51fb13ede1378f7881a300ec0898fb72baa03447cf8095812a30a27dbc591022609647cf827520021b4c9fe8c289ef71b4c9764f53805e1734a5893ff29e13d1e7ab85cf1ac601440f5802d1fee5dcca588cc50f722f143fb94f11e47438c80042898bba1b5c34b92ed0caa0a248004ee384b22742729c5cf03d600b43f187e50f6e1fdca5894f11c56394c8004ea39eae173c6b181eb005a12ac3699001160e3fdcbb994f110aa21643ef87b7036a52c41128bc52e4238aa560cf570bba1b5c751822515813a8e7598ff70bb6164436b84ab07da07ac01694dd0fc61edca588e2b1ca6400413a93a91f3d3a7617b85109d3700ec089951a9d2316a40e94e8f8d8e53ba743c029178e4ba4a5840058f6e02cc002806e9d033e7c7408e2b021a3a0e72987d09d0309e413a8f7918424002734cdc11f3d37ee1f68c230ba6403c1228cd11016385c07e8863012638ac6fd8f9e9cc33ba40f687e30fca1f043fb90b729e238ac800810d1ca71b4c9fe4e17806658fc1de4dfb88225f3c7fd81f12001215e0fc88570f6a53c403794b12002014c715916b1ef137061378f7904e617fc1008d43a11638aa668c033048a10ac80790710179331e6f6810100663d5ca5181eb036a33143f1800529f9330e08680868c833d5c0da8ee903b207a40ed8ffb1fb23de42ee8c4f0bfe1904174874322ed311e6f680330b3a16447ab94a3188e1f8c3e090b7298e38aa623c1b51dd207640ed8ffb1ef217748bf4c3d9ffe174c12280330b3a16442518c3d1c5642dc3e187af2b124004358955d2da930f601f805528ba08340434c3b822e3c12610c1ff29f12fbe2fc820d2431059e6f6802902023d5ca5181eb0bb6059c05e4bc1805204042ce8591048a174c21580bd0f7e1f0c83787b50f5e5cb4ac48ffb20021b54250846f1c5609e413e8f791fe644bc7ec81f525652d2e0fc82751f3e19541f785cd29e2215442c87df0f6e3ba4ba98f571c56094c8644b078bce4b6a581c2731c5627860838f0490bf0a04800459d943e167424f885e936b0444782485f90be1674244810d1c5626d425e485f8b3a126c42f89e11bd92b0634b8655178927862ce89cb822a3c124dac27905023de491d900090bf029c4da885f0ed615dc3af878d0f1e48042f290791b7526d64da8f9f04e609d4715900109c646c4bdc49b59ac600a42ce80f9044a029c4da810f222a272c61682532cfe3d5c7fb81eb036a1f8c3e080b3000a33141dd8b4b05362c8a4e5cb3d05360a5c58f962f15e526d62ce848919ea33dc71581190b3646dc13e8ff28b3b167450f48b58fa23e7a41acf470fe309fc7f9459d8fe220d40698ded0b3a26b46dd94a3048a00fcb958ffe8b3b20d40698ded0fe203f47828e2b0b3a166c02a88b50932034c04292cf007e431c7fb94a316062c1a45ac85f0ed6480415480af167920d641a84990fe22b0441a89cb136920d641a89cb137230ec24088b52f62278241ac9cb136626e46238c3b0442529c5f789f3052e15dc2b988351356580cbd68bc1242a46c4af749cb8fe2272c24c8ac11396121c3f880a701fa38ac02a97bf1f3e09a436987d09397330c3f889cb15835f7c6f649cb8fe203f471580551e0a30f404247f19ac61fc40698ded020226b46dd94a3048a3ffca538499136241f456047f19ac61fc46f689cb09323082623cfff0cc626f42bb97809843358c3f88ded188e26e44e58bef13e60a5c2b989ab2c5e06446104cc39e0a166c5f749cb9396121c6618e2b19ea33dc139827d1e0a3e7c7f9859b236d330e4e58487285d272e25289cb188f03fc7828e2b012a033c61ed59f03220a6414e8b268fe3358c08087f1093226d64d98c2d090e1b4c45a90012d2e26d23f8cd630202))) (q (ReplayFast.packedGroup 6 0xa6459341f181fe219204ac385074d023e3359073012608e405d408787da41bc80784051fed00160438095000a113c047803f0bd20bfc1128dbb037e07fc7bc81f1087d0bfe043808f012a00fc002844f1bda111c7fb842503e240042ce8ffb0b9a0bfc7cf80931c2e0fb46108f7904f238ac08692c085ff025404781f12002021c2f4803f04a65f3c0df8e2b03fe5b520f8c087011e17a404a803f04ea3e7c129873a811f021c002844f1bda111c7fb8033012a10947ab94a30bb6023c3df87e120de527c320408f811e40040438005089e528c6f684471fee00cc04a8425216e02ec71580932f9e3e7a047c087000a113ca518f571bda111c7fb8033012a10940f88ffb011e3ba20f8c087000a113ca518ded088e3fdc0198095084a1044320808f8fc61f0485b80bb1c56024c2064087811e0254043900118420bfc7bc40879ffe001404a808f0b4216946f685d9048a3fec21281f110c61f0454b803f000a109402c81ff00aa021c71580f9012202e22ecc0951bf6307a2d2c5a518423de41378f9f0ba7094487145a5a0022a5c089803f00b207fc04145a1811e5d7404a405580aa330a2cec411160511267f9833b0f2d023e7ff8f57047e001421284491bda09b4018859d1ef216847fd86cd03da3ba4a6d87e30c8e192c3e090011f3e02ec04790668b3b00c411f85d5012a001421281db123e1f8c3f287c10f5e09bc2ce45a1b09e02522ced0b72ef62f2c7cf44499ffe3d5c11f85d5012a001421284491fee00e42718ffb0d9a07b448f86b70fca12dc3d787f70b4219c430b876b0e5e1bbcb3544e39eae00e47ff823f0baa02d47bc81db123e1f943d7977b20020bfe1fc8167af9e232a05ac059040e3a6a04acd63012a059c05a82fe88f309ec21fd001252a232a05ac225000a1094223844f1fee37b46dd802f020211e480092951c56024405a87bf20de5cb47fd843f2da911e6002844f1bda111c7fb8b4b1ff661e454b42ff82ce025417f8d62887f1b442fc864f040242bc23c86bc85ff00142128447089e3fdc6f6802f020202f43df906f2e5a3fec17f8f7904f6400421f8e6885ff08046e0919f1f3d059e04a8d63000a10947ff81671bda00a41228101017a1efc3e1906f0f6a1ebc27182ff1f3d138e122864b1b823fec366956c85ff109412282ff200233d467b843f1ff607e4b968ff7087211142718f79098b09dc26244e388a24acc71544518c0a196c237930d23621b0a21fc6d50bf22dbc71596d50bf2178c91d820108f218fa17fd77b04f607c42e985d11ef23fec7fb900304020134ae741679ffe02540b382253092438c80092491fee174c6b18005084a0bfc7fd81f92ee65cb4b698e8e85ff334c1008a9682cf3ffc04a8d63000a10942248ff70ba60bfc0b38ffb0d9a07e4bb9954b2e59059e7ff81672002334c1008f7921c60fe61378f9e87330e641d38a5885ff00142248ff70ba602546b1842504a23e7c32582ff1ff61b3484d972c85ff02541288f9f000a03246b1816720020bfc1fc81d91e750fe604a89ab04023eda17fc0951ac603fc7ea8e2a82cf11247fb85d3084a5dec430906f04f65cb47bc8ffb0bfe080466982511f3e09cc6a140959ac600142128cf519ee3d5c01681eb012a113c6f694a302ce04047fb80bd0766114421f85e70f7e1f8477494dd1ff6176480187b30b3a40043278edd0da217e43bd85a51f3e09bc7bc84e303563ca485d90fd05fe0fe4b2c45a599ea4a542d296de8b3b09d42ce8f9e8f6710fc22883b3089e3d5cb0782630d22167480085f929d21b8c7de9775057a436c3a18fd88b3b33d467b827f098b0d047f940959ac63d5c0f5802d000a10947ff823f123e1f8c3e080952b2a37b204ac005084a3ffc7ab85d5047e358c01681eb123e1f943d7977b200202542628e2b04e6438c7cf44c5a52a1604068cfb71f3d025600284251ffe3d5c2ea823f005a07ac48f87e50f5e5dec80087e3101611247fb972d1ff617e404a87b704ca2dbc71580ff2a05025636286d50cd6191c8004005800a034401f80950bd216747bd81bf098a40022cec00501a202542ce859104a63a0239dc1bf098b07fc54b40d19eae001404a859d0b2203446f694a3006213141f684111ff6173c73044c59eae1674002809501a237b401894a330623fdc3208c470fc61b4c3e09001216e38ac13a840d9f3e20d47824289967a1a8c5a14051805a4f5c81540059ac601446f68005012a0a241f6840d1ff607e4262849d294e36ec5e144c59ac600140288ded051210347fd81f907da02542f484c51ef640045a592491fed131604a859d0b2208941298e871f3e3a0c715440d812a1b5ca538e688513358c0288ded020200a404a80050bd241f47fb82891ff65dcc2e688570f7e10347bd8b4b2001103611282530166024c7cf4289812a16742c886d7294e12847cf8275200242bc2378201174d014600294931f3e025412f8045250e30a2002cd63081a01441f680f91eae07ac0168095051237b4a518cc71fee10147fd85cf1dd2215c3f187bf00090a267ab81eb005a042471594b10f661ee43ef87f705123fec2e7902b29e208947918bc485133d5c0f58eb305123fdc11281b480a310346b18f57005a02540288ded294613147fd8ac51dd1131604a840d00a2528c6f68d631eae07ac0168cf519ee177436b8ac529b2) (q (ReplayFast.packedGroup 6 0xc7418b8e0703ae4ccc8bb423380a6081c0f4900104fe0a047f98e2b06fe21420f4c0b51eae3ffc11f8207000a005c0298a5904da07a430281f121be218cb30967a83e307647ff823f0baa001400b86c508a238ac0f880990c0a016401d811303ae033c8d8891a83d3001400b8f571ffe08fc52c826d00a6400413f82811fe638ac2068f04816b3d5c7ff823f0baa081c0298233200202d40f48a4304da09fc1408ff31c56544420682ef075d07c60f88d6283d302d47ab81e903d607b47ec8d631ff644bc1d58411244d02d67ab8fff0baa08fc1198005002e296405a826c8467001400b860529c61eac715950f0d8a358c0f581f1805a07c205acfff047e1754002801720021b241198bb70db25df475980b51c563fdc6b180ff2dd508ce0f581ed1605081e7ff8cf719ea014c10386c504661b347fd8201178108ce10386c51f3e001400b8fff00a63d5c11982650d9a1b2452c8ffb20021f4410283a7097a38ac85483872f711f46002801714b2290c0f481eb1fb2358c62783192c49081e7cf80530fa22d2c10381fd075e0e9c25e8e2b02f609d4800810f235d103608389e0840f2d2c3e88f9f00a63d5c13a9001040e2f0c02c8203074e0dfc92e4207800a005c7cf81d91ffe08cc2ea864b040a081c1d783a71ac600b425e840d10ca38ac05680f913c237b25e1c219097a0c5c9868e2a9783178c5d3c63d2a491f467cf8005002e014cc248a59097a09a471585810fa12d2e7cf8053116a538c6144b039ff6542c6b149e58dbe56c20c1c1150305278602f817b2c4126e6454848b29c924761bf8848923711f4a7248d982f6565a431d1b1261918f62ff950900ca18f23d5c6051152437a262c6052e9108362d485ab2a42074a068d4df30e9021e3a2878a80ab0024c1d405380aa07647ff8f7900a603440438ded0f563fec2e486cd04f238ac262886304191eae13c8e2b098a082c1d3827b200217e41c186d521bd1316136891c810f3de404382791c5626e47bc88d9042911e61128222810f09e43d58e2a80a7001400b8f791ffe01540ec80531ff6172436680871bda091413c8a591c5609b4134820d2f9e2b02106ccf719ea358c080802909aa0fb4bb9907b20fa15e421c84c4810f021c7bc82791c560414bf1408780a63de402a821507f2094423c4053800a005c7bc8fff00aa021c31a862500a61b24800891b1bda091452c8ba704d101b62128c2c80a7015400280171ef23ffc0ec891b1bda091452c826d041a358c029810100520ac43f787b500d926e6128891da52a2b02043c005002e3de47ff805503b2246c6f6824514b209b4134820d1ac6040413d90010bf2021c3f782b10d8a2e9a043c005002e3de47ff891b1bda091402a8a5904da083413d90010bf2082c04386d520c5246e7bc82791c56246c1fc89e11099246e7ff8f7904f238ac00280171eae08fc52c82650f5709ec80086718daa1eaa336cff32b323c122d1c66d0b4619c2431c2091a45209e02298a5104d213604c8251272d138e1f7981d2e5903ee04880fb2ea602dc1f697e0837f1d64a0241679372005c4f24055800a005c7ff8f7902ce138c7fd86cd03ca2edc431891b007e06fc521891d1bda09a413c8e2b2f9e015480083ed1846213248ecffb03ca290c0b38005002e3ffc3668bb710c62d2c48d41bf9ef2059c2718ffb10c6079400280171ffe1b345db891b007e0894c248245037e4dac6f6491b83ca3ffc7ab823f148609b446cc27704f23fcc71583812335218e0f28fff0d9a24740028017176e246c2e485f51ac6218c46c8a4304f640045818ded04d20404014865b04f2135471597730bde5ee48ce910e960707945e348d99ffe0894c2482451bda4dac65a48639ffe1b345e044e39ef2218c6b1975d10c6358c7ff8b0311b2290c136841102263acc73e8ff7084a138a431c16711b23ffc5e1827b2002218c1f684051fee2f2c6f6810100de534c8074bcb960623645e3cb4b14852f0e7ff8b0311b2290c132827b200217e45d3cb6f11952b0613d90008f5717e45b745a580ae42220b3cfff174e3fec36c81e50f562b042d28ded048a290c0b38268958307947ff8f57047e290c0b382648f572e9c7fd81e51ffe17242fa86c51ac62f043d580f9093a125c83e8ff72ee62b023d5c6c5174e3fec2fa81e51782358c0298fff000a005c5e18ded0202091415887ef0f5648fa5e1c04504f238ac5a593209783358c7ff85c9000a005c7ab823f005a40ac52188650fca09b407f87f71c5618648d49772974f09ec36a9000969709441fc4b03844a091411f8ded19a63d5a562c03f2b9d2b0601784d4952f0894066406f80a601ba4f9c11f313126b62aa878e932306f40dd85ab275515562a28554923f005c510463d80c618f2454d1b12a25218e2f1908e90c3002474848579b1e372454648358bea173c30b941b29b11f862e781f32a5e40aa3dcc4af213d1ece32d92de8f43036c4c8423993e608e23cbc6fb21cd18062da86012f791d866a787488e77163cbfb4641a4e6062a279d1b1109102f610986052bdd02e62798218800702e400180bc8bb71c8418f45d98a0215443d0406f805201ba2d0c5a11a3603f469245a181fe04046bb459d8e924c0c38e87611a9910fe6798cef0972323a206c5d520d622a21eac3ed07a90bfe1f78f5281db03e407642399372) (ReplayFast.packedGroup 6 0x2bc50849d186da28922b3c66d0acd273672898331e391dd621493491535159e511885106da19b451388510b0a27341a9856713a228943aa86ef0ee927464288a250dde448c0c88a0c90331a6440c8dfe939b19b44e5c3f314310fe60308b1f16562c8c2b393b307f1271640c89c490a30a6442849c58d3259a24dcd1b116e923ce188837b16ce23ca4bcca27123b46c450943f3892a0fca48dcb5d002e304a45acc0f002e2d6240acb87002e2baa389ca61169916e607e8e3887e715d424683f30a52124c23d859f000e22d4a1f819106da0e842dc87131336265c4c689a5102a269a389c3530a52001c2dc87130b220182389ca0d144e286c50b8a21144a1a843aa80dd28da357c278887f0e2614ccb77874a916b15d41f985290b3e0654bc6859106a601842498a1510c70a6c51043f387e6218c45a866d11b31d9492a8a7a916b218c45a83f30cda1d94465d255132522d643183f30aea123445a91150a42124c1d2836d074219b43b292550f461e94393872316ee594495d92bd06d604a410c951d100655bc1548a4e916b218c1f98585116a0e542ba835306d656ccbe48136915313ec88743f388f60fcc246859110c6005c4548195241613ec4ca8a81150a28bc27983dd029a1d64ada48a9915222d633688638926218a454c3f3092644fa431ca21053a262a1f9c49307e6265414e8a8a87e70fcc8d8885f802e284a1f9c3f310a316441a9863c8a6b14d4593466d8b2213ce1a9806087e711ec1f98017144d0fce00b8493144a13cc3aa8017091a28844c58a1707e6286a279c29b0f69016e2b484f280af015c02d905e8abb2b6c2ae866c90932dfc00b8ae2908f271400b89a88eeb5a543ba47f19d863bb41708eb48fdf16aca1347d197ee2fea0d8c4af03611aee35d8b1e8f8b4a54a0b47ab8f8a5bc235dc7c50c7d19b658f8b2d0912198c4238755164214d494f466ba6661af2156c017055a0abc4d5463f8cc6211a31ec061142913ce2b68aa0897f15a425f44bd802e25e44d44449802e2894513897914190fe658f92cb16390e1e5308b22853f005c4c541e9934601ac54d40fb8c9619aa029c09300a100160168d6300a603ec00280f9020203fc14f8ded1c560964a7a88b4800b03ec0168d63000a005c0f483871ef2538c80083f91ff607e43658bb687f307a407d83872efa3de21c3c02d01f6358c0f181e9000a005c4e589cc83d303ec0168d63000a005c71596df03d23fec0fc8bb70d9640043d584bc83d303ec02985dd2dbe33d467b8ba681f703ec02981e922d64004016827f0cd907a607d80531ef207a410a87ef07f107a67bc805310c603ee715885f2dbe07a47fd8d631c56076467a8053097a57dc91d93a909e611a46f6822504a600a47ab821904fa3ba47f987e305de174c3e087b724ba112c07d9753001212149a9977283d338ac4658f79040208147ec8f57097a09f4224402d805a246c0f48e2b10a2538c800810f13a223643f841e9870e07a2016cd6300a61aec800802d01f204046f6844f1dc6034a016c6bb200218f40ec81e90d8a358c002801700a618fc0168ffa8d7724740f4463d83d238ac1c3c91d10bd07a648d8d6303d23fec0fc83870c7a538c80086cb149d0e1e029891b0c7a358c0f48ffb000a0e1c07c81011bda113c8d487d125e2148c51b438780a60e1c80086cb03f2001400b802d84ea3e7cb9087ef044a00b47ab4387a61a0c5c1c383a68c7b38ac42f8e2b1236014c327860504fa22a435d41e9923617fc31e81e9211618fe48d8201040a21220f4c1e9200118f667b8cf500a618f410283a707063ca231ec5dd0c7a18fa48dcf791582246c48ec6d300a5246e7bc8ac11ef2232c13b97b911530e0c7f948639582193c23792de90a30ebcab583aa90934e34ab443878c9e181435d838726191fbe12997208f7b16a43de47ed85ea3a7231fd519003217fc86c85dd0c7e14ac0d5864f26c653ac8b98f3c8fa3113c25547bd8b661a6a1dfc02f077d1ed6606801716ad1756082915c8ba716341a045a1a41e1ba481e4451807e0702016c5cf005a2192208c5250df61d1a0a7c13f029d08ce32a8232881b11ac83643998c6a467a158ccc1047a31aa119c75f3005034601f80d0840f361c6f284b91bd507c631a831d0425032e2f280ca816b60bc6cc406d8d1a5a82029c053000a3ffc00b8207016a07c40ec820103fe07f47fd8d630d9a08cc2e98ded048a040415887ef0fda1ed43de84511c5601b452c891d073101b601481011ffe0914ba9974307da01b2119c0b500a607c410381fd200208cc1d783a7050238ac08788d8846702d402981f104023fec8008fff040e1b6436681fd1fb2001400b8c0510be38ac13f8ff306763ef415f816f155e2e0a0f8c053040e02d40f8823329c61eaca8989b906fe4734980423380a602d410381f120020a04715951104fe0dfc7f941f1800a005c0f8860529c61eac45495132aba38ac2e98d630b4226e44e681f504fa47347ec95271fe507c600280171ffe33dc67a90010d9207c45db8bc11ff609fc14081f71fe638ac7788fd883e3400436c977d03d30a0471540b5840e014c05a81e9046618140f890df07061d948d8910f248e005495d95852ee907c67ab81f104da24749be8848846707a405a820700a64004119826d04fe0a047f98e2b0676017c20683af2c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27860828aa28f2f1c6c3cb49d180b636124e5c455160d271e3ad8fa2938b016cb9b48d58b6623524d8d60f187125ee2c591e492cb5d649ec4943828a47c248fc65b2a6d23cebcf91168ed3158450044d583ce13521a4c7690691236627a979291a751246d148b3929e2e92282c52928c111c62828470914f0db46b54899863243da443cd4f2665218e14e89a490a30a744d3481994fa0fcc4c944e986f613a23ccc83f108244843e5959b0f31204647b801712851ff65e980171629114e57680171711110622984408ff74344c4d47f990fe616444447b19702005c57244e98ff213a483291210a6614c4ab24775982e005c5b046bb923e2a2a353c017163519b60cc8f068c932d7c5e683f3141118f628a8bea82df2dd40b78b0e8ae3158c894456d895e1494bc745678cca02c4963455d8a4a1d1a054d24f015114669ea985a8a1705a4bf943f38ae20fca1afc571255a0d7c42044f1a0964ab225ec02b1e3112eeaaa8fae886b08ac7d743f392e621043e59127283d0a9e6f182451fd9016e278805b222213c41b6850b054e2b2c568805b09e210d425d83f3097a198c1b584f1086a5fac02d84bb0a160fcc25e85850936299c05887748a17016c27884350eca4954bf5870b14fa13c4bf5858503264f8225ecaa72fd616149f3855c886b13c41b6805b09e20a9c1f98589086a12bc88a85210ae60e941d0876524aa10743d187a50a161c8cb2892bb097a120423784692c7a3d3c7eb961d0ab60dac19b8b94897b203c25784a50cb2156c08e9435313242c43248708886b13c421a84ba86e3005c51742a786e2016c3b284f124aa12f41538487000e0fcc2b3849f097604c427885850a320dc402d84bd054e4f9c24383530ada18f44d186a7156518f6095863c86e313c402d85290e3a5fbc1b8978a8c7b03cc38589c717522e5c705456d89e20fcc25e836b14b9146602d84bb0eca13c492a84bd054e121c00383f30e5e14642b3d1150a4215ccbf585668a331d9492a93e7090e161424f85190ada488453e456d81e61cbc3858131173e25940958e0a8acf12648698f55074a0e84abc85a90b5a59f4b0e821903a20dacab7455d8a3228cc9108aa889e312ec02d80172d3d12f602d84bd222212f402d84bb07e60d4c2b384f111b20534058855d2aa616122aed5c30d56443c2808765044a16242ae44f180b612f49f384f10eca49545bc44f18976159c02d84bd07e60d4c88783832b8613ec28086ab01621d949f38225090e001c2c488b32af2377c2c285732fd604a424c90cd182213c22b3c05b097a0fcc3b2925514e115762b997eb0252126486686d309e3600c6d744bd80b608941f983730aee48bcc4e84bb00b646c400b8bd709760d4c1f9805b044a0dcc8d88811016213c40a680172aa612f2278d1b10aee48bc44c44bd950e15cc91792048977247402d4371873e1b543a742a78ed60dc49004181ab221ec49f840e19dca03761378ed480b719b4513866d01ba060402d82a707e60d4c25d84f10aba445488585850ace15b407084bc8adb26c459b8b3509121d5431f92ab1661159e8858b2f15be2d044d9875509123ee459c455d89760a9c0c9898a89e312ec24f898a897b442c51244bb81f2037415383f306a60db425d8a17143213c4510866301c2161486990cd06d612f2278c2a70976037450b8181141a0fcc50c84f1090e286a278d34b1042205c958836b142112f634c8819020235b206ec66d01ba12ec3aa849906a6288431f887f2fea120450d44bb93a20a9a06ec2a709320fcc59e849b13660db406e8481167103761f982a71682060456f835301ba13c4977853310fe0dac3fe96f0830319b402d82a7030206442048547229a2c6a0c0c2a70322445409884bb0912001c153849b00b6064420485470a8a445429483f306d6502c8a991790702042408693472f4e485c0c0804f063a3d3225dc66d054e016c0c891150a5212f425d97d906a6161451280e1142d12f64c582a706d60a9c02d819109320fb425d85292fb20fcc06989c5161512ee153819100b610242a3914d07e62c42256d331223e1d22224d1cd2d590a9e3368a1500b61124153986f0a5215dc90388628893289c224805b054e0d4c595849f164e15741f986ba8893218c24f82a687f3049c26b8f30854f262c14c8a1481c315b4070418f91a634820a8c0af0959016e336805b144503861dd85170dee4ecc25d405b81c20db4070856700b65fac4c5405b82a203842b383f306a6262c513849b00b628920a8c0e103224454c08940b22a6539c0c040e18ace0fcc1a98151031e0fe424d80e1240a28543b5891f06de0a9c90040e1944e285438a8311143211241bd91310a76038437a8a1c88932b748e98ae287f305442c88353089218f20c7c9b3135226fc4d7837b0e2a12f418889bd0aee23cc898839d133a1d7c29d85310a6e1fec07088170dd655c4b2e878882a3159c1f983531316602458d849b031e44540a888510b223d0444383f882a3063c90584fd02a215dc88a81530ebe519c4bd94110ca61e22428cb2b166e2d845a08b4d062231fa02dc39516461bbc28c805b21da21fc4449121106612ecb2988a68acf19b4428836b0acd1de6570877915d9159e1f980f910a2159c06989cb13a20db42b9852113c212645088669015e37fc6088be32fad278607c80d31032) (q (ReplayFast.packedGroup 6 0x145692594ad2e311306b838596881f3ad415f8eb6843b1494260415f8b0a057c095806b0b2218fa0afc585043a40e4420861d02be028c4c18abd06a629f4051837f2d82103a1f3c65d17d1057e0af8585043a40e441f83e70fe64e64569927715950f9e483815f843a161428a812b13062af40af887506a656a416e80a70dd60f9c0988a7d1d1245c43c584331cbe0c741d1919f28650f9e18c938f0b0a08744c19039157a444441f8b0b24ee2b3210ec585043a04ac03588750dea28f210ec21d01460f9a10ec1310d3a0f9c1b68585025628dc10e831d00d629e414b8b628d3b4e441f3d1110b0a0f9c0358bac87cf161428a806b07cd19ce93e827d26a1197693b8a788c7f04c40cb8e508a330a5c51444e7979209b226ed4851ddd10ce5c58e5083f734846f181fb1bf10e2638f923680d7005c035838914d9105669f81011b3d0e2603581810b2262fa039c38927ca1e943598a4b2b0a01ca10ed5a91d11040e4a7857b207a258c2e240ada5c218d4af785ed03863e2c00481d72ac1027e325869d043901ce82393d126b901ae04f838100d61d940c08073015a4d74bd88a7927ca1e94b3095850d660054bdf40ad830201ac04f8993015a216c42087cb2d9215941b58a57265614ec8e58a7c815b060403583812fde027c03989930eca2b2c9f287a5051e1acc5338a4b06d65c2a039c153013e01ac3b283812fde5b240c086c500e625cc4209127120e02b49ae8103027e1054219846b86ca29f2219ca7d2b2229c220acad12a5a2a9a09fc4af2efd040e525957c815b0dac40c8a5680e701cc04fd1b100d7040c056806b0702027c1b681530ebe0d342c7829d14f6216c420861d23ce16142bd97d526e25fec53c410380e602b61c08153013e0db43af834d00d606042c780ad15a6216c420861d23ce16142bd97d526e25fec4288ace815b04fc1c08153013e0db43af834d239a027406c834b056e0ad4a25806b0b1e1594235885b1082212c40b861d0f8e479c2c284af129e15ecbea84150cba4dc4bfd84dd14ea2ac407591c7004a2a94056810308660a540348661149e1e4418b81b7086d137614e813e88d70db49be829514a104fe04f81530ebe473403581811346216c41f88410c3a479c2c2858f2faa0364aa7846b1335027e04f8a7f013e01ac53e91cf14f5027e03581530302473406c809f134e2c2c56a8ad3157a216c8e586f10b0a20fc420853b0a6e1d4c93584af103e61440938aab0af243948e38a9f251a2ada04fc06b027e2b4442d884b0f8e1c5447088df030226948e680d9028a0e040a9856514ea2ad44318acd08fa2aa40568103051e0a5403484dd14d2294c1a9831710561c9404f81b924a51376056883f22421594c2887990a765f6a09fc18100d6473c4d188db11ba0d948e680d90702159409f8acb051e299c1b58a75156611f455384dd209a210414a912714a2224418b814502a61c94415886b0372027a09fc6c5106a1a8c1b597b9200101ae1c08153002e01ac1b697230ebe1614098834d146e04ac1b088751ca21bac16e81370fae1e2c72f93dd294d01ae0358a7d00d60d9427385910a3204fc1478a6a8a330e041b583a7063a2aba09fcabd0b0a0d941c08a5703021464538813f0dd65674448413f8a4a15e409f8021286904fe29284af02a615e482c98c3286a04fc4bd8a4a89cf01ac03944618a4a1e5cc2592f880e706044c9406b870206042c78145239a01cc230806b1c1a218c566406b80e611843908381028a0c6418485850262145409588750dd6139c566882d292a3f74581914b14a601ac69644e780e611840c0886288c30e040a291cd0b1e0d9455e85851c1a163c18c8725028a118429283812f6a054c390830917ea5c6442091270c7e2b3c5528891209a139c81a463fae3221043e581450b1e12bc390838106320c2429290e10e4a1184bda815317ea0fccc228a5d06d6027c38194af2f1d01ce3908381028a0c6418497b50e4a47340a981810b1e26944d3889b06ca1d5403985850a4a2fd470689991342567431f466b828a0e142c7852506321c84c32856d061106060c0801714de29b2273c3b9206d06064378181030f0e24bf7818d281e5b243b290231cee4b4492a93e5030e45b419294e70e460394a5c9435263656c48928672830329bc43783892fde0634b64866b0e5a139ca0b869f01b229e453e8a7b14e629c41b281808cd721bc1c497ef031a503cb64858f08fe054c396918909fa140c48385790cae19aca1a4a6fa19621ba483c5852232103a437c907120221ba483c907183229fc24580a30aca2c1c9d78a7d14e64a8c3aa8a6f09222b02583c18d07020eb4b32831d14ae0a2c522440f8aca16442c2840f08524e2a545c10f226d241e583886f002e2c1c5458a910d4615948e680d901d2241c5424b07acca30645834b2f94f20a5c5224b0b86ca2b52583ca57052229e2581ca9f25722a72576c10b033d207640e8d47047612e46d54ae39bf2378c3988e0295bb5c947ec4ac194e64d6c5384aaf805a54347bc82771fe520d653383f315a11f1639687c52f6113c62b184f08fa31b143e841df83be20d2551c1d910ad1d863128760885312dc21448d98a022362469c24511a52a6e98b8a6c8a7b016c29e42ff83f20bfa530c40520f928262a48c329403016c1d748498b0a2122208c71b0821) (ReplayFast.packedGroup 6 0x28b2238c073075d10a657c8aff23162c021d1ced52d76386a144cae715be2bac3bc89a8830f19ec81e91732e2d050e0168f7903b607947ab975d1ff5040e0ec8ed5119e078c5628d3e803b007400781a9035a583c067868904c901fe36b888080e70c3403982890632040c1b5814306fe11c421480a30fe6294403f86eb0746061c52685198a3a216c421883d26da29520c3caf916021c540c3447183260eaa214c1430206028c2148297158510a60a187f30206028c03f8289063210a40a182890206028c3f98319183201fc3758073061a25cc41f8843107a158423885188ac32b2c567851d26d911c6b3b927715a510a650f86eb061a288c5108a27103624621d1d7cb02850a26081814305120e8c0c9910a87475c8c23841238ce634bc0fc8ebe80ff050c081807300fe0dfc1d191710aee15ec2c281230852233c42e847382622732091c36b0f16048c4258259114d01fe1b581430ebe1a74a25810301461fcc0398831032618748b8878b0af646d4a19825308e6587c17482e5063201fc3218117100501fe03f816088e7050c4189171020615ec0c984719426057c53b432595d22d5c93b8b5e85cb158450742ab9c7a07947254103828601cc08182ab2f06263c14e8a4e8557040c4a7837f06d60eac0cb80730fb5040e4a7837f06d6050cbe5875f0d3a512c3f98073020616242bb917d2f065e043eb961f064a12bc2908b6d05560b941f085110fda3524a2b816191c207ac0b0432582860dac4a7837f020615dcbc0868d064a0c64098870d056e0d1c12997748207253c1bf836b0756050cbe5832528960c643af8073032e50ec2c791cd028a0d341a582210dc60bb4174886b095e15ec08197fb08e611c461b860a90d71b8c503870d27261a3440189e104d90c964a7837f028601cc1b593dd075645c42bb8197064a1f6e507806b14990c96192856b852e28822b0c15f149910a62b08bb087c30f841f284a4864b01ac435414388520c940c8814288530c943ed807308520c6424f8b2e88530c943ed97eb0b0a0dac0c996d9112215ac2c8830d00c22c2c4bd8ad1085204ac38a92dc91232244bf5830d141a289c1be88d08fb70c94039894f23760c643ed8a0f131e294452a8a292ce6294a4b1c59110c51f6e192894f23760c3418c87db0b220a544b1497b8b0a04c49a0496392c601824b6c365147d258e1b289a48fb7262c5118a25141a289cb29837d112e1f6c9d8494f80e624bc52243e787ce276a497c2951325241e6b88d69097234b2470cd4b03b6354246fc4472801236e14e8a789137467495b48798b5a0ae2435c295052e27f2425c1d1039e16d4235c01505710f9e1be89c2864b11ac19283e7109511ae50f832588d60c94035889088d70c94235806b144a01ac18685631446147487a947288d70c941f3806b144d0c961f383251096287c192c879064a0c641f38a7d14fe453c516432590f20f9c039886b00e60c941bf887907ce0dac2358ad5113628fa454c49d171d226e186837d15a2595c7f98c310a3a4db417482c71f8111ae235914f239e28f2235ca4108d62b4a43cc87911230c64509487987ce2894506886f144d11ae42d8843107a0c3458586f108d6137a437d79b144521ae5148a53229e2952431c36500c1212e0308365158d20668e78a408f4b5434a9e4737807a1ce203fc07f00f2352401282b506151a7600f80130016006c34e467383da07ac69d456182be2bba1f3d1b107cd11ae4b6827d2e7d0f9e888828980e60c920c3c51d0e6e21e48ac85950ac20a247b9414386d65052039d3eb242a12bc18b836b00e615ec3af886b0b121484c4497eb22fa3b7c437407388d60f9c03983811dbe28e2039c36b08d60f9c18b9215063a01cca1c83470442050c03083650756064451f41438a42256c2b9836b28964f9c3b2881910961e9495b93330d7a2794339919c80e70f9c18b8863242a1d940a18819030e01ca0a1c76508d60f9c18b836b14722b1c561815302860d9418684df04ee57a40c68eca88d70f9c18b846b1dbe29da235c46b0ebe48542bd8169095e0c5c1b5886b0b121484c4497eb10df212c5b6978105ca24bc33d825310de0d2cbba8155257662649e6942d277e0852437c5210b1212bc862923d002a43849df97c1042921ae1f3940888d70f9c18b846b07063b7c431c86300c111ae90a816908d620641f3831700c20d9443197eb0932124c24390cd21a627dc0798d7b1a4e04044ec486386ca2f9a40cc36b2896559cabc886b0d0606e4bf58493110119ce2b997eb08f63044440446b87ce0c5c339846b00c119ce1f38317242a19cc2b98a768ce71d941f39215095e0c5c18e836b1c6a19ccafc933314ee1484bf587a5256e1af44f2847b103119ce3b2886324290f9e18b885107ce0c5c18e830d0ce521aeab3886a8ce729ec437851d0ce521be53d86f114f921aeabc83ab0d0606e4b7c81968ce75c7c41f884320ca20f453d896d0ce5218e454884a87cf0c5c1f3885180d628b2425d437214650d21f3d2150af61d7cbfd87f3062e0c7418691710dd60f9c28e8a7a87cf5c7c41f884307ce20f49b68a7e906b3c14ae08e50903352cc90147d7a7e63f6a3e3c63f06d656da21bd5e10dc610da31fcbbf0c7d1e661b395a48c931924622469da896574a32ec26304da0884349463fa29e29fa30ec10f1fb5))) (q (ReplayFast.packedGroup 6 0x185443184288c2b10a400e828901461d2c568885b108620f441f801d0512028c1b580732b6e01ac3398ad50e2a1854454814d11011d2e039842906d656dc035865f8f8e28f40358818885310a431fc01d00e6134e0c98a008853287c00e828901460e0c1b5862b09a62bf42148ad706fa2c02269c01d0512028c512847194464ab4421883d0a3a1de4513428988e201cc9c7828908e229dc00e807309a518aea0c801c851311c4144815f00e65c8c9c78a7b08e201cc9c782890c7e2144315885a8c7f11c403987f3271e29fa2b0cacf2d1a2952144c4710512284a260d435286e0504182447186d6007403997e9098200742388193158e15843a584c12222218a260c5610e9618fc32f8471003a064c87f911115aa2b342608a3e8c7f1d2c2b0911100e60074238863f0cbe064c87f8a33103628ec33187552e322104893896d0eed197e3a5865f003a11c40c987a510c623445f347a58e96197c00e8471032615840af857909221e9456a8acd147e2a7493b96ca8f4b01cc0af863f10360d9451887550a3615c451686eb06fe08723a5c01d08e2064c50f865f003a28345138a21144a49dc2b196e9107e286c2c98485142d197e88885608cbb1e9447746318aca4a42315d70714f115ae2b58a0e8ac315841c1862b15a201cc1d388630f8e0dfc5bc462b91a22c5a2b0c01d00e60e9c1ba83af03260e0c304862b158e0dfc2b0462b80e60d9443186f113a61f6a304c8d1142515860398a2d0f8e29f206fc71f2cd9036e06d80df15c1149e3ee8837029108462bd964a803b0074039938f0421137e907943c867b515ca12826c851301cc9c74211867a0a24108819113860074bc188da85130a2421bca1300d629da19fc06b13150cf600e833d2f0629e414e8992867b05a4144c197042301ccaaf801c831f1494c3240bd831e03fc0808d7a80ff491461f8c2e803b234400e407babf210da00eca7d11a2007202bc6252e090076435801d00e6229c294876100f6015c31a84930c56535c04294fb21a64aec0eb821680af01ec435801d114e01cc3b08a01032214a402d95b70b121f5c02b84af0ae61e5c03f90d3219a48d4252821113621c0c82d85c5036e107cc4996c480ff01cc3cb805b074e56dc2c4847b20b201fc35f81a925f253a482d85c50aae0cfc32f4057914e01cc435805b003a1d8402b8529140201ecadb81910fae02f414484ad026216141d383750dee149cc3e87f509be58447444289abde18bc32e40bd8ec25f7c14487dd042206e40db82512156416c067834f003661f415c871b0e95015e05e8073114e21ac00e805b074e1d84adb8a0103221f5c03f81b9035211ec9a78575026216242b08269087619f48c0833d00ad1586039886b00b60e9cadb8a0108f64d3c35f813106761fd471382811fdd02f6453886b00b601cc00e83a70ec256dc50081910fae01fc0dc81a920b615d42c4825f08f61afc1289535087a156c19e934f0262015a042cb9d0e9d01fe2ba805b0b1257bc317807f04da098c8fc843b068101fe2ba805b0b12113c21e8265035a088419f918080f721ac00e88a700e61d8402d83a71402064429495b70b121264246863920a61f5cc2a95ef0e921c6c0dc81b70e1e171482d8573044210742408269269e475c19e973100af1fd471382731f250076039886b00b6229c2c48057003a18ac03f849900f606dc4d485210ae6253c4ad8493266657e4a18848712ca5b1203dc073114e21ac02d805700fe126444885610b12084caf780bd043201ec04286070c12221c36c9297259e2384344859b090e16148db85fd9a1a33f425c8c9c80ff21ac02d8057112201cc45385890c6e01fc2fe84af0ae6124c24386d7219a46dc13445fda0f604c438585850dee149e47a900309cf0b44757407f90d6015c02d84e7092601fa273c86b00b62244039870b0c610a26bef8828810b02e41314057851221ac039805b114e56dc2c484e70a4e06dc4bd84af0a42253c999961b010a4aec02b9617042e11ec03190908a4f2764273828900e6229caf7821900f6221c94b900489cf0a24435805b114e4cd427381b90c7617ec2fe88e112f5139e4ec8289266a21ac2b0819100e6016c27385750c621484293463182624012293c589095e5104867967d2c6e00549e644e7914e01ccb0284e704da0024bef939a851321ac2b0819100e6016cadb85910a4e27642468481269e218c35f8b17051222ec71b8e310d9629e2293c07310d6016c45395b70ac206443eb85270b12189c31889a9095e15cc98d905b139a2764246848114c246dc20e89192ae12766435807300b60e9a4e6c573114e18c402d85270b12123420e865c935321ac02d897b92f6284a4c7c0ff13f10216042986c929f148425785892882433c00a811b257a50b410b4919abea09a2273d60509cd2386a2090cf0236417a435c86b00e60dac9d148a7914e294c470894f0b2224648e88862929f21ac48c806b114e2932497c579043924664538a0e91c3229c5224383870601cc61348d180e62efa453c36b125e0dfc448c073074d2206832837d30ba5a42435c1970ac120c6956883f22425af494e4779862646422b0c7790ac1206e0398ac90fb718fc520477986fe20c234ecb5b2b4e2b9a2b0c07314021582339c06b00e628a43e38a528ac301cc1b590a7142629f453b80730f8e) (q (ReplayFast.packedGroup 6 0x513424b8841224e4f5455596f1149209140fd409586fe02541d3438594aa1d542788a50812b01ec1bf91d1028600741c2809502ba182204ac76b17c602541d4c7fb22ce5cca1c2c07b092e01ca1b5c3310c410a261b1802c841b1474378836a812b0cc432a8301041a1a6a03dc591032e0a22039c07b00d6007450891d100f60ea418b80950ed601ec2c88c19028605141d48317070a617c8e68153003a01cc27d85232bfe27bc15a833502a21fec10e92490ce615e4255415181a604fcba040738ed601ec03585911832050cb8c8841224e0e141d483172f6a00740aa81e9036215e4039815109550ea603d90cb00f601ac60c814308e20fca0f4d137239a306400e948701a60f2c84c407b803a01ec50891d103d10c96af0867283d31dac0a181e90c560ea4289944d107e01ec1928831144d0ea632283a88c5701ec0a191d10c3b11c4507415d875a521c0888d1c80f707a40a1801d00f61ce441f8841103e449c0ae852306ca18ac5328a2b14b618743888a5d08fe297a0aec01d028601ec39c88410f9607a40ae874b14ba0d9439c8841224e1a723a5c01d0ed60dfc18b97b512b612bc2bc81b12c260e9c1a9874b024e4584485896b2bf242ac3b382b730be0d4428498028e974c648f491cb16e11ce642d8a668d3b1874315c6f114cd18763b9866314c901ee0f4815d062e1dac1bf81430c56191428995ff289a0ad4420912727aa01ecaf0861c8ce751644c2461d803a49241b38d7f23a2136c2bc8aab0f3a5b6c3788c2480f70c5c1bf876b0c8a57fc15a84fd09f60e9c18b837f21065ed43b5801d13de47443fd861d022248248b3807a8cd746d4af084d917561ce2322c37f003a191432fd249036215142a3864909b2203c6bf9031023e4c7a324d5f92bc24f249d583508c8b00741bf83172f6a055431fc115290d01eeb99807b2a5118ae0ae83a986fe159a0d8d2492da105760a1815d23a20ea20aec1e9003a16441b381b102ba0e940028163b07a2df20aed1d102b9055634c857902a905760d8837f03d2158c00e83a702ba13ec27e851320ea27bca2688410f96449c0b181bb10c206f20b1c3670ff6029c08881631a3a14ec0a696e516d5057600e892702861dac0d881e902ba1a64a4381111a3a182652a91cf14a1057600e89270ed6050c4ad837f2f6a06c41b381e90af20554a4380a70222031c0608d1d1a922954c2f896b024e05743e9888b0f3a293a0aac95b0f92310ca218c11286e50d42e2905b02aa19541a841b182860d9c3b58563003a3c140d885130a46513432188411e2a1f2c322814d02c60914a9186091e3106c665d801d124e3b1411e823f044e367c78c8ee53102115c19b81b08c2b0cc426283008c1351f476240b5b05e523405a41e9a3a2050c00e81e914220ea600e835f8c122dc48e78b7283d316440cb856303d25c644c5883f10820dfc893835f062e0ea41a9869d2de6289a1afc2a107e507a60a18591032e0dfc0f4852306be159e18b83ac86bf1dac2c8819706ce3c1400e89271d8a08fc11e82271e32367c77298810f92510c22b915f01324aa20f4c591032e00741af81e9062e3be416b82d905823b147288eef0853047c6bf41e9811634fc37881e914a105463b586eb08520f0c34c80d302a214563788b3e885b0b5c78e4429b04626ea1f9cafb055226aa1afc3f30a761d5432492ad10820d7c893879914090fce1b38571220a146c60e83f313d50876af094431b5d050e0a1866b043a1c8418c814321ce1bac8e8882d06fe0e0c1d383530ae21d5451343838a36285a144c37f0759087600e91d1043a1824515421d8e420c640a190e70dd61494c3291d108520a2c52a4143828601ac5108143070a01acb1d85250e420c6400e8289161a1a8c1c1874d043a18342bc851516090e0e00e814300d658ec1448b0d0eaa0514292838506321c8418497b5310e1bec1c18663160a163c292815317e90a2614486eb2b3a59c21c1c5630dd656743b84143ac7600740a1842d0c12159c1c14609a29e29aa2b3d63b028610b40a6837f0ac60d9c33285672b3a1e64b7886eb125e2aaa216ca3b003a0a44515442986ce5674b6d438386ce05341bf963b159e1d54b518aa50af20874375842d0ae2268428d84911531050e00e8a0d1422050c510436b8eaa15c20a1c66506c6050c51342898a4a43ea0a1c5630f5501ce2b1807306c65744b6d8b4280e72c245868b050eaa598a00ec8d1028601cc31f801d0512028c5f34073828618fc039836b2b6e23444318b148287050c00e8289014601cc1c184290c6a1d8430a88d130aa18240af87971272172a304c289003a028c58c442986d601cc00e82892b6e18240518ad10852007414480a30e2a2a74952848b1569182600e828901462b521c1c36b0c5601cc00e82892b6e050c05186090c6a4b843b08c2730aa1bac1ba86150cc2197c1c1815f0f8e1e5c48a85ca8cbf158c3aa87f90ee11856039828906d600741d786352b6e045436c8117091609a4a7295608c130dac31580732b6e197c1b5862b141a21bc1c144298512127400e438386d601ccadb8a26828723440a1801d051218fc0518be70706050c431863f1629050e0a18289003a028c4688a7c8287182414480730f8e10a4468815f0a4a612c0e8836b00d618fc1b2814316c510a631f801d0512028c30a8ac70706) (ReplayFast.packedGroup 6 0x7c11183b7096216bc28a932d0d2d145600e8011003e033428a4477a7e6158423b40ad8b7a007400f82230022033428a801d002216dc2d781c30ace0c7431a80ad30024baa2b3c0110b6e006404181d30dae200c45b45618da6145228cc2230a2b007420580110b5e070c6d744c5adee11f434a42699b8609a4205426b91da227415788f884b30964926423784d608dc20544ab8eb2461a253c4e906f65b72238d7771d89108e38a91a688172844205842314d24e74431442388161dac9008a628817284400b8a5900aa295a1fdc05b2db10fd60cc8ef887531d5443e4173adc241140b9435fb09208a41218fae864b0fec205851086272fb400b8b3a85db0bcc1768346861301943f64303835a4e1a172c34d05ce3b62144cb65002e2b5a126c2552701091e39581fb86120ca418341e980d601820b0c5b31572108a0aecc672a5505461fa965e826f2cb41be8ada80f701ec12482471b3901ee6c9824d1d8101ce1148d810972371202ad1d1005a0c5c03d402d80aa0dfc016836d003a523ca3e86c1132250ca02ac01d02a2290c03d805506320c34016875f01460db41bf839502ba04dc2bd80730f1905767628f05106a0b0c39b8eef05d207720a8c07b06320154016836d06fe16440a894a3178a04440ae813105ca5dd4174816082bb15ec9d48ba082a33c1c762815103665eca0aac23b04863b020a8c361061a07a475c8a51047a216c28c884105c23d8203dd38f005901ce3758a110e72299c421883d02a100b602a802d00e630641bf815d00f6055418b986525c21494c3e95fe82bb01540168073183201ec05a8155944a2b5451f8ad1029a216c440883e816b0dfc18b83ad0c6a387a03dc01d00e629a41488acc805b01cc00e8a690b2201ec0aa8a53016a60f40dd947d222601140ae8dc30db200b426282411a2902d60398155016a294a0f4c36103663ae20aac07b00e60074534837f074e07a4a47947d2226423436c87490c2a294c0aa942283d301cc02a8a5306fe0eb408b8d1c82ab0c4c568407b80e60074534859100f6294c0aa983d22260574002836105462d620aec3a503d1055603980b580aa007453495ab074a0454a51407b80e6015400e8a6906fe02d41d38a5300f60554c1e9113211a603c0fd8579144a02c4554415586fe0e9c1d697b5003a057468e8155022213ec27e89ef0ff502d600e97790e420dfc0398055144a057c5298525003a29a40ae869918861244859407b82be289202ac055062e0a2202ac07b003a284405a801d06da604c00e80b50ebe0db41bf8591060650ec1a68197239a3d1403d94a300aa48a40b08a0e860762ec05a4289a71e02d603d8073144901ee1bf8073003a1644035819700f6463c534407b80d616440cb807b02be12bc1bf801d05120db43af94530af61e3c0698cbb26fa51f411980b4851301ac2c8819706fe159c0398a53054226920a8c51d26da158203dc07b06fe01ac2c893008287366411d8d9280f701cc00e836d14d201ec18b814314a501ee035807a82870a841518a0280e7050c00e807302be28420a1d1d100e616140af90391082449c51386f706c65b6a039c14323a201cc0a8801d06be28420f4cd3f03f23c520b1c1f91a6d054600e806b1421025641380d280e701cc8e881430ac61dac00e837f012a01ac60c91cd131605449248163062e1c94ad881e90c3a0c942899075109a26d4304944d08fa25444208817224e0a2433480af263a5bd2144c515168507a60398317003a49241bf91d10286158c3b5859106a6197c28985232bfe41d4a2682b50402210433991270af2129c330945e82c7007492491cd226e0dfc49381bb037a51f488980090b52074c83a83a50db24a54192415182a202548e6801d0b22528c4bf828882a3025489b91cd02a63064035837f23a2050c00e83a50e4a058c0f494872bfe0cd40a8416386a61daca2181630606034c3fd41638ac61dac3309443094e0f0c44483832dcd02561bf807323a2050c2b1876b003a164404a831708e20ea49248163032e12741c1944d107e210489091270956182419284972926254451385158eaa158c1b196f52db619a428a44aba4921dac1a9865f2bfe0ad4af086730af2129c3348adf1686594c59f44a7ade21dcc3788b5e87530dfc04a831700e6050c00e859102c6065c9be863f0ed6125c5f183a906070cc432a87eb2bfe1a6c407830288e301cc04a831706fe47440a185630ed600742c8836702c6065c253937d0956125c32f8513289a21043e5912727aa11c455596db0c560454b49462ba39e0b6498c8b928c3b49240d885450cd50c961a39433056a0c92304c01d24920dfcaeb800b001a1fac1a394330649129e2c88163032e01cc8e881430c7e16440cb85630cc2125c238884110b62b4c51e84a7154d11c61b3847089e312bc2bc80c7221112ae924833706720cc432495ff09b2203c818822288e3449c9ea96f115550fce4fa8dea870b0dac3fd416386fe159c04ac37f23a2050c04a861d003a16441b38385032e0e940b1802c870b0d9c2578563003a0e1449381bb291e144c0229459289a15e4420912727aa2aacb7883cb848a367a1c2c367003a0eac65d8ec5044e08fc11e8ee51e320e146cf833706721bcc8618f9c812b47440a1861d00e601ec8e88563003a0d9c04a8927307a06ec8898513008a)))) (q (q (ReplayFast.packedGroup 6 0x16c324804328d204c41e1915b09ca04b427b84fb2cb26294763910f075a520c0c68111043234740164649803a102c10d87fb22be16141138f671eba12e472f4645803a1f241d9840b249242849dd97690c12161431d822b0c7f380c4af8df48c773ecc73a84b91f4d187666a822b18f1185609897328c1315e4c60944309b5170e021812d023e18822e0cd97081505f6a0b88c902fa40ea2dec2d9059a51d22dcc22b115516de87381308b67503c194925e8b63001cc2585ca8b07001c62186950b7e193c8b4407b80f6160a28ac22d0a2a0afc4694515848a36fa1d9c01d0766016c205836d0a290f2e00e83cb08151586a1184c5057e15822afc55f0b623ed41668fea8b63157c16c82bf1f9913166ea822b1f110ece1d998811e310ece1d9988100b60d4c00e83a5098a3fb42d88eab279640bcb7e90250b5a40743a482c10e623f3c81691b100aa01845a845b1803a102c16c82bf204a3f3cc458331086a37fa262c36d003a016c21384c5081516be00e82450815159e15f8dd48ac362ac738455f9d5239ec1608e848a332ebc11e8dd48767620402d801d08160db41d98515884e131602a84c4876700742058f63290e089c7d7833120860ecca3f44c594f2199c3328bde89770074205948722ce54a419884b1b1060b543d6402d976600b438b4477899e15fa1f8c01d1b5e102a1dbcf272aae620a1dac3a51dc10ece16498a884d72ebc72f82bf121109961d2890e828f31b479b81471bc20b2c6d3424b80b6455a118c2311e9506be00397e5001f06bc00788be84471a1c20541f1861a439a0d7c017115d06ae7628eef05963c720b2c19908e104d648688c281df06b40d4960f279e102a010c2651a06102a007c0ef06da0084077800f073e06a40d581351d16245a09ac37f001d0086007837f035203bc007839f0356084c00e840b0b7e16c40b286350d2a04d2007c01d081606a40d5800f004206bc0f88165926e170c2d8870902ca24ca0d7c01d08160a2c48b4021804203ba0b2c1ad03521bc47d982271ecd008602d80551199003e00e840b0b8616fc0d681a90042003c2d881af0d2a3c9c09a97b506321c2464082cd025a1eb209ac1ad035224dc53c8665097503be00e840b035a06a45e240cd8b525142058c00701ce485c01282e724bd02b67c9822d1fd901d6a3e81bb008a09a2011c05514f1007e003878b019615dc2949786800f001c28a801f0a3223da003c515000e015445e4007800e14543f98019803a102c008c36100c1001e28a801d003202b41d980110046001ca4b85791311001e00e8019000e16f42d780750af2131203ac01d002216f42d7869b038618aa00fd8890033007c06680170b8202b42d780b10e0e16dc03a88fb003218ec9b39020803300642408006819b00640038487019a02c44a4801d003216f42d786951ee2249409a40cd819a02b41c386ef11b9033600c8007090e059406685c1015a16bc05887070b7a24fc34980ee82cb3dc400c40cd884a007c00c800702ca120406641658b5e02c42de86930b8202b438380ef803a248c81240cd815a251c4a0893d23ea251200fc007090e006605880ad000e03340778165003225244a38941127e1bbc773893d090602c40668019129202b44a389410dde059449f85c10b5e1c1c2de869322ea251200cc017016223f4304824b02ca03bc00c851d000e513441f892b22420ed4b47896080331824077824b0a3a005c111800704d6120c2ca883f22420ed400c807501de007c77396811259007eb408928803303bc05880110046007c00c8971315a3b9c4aa43b586f249c2135c609000e1acc34f824b002e03bc97b88fe849702b4125829b1301092e07780ad12d205944ae80b1000e120c4a989871dcd0596003847d02c9088e058855f0ac625ba0b2c42502ca01d407780cd016202b400b8f0b12921bbc4a34075816202b40088023003e006447e88fb0dde01d20b2c0ad019a02c407785c10b5e1c1c30e826b00d6066c78e40ef9022033606680ef11ed04d62e080ad0b5e02c43838987204903be28c80cd803a102c058815f12fa0d9c056897701de16142e085af0e0e004401181350386479c095882f1cba0594442824b0ee502c6056847707e2005c058897702be251a058c3f1002e11dc1db83b501622044482894d10b620fc93b95a7128a408c25840b187e211dc1db83b5003a102c0af80cd014625d405680070b7a16dc2d7847f090a256434b94970c76350433380b11bed033600e80110b7a007c06682230fad0fc623b83b7076a0044011801f003223fc03a88e511ee0fc428cc05511d50fc69ca889d015a23ec47683f122721a7c08789c088ef0ed42b090d5076e1f5a211c5b91c050ede211801d003e16f41b6875f076d108e21198951021108e1da80110046007c00c806b11fe01d4056806b11f614744769039108620f421143b588ee0ed400388eb2bce11bc8e64477876a1fcc47695670b650ed63f980171c31088e11183b4876f088c1c08f50876b001c1db83b508ed02b630a801d003e159c2de85af015a1a5ca4b85188c570074a43840a815b02b430ec47f000d18562b388c10c13005c2d9c29b11f1159e81180ac8ac3121c00340ad815a14564608017116112c644e8017113d02b605685bd003a007c11185af09621a5428a44b1a22202b43eb85bd003a) (q (ReplayFast.packedGroup 6 0x1eae95d949a8f4f1e9c48745b7803a102c3d285b6897712ec7a547a7a2ce1f323d2c32b075a045431545b79b5e459c3d644f189e204ac572812b18322c52278c12b09e22e8c60c8be689e300742db840a800f001c2784211800e084226fc00709bd0c0e0038302830f001c0c340c3800e030a3cec0071135118600384608b43001c2d04799800e51aa39dc0070e75190600386408f27001c8b44779800e4bca3bbc00710250f6e00383da8ee7001c4414771800e53a2036c00700d91d9e0038f2c8ec7001cc484761800e45ca3abc0072ff91d2e003891e8e73001cabc4737800e4d122e5c0070b951cc6003920c8e57001c9bb4725800e49ca38bc00723d51c4600392a08e0f001c6bc46e5800e4712360c0072e351ad60039180839b001c0e646b3800e587a34ec0072b151a4e0038d488d17001c97e4687800e4de2335c0072155197e00392168cbb001c9b44653800e1ad2324c007241d191600390fc8c7b001c88145fb800e46722fcc00720b51776003868a8b8b001c81e45c1800e1712012c0070049134e50991cf14f904ae09597eb09a6485400e840b0516283a095c01d08160d84bf585850326016c098812b1c8915a62b495728b6f0d9c030453f80222d42284c1f31d6d141e00e938086c700742e04357803a528c205432d86c60d54595430f948a0c3c536408d96f6005c56f404f865a0234292804e811b141c046802d06e609741ab404f800e141c2f2832d001e1bec027864f01be1712027c08d005a0dcc12e8f21009d132e25787930996582a027c7a7065a12bc046802d06e60974a948333066a013cc60879319da332c16a8c9e809f00b419685070df61794257808d06e6097412b82610d26194c28497470a7e013ca94805b0a2e067c2ee404f80b654a419983530a2e07a42db91250a1a013c2eec5b3226e4312027c10b009d143682091cd2189013e007804f02ee14342dec10f031505de00385110e7605dc82845b78e9e143c390903b0316042cab4856a8a2f0664a624509805a02341b9825d2a520ccc283832d095e132cb05858f0b79103e2848893081d14267208e43057a38ea283c08d005a0dcc12e9732865b0234016837304ba5ccca9482b58bca5c4a046c08d0261071602d8353002e19145da413f8b1a1d8c19691d68197076432e408d800e04fc292808d005a0dcc12e8257001e1d2420880cb0e9e141c3909173205a193c28b81c4827f0234016837304ba04fcaee95f50c4240b48d882b527f2532215ac2b52bca3fc445a86f10f690ad631082b5098304b4551803d0432363c6e48bb882d708640e9413f800e00b41b9825d001e04fca7494430c420ca41998335205a1cac2bc84c10876519a09fc02d06e619f412e85b50ece04fc0b585b5005a0dcc33e825d00b61d9c09f86b90af2095c21d84470b6e259c3108509023e1b9c1fa45b78ece12bc37184770ab6145e196866a827f016c09f833302a611fc25fc19b0cca3be2046c007011a17e432784bf001e17743f485c4897f001c04685f9001e177432785c520b6532439184bf0f464d7c1968329027e1c2c8b244bf800e02342fc800f0bba193c2e287230b6e001c04685f9001e177432785c5048f1bec098408d8cbe4494b9782470cbe1b8c016837304ba095c1a9866b097e0e2c0f482390d0e449425985b50eae40fc38580810a4602349cd44bf805a0dcc12e82472bba197c02d869d0dc61bac21285b5024e08943308649097e40fc86d83ed0bf6124433244bf80b60d4c3cb86390c7a01845a98b5516922ccc28b84be8c7b1acc31e86c110ea2d32360c773111220cc9de8b4f225a212231ecb230c7a2cb425f8b2a8d67005c78589830c7a2e1c95c84528c9300b4aee84250b6a0d4c86c86490f2e1914030469d8b6a076486c86878f2e04c2335c66b0ce73f7c1388f928cd710b415e8fd104ea3e32332c19b09b9197e12395dd0b6a00b41b9825d0c421b942db90b92cb117ee7a589211fc110b679a82751ec9091e016837304ba091c816842d0bf61882322c0171e16260c5b245fb800e00b41b9800f29d217ec12b94032df6133c443972f1b6e0cbc19686448c93016c1a98ad715e22c0457f912d15f119161c9858f22dd10b60038247205a1774016837304ba095c007960320b610b41a8854702a61884a2196fb0e8216f6016805b03321912284d15b0a4a2a6a216c247205a00b41b9825d065a10b20e2d403038a5bea216c62128865bec3a084cf0a11091e016837304ba10b4197832d06521884a2196fb0e82133c1238509a3ae11de6768ccb057a337a123c00706e6097431096fb099e500c00794e90bfe091c284916e885b10b4016805b2d0206641a981e9239a043c11c442d805a0dcc12e85bd085a11dcb7d442d9df210b4762447780b657d43a084770c8b00b41b9825d19763be476291d7057a0ccc77745bd800e0974112800f084a53a42ff8247060241d4281850906660cd43c98131096e15e4a1b8f0d1d8a040c35b45b99cce16f42dc407f80b601fa1c2cb5506fa2b9210dc21b1bc20b2c6e7421b857a0b5c6eb402d800e00743e483b30816003c016944325165bec292864f0ca2195446a844f0ff500b61d98645005a086c310973306660cd4198946919ae430a10dc645003a0e142054043999608f463d402d8766191400e840b04361fec22a84571886) (ReplayFast.packedGroup 6 0x343a438c44b22dd21be37197468f9b016c0cc47b985de0c7a38fc729061504d609a8f3f0e3e3f4a3cdd0111eb60b8474b46858d0a3b123aec3290bca532482495eb00451c7e1708e7e8d4302a4592469780b62da40548bb48c7b0d4c4c18f0a894f328464482c919490ea66518c8b0592329a146cf8d05963eca0f8cca3047a3172054c0a903e20a341b74369802e28720f8c017143a07c400b8a2514260ea48d88a2683e3005c02d8a1e8153016c0548017143d02a600b89790152005c1a984a714462894007836f06d221ba054c017072a02a45118017142646c400b8a130e420d4c0f88a268b3b3e0479282cb1edd14d676b845889d71c7400784eb0df61ce476d863d073e167228dc72523260092278c8832f610d26590829b168905f642f8b0e82d359840878956825f0d2446040c188fe030424b86be818305a424a8497004604bc00b806b181605f427980c106ca40020bec6a1173504be24b8023025e11fc446412f892e05a4097817d165904be0608497004612540b4812f164a13c423f8b210a6a146c2488b1c8a6b158c3aa8595107e4484977879b01b24a02278c145161d04be060849702d213c4011812f107e158c2c98491142d13c624a802305362c92060c4950182125c0b4869700460a6c595434d88fe1afa060c4950182125c0bec29b004503060b480c10eba2c92060c49702fa05a40d4806b018214c429b8753078e11fc76b84f110a2216c006834d1ce6124438f434d82a61e0c76c834d07164312278c02300d611fc596857d0f1212443758b1d0e3e43cc4598b28818305f40b4849703520f1c76b84f10182031c39287b889e301ac23f84f11652530c1fc81311b2208ac73a44f18a3a2cb429a8b212536225444b882522b2165429784912aee2c720c0c24118f105f61e3857d092e22043af932d08fe140c35f817d0f1a1e3c67a88272752008c6848c9d18f2056c446417d91020cac93f810f02f905a6c35847f092e05a427881810d7e0634011888d1e351c7e38f8b2516422c7429a8c1b20711ee60a9810903051c7e591806b17f91c6e27a84b30f991aee3b087b887072c541c18b19289a158c42091272de22c6a2cccb25165a2cac1c187550b311a5e00b806b18111736add8f0489ab17341f784d48a7337646c882cd1c0513a629291d6873b40e437b8af686f71a5c43841718a7205c20f8d12d09d20dec37581f107391a5e3ca80228b631c6c38f86490b8a1e42011c6bb00460062112c2250d2d0b8e11282e28b0708942c1440b8b62102a03ac22500e90cf619e840a8423084420543038606102a0d8c2250361030e061840a91bf237c205401d803a102a3dec2250f7911061128440921f089496947c5844a1f12486c225132116862d0840a812b089404a4233844a08ca484c225197d06fe0df840a920b0894bf34427844a109a3e4c2250f9123fe112902e91fb0894a4048fb844a4aa2094c225025123e64ff840a8ee71dcc20547718ee2102a47bd3dd081501b6036840a8fd708943f548f5a916102a476d3e3081523aea02840a91cb0894943417f844a05fa470c2252329237611298ca91b708947cc45f7844a17da46ac2253161234e11298b291a3089462948cd844a5bf2464c2253115230e112939691830894c0148bf844a61e245ec2251f1522ee1128f82916f0894c5248b5844a4a2a458d51f081522be1128f448b97172c20548a9844a5afa453c2252225227e1128be4913b0894976489b844a4302449c22517c5035e11280d691234c24205488b844a523a444c22526dd2216bc0840a91070894bb14881844a4dc243ec2251e2d21d611293c890df0894b33486b93a2102a430d64d0815216e11295d690a30894b114837844a4f6a359c6b308151a7634e840a906b08946724833844a334a418d507081520be1129294905b08948334829844a51f2413c2252795206e9e9840a903308948b34813844a4322408c22521b91fe611290e28fd3089484045c58b8a102a33ec67d081519ee33d840a8faf0894818425d84ba102a12fc25f081506de0db840a838708940e1426184c2102a12dc25b08150dbe1b7840a84a30944205425584aa102a12bc2570815094e129840a849f093c20542218442102a0dec225037906ee11281ba8cef19dc20546898d12102a34cc2250d311a6e112869a81ab089406a426d84da102a133c26708151a3e347840a8d1b1a3420541b98372102a341c6830815098e131840a8d2b089434a4373844a0dca05fc0bf08150316062840a843f087c20546918d22102a3aec011078f5f2c20541878ae6148402d84d70e02530c5b687d704961e2c025875d088e4d4c0c383c68fb70514b4244df89be102a3ebc05b29421c14ab844318862480c20547d380b61c04a6194a12fad0326064840a8033006451047cd8d161d843a647cb8aee1e4234bc4990d2d1f1e00e840b06da029c3dac7a529451eb612082291a2d1e9e38a9446897712ec12082431be237f425c8d8c8f4b00741b6981280e7372c0398207045639ac25c8f948d2f123434b4073848201ca069c01d0766028c06945b780c22be225dc207048a3a347fa84b91ff905560aa8f01047e3ae21dac4bb003a102c3d283b48977007420587a50b6e33a416a84ba8f4b1e943d383a5003a102c11f8f188f4f0e9476245b7803a102c2db83a50f4d))) (q (ReplayFast.packedGroup 6 0x19dc007801d00ca018c91881cb038e172c19193150a961aea123c035257600e400e81a3064e1ee4397803108161b1412b8c7103a617c43f08d54806300c40d18035007a54cc12381a104ae09bc1464247834209742ce4031806206841309586836b347c1658d188167080c1904031881607b407c81a10b9e00e436282570062536443287e3002e1f0405980930519068e12e8621034300e40d080350d121d4412b81a30da640620d1c2751f4d06860d184e90072102c2e781a10446095c1d881b50fca1fdc12385f3213a53c439783ef2666510c36d88530c9a356c7c6950f057a080c7c9424789d206d43f1880b034600e401a94030816183433b822304ba0fd439793330e160a1c25b8247077e0c221fac4e9036a1f943fb81a3007200d4a01840b0b9e183433b86c504ba185c30d85f107de0a1c12383098da63f446b782bd04063fba143c58d0b161b0c685424783a6074421183090995068e2748039006a1a243a8840b0b9e095c1308599048e00e411194430db60974205860d050e084c00e84e903b600d434487510b9e095c36983f5061e3dd47f08f931fde0ec40da864d03450fd612e803500b60074183811b028a13041fa4287807216841118683264a00741918257050d168601a840b04c2095c01c86890ea213a42cc85cf048d16662e788550fbe06d4a6c8db904de3712123c72f00721b1400786170be2091c2e544e983da102a0edc223001e1dcc0ed44cb801e018c02c821908464384bc786df0b95108e00a8009099204ca205c0530072095c3699757203d0a1e143815307160d42029c6d7007100d626580352f1a108a01ac0530072088c20596fb0dc216d4265872f084619dc362825704ba098400e815306a20e2ca94874309d216642d080f9006a3cd413a8f6509161b0a2ccce5f1cea364475280930062077c7748e650fc656b43e08d2d020202ca274c35303d1102e01c84cb001e014c37d85cb0c3e007412e822308461494a0184e908160c7cbc686610b4212741a981e90b1e016c2388599022e085487081792cf20de458d45a180b6067c23844e98b1e05141c588f28997108c02980390d06088c12b825d003a4c940a9835107160c8ca94442384ba0e26238834d80b600740cc405384ba04d2027c6830b9617e4374403987120d3412b8353003a411c01181e90472097402981350bca03e41a981e90822013c12b826100721d0c21184cb006a3a943658eac899720047af44238d7e11fca644035806a0b247c68dd91f92024c9eb8ee888231e0c09a43898652016c00e8411033e0d340278389247a0ccc2de438980a6095c12e879b04e23cd41c48e7488230d34029804f04ba0e0c342438985c23eca1c1d23d06660ca40c2434d80a6013c12e805b003a066465d84711ca23b141708f1d0f06179415a86e3066641fc19a8743099618243ae432f85d2212a185c7f12a8a393a029c04f04ae0074029828700a60c2c3908145009e0c6c098858f0ada095c1c58dac8617014c027825706a6007414390cb03d2014c00e8257009e0a1c865802305362ca400e805304ae013c14390cb165a1c5402d8b250046163c09884af061a003c1a9820d230a2cac58e87830f0e1a3435985230fb650dc2d0428780b60664772819904de09c476a82ef0cd907ae1388ee4827f2b5c0548af080731e0c02780392be904760f58cdc80a7013c007801d02620c8c18f852500a61e0c348868d0cf6530c3b0804b258a1d1a029c04f026200741918525050e4aec007805b027e151c08e866b02a65d5401e819900a50a1e09893ad205a50dc2bc95dc827f0074027831f03b204c425784b706464aec12b825d00b60d4c09f83830332067c2c7978d03d2008c14385e509a2133c8438425069a245423f86b7111a3d92143c3532f1a07a412b825d065e11fcb0181d72842532448b830b27820b2c7c682871edd0cbe01186bf065d0e0e12e805303550cbe4468f6506173f44165902680a70074027831f03b204c41918525095e12dc95d825704ba09841a9873f09a21d0c10a81d72c061814212972f112e50b49e681e900a504fe098801d009e0c8c29284af063e203c95d825d001e016c01e820f004a104408d813f033e4af465d81ab071217942678771210d04fe027801d063e0c8c330805b06a6020409f81992f1a07a41c1413f84ba06ac027801d063e203c95d800f007a009408d820302620c8c29284af0bca1cfc26884cf06160cbc09f858f10e213a209fc01d009e0c8c39f831f03b2149425b825d07263b14786813f084a1ada185c257001e0d442fc98850c061ea20f5ccc905963432029cee51a7e367c7628f150202014a027c36f009d076e36f9442817700cc00e9095097220343e180bb002e3c2c5fe4039888e1a44212825704ba098402d801d03b61c2c34781eb20363ecc7b38e03036a024c01c89210fc60fb43e08275016e409c07c9385084507ae61a829b1801076e348844b088e109412e84b7061613dc665889722b607ac0ed81d92666315ca878cce86170074185868f83b20c9a185c01d064e12bc25b843b0896111c33e868f0d22003c00e89190ab61ad41978335264a456c19184fb09fa07241854919803a111c212825d02a61f3476286b71e19245e79a8f65050e3c9248acfa704ea406244bcccb0d6e33fa236c58b08d9220e66f8ccb0596) (q (ReplayFast.packedGroup 6 0x13d4188c4f728ce24443bc841f0db212820c7c28d0bda062441388c90a2a1fa476b888b00b60db402a95e12e2663040c78426861321d40058331061a0cacaff84791176504217dc6d906f508760c4830d119217b428a86e30fd20ca483a82cb043a22ec50342cb904e17b443a832903120c343f49075111600fc10b8ed70e7a18d40fd814505965c4cc6083b306e50b2e1b688bb0f9a04fa153cb2900d6301a146c33103122324413824504bb376415f8d9083130a9c1b9825d1192222c0c4828d03fa1df43c282cb06620b2c19582fb201609dc7bf42fb85f604bc1228c6304ee31ba17dc24518c90b2e15b824508690ade6e6822d1bfd0a9e14683a511920974149cd9f048a3c62146c8c904ba0a9a143cc69048a339a130ca090db1095e4138ed704ae21d401f800904c2222a12ec8271dae095c43a803f0012222c130825c84af1e0c12b86990f926304b7d426188961e0c449889b05c61ef4ab096fb031e075a12ec7830312209c1b98875113e1b842f68ed710de002c3f5826106a1062643a803f00160024464888b0a8e156412e8783066e227c36f82e30f9258ac24b847d050e0dcc13083ad062e48540d880f109fa235c0c483e729050a1e02d943a84c30e7cc3f425d84ba0cdc4649423074a60d212ec8c902a6016c0cc83373069095e3c195f91169091e104983e84270e3c3e241ed86222f4c0358b0e83d7278c03589ae8397005c1888a22838f11a432c41a5866e04ba091c78923c215ec470404f8436013a067c01d024646c4067412382465abc546412386a62ca41068b2c819f0074536409fae9a3f7a00dc12d00b60074544801d145e006c1bd81a502460d3401883531e2a3c644c186c7150e3c6c37d8701019e027a0d2c01d1429033e02d8a890dd6003c1a98565145e2a3c4c18a870e06194c54280e30b2e49ec41f84e1267a15c205cca2f013f071c548401b803606dc2f6825b049e00743628123069a00c405c98650a4a04c4096809e8173006c0db85ed04b6093c00e86c502460d34018800f01720f6c09880c3013f3cc404f8e3e8187005c0548ad8813f392c7268d7d0b92024c0d2809f1c92109484940b980360d34127801d0726016c0f5401b82460d3401880b906361d1439f86d90186005400d800d019e00c436c925d042a072c0edc33108e1072e13388b1278e4fea067c4b5001a006c00a801d001e047c098973102361bec1ed870308da03dc79c80cf0c064c8a067c5f906060d42061c123006202e436c873f0e8a0c6c1a690c501860854302963501720c6c8628388818762641d484a70b4a052428883ff08da590205cc123069a08640619899081e43141b787210171030e09180310db2084c00d800d03961274ab1848f0906033ca7282668173007410c821300b20764018800f3132103c862833106520cd417d826723361a74061803b0172033c24181ed03b6322c16a8caa83b7091c1f6805b064a40cc0ed84b70afd091e65482d5191107b6707936111c5076e9198e4905aa3bca0e5c123001a4bac0ed8213043200c43a786d9022613f430281ca83b71c845a341cb8062099c4f795ee8347087c0124123869a048c02d801d06620ca40f541a18062003c098880f25760cc408f84cf11f200920b0c4dd1df1048e09186350c4a1d04317834d0062003c0b081310df6133c34585f9060623e4b9881a1004632ec78c86571e5506862c68657260505863a1834d081e093c10081610faa3be20b0ce3d04de38fa09fc12d1e623942096c01701522832091c62f02430dbcb54405380a61b243668ea11f8e0afc7f240539fc6014c15f8e9f0d963a9a029cfc50d963f2a01cc27d04e23882000c3ef000100c602d801d03da048c01c82230062068c371800f0d060684a2285cb056a076ca0180530d12097400e858f001e1ce429286e300b60d4c22480d9025a431400d800d024216cc39d90e107ca5db40858803042a07a40e5412d80b64772091c039044600c40d186e3001e1a0c0d094450e720cd42e582b50a4a0ccca0180530d12097400e93ad023e133c091858f089205144a1855b01ca0582091c24700b604fc0cc812d007a048a123c31b2f29068e00e805b034607b60cc81a104ae07ae0f5866c8347068c029803100720974007805b003a07b40ef82b7239a172c0e48aed042907b689b81df80b610da0d1c1a100a600c401c868304ba003c1a9801d0e72068c0f481df10960c7c4778aee83bf007401c86890062003c34181a10e72068c1a981e900a6097402d9137239a03640da80e90216072c40182e91a39072e5798af916021da457a41b580b6067a0d1c00f00721a0c0d0873900a600c4111825704ba007409f81b511de3ec442582fd056e0bec2e586050526068c09b81cb182e3e8437b86f1180615b460a41cb83463ec4477805b1f420df440a8b81157a1bc45bf856d1709071e8a78a8e827f04fc34b801717762d948a78bbc836b00c41978257034236b20d1cf5903ee07b47a141a1865200c2027cda5058236c2018c0390da600c412b825d085900d64ce89dd0776277a018c25d081618340188035042a00740d183270e5e068401c86c504c216740ef9586806b00c40d181a1081600d401c86c504c2003c00e8247038e06d419182f70392013a0dac1d90b9e1cbc18d81d70be21f8430b88550fbe53640da41c78d06) (ReplayFast.packedGroup 6 0x151cb7d852509d61bac18c85f727760acc19482b9075a02d439081110e9e0a2ca8482272776029c0188661036635140f18db486330e544638318872b0e94018881927761a1218cc39f0766034c01882e3302e237440c80d72bf217943288319093a43144e583510a8e5d1a113c64f0ca2016c1a995c3044e0e7c1a882b9062e0e52113c03100b60d4c11398a1288a431431a839485170c3402d83531032237414597332a5243141cac0550b6d089e7c882271e910e1602d84f3070909266598ca1049232b218acb9913ee2722117c881086a14d2095d03b115a1c92094ccb1191212e465b40db8b4a020a033c50309fe12d4033408b845e3282042c01d00b6528c00e812b302d01ee3e780af137901ce039805b075e127c0458073222a01ec24c849300b60eac18a837501b60fec04240db80f6465a042c01d302e1614186872f010a036c4f687cf13f237ca06dc6ef06ce48ac1f94085810a26f2045c0730116016ca0a408b890e01cc24c80f9222a48540458493003a605c0798129072a036c0558d12872b03e40798d26825303e4c0b87a1305635ca03dc073222a124c255872f003a016c0948fe9072a0084283807a872b0b8cae641298926007402d849f302e0c4490584870aee124c8368ba108d21dec050946680e7124c00e805b0326605c25080730956528a039c72f0326124c00e9817094201cc02d94a3003a0e5402d8129070e4bec90a87a5115212ec32a85e90d3504a6094801c80e7124c02d831104d217a4255807309325f5a039c311003a0e541c392fb242a22a403944ab803a222c09492148943016c1d3819309260074c0b859b090e36ecc0b858920da0d04c158c7888fb1a64c0b982b0b0e37a2234c65506ed06f60dd81bd001a21e2225c01d083f107c5e24437889e605a21ac7eb00165caa216c5e508aa21ba213c0750621108e36b826c878b0df41e2441f86be4eec6dd43c5ab4e20fca3985330a620f12205c6b10d5a19121ffd06d285200821fac223251d0f9e1c7941687cb219c436881f22b24ad4297859287774734576913685cb003c38d41898ebe0b9209bc189026d0d86bb08310805f00bc26a432d86c20cb21d4c24711790e2602d87ca86ff15ec25543799b5e099a06bc0d700610dde23c801c869b1d648778ebd0e2e4c0c38e91fa864b22340114315acfe4bec989826c862336ec131417381c61aa40b943098a52016c125878b23c61d6c398426d9b5209b217fc57300b653ec6c1961720fa36a419e42fd87264b62165c77510c62cb2033c06700490a3658f836517e1095e2f494a2810b021433489b2831f0c545114189872a0ddc1bc84528287050c1208718810b26f44dd89bf0ad22672029c06b15e1000641385ed10ea232401f818f043a5aa4165805327861b8400080851a5631241bf8310810b209c0c7821d00a661f49e185bb03120c3443a800b1192021445a8308810b000410e8053278616ecc3e82610e5e063c0c4830d1116076476b88c9104e1b1431a8085084a0b8c14685611d323a7c08088131caa3822042c261111618d436280010e5e063c0ec8ed7104e021474c84e31d3d0216130888b0c6a1b14000821d00a64f0c37082cb0bda5aa439781d91dae2324413808509c632446c4822b06fe39b2042c001043a014c9e186e1059617b4b5488c9104e0bfc64a837e8003087402993c30b7661f40c7818910ea002c46482bf000222d423c84c48003209c4458ed7031e098410e805330fa4f0c0c482bf07121cbc0ec88c90d8a18d404282e3051a3f147e18101000102164458875007e062418682610c6a1b1476b818f043a014cc3e93c3057e0e2437085bb05961cbc0ec800b119217b4212834d04560c9419b882d10260bf412b946701090e261c48053843a098476b882731820dcc1d982611dae209caa482570a4a063c0c4830d10ea00fc00588c9111618d410b98650fd2014c2b04389859617b410e96a9031e21d401f88c930fa4f0c6ae8c4d1a321b841158d5306ff0cdc12b855a859708742a1889f059610ec171434d9ba6138c6e843259f0e138c7c243119a5208ac68842ff9cde08ac6c542cb843a150c2f688271dae21bc0c78189061a232416542fd9f8a35747e18fcb05fe388a029c30d040220b436c805314f108760c78189061a2324413878305fa0874165c8810ac1087617e85570a92153c13086f90f0a1e0c43a800b1116016c2f681a90fd20b2cc0082010392087217ec2610f0a1df43c1818f03120c34464888b104e0bf43f4833305961c84a3382010e9d0bf6186856105fa0cdc2ad8cdb057e326217eccd9057e325a130c18f03120c344648875104e0984af0870b13ca57e41b983111126242c88782fd06fe57fa17ec05b05fa29ea188c30d00160c2623c856085fb29fc2698a76851b159c6c64261831e062418688c9104e1e0c130856106120db454d42618f0a1df43c18189061a21d4005888b00b6209c2f681a90dc61fa41998329140e12bc45d941309ee13f483a94671056080410ec5c10ef2107c13084a0831f062443a88c91116016c41385ed035219841468515043a1b8c3f48333066a08040e485c1031e0dcc17e8785140e12bc45d941306210bf60c785ed0cc20624464828d0a2a1b8c0d4821d11161fa40e485c1040221d419a82fd06660c3401f8ed700b60dcc3c291ad0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x8a410583270c66167c00284330252086a100c2010176007410340bb89ea13fc20985e3027a02d401584b3095e229c05d86370c72335438694a7097608341aa8386840f080427a84ff0826178c0d484b3095e1504103823bad521c3431184de840f04f4103820104530834113c22719360b44675422785a60b7c646420d895e10fc0424207840213d427f8413005615442a094b7040e094c36b878d0419086e4e78b22841b5eb42a98551096612d4ba59547069d081e27a84ff0826080405a82690966178c10583030c460c9a100c4f509fe104c2f1813d016a00ac02d81fb003a00c4127820103820024103805b0332067cc5e831e840f016c27a84ff08260fb42a985010a0606640cf80f9021e062c1948207061e54241834207895e32346348ce719c63cc400b8cd0840300740d485530a9e12d427f81b7040206640cf851b021e02920fdc5e30a02140c0e188a7117e3c7c31b86390766081c14381fb1535081ea53861c83270a1c64b82d91a09028e62d8cb3196210ac05140b5a8d200ac27f84f5016a007447e88890bc6104c0409816816b4eec022802b035213fc27a80b508265d942f182010c72222412d8193021202fc0334193a8c612bc259870d0aa215043c88193095e3414642898f18a9064e2578d0d0bfa33d43b68712816b4eec01581a90aa21504bae947b02265a0c66a981704b6064c0dc820903fe02d40d9c78f2d5102d62a884af09fe1404281854109ea1e443a680b51802072c47482851999064e089802b302e5a0c66a81a928f6096cb2280b503260b7c63e419384e6320a0c6ccf119260b7c68040b584e6321a045cc01055a30d2015c1a9095e12d427a8491091a022c05a80452776232447e88890bc657f40128133013233540c68585033e00aa0c6c22d19f502d6045848f0352153c25984ff0a8213d422c885b105200fc209865d0cf202d206bccd5017708ac1148c6a816b428430e40a3895e316c6588cb71912024c05d408b803a1234248819f197102162c28369150d00be0808291005d00ae01593bb014500ae650808528d20dcc2538c8906620b840158cb70f0632ca042c0b5010a022c65640b58492028e426802b196502169d48cd480f708ec158404f840e007402780d700b6086c02a89d7003a081c02780d700b6086c02a81b306da01ec1d083a507660d4c00780850bd2089439c89f1041a2c6a027c04f016a00743fd81b301ae0e8405a804f040e028c00e82e3044e510c34c87bd031a003c2f481c310a23b5c2fc87392906064ca2c8585045618ea0c9c00d0a8e0d4415c80550709028e0c9801d06da028c18885e9038600fc1208004844f013c00e822706da107a113c1b3009e02d400e869908960e943fd822590520004970421b85f22cec05789b6840f013c05a801d040e086c327869b06da36ea10dc1b3016a035c1d28de3010a007410380d7038600340d983a5044e089400092e106da0b8c1d0821b2ed2016c02780b504ba2b8c14582b900aa14fa145c5b911560afc6eb425d810a007410380d703860034113836d05c65da405a820105160ae412e428b8366035c1d28227044a0074042800125c2081c1b6869b1dae5da41d0805b016a015483a830109b20ccc03f857f18ea31dc84240d781ae007212bcdc70452379a113c01d10520212112c01d0766035e02780d6843720ec3cc85bf0d35081e2f48085809e02d43fd801c809f06cc05a801d0caa081c11280850d3617a411383a50662013c10d8da6844f095c00e408586da02141c083a7016a007411392150f69089ebd582258caa00742f2869b0ef6231c0428381036606340c883a7044a1e941138317001a50ecb874225918e0a2a103c655003a081c34d85e9036602d41b18655003a081c34d85e50bd202d41594207810a00741b683810b1e1f1ca4884af0af608ca042c655035a06cc00e83190326021410389f1044a1a6441b88d10c8a1d5c3e34225863202140d98193003a081c4f885290caa06b41128395061219143e3831d30950e560d9819300b602d400e869b0bca179cab885851a8e1bdc03dc07b0f9e2d02112c5290caa06b400e85e907321a6c11287610fa61e9490a874e840f0c641038577003a162405a8c79046502160428073294d081e18c805b0caa02d400e869b0bd217942f395710b0a0e5440e8206872b0c6432a801d0d3617942f3957128f21faa1bbccc91996156a11dc23b18bd0c660d981970caa0c6400e905701461a6a18cc5e9036602d400e831906c70e94a5143198bca17a400e82b386d6528a0d9c1b30caa0074159869b0bca17a418c8357866206aa18cc1b30caa0074159869b016a17a418c42b3803a06cc32a82b320ae17942f383570af611cc2c2435783660acc00e865520ae17948b8431982860072159c1b30caa0ddc1b6800b0cfe089c145c0b506ad089e0e1801c836706cc05a8362836706cc00e885b044e608446a848b2a75089e00e81b3044e007442d800d0bd20b8c34d86510702054c89b98b8844f028cc1041b3803a0ecc06bcdbb016b4eec9d4801d016a2f12069c2e92a2902d69dd803110320c6405a8331118e395a05ac319006220649dd9733076600c406982e3302e0c6440c93bb01ae1794328849d13965d1c2a380b506a20e8420740b58062034c1719817103217941d988dd01ae57e424e89cb2e8e) (q (ReplayFast.packedGroup 6 0x4e400b8149006a279a05dd75d017505262cd88d6806b005c0b389df006a198c1b28ff48273015403391110471017623a809d00b9037e06685730056021409e80d730fa15142a3806700b621341a740d7805603342a290ef0aea019c02d826d031a0082066c02b010a04f4007852900b6033406b826d00420264bc581490c02037c0e3813882930084136871d0b1a5a2c37d86532fde46dc21e834081bf5e2c015805b01ae008402a847b20b9035ebc585290e3a0334204911100ce035c06f846c81af14a409e802b00b601540338085019a035c0a482690bda16349af870f0eca10720a4d06d0271035e09e85ed019a102401580852222019c007805500b6163406b82690cb64d7c35e870f0c061aec06fd7ef02f2065206bc40900ce163421e97ef0eca156c0ba8194819b4444033855121de0e3c45c408580b627ea015c0cd005614a402a80d700ce113c25292590eb2016c042800f027a1be438e94c109be441c1f081872bda104c204858d260a21ec06f9489096a097c8888195215a1b9cbba40dfa0664fea066c5290e3a530409e800f00aa11ec92c86f90e6d00ae29480d700aa00ac02d8085019a098c06f843b0273174cbf740df8b1a49648db9238819b1d9406b80cd0a521c743a780552606441ca5a40d780aa15143cf9302819b0214129802b0a524444033805500b61024066837f28ae49642468447087663040ca8409001e1c74294858d02ee1d9495d964125fd0336294813d010a1c74a608067001e015402d80cd24b25bec33e85b50d7a1e4a066d0770e8606fc98286f90b8a4bec2528603082500ae04285290e3a5304033813d001e015402d84af0966176432980cd278600ac0df84a4819b1764294813d001e4d9406f855121de1c74a60860526c612bc25a808500aa016c131833b019a496406b8215306e5dd206bc0670a821024888831f312e0652066c6912d510216294871d298204f4007805500b616342c187590aee442c91c93050df222742ee844f01be180c0428233086a01ee03d8241056102162138311063605fc004800d01ae21c428881750291019e042852900aa1254033925900b616342b9849b019a12243b2853d05fe09a4981833d0cb62592066c11508110216244876500aa019c09e80cd2605019e2948495027a1bac00780550e3a016c2c687590aee442c3438505030e48e498286f930de4054ae38375113a045c08a810f0912137c883860501be180c0c88215036e094c0338511027248f41a7814b010a286450692671435021600b80851502443451740cda6be03343874193904a119a0c8d1b1063d04f6abf91c3001e016c09e820b0c4a18bc3c981910cb6193c0104191801e470c09e86250c5e1e4c395957f0416271402a852900b61a2c35e916508f60cec92c8020827b04f48e180550e3a14a43b29303211e44448d885ab0b5a06ba09ec71d00aa470c3168623001e1b0439587930e9618e429489c5091a496402d8021027a09a2094c31506b2238a02ac05500e7127c00c405585325e34bc586d301f2121c88888e301e601cc3b5871d093214a42498055268e016c0948191109a38ac7178d7b1c6610ac1464191825203e4bf7849300b609b40c6c099067640a4bba412980b6008488880f9032a04a209ed6451e76470a094d78b0d5e003c24c80f90926121c38e852900b6163420485410e2209a48e187dd2c8a0facc3385270a2101ce24984870e3a14a4bc6800f0eca0d34888881516562fe45f8814d24cd0156249871d0ae65a2cbeb800f07b50066094818d027a267c00e8055134a01cc4d38755016a262c1b38191003211f435196e525ca21fc3d389a28323007405a8055134a124c4cc804f0cd23ffa0c6c13d133e007402a89a500e6269c3aa8191131626340a696a3052226642498018827b01cc4d38055134a1d5419f898d06fa18c44c540738eca0a7c465899480ab04a402a87f3134d015609e898b002e265402a89a322165c8c0af899e80ab262c00b899500e6267c02a899280e71c543af813d1316005c4ca87950b2215dc2cf9355049601cc5d08513132e1bac00c804f0c1e11ec399835b133504f63ca898b031a065c2c88011027906364c5801700d626548be899e827b0074094c29f132902d605a899300aa016c0cf9137108e02a44ca4121938602a44ea40b580b61e54052c4f3136d028e32d86d880cf154c2a780a500cd022e2a885410bda06ca015c02b095e4bec2f785512d52111c8ea40798dae529a015c0b5027a00ac01f807910ea216c12382870326091462c82d918e901e60d480b5005600fcbae808b049e01e466a80312ab2016c09e80a280f3154c2a784b500f204340528024814700740cf80a2811700acbae84b3095e140427a954d011502ee83b874e811704f4015975d007e12bc28084f501165824104874d01760e1c113843e8177072c1138ce0811715442a08791016a09a400e84f500565d7401f81a9096a140405d8117033e12643a3808b2bfa068a045c4af01160c9c42b8cea817704f4015975d031a02d462d8cb3196232b40948cb70eda2022015c02b003a0482015c4f509fe104c09e80b5005607ec05d4121827a080405a820700b600c41278cd50146081c27a84ff0826178c090420789ea13fc20985e3035212cc2578541047604f410084f509fe104c05a84af0a82) (ReplayFast.packedGroup 6 0x226400e8339066e04d4441811d290e04c4821844109c900be19581c303fa093c01781bb8fae06ea017c1fd049e10d4017821a84d715f411740c1833203040cf421b83fa0ce4198821b04d647849dd85388437086c0fe426b83fa0cc4a49853883fb0cc402d81fd23be016c0cc81aa83fb0cc4191862083bf196c3ce41c3afde04b20becdd91b660b246c8413faa525c4cb99412d80b604fc8ed812c827f02e48e681de825b0d4c05c81e9226e05f205cc05b033202e4098813e817302e40968a148207016c0cc810309ae09ac342410380b6066476281d90a4a12dc1458f0d29860dcc018801b0d6e3c640d5842b217e367a05cc525096e016c0cc83530172049c08181d900c2070c762828b1e1a530c1b980310d6e3c6421595808387016c0cc8d7f0092047c77781c310ea006a0e1cf1d05823be418d81fd1daa09dcb274103817202d4af197b70e92176c2ae40b580b606641718373006232ec05a8525095e070c0d0823d0642040a0e1c05b0332070c0d542e38a4a1c042bd94c3286e21740d540b989ae005c02d80b915110ade0249542819b016c18d80cd2726007a066c31b0199028e05182688563113c02742ad918a11e214fc6550d290a367f882df1d110a2e26884cd286e06aa144c3532f1a07a2143c10906f10a1680b86cd202509d63c3908484d70dcc00d42638412242212ec6fd0e0a170212bcddb04ad092e09883c30f55092662d8241195908ee01f885a84731494b84421b86e6093a0cac05b0d421ec205ac2890152291a02ac35300aa02d41ce8a0a83231c84a6185252e1221720a8c1910b4500de02d8011006e02a43d88ae908a64a0c424403784362ca2008c353002e00440ca8151006d08a650a806b15110576630833102b902860508621047600c40e140a180b6007411d85df21b65aa4992870b224a41fc38484cf0496028491184bf2446007409682390401028623b84b7047600c400e824910e607640508a9b00623d2c7f086b7084a3ccc81490431f261b540848228849300741f686371aea3684124424b8bbe41fc11d870b099e12dc89293332d52436c99a90d707da07641248477047600c400e805b0496488c332848509220ff47cd811b217a099a125c01d153509267a592331fc108f60cc816084775ccc2ef80312a5241fc3c28884832341cc001405d8322005c02e41458722051211cc05b0a160dc456d41518c7a05340a8421b80b62c8c10d8b2c832b2ca40ca8bfe814340cc0508266845309cc13a8e248397072c50a4227a62e2c3a10dd2831649083602d8b25019e2caa100c05b180e033c48d41c78abe09140e388aa832b005c02d8353054e06545c24145828a1c7a0e1c331217e0de20b7c05b06a6030c0b78bd28377203c23c41338092550c2ae8132834f521c01782b71bfe069c1218e011bda20bc1958d7b04fa37ba017c245048208ac7ff8faf000240940178049066201ba017c24504823ffc76b9017000240941158faf038606ec2f18331203a3f3c1608fed048e07f46b6802f1efd069ea4382b71bfe1b2432382431bda000476b8e031bea17441d8820d03b208040e185e3066237e46ec85f3034e0b0436e8de31072169c10486f5100a0efc690420180920802106c8a904030cc429c41fb822a23ea0bac17506e506ce100826a82eb07ec01a81b3074a54a41db81b3006a07ec1d2862b06720ecca34813108ee15e40ba4201847a08fc6ee82bd0a3107ee01a81b306e60e941988ce906f242fc258415f806a0dcc1d2836b06e60e9401a81b3190233a416b9882806b06cc0008373074a057c0fd8201006a0914198855e840306cc1b9815f03f608041d28001119a1d2403f85af204908060af81fb1dae06cc1b983b30aaa0e840008579041a116426d84fb0832106c47f88cd0f4616a435c80230b5e5dac80e415f86e6000400788fd111216ac2d68757040201fc08a809480ff161403f86f70dea057c5ae420d8af206c2100c88906e600042f181b3040e1fe41009024840f570c6ac8022840300041168fb283f706cc15b8373074a00041988e031bc60b046ec41c7838e375c15f8de0838f0b641668dce837f157c0fe81c7037e3df413b9008838f3a5413b8e62837f0b347b682771f7d06f610588a6806b08ac122803483670dcc0d7c3a5005906962ad837705c2327201bc05b17022e1456d9399109100d67d680371ce23b5c7d285d7115200d4a1182c108523e2201aced71f4a091c01a8d56806f3b5c7d285d705b20b347c78f89048e355c01a88a7037a3ea417480371ed220142fa81e729ed00d60ec820b03fa3ea47b483ef0bea00d41488618814302845c641959306301a0c8c0b5137d0636837884e830f341c11f8cca82ef1d7c0bac32b066206920b9c65b06061d84937405791d61a442aa401f8aee14a402d8057003e1be426f4167801e1bec38186bb07d21702032c06500c6614cb0c414b835206b40104149acea156a09ec44f0d3104e6c2585c081bf0df40b940d7808a243a066c7210a521d3a05dc1e71d61029600b8b1280a7014c5da4085a64a0d42037cfcf059a3aaa033cf8d1cea0b347d9405d816a27a202ac05b014900d61f7885510b2201c3db972d015e01ba015c5290e3a04f406b80bb019a15cc2ba92fb005602142a293030c0243bc2a0911100ce015402d858d01be09a482e805d0902))) (q (ReplayFast.packedGroup 6 0x376068801d2776001c08884bc81b7001c7d9822d20490346158808f003900f62e19732802b00f48d58015003a02ce1d280b4811f001cc419555315d005601e808f002a46ac059811108e102d6003808881670ca401e808f022204140e18e1b064e080cb55408f800e023c19481c3064e080c6d6408f807a06d48d5801508e100f600a8003016600f404790770a720ca40e18326811f000c00a817d007a02cc1948def000e373418f82e9050500ce0038032807b001c0474015800e005401e80b3064e023e00e82470ff500f600a808f064602dc05a90bd023604c401e814f10ee04142ea82f307be4af205bc111036902d600a808f064e080c003919b0f9a0e8a047c007003a0e941238089ab7e3b9200ac007011e005400e831d307e1fec1258818802b023ca44803d016e005485e92bb026204b408d85250e3a1d1c288840101110056001808f01660c7c39089f32b0e36ccbae80d1002a04ca059c007041200ca047d077011e0c7405940338ff600ca059c131025a070c1c78102811f41dc003808f003a1fec85e88190f56124445b408f8e8a1cfc83b9489007a001c18f80b70166023c06d87cd02221fec0d081450259023ea44874500061cfc83b803d011e367c08290bd0262053c05a40b78b1a04b2047ccbb01b5014e17496868007000c05380070ff6000c0538007006700c41334003814e00fcbae81470062042c0e0885d0b8e000c029808f022e00ca047c0a7007e051c00e81b500065d74053803f028e00c4085885d0382171c02980339e323c54786864b0d9a00cc215808e80a7000c01f810b0382014c2d4950f01b9014e02980a7007e051c0b24053800600fc08581c10b8e2174ae780a7028e00c4bae80f901f6014c07e828480a7005c0498031003a016c1428033016e1efc3e1906f0f5e0ef41e084b7027e40743098053038904fe32586cd0cde408207dc10b10ba045c78680f9000600fc08581c10b8e16a40538147006200cc07d80fd8856045c78c40fb812602dc3e187af04de543c07d8f7e800700fc08581c10b522174ae780a7028e00c400e975d000e3eac7d7815d1f663e9c36680fd0006005c09f810d1c4209e4aae8f6a827f001c02d81eb03363b9207ec007007e042c07c80fd2be63882001c00302a21efc37b818c8217029c01f8147000e07fc09f8f6b04f23884772810b02cb00740da415d800e029c01f814700623ebc212842b29aa3e9a0a3c85b034d04fe137822b03fe001c1398dad1c3a3b5400e805b02f6042c0cd40cb84121142050c067045614e2017c907020218fa003c00706de00ba04fc6d9025e008a017c007049e007402d8331005e0594003801d0656070c1278331005e54a4191805b23bd00be003801d005e0cac0e1870b00b6134409f809f033e0284c5e83228143001c00e802f0656070c38584d1027e4aec9998331049e016c05080cb077605ac18040cb800e0cac00e81c3049e0284017870b0992134425784b70062095454d80cb1e963ccc35b8fe0813f001c00e802f0656070c38584d1027e132419b8185226e143c191809e827f001c00e802f0656070c38584b70662093c018825500b6066411e8f191d8a367c7868327085618a204fc007003a00bc19581c30e1612bc9998331049e028404f84772bde35d479e88a4825f5dac80f86c920390476687837705c2327a01ac00b0559001e08e8007113604740008035290d0476003802e806b001c0178035000e0cac0e19411049900d62578035023a1e14097942509ee05da097c09901aa125c54b411d800e0dca01ac035023a0cc40ba800108e1047625780010f061e140c38176806b12bc0008339000e0dcc19884cf0f060cac19b8187025d001e00393a9000e051c08e803506a60cc40ae818b000204fc03f8eaf2b8a0afc7e9418b806a0474198952882bb001c0168331044a54a209cc00f0271047601a8007009e1954007815d005a0474340813102731e5c292813882bb001c0a3c7870f0645c208ec007028e2144021811c828f001c42880350e160aca01ac0350262001c01a8851074a07c408ec007009e15e425783390caa230201ac035242a047409fc007009e0004708972a806b0cc40038829006904761988035874a11c2003c007006a000413280350002001c0dd800f06da0cc4195833702ba06cc1d6813102ea12bc3cb84cf0a4a1c0cc258776800f0cac0dd811d00b6001c1d6813f0b1e04540cb413f83760db400383ad02ea0cdc0c585df0002003c0a383b508c204c409f4147800e00041988099028d062e19c805b022a1b64c0b8197105e2414226858f1146062a003c00101320ce400783a503b6204447d8131257622046398006837700d41309487006a0db4afc824c828f23eca944089841e022201ac035066206ec0de83a5028e02640fd41bd806a0d5a0ddc0350662395c1d2830a806b0474017801d006a06f40dd81c7105e06fa0e3c36d003a1b6410383b300fe384443e41bf805e00d41d2801d037e234c0e341bf837600bc01a83a5003a3b5c198832b242a136c2bc9493079606fa0e3c01d109a0a4a01ac02f003a0db4198832b075a00d410d81c7119a1b6400e880f1059086e08a884c837700bc0dd801c823b00bc08e81fd003a0cc410d8749119a071a10dc02f023a007418e890c83fb007484687e71cb10476017832b0662) (q (ReplayFast.packedGroup 6 0x3c12056c1a7003902a6000835f003902860008311089e0082049c0010b9900160008004811f0004bd84087942a005c0c7406387d21444031860a810b00048a0407f80021d0c3c5406f80024762033c0012bb501866fa82351f4d01760008d6280b700047ab40558d260c12029c38f0c81013e2fd9162807b0004302858116de08da01cc3ed26e500de4198250806700047ff40318002528a017c0010af65f54a3381b1197900b6000808680530004b6b401b80023bfa00ac00106bd0046000878a800f00040aa40039dea142469b40018002004400e8007003600b40e1800321962a6c33940038002007401681c3003600bc12d80110062005407c8003000e0d4c0f481cb1fda35840148f92805b00441c5801b0002004400e8007005a2a6c7c982731c4e05ec77c402d8002004400e802c80370004008801d0066006c191802d871e04b200dc033000200bc00d81270022007400a800f219604b419381b7005a03940bd80b0806700040178011003a005400781c306460c9c0db865f021e00b2017c01b024e0044000801d002a003c019802f006e497c34e80e7000e411c8e6812d064500de00a800100660314008800f006e0ca432f4037802a0454019402f802200540008033017e003c06287250036049c01880072a520ccc143818280370044000801d00365e34096401b8022006c00a8a8b005b473400840298052378a00dc01b000200741138031005e00dc01683231fd900de000801d044e000c1918d60805f006c000801d044e001c1918f92805b000400e801501f209cc0148323000200741138e27005a378a014c09300521eec7dd402d8212005200dc01100020074003805b06a6005c0f487652196006c15381ed005e3a2401683750f461c8c8169046805f00448658001003a0c8a016c001003a004402d835303d2432c00b801b054e07b43ff401b85120046000801d002202e40e18375236205bc000801d00b600440cc81c306523bbc05c91b1059a0afc78e8ef900360c7a008c00106de000400e802d002200bc56d8195102a24ec22991b1018500be000801d005a02a41b7820c805b000400e805b002e00b41a996a500c100b600b8001003a033c016836f102900b60168001003a005402d850a805b000400b801d06de0802008cae901522ca2000c011034e000402d802d005e0664008800710a2365a017c02d002200bc00083730ebe005400783530b1e054c40781310af622ccbea922f03d2072c01b8323239a03a4a1481a6806f001ca118de31f262144118402d800200b41998011005e0dcc00a8007006e1874a8b87fb04ea1dfc0a385e90016415c2459428806f00440d3402d802200041b981a70f0600b2008c039007a013c46480370022036c116806e802300f40008373009e232476b8e73005e011447288890b5a237400383290572070c22491b1002204dca414037807a00041b9804f11923b5c739802f008a239444485ad11ba001c0338fb31cea0ca415c82d9038611248d88036809f00e4047403d805e206201cc02f0002016c01c8c2b0b1e066465d403980020dcc3c193bb002a001c20883290f3600f40838038807b00041b993bb0f061a12017c00106e61d7c2be802f007a4eec2218783009e1044199811d21860694686404f805e00f400083730f064eec00a80c70ebe51a485f97311106430a01ec02f00020dcc3af91e11192023a01dc72524d900be019800106e61d7c00381a70c3a545c10e8851005a0ccc438402d800e0282000c36d002a000402781a7022a00ea000c001005a4eec01786810cea00f40598053027204c201ec02f005a1a0400080152776031c00380b507420e94029803d217e5cc4042402f800200b49dd81af016900b604780150002001c464849702be12f2000c1a7000e1fec0a380011dae21444148e11015a1614016863b044a08ac03f8e02802b000c003800f002a017405b801d07420e941b687fb028e069c000802d1dae21442f48661009e1ce47088585005e015205bc1b500b902b60278e112429017600a80031b3e34fc056810100ba255c8d88120815b001cc0f801c812b1d7c8f04015802a00ec00a801d116e42f4c0b83a506da014c46493bb012a07f403f80da80a7023cb99952908ae10b201dc01d000e12f49dd80b4802b001c02d819f002a00ec12d93bb097900ee0038ee500b61a14a62847107060ca433681c300a60c8a00ac05b033e000c4078131217e23ec81484b704b610943798ec503561adc2688f0c8007005401d8003015a034405b90bf02c1034605680152a52034400a80071f260ca41388fde81a302b400a9529000e034479a83291cb5034616a80071cea02b400a9529065209c474b40ad80060054003825b277602b4001825b2eba001c06e80d1045a3eaa06ec00304b64eec46480db05b20b0401d8eab1f9e0dcc19a812281a3000c12d93bb1192036c16c82c1111216ac2d4803b000e003c11686cd1cea3e341b9833507365cd43728022800700ec00a8003000e37346f180d1007e5d741378dbd03fe573c3a4885681a3000c00a8de31b660b5415e8d9113e6376201dc0150006001c007801d007631ec6f180d11b660fc416b82bd009e380cc2187830666511415a84610059034601d801d007e051a01dc01d0076034446493bb0752036c06e88c3302e203c43e836d00fd) (ReplayFast.packedGroup 6 0x3aec16d8e46847b039469a82c71a7908de0b285e50461046608c88d7003107ae0f58088846b1b5c0de407b893a063a021c145008601ec119423182ca581c0a2419d8e6619840ce41cd8442087c0e6422f903e038cb4e9265267a1172043ca19002e079a00ec01d010d030600e80c0845b007428b4229803a08a2115c01d1525089e00e89b8837f00740df4225803a0b2a046c01d0119087600e87b0843700741a44137803a04da109c01d08a5084600e83f8841f007454d420d803a1f42103c01d2a4d053e00e814e833300740cc4201803a0c8a0ffc01d17b507f600e8bf283f700745e741f3803a2a120f8c01d17a1079e00e8a8283bb0074547419f803a2a220cbc01d14d9064e00e8a908307007458f4173803a28520a8c01d164d04e600e894a817700745c040a9803a28ba051c01d1815022e4018215025101863d683ef00c1015ea4e81f3017500b65718241032d007e00e808b003e496c0cf81930151007e045822300221c04007863507ea028c20581650306007c01690770272496c02b4139891e4becbb8401f84460594007801107ea102c31a86ff03e21c0400f914700af128c83d80568117088c008816501162b141048117023d022e00e822302ea0594008800f09161bfc03a815102e618d41fa81b703e2028c0c194550c0600b418d808b0a2248f4442821f02721c941c94173844605d400780110dfe1be4094817303ba187c18141dd81461b644788605030505ce00e822302ea059400886ff0df2003c0a8802d00fe0c7c04586d9110a05cc17582f10271076e00e8b2d00d6302a08fcef90162047c1678ec4823f02c416880b1001e394495d880f0092009408f82bb1ddd064e0c98ef9059e0b4c1688ec51e3a5edc7284193803a04a418f81931d8a0b0c16d8eef1ca2047c174989903b9064e00e831f064e04a40c98e5105be0b1478e8eef0e862b1417481d59e2a34fc0f38ed48327007418f83270e4204c4bdb95e30ab905a60c681a7214200c207ac169002e288a06fc0df0a7603d20b6c14d0aca51bc0b684e109de4e842ca40f581c6037cc6380f50a6e1f642768192830312640c74169803a2a3208dc75f0235057e0b481d503024afc00c815f03670a54094415f803a0e3c0af80ad036606e439487270056076c19195ee83b70e3cb4b850f24fe19c40474181a57e1ca40c041d580d6247201ed16b007906763758388831f063c00e8a80831f005c50b415d803a067a094c01d141e005c5234123803a06640a1410b99160b6c65140b98172042a049c093010902e617080b882030ba423581d481e7007407c819f0829033e08080ce81c30a3416984e681270b7416d8eae810b3d9c02d82df1cbd01d6007808500ea1c449834075afde5e2c042871d001e024c3a387170c6a1b4419d802100ea062a049c01d0056024cbc681da815300740cf80b0812700740078085069a0f6c8d887432fde5e2c55d802b03be5e34049831f026202a423881b92aea236407080f30252384c1628e0481c302a42c684970afe46dc0704093867661f415a8020810b00acb5b8abb2f1a1d94295852526061a7c091808515422a54b618aac810b048c0498525005602140ae801706b22d32091c01d012600ac091808502ba0d6424b819d01e60c5470d415d803a076a091c01d21de0dd4981869f012614ac292802b001e048c75e815d03f604c40cc8355031d048e8d8812306b22f845ef96c317b9048e8a4830d095a1cd40914093803a00ac8d8978d0126076c0fe801d06ca28520fec01d17b1024e00e871d2e5e1aac35792b72f1a00ac0078ebd11ee060c0cc873101260cec4e341fb84463af400841f18ee6028c3b041ed803a2c7c035831283bf00741964181803a1ff2082c01d0a1500d601a8030816706040824035816600d42bc822e806b02cc135803510e902b6b4b838f03be023a054c01d071e066200ec1ed015a07b400e80a9013211e42d5888881530ac405441ed803a02d603381ed016a016a0f6c2432c2907ae49a84bc800300044d641e980020922051c0010145076e000967a81170004045413b800204ea0e5c00104ad052e000814a80f7000403d41c780025a6a0a4c0010291015e0008056828700040a141c58002108a0e1c00107fd06fe00082fc82ff00040bf41bd800228d20ddc001103506d600085b08367000427841b1800222420d7c00110c101d6000807481df00040774189800206220d2c00105d9068600082108337000446f419780022b720cac0010425063e0008f02831b00046dd418b800223d20c3c00111d906160008b6c830700043b3417d800210c20bdc0010fe905de000836082eb0004134416f80021c1a0b5c0012ee90596000826c82c300048a1415f8002512a0aec0012c51055600093b682a30004418414f800254c20a3c0011e5d05160008310827f00044474139800246d2099c00119e104b60008f76824f00043c6412380023fda090c0011df904760008cee823700043c7411180023fe2010c0010041042e0008e928213000477d410780023142082c00119e9040e0008cae81fb00041a540fb8002346a074c0011d9503960008d3881bb000471440db80020d1a068c0011f2d033e0008dec818700047fd40b98002400a05bc0011c5502b6000801d015a216c0058469083d02d611f80328167000420f40b18002)))) (q (q (ReplayFast.packedGroup 6 0x41600381b081ff001c0ef40e5800e1a4206fc3ed0951035e1f683d0819b0fb41eb40bb87da0f4a05ac3ed0c8502ce1e4818e814f120c0c740a5880a063a051c407031d026e248818e812b12140c7409387ee063a040c081031d0236201818e802f07ec00b8b1080d7217c0cb4067814a07c2030c6a703fd00561ae801480470504092400f804601ac007809a8047003c0308017004603d4082801900ce0f148d8819280cf005c007819e8047003c00b819f014e003c00b8193229e02140339277107e25ca007c0612362003c00b81f3090e008c044c489012501ae05d806b090e122400c815f016901ae00b800f03e500d600383c6801f00d4035800f02b9021e0178bd480d701ac89b806080d700d422d8018806b021c046837b011200d40358094811b0224035808706f600d435282130146063c248808d0ed2239c13e95d88147021c1bd8089006a01ac10985650d4a0f742c99869107e207c890827d2af5022603091b1001e018400b80a30112240410e4095802e089a043c0a7002e127404a806b010e02cc0728212810f02542b2849d031e003c2c9883f2242207c1ee86a908c649040718086812b003c00b80a3012a003c05dc017045102ce007801f01ea005c0ed80a30426159428e814d2e3e20fc420822f092e07f204ac0890175021e24b801703da0232007c00f014e258c042402b831e126c00c400f800e003c015925b004500ae2bb8007035e0dea007c0612362005c0c9800f010e1a9407a84170056063c24d809280571c541ee860f0a3e208c96a9275107a1d4c0ce400f810e105c2b78061012a02cc352849b031e4c3c410881727de0a5c094802b02b2021400780cc8057018404a80870166126c0c7802b0d4a4c3c14b81290ade105c410881727de164400b8139019a0892059c0950056127c01140958056018400c829d0166008a032c06503a5021e0438095018f125400c4095812a029c05ac29d004502560398095002e124c05381fd00c212640c78abf104a225448980f50167619c0d940a7a362018204fc7530eaa0214003886a812b0214003925a81131aa406f4067803e0dea030c017032d00d635280e302d900b697d804d0bde52ac01a954300c21c040c884d7085e001c9618253005a163c2a681be805b001c02685ef29564bec0308701035206d483e852307ee00b485a4061809a00d497d85ef295641f40d4820100c206940c4854d02ae19ac34983e280c3001c12988848087001c0d04035806a17bc83e92fb0352001c42e8627034100d683e85ef25f606a400381a1009a52ac29180350062217410b81c90c0e181410792430086088caf280228087490c04f4035800e1c040da874c805f00bc01140318082071c2bd84070062010493492c28063101cc18402d9722590a003c02d023600c400384368063010c0038031109a00c407f80348063035c0c640078062018436b8007031a019c0038035806200b4a5380350ebe049a003c115000d019e033803080c3001c08a8061008700b4021803080c30184018818d09221274a5340618112127c04a808900621254a5380610395025608b8006811300c400381990b1e02ca030c015031e41f4a538060800f022425e8089014e0254a498006812b029c0638089012a21d40034089814e4ea49dd8088814f0a4c0a1802d014e607c0f48232816700b405982330319029e11d80150482317203cd01d1ada0fbc80b4031823600b603c802d014e069a016c079014e15f43c080b5006217a441a818d1212098ca5392e1005a03d205ac0790482005203cc079016a035e022817e80f3069c06b85770af615f43c0818d006201e497d94a70bd237e46fa801f093a03d40c78ae307de098c69040e5831e0214a5f883f20ca207c24581f301c60f74232928d04fe05c205cc48b0031024e14e8018810b289400b81dc80ff122400c4075810a024c05c401f803e03ec380801902ba04c472882990421007e072807500fe03fc00f80fb0e02127408a8113031e4c4405b407581fe007c07280fb0e02041c24e818f262201d431a8115022602da03ac01f00ea061a083c15d023d03fe07280fb016a23240d340fb8022039611180b5277610d40c640758296122c03a801102c20884a4987630db2044ca72808a819f080ca7f40b7a3da34fa057c219015713e4094409b815e005c5064033822200ca04bcd271c5e0fbc718405d81ca07e400d402f864a005c10640158156005405b804708aa179c1ec88db01aa096404b809b00ba1a644688649005d01760558015016e272c22a849d00b902de07f8005016e03ec07f837b002a02ac08a844f093604f488588d1031e03d4b2c860f2752051a05bc58901fe03ec00a80ab035201142f48115089e126c09e910b11a2415c06a818f019e19243f780b7206503fe07d8015046a01ea07dc015086e02aa00ac01501af0a3c00c40af845202a200ac0af092e02ac05a9493002902be019837b0cce02bc04340ab8156069a067c577000902ae055818c816f041c08e83ef026502ae05b80ab000a1254a538030816f02ac24e80b7031e02d483e8234815f125400240ab8032033c07d8243054a0aa405580af0066060c0a880b7888e1b5c0de405d8032017405a80ff01ae02da0dec48f037a063a088c6c90d9a0442090c0e500360fbc0904243848a03ea11fc47105ce) (q (ReplayFast.packedGroup 6 0x71401c80b9023202bc07b9137040100e600f8047008200c4079401f803e00e401683d50bd604d419d806f013100ee01d800d007200c401680cf01ea0dec30780750a3e0ee437580cb227a0214421944c807700b40cd8047005a059401895010b160104023801f007200b42f380d701da0464257857b081a4a640b5401f805a007c044400d805a003401d80898046008201dc00d005a007e0238144801b00e401681ad0076007c04485eb07aa035c00686fb07b605ac19d8345218a01c409b812b02110226016803900e9007e018803b003e021401c802d088e111421c8091026a05540444091803e17acb54816b02064a6201dc039005a00ec04883cf079a01d401a971302d5024601d8047007200b40b285e701da135c06b403b835a019401c8031005a024401280ad0076039c07580de815b06b4032802d006200e40488025044205ac11681030d0a48f40b380cc812302b4238833b2fde0242056c11b0676497a03fd3df01e90196005807e8073019401c804b00ff008c016807f017e059203fc02300b101960258445099a02ea01cc04b0046016402580ad07aa16b42d480bb098e494401c8023258600c401680650172059408980af011601fc0a782e9205901fe016804b0042070c05d84af00724a640d54065aa02162c1bd84af010a0594089808b00ca031407a807f0009031608e963480cb019406d40ad805a066a048c1371e0d022665c929880ff183cb004059805a066c02c40238bce008a039cf5b1bde38b48038d6700a302440284031805a02b4039837b033600c4044805902ca008403f80c5028604540824089815a00b40cd807306f615dc2c485e707aa035c0058047009612bc0a290cf0ef605ac1a1833b01120522065c5eb006a0f52056c0ad06f601ce0398487092600b402c868307aa00240058047008203c405e405982ca00840238058815b02b4065410b86b20212082c08b01ff48ec45040ed87aa011c11840cb81321b1401682af018e01fc06583d501ae011c2b9852102f9032e01685e70bc202063628165004200cc089923b0115013608a81650bce08c2016c5ef009a00b404083d500d3124c03480c6815b04040424081805a00ae0c0802b00d30a741bd405582de087c034838d00a900b642e804d0bde03fc01680cb00ee0204076811e805b03fc08280c9005a02142f781a9003204e4099837b000a0d640cf81f30ac61a94c3480d901c6046405480ad0181041642e80ff005a021402685ef07aa020403d800502030d6404c40ff90ba026c08f820901e646a4a3240f986f61afc09740ed81f2045a074c797060500b601a802c81b70dec0028129010a03d43089600801f003c2b540d5801e08aa069c00f043501460078050819f003c50f4099801e05ca041c56330d100a604280ff005101c619d813e80bb121c1bd40458b525ea201bc5e90222094a011c44707a9006e09782fa8023006c02286ed006e0adc0ec802303c603a471e80111da21b5c49a8d9502b615aa008c01b0022076408586610315011600d8011008a0084bae805c808b07640388935008901c600d805d00225d740a2405d8022008c699826f1a6100460088d3f0046078c76a4059813253b2008c011008b008c4674011802200de0118c40803b003c00e4011807e006c4988e79002202140588f190eda3c72011c01b008a006c2ff81d92116006c08c802303b200dcc6640458bfe0764a87402383b2006c2ff950f0de5006e296808303b201c400d8023126a17a4022810b115e098c08c404583b2094c06d8ef1028d008e069801b00e2020c022802304a2033c06d4023808a034c00d81d902ea016401f81a92a1a068c02c803f035219aca8780230b52589a022c01b00e2076402e804502ea046404e9511226e03b2022c1d9008a573c11e81f91e260b1c77540d383b20a84151810b05260dec04c80450272035200dc0830202075483b80d3003605340f281051da1053678781058eda0044042410183aa00fc0ec960880e3020c0ec832f03aa41dc01f80d32c1201c2069ced303ca3c4a038c08303b2034c19786eb03b2217400d81d5007e04047878d9b1e121db42158085020a01c47258e733051040600d81e51b2a3b34768876d101212dc25c839b0555034e0ec8083008a07042d480d303aa16b42d4810081a7020c0ec90bf01a60aac16f801b81d2079400d4137801e04da076c05f29c6403407688a1029702e41bd408383b2052c0fb81e502c63b2402c808318e23bdc08682811c29020eb9d81d9029607dc0b1803f03ca020c764414bae763bd40fa81e11a763b3c02c81d3007e18147888083021a5ce2041c0590105051e12f8119007e05da07ec2f705d20bbc17a9885029e1fb42a980fc8287031c928414180f60dea09ec07306f503362f580cc81f303e4c0a40df81f2037a041c0f9010503c607c80f0813703e40ae40198136006204ac095003101ee03d80188103020400c40c98192006209cc497003104ce23f8018821f043c00c4115822a0062086c10d0031045e08b80188227044c00c407d80fa006203bc0770031039e0738018817f02fc00c40c5818a0062095c23f298901a619d81cc809f06b4027405780d2015a092c00702d1014e0a98052821707acc0f41038216040a08ec7210471046e0d6812a80db001c0364111800e0a7a083c0070375) (ReplayFast.packedGroup 5 0xa04bd7401b810a0d6400481f308be067a009c11502720492002c13302720014330837b0c1a031c00c80e5010a002ca5f884510d21b3c35280d280170a6c0cf4005827204cc00580c902ea1ecc0b28013000615540638019006a006cc60800f02ca5d740ba87b304164c0c00280e1005e61f40bd8fee803702142f180f5016a52a4378910704160072009c00b000603242aa81330272006401a80850026178c02482b702ea1eccbad801b01ea52a43789107003b221c01790268037002c024975b0c4a0adc2f180e90261004e00580c902c9002e09c829106f5002635281f28007007c015800300b200241ec801f014603cc0014009803e02cc2578009088e000c052809301460234016800b0b16022c05791a929da1fb400984212c79002e00f80b3095e0024053858b088e179c00180a501460234016814501de02f4118840d08de1d7cbea8043011619ac30380628013007c0518003014a00b4004800b028a0274078805f0115002e001801f014646a4004c09b28c9000e001801f01460294011802d001604a4a4e80572509000e00581290046007c05280a3011a00b4004801b095e00840f79619223600740014021803e006c257800b012a01ec049808d004e163c2c694f3005e04dc1038cf88037002400d802d0c29006e005801f0032024c04680fd039e01140e840098016007c00c80a50126028c046802d0bd6006c8498009015603f40e7401b803e002c05280930146023401684af025202ac62580268017007c04a807b014a028c01682150016008491d801a801700c42f5801f003200b4051807b012a008c05282150016424ca2d80392992193c302825c8073007c01180a500f657ac1bd400b8bd6002c02381c3028a059408c82372476403432a94e10ef61e040278153005e34242ad4031803e028c01680a504320854011807b06f6025400c80310d0a00e407f8020807306ac1ec82e9205a0614aee4031828a059408c906d0bce5384806805f046244dc3af815303ae5f542da93c500e204d2013c7ed2c31008e0168115003e01ec00c804d021e025405280a302ca03bc0a2808b247601b4017901f1ade3d9471b80511c01007e016800d003e04540b280230096066c2f380d7028a043c0188027009a1d7c2bd812702d60cec2868198804f00b4006801f022a0594011800b028a066c2f380d7095e009c004810f022e00c436281c5017202bc04581c30332163c8e681cf03ae065c0ec85f1007201cc0bc8341098650b201cc03900760e5c061403b8b9e49843f287f70c2e1cbc1004039872e016a00fc00d0062026a006c02d033600ec0068065005a007c00480470082))) (q (ReplayFast.packedGroup 4 0x2002c013027204cc0438013000a04e41bd8133018e002c0048081089e003c0ca8122801f003c00c8139000a004c005813306f602840048081088e04840d6858d0eca087c00d4009801604cc09c8085001e02840d6858d00260014004835d019205943b2821f00360464045803d0e5a403200dc07700fa19ac01284b510e100260638019026604e41bd8085002607cc0cf80090ac661a406c80e307ce02a2007c139001d002e09c837b00160a5c094400b8026001409c837b003201fc0428013000a04e41bd80c70266006400d80290192007408c80d9003e1a7c06980830015007e450837a803b006c09c837b005206dc0dc871d0352082402a806a80371d940d4858d0026113c2f4801b023208ec104803f00ee19f400e866b10e10076b5482e4803704342238013000a02dc00c4013800a04e40638019022e004c001801d0036007c01b8021011e0662010c01d018e030200fc37b0d9a01e200dc01d00260454077810f000a04e41bd80c70266006400f802104a600d4042801b06b2087c364876f03e6067c07c800f30d206dc07180530151008600c81390266031c08a81750cc20dec14d80d3001600241f286ce803f037400f827301a1007e1bd8253006648ec13c812c803b006409c8005022e043c0098003014204cc045923b012e) (q (ReplayFast.packedGroup 3 0xc02e809b033e079c89b89030151002e8d88009832e001e14c8003802602c404c80130276042c001800b20ee044c004400382820264003800d0006004c786400d80260032001c3b90026004405b80031e350046009801102520ee405b8013013204ec102827b1da9001e00380150109004e0098591002e006c0cc815f00c1005e009801b0282005c00c814b00cd0066a5e883f103e1e5400c930e8037004c2c88199021e473200bc001002d00663548060802704f4067400180d200d4042800101360404058400f813e0dea005c0fb06f50026083837a800b619c1bd40038daa0dea000c005000e03942be80c90006) (ReplayFast.packedGroup 1 0x1320a6c00381970002001c0f3800903e6105c0058193000603543b4819f001e4b5c14a87150252001407a40098002002c00381930012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38695 : (runProg 6 (evenMask 217) (s38695,get4 s38695 0) p38695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R (R Z7795 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1019,Z4897,Z1019,Z1019⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z3874,Z186,Z186⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z5012 u12 12) u76 76),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u104 Z2080 104),Z6132,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2772,Z7248,Z2772,Z2772⟩⟩,⟨⟨(R u24 Z365 24),(R Z4206 u27 27),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1407,(R Z5087 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2233 107),Z6682,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2984,(R Z7366 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z767,Z4712,Z767,Z767⟩,⟨(R u93 Z1601 93),Z5272,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6904,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3201,(R (R Z7566 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z7848 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1931 109),Z5828,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,(R (R Z7106 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1213 24),(R (R Z5030 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 Z2096 104),(R Z6234 u16 16),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2795,Z7284,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1461 u90 90),(R Z5150 u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3035 107),Z7402,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4747 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z5302,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z6932,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u128 128),Z7610,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1109 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1976,Z5868,Z1976,Z1976⟩,⟨Z2678,(R Z7177 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z277,(R (R Z4084 u12 12) u76 76),Z277,Z277⟩,⟨(R u26 Z1311 26),(R (R Z5046 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,Z6314,Z2180,Z2180⟩,⟨(R Z2838 u87 87),(R Z7303 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4568,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1507 93),(R Z5170 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2314 109),Z6779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3092,Z7444,Z3092,Z3092⟩⟩,⟨⟨(R Z933 u90 90),Z4768,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6961,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,(R (R Z7711 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R (R Z4960 u12 12) u76 76),Z1141,Z1141⟩,⟨(R Z2018 u40 40),Z6044,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2734,Z7206,Z2734,Z2734⟩⟩,⟨⟨Z315,(R (R Z4116 u12 12) u76 76),Z315,Z315⟩,⟨(R u26 Z1327 26),(R Z5066 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2214 43),Z6534,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z7328 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4648,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u26 Z1536 26),(R Z5192 u78 78),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 Z2331 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),Z7484,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u24 Z994 24),Z4861,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u107 Z1818 107),(R Z5691 u27 27),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6999,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,(R (R Z7753 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7813,(R u65 Z19 65)⟩,⟨Z1029,Z4902,Z1029,Z1029⟩,⟨Z1877,Z5781,Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z7049,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3878,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1164 23),(R (R Z5016 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 Z2084 104),(R Z6170 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2776,(R (R Z7256 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u104 Z383 104),Z4224,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1411,(R Z5098 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2994 u90 90),(R Z7378 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z775,Z4732,Z775,Z775⟩,⟨Z1608,Z5276,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6910,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3205 u128 128),Z7584,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1097 24),(R (R Z4921 u12 12) u76 76),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,⟨Z2665,Z7140,Z2665,Z2665⟩⟩,⟨⟨Z256,Z4032,Z256,Z256⟩,⟨(R u24 Z1217 24),(R (R Z5034 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u104 Z2100 104),(R Z6254 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u23 Z2807 23),Z7288,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4480 u27 27),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1493 93),(R Z5154 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2274 107),Z6751,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3044 107),Z7413,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u128 128),Z5310,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2506 113),Z6937,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7623,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z4944 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u104 Z1982 104),Z5964,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u49 Z2687 49),(R Z7181 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z289,(R (R Z4100 u12 12) u76 76),Z289,Z289⟩,⟨(R u26 Z1315 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2197,(R (R Z6346 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u24 Z2844 24),(R Z7310 u16 16),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z559 u76 76),Z4584,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1514 93),(R Z5178 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2319 109),Z6788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),Z7451,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z971,Z4782,Z971,Z971⟩,⟨Z1772,Z5495,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6967,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R (R Z7726 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R Z1145 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2025 104),Z6062,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2754,Z7217,Z2754,Z2754⟩⟩,⟨⟨Z335,(R (R Z4142 u27 27) u78 78),Z335,Z335⟩,⟨Z1388,(R Z5070 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2219 43),Z6556,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2942,(R Z7344 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨(R Z1543 u29 29),Z5203,(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R u45 Z2335 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7497,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1000 24),Z4867,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1830 107),(R Z5706 u27 27),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z7005,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,Z7763,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R (R Z7817 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1882 104),Z5785,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2646,(R Z7055 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z5020 u12 12) u76 76),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u104 Z2088 104),Z6208,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2780,Z7263,Z2780,Z2780⟩⟩,⟨⟨Z390,Z4246,Z390,Z390⟩,⟨(R u26 Z1426 26),(R (R Z5130 u27 27) u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2241 107),Z6714,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2998 u90 90),(R Z7389 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z813,(R (R Z4736 u12 12) u76 76),Z813,Z813⟩,⟨Z1617,Z5288,Z1617,Z1617⟩,⟨Z2435,(R (R Z6916 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3209,Z7595,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R Z4928 u12 12) u76 76),Z1101,Z1101⟩,⟨(R Z1966 u40 40),Z5855,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2670,(R (R Z7166 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z267,(R (R (R Z4052 u12 12) u76 76) u78 78),Z267,Z267⟩,⟨(R u24 Z1227 24),(R (R Z5038 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,(R Z7293 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4500 u27 27),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1497 93),(R Z5158 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z6765 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,Z7419,Z3067,Z3067⟩⟩,⟨⟨Z883,(R Z4759 u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5358 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6944,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z7630,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z4949 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1986,Z5994,Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,(R (R Z4104 u12 12) u76 76),Z296,Z296⟩,⟨(R u26 Z1319 26),(R (R Z5054 u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,Z6416,Z2201,Z2201⟩,⟨Z2867,(R Z7316 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z659 109),Z4604,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1518 93),(R Z5184 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2323 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3104 u128 128),Z7456,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z4809,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1778,(R Z5665 u27 27),Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6985,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,(R (R Z7731 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3858,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R (R Z4994 u12 12) u27 27) u76 76),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2035,Z6072,Z2035,Z2035⟩,⟨Z2760,Z7223,Z2760,Z2760⟩⟩,⟨⟨(R Z349 u87 87),(R Z4160 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1392,(R Z5078 u78 78),Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z6582,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2959 26),(R Z7353 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4690,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1560,Z5219,Z1560,Z1560⟩,⟨(R u45 Z2339 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),Z7526,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1004,Z4880,Z1004,Z1004⟩,⟨(R Z1858 u40 40),Z5766,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2575,Z7018,Z2575,Z2575⟩,⟨Z3569,(R (R Z7768 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R (R Z7831 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z4913 u12 12) u76 76) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1918 109),Z5802,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R Z7065 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z5025 u12 12) u76 76),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u104 Z2092 104),Z6220,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2784,Z7274,Z2784,Z2784⟩⟩,⟨⟨(R Z400 u88 88),(R Z4268 u27 27),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1446,(R (R Z5136 u27 27) u78 78),Z1446,Z1446⟩,⟨(R u43 Z2245 43),Z6720,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3016 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4743 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u24 Z1630 24),Z5296,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6923 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3234 u64 64),Z7601,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z4932 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u104 Z1970 104),Z5859,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2674,(R (R Z7172 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z271,(R (R Z4062 u12 12) u76 76),Z271,Z271⟩,⟨(R Z1304 u90 90),(R (R Z5042 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨Z2834,(R Z7298 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z512,(R Z4508 u27 27),Z512,Z512⟩,⟨(R u93 Z1501 93),(R Z5165 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2310 45),(R Z6770 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),Z7435,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z922,(R Z4764 u78 78),Z922,Z922⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6952,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R (R Z7696 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z4956 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1994,Z6034,Z1994,Z1994⟩,⟨(R u113 Z2719 113),Z7193,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R Z4108 u12 12) u76 76),Z300,Z300⟩,⟨(R u26 Z1323 26),(R (R Z5061 u27 27) u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2205,Z6518,Z2205,Z2205⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7322 u16 16),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z679,Z4632,Z679,Z679⟩,⟨(R u26 Z1532 26),(R Z5188 u78 78),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2327 109),Z6815,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3134 109),Z7463,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z989,(R Z4847 u27 27),Z989,Z989⟩,⟨Z1782,(R Z5670 u27 27),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,(R (R Z7740 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R (R Z4998 u12 12) u27 27) u76 76),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u104 Z2076 104),(R (R Z6098 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2768,Z7239,Z2768,Z2768⟩⟩,⟨⟨Z353,(R Z4176 u78 78),Z353,Z353⟩,⟨Z1397,(R Z5083 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z6620,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z756,Z4701,Z756,Z756⟩,⟨(R u23 Z1581 23),(R Z5255 u27 27),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2360 109),Z6898,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3184 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4891,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1866,Z5772,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7788,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R Z7796 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨(R u104 Z1874 104),Z5778,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2613 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3875,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1159 23),(R (R Z5013 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z2081 104),Z6134,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2773,Z7249,Z2773,Z2773⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4208 u27 27),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1408,(R Z5093 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2986,(R Z7368 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z772,Z4716,Z772,Z772⟩,⟨(R u93 Z1602 93),Z5273,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6906,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3202,Z7578,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R Z7850 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z4918 u12 12) u76 76) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1939,Z5830,Z1939,Z1939⟩,⟨Z2662,Z7124,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1214 24),(R (R Z5031 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 Z2097 104),(R Z6236 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u23 Z2796 23),Z7285,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z449 65),Z4356,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5151 u78 78),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2270 107),(R Z6732 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z7406,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4748 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1657,Z5305,Z1657,Z1657⟩,⟨(R u49 Z2491 49),Z6933,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3260 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1110 24),(R (R Z4937 u12 12) u76 76),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1979,Z5869,Z1979,Z1979⟩,⟨Z2679,(R Z7178 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z283,(R (R Z4088 u12 12) u76 76),Z283,Z283⟩,⟨(R u26 Z1312 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2192,Z6316,Z2192,Z2192⟩,⟨(R Z2839 u87 87),(R Z7305 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1509 93),(R Z5171 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2315 109),Z6780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,Z7445,Z3093,Z3093⟩⟩,⟨⟨(R Z934 u90 90),(R Z4772 u27 27),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1768,(R Z5448 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6962,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3380,Z7714,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2020 u40 40),Z6046,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2748,Z7211,Z2748,Z2748⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4120 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1330 26),(R Z5067 u78 78),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2216 43),Z6542,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R Z7330 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4673,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u26 Z1537 26),(R Z5196 u27 27),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2332 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),(R (R Z7485 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u24 Z995 24),Z4863,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u107 Z1819 107),(R Z5693 u27 27),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z7759,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R (R Z7814 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1030,Z4903,Z1030,Z1030⟩,⟨Z1878,Z5782,Z1878,Z1878⟩,⟨Z2626,Z7051,Z2626,Z2626⟩⟩,⟨⟨(R Z192 u76 76),Z3879,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z5017 u12 12) u76 76),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u104 Z2085 104),(R Z6172 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2777,Z7257,Z2777,Z2777⟩⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨Z1412,(R Z5100 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2238 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2995 u90 90),(R Z7381 u16 16),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z776,(R (R (R Z4733 u12 12) u76 76) u78 78),Z776,Z776⟩,⟨(R u93 Z1610 93),Z5281,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6912,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3206 u128 128),Z7586,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1098 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1962,Z5842,Z1962,Z1962⟩,⟨Z2667,(R (R Z7144 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z261,Z4036,Z261,Z261⟩,⟨(R u24 Z1218 24),(R (R Z5035 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z2101 104),(R Z6256 u16 16),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2815,(R (R Z7289 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z478 26),(R Z4484 u27 27),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1494 93),(R Z5155 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2276 107),Z6760,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),Z7414,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5311,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2507 113),Z6939,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R (R Z7626 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4946 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 Z1983 104),Z5972,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u49 Z2688 49),(R Z7183 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,(R (R Z4101 u12 12) u76 76),Z292,Z292⟩,⟨(R u26 Z1316 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2198,(R (R Z6348 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u24 Z2847 24),(R Z7311 u16 16),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨(R u93 Z1515 93),(R Z5179 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2320 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3101 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z972,Z4783,Z972,Z972⟩,⟨Z1774,Z5499,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z6969,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7727,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z1146,(R (R Z4965 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u104 Z2026 104),Z6066,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2757,Z7218,Z2757,Z2757⟩⟩,⟨⟨Z344,(R (R Z4144 u27 27) u78 78),Z344,Z344⟩,⟨Z1389,(R Z5071 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2221 43),Z6562,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R Z7348 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z736,Z4685,Z736,Z736⟩,⟨(R u93 Z1547 93),Z5204,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2336 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,(R (R Z7500 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1001 24),Z4873,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1833,Z5755,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7007,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,Z7764,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7826 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1887,Z5786,Z1887,Z1887⟩,⟨Z2647,(R Z7057 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z5021 u12 12) u76 76),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u104 Z2089 104),Z6214,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2781,(R (R Z7264 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u104 Z392 104),Z4248,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1428 26),(R (R Z5131 u27 27) u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,(R Z6715 u16 16),Z2242,Z2242⟩,⟨Z2999,(R Z7390 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z823,(R (R (R Z4739 u12 12) u27 27) u76 76),Z823,Z823⟩,⟨(R Z1623 u87 87),Z5289,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6917 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3210 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R (R Z4929 u12 12) u76 76),Z1102,Z1102⟩,⟨(R Z1967 u40 40),Z5856,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2671,(R (R Z7169 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z268,(R (R Z4054 u12 12) u76 76),Z268,Z268⟩,⟨Z1254,(R (R Z5039 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R Z7294 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4502 u27 27),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u93 Z1498 93),(R Z5160 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2301 45),(R Z6766 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),Z7421,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4760 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5362 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7632 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R (R Z4950 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1987,Z6012,Z1987,Z1987⟩,⟨(R u113 Z2713 113),Z7189,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4105 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1320 26),(R (R Z5055 u12 12) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,Z6436,Z2202,Z2202⟩,⟨(R u104 Z2869 104),(R Z7318 u16 16),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4612,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1519,(R Z5185 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z6807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7457,Z3105,Z3105⟩⟩,⟨⟨(R Z985 u87 87),Z4812,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1779,(R Z5667 u27 27),Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6987,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,(R (R Z7732 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3859,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R (R Z4995 u12 12) u27 27) u76 76),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨Z2762,Z7225,Z2762,Z2762⟩⟩,⟨⟨(R Z350 u87 87),(R Z4166 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1393,(R Z5080 u78 78),Z1393,Z1393⟩,⟨(R u43 Z2225 43),Z6594,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2961 26),(R Z7355 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z749 u16 16),Z4692,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5221,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2356 109),(R Z6885 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3180 u64 64),Z7527,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1005,Z4881,Z1005,Z1005⟩,⟨(R Z1862 u40 40),Z5767,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2576 49),Z7020,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,(R (R Z7775 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R (R Z7832 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1042,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5805,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2653,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3976 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z5026 u12 12) u76 76),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u104 Z2093 104),Z6226,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2785,Z7276,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1448,(R (R Z5137 u27 27) u78 78),Z1448,Z1448⟩,⟨(R u43 Z2247 43),Z6722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4744 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u24 Z1636 24),Z5298,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u104 Z2476 104),(R Z6927 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3235 u64 64),Z7602,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1106 24),(R (R Z4933 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1972 104),Z5862,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2675,(R Z7173 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z272,(R (R (R Z4074 u12 12) u27 27) u76 76),Z272,Z272⟩,⟨(R u26 Z1308 26),(R (R Z5043 u12 12) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2835 u87 87),(R Z7299 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4512 u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1503 93),(R Z5167 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2311 45),(R Z6774 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),Z7440,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4765 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,Z5380,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z7703,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z4957 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1996,(R Z6038 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z7198,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4110 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1324 26),(R Z5063 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2206,Z6520,Z2206,Z2206⟩,⟨Z2893,(R Z7323 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨Z1533,(R Z5189 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2328 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3137 109),(R (R Z7467 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u24 Z990 24),(R Z4848 u27 27),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1784,(R Z5671 u27 27),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6992,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z7743,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z177,Z3866,Z177,Z177⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R (R Z4999 u12 12) u27 27) u76 76),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u104 Z2077 104),(R (R Z6100 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2769,Z7244,Z2769,Z2769⟩⟩,⟨⟨Z354,(R Z4180 u78 78),Z354,Z354⟩,⟨Z1400,(R Z5084 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2229 107),Z6638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,(R Z7362 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3189,(R (R Z7545 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1009,Z4892,Z1009,Z1009⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z7031,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,(R (R Z7790 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7810,(R u1 Z8 1)⟩,⟨Z1024,Z4900,Z1024,Z1024⟩,⟨(R u104 Z1875 104),Z5779,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2614 113),(R Z7037 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3876,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1160 23),(R (R Z5014 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2082 104),Z6154,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2774,Z7253,Z2774,Z2774⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨Z1409,(R Z5094 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2235 107),Z6694,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨Z1604,Z5274,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6907,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3203,Z7581,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7851 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1095,Z1095⟩,⟨Z1943,Z5832,Z1943,Z1943⟩,⟨Z2663,Z7134,Z2663,Z2663⟩⟩,⟨⟨Z244,Z4029,Z244,Z244⟩,⟨(R u24 Z1215 24),(R (R Z5032 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2098 104),(R Z6250 u16 16),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u23 Z2797 23),(R (R Z7286 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z455,Z4364,Z455,Z455⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5152 u78 78),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u107 Z2271 107),Z6739,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4749 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1663,Z5307,Z1663,Z1663⟩,⟨(R u49 Z2495 49),Z6935,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),Z7614,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z4940 u12 12) u27 27) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1980 104),Z5870,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2680,(R Z7179 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z285,(R (R Z4092 u12 12) u76 76),Z285,Z285⟩,⟨(R u26 Z1313 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2195,Z6332,Z2195,Z2195⟩,⟨Z2840,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z557 107),Z4576,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1510 93),(R Z5174 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2316 109),Z6783,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3094,Z7448,Z3094,Z3094⟩⟩,⟨⟨(R Z960 u27 27),Z4774,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1769,(R Z5449 u27 27),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6964,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,Z7723,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2021 u40 40),Z6048,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2749,(R (R Z7214 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z328,(R Z4124 u78 78),Z328,Z328⟩,⟨(R u26 Z1333 26),(R Z5068 u78 78),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2217 43),Z6552,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4675,Z696,Z696⟩,⟨(R u26 Z1538 26),Z5198,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u45 Z2333 45),Z6860,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7487 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4864,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u107 Z1827 107),(R Z5696 u27 27),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z7002,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z7760,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7815,(R u65 Z21 65)⟩,⟨Z1031,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1031,Z1031⟩,⟨Z1879,Z5783,Z1879,Z1879⟩,⟨Z2628,(R (R Z7052 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u76 76),Z3880,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z5018 u12 12) u76 76),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u104 Z2086 104),Z6194,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2778,Z7261,Z2778,Z2778⟩⟩,⟨⟨(R u104 Z386 104),Z4236,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1413,(R Z5101 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2996 u90 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z811,(R (R Z4734 u12 12) u76 76),Z811,Z811⟩,⟨(R u93 Z1611 93),Z5282,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6913,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3207 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1099 24),(R (R (R Z4925 u12 12) u27 27) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1964 u40 40),Z5852,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2668,(R (R Z7151 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z262,Z4048,Z262,Z262⟩,⟨(R u24 Z1219 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,(R (R Z7291 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4492 u27 27),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1495 93),(R Z5156 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2294 u76 76),(R (R Z6763 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3047,Z7416,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5312,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z6941,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7628,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R Z4947 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u104 Z1984 104),Z5988,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u49 Z2694 49),(R Z7184 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4102 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1317 26),(R (R Z5052 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2199,Z6362,Z2199,Z2199⟩,⟨(R u24 Z2853 24),(R Z7313 u16 16),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 Z622 45),Z4588,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1516 93),(R Z5181 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2321 109),Z6796,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,Z7453,Z3102,Z3102⟩⟩,⟨⟨Z982,Z4789,Z982,Z982⟩,⟨Z1775,Z5507,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z7728,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3831,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1147 u88 88),(R (R (R Z4992 u12 12) u27 27) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2028 104),Z6068,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2758,Z7220,Z2758,Z2758⟩⟩,⟨⟨(R Z347 u87 87),(R Z4152 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1390,(R Z5072 u78 78),Z1390,Z1390⟩,⟨(R u43 Z2222 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2950 26),(R Z7351 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4687,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1549 93),Z5205,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2337 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,Z7518,Z3176,Z3176⟩⟩,⟨⟨(R u24 Z1002 24),Z4874,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3546,(R (R Z7765 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7827,(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,Z5787,Z1890,Z1890⟩,⟨Z2648,(R Z7058 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z5023 u12 12) u76 76),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u104 Z2090 104),Z6216,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2782,Z7268,Z2782,Z2782⟩⟩,⟨⟨(R u104 Z394 104),Z4252,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1431,(R (R Z5133 u27 27) u78 78),Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z6717,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4741 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1625,Z5291,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6918 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z4930 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1968,Z5857,Z1968,Z1968⟩,⟨Z2672,Z7170,Z2672,Z2672⟩⟩,⟨⟨Z269,(R (R Z4056 u12 12) u76 76),Z269,Z269⟩,⟨(R u93 Z1292 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R Z7296 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4504 u27 27),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1499 93),(R Z5161 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2307 45),(R Z6768 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3074 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z906,(R Z4761 u78 78),Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6949,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,Z7693,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R (R Z4951 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1988,Z6014,Z1988,Z1988⟩,⟨(R u113 Z2714 113),Z7191,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4106 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1321 26),(R (R Z5056 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,(R (R Z6446 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u104 Z2872 104),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u26 Z1530 26),(R Z5186 u78 78),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2325 109),Z6810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),Z7459,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z986,(R Z4839 u27 27),Z986,Z986⟩,⟨Z1780,(R Z5668 u27 27),Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6988,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3860,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R (R Z4996 u12 12) u27 27) u76 76),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨Z2763,(R (R Z7226 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z351 u87 87),(R Z4168 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1394,(R Z5081 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2226 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2962 26),(R Z7357 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z753,Z4696,Z753,Z753⟩,⟨Z1572,(R Z5248 u27 27),Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z6891,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R (R Z7530 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1006 24),Z4882,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1863 u40 40),Z5769,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2579 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3599,Z7778,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z7845 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1067 u29 29),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1925 109),Z5811,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2654,(R (R Z7094 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z5027 u12 12) u76 76),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u104 Z2094 104),(R (R Z6230 u64 64) u128 128),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2786,(R (R Z7277 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z437 65),Z4300,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1457,(R Z5148 u78 78),Z1457,Z1457⟩,⟨(R u43 Z2248 43),Z6726,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4745 u12 12) u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5300,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u104 Z2479 104),(R Z6928 u16 16),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨(R Z3236 u64 64),Z7603,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1107 24),(R (R Z4934 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1973 104),Z5864,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2676,(R Z7174 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z273,(R (R (R Z4076 u12 12) u27 27) u76 76),Z273,Z273⟩,⟨(R u26 Z1309 26),(R (R Z5044 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,Z6300,Z2177,Z2177⟩,⟨(R Z2836 u87 87),(R Z7300 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4556,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1504 93),(R Z5168 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2312 45),(R Z6777 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3080,Z7442,Z3080,Z3080⟩⟩,⟨⟨(R Z931 u90 90),(R Z4766 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1754,Z5381,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R (R Z7704 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z4958 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2008,(R Z6040 u16 16),Z2008,Z2008⟩,⟨(R u113 Z2726 113),Z7200,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,(R (R Z4112 u12 12) u76 76),Z309,Z309⟩,⟨(R u26 Z1325 26),(R Z5064 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2212 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z7325 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z692 u16 16),Z4640,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1534,(R Z5190 u78 78),Z1534,Z1534⟩,⟨Z2329,Z6835,Z2329,Z2329⟩,⟨(R u109 Z3139 109),(R (R Z7473 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z992,Z4859,Z992,Z992⟩,⟨(R u43 Z1789 43),(R Z5678 u27 27),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z6997,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z7746,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R (R Z5000 u12 12) u27 27) u76 76),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u104 Z2078 104),Z6102,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2770,Z7246,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z356 24),(R Z4184 u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1401,(R Z5085 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2230 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2978,(R Z7363 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z761,Z4704,Z761,Z761⟩,⟨(R u23 Z1592 23),Z5270,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2363 109),(R Z6901 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3191,Z7562,Z3191,Z3191⟩⟩,⟨⟨Z1017,Z4894,Z1017,Z1017⟩,⟨(R u104 Z1869 104),Z5774,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2604 113),Z7032,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7792,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7811 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1025,Z4901,Z1025,Z1025⟩,⟨(R u104 Z1876 104),Z5780,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2616 113),Z7045,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z190,Z3877,Z190,Z190⟩,⟨(R u23 Z1161 23),(R (R Z5015 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z2083 104),Z6162,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2775,Z7255,Z2775,Z2775⟩⟩,⟨⟨Z381,Z4220,Z381,Z381⟩,⟨Z1410,(R Z5096 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2993,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨Z1605,Z5275,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6908,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3204,Z7583,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R Z7852 u64 64) u128 128),Z35⟩,⟨(R u24 Z1096 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1950,Z5839,Z1950,Z1950⟩,⟨Z2664,(R (R Z7136 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z247,Z4031,Z247,Z247⟩,⟨(R u24 Z1216 24),(R (R Z5033 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 Z2099 104),(R Z6252 u16 16),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2804,Z7287,Z2804,Z2804⟩⟩,⟨⟨Z459,(R Z4476 u27 27),Z459,Z459⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5153 u78 78),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z7412,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4750 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5309,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z6936,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3262 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z4942 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u104 Z1981 104),Z5871,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u49 Z2682 49),(R Z7180 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,(R (R Z4096 u12 12) u76 76),Z286,Z286⟩,⟨(R u26 Z1314 26),(R (R Z5049 u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2196,Z6336,Z2196,Z2196⟩,⟨Z2841,(R Z7307 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),Z4580,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1513 93),(R Z5177 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2317 109),Z6784,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),Z7449,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z970,Z4781,Z970,Z970⟩,⟨Z1771,Z5483,Z1771,Z1771⟩,⟨Z2522,Z6966,Z2522,Z2522⟩,⟨Z3399,Z7724,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨(R Z1144 u88 88),(R (R Z4963 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2022,Z6052,Z2022,Z2022⟩,⟨Z2750,Z7216,Z2750,Z2750⟩⟩,⟨⟨Z331,(R Z4132 u78 78),Z331,Z331⟩,⟨Z1387,(R Z5069 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2218 43),Z6554,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z7343 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u16 16),Z4676,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1539,Z5199,Z1539,Z1539⟩,⟨(R u45 Z2334 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z999,Z4866,Z999,Z999⟩,⟨(R u107 Z1828 107),(R Z5700 u27 27),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z7004,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R (R Z7762 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R (R Z7816 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1035,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1035,Z1035⟩,⟨(R u104 Z1880 104),Z5784,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2645,(R Z7053 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z5019 u12 12) u76 76),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u104 Z2087 104),Z6198,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2779,Z7262,Z2779,Z2779⟩⟩,⟨⟨(R u104 Z388 104),Z4240,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u26 Z1424 26),(R (R Z5128 u27 27) u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2240 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2997 u90 90),(R Z7388 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z812,(R (R Z4735 u12 12) u76 76),Z812,Z812⟩,⟨(R u93 Z1614 93),Z5283,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6915,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3208 u128 128),Z7593,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z4927 u12 12) u76 76),Z1100,Z1100⟩,⟨(R Z1965 u40 40),Z5854,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2669,(R (R Z7157 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z263,(R (R (R Z4050 u12 12) u76 76) u78 78),Z263,Z263⟩,⟨(R u24 Z1221 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6260 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R (R Z7292 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4496 u27 27),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R Z5157 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R Z6764 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z7418,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z5354 u27 27),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),Z6942,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R (R Z7629 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,⟨Z1126,(R (R Z4948 u12 12) u76 76),Z1126,Z1126⟩,⟨(R u104 Z1985 104),Z5992,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u113 Z2708 113),(R Z7186 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4103 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1318 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R (R Z6400 u64 64) u128 128),Z2200,Z2200⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7315 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4592,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1517 93),(R Z5182 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2322 109),Z6801,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3103 u128 128),Z7454,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z983 u87 87),Z4795,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1776,(R Z5664 u27 27),Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z6982,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,(R (R Z7729 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R (R Z4993 u12 12) u27 27) u76 76),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u104 Z2032 104),Z6070,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2759,Z7222,Z2759,Z2759⟩⟩,⟨⟨Z348,(R Z4156 u78 78),Z348,Z348⟩,⟨Z1391,(R (R Z5076 u27 27) u78 78),Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z6574,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),Z4688,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1554 93),Z5218,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2338 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3178,(R (R Z7521 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z1003,Z4878,Z1003,Z1003⟩,⟨Z1853,Z5764,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,(R (R Z7767 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7829 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1892 45),Z5788,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,(R Z7063 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z5024 u12 12) u76 76),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u104 Z2091 104),Z6218,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2783,(R (R Z7271 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u104 Z397 104),(R Z4266 u27 27),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1444,(R (R Z5135 u27 27) u78 78),Z1444,Z1444⟩,⟨(R u43 Z2244 43),Z6718,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R Z7392 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4742 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u24 Z1627 24),Z5295,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6919 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3232 u64 64),Z7600,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z4931 u12 12) u76 76),Z1104,Z1104⟩,⟨(R Z1969 u40 40),Z5858,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2673,(R (R Z7171 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z270,(R (R Z4060 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1293 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(R Z6286 u16 16),Z2155,Z2155⟩,⟨Z2830,(R Z7297 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4506 u27 27),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1500 93),(R Z5163 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2309 45),(R Z6769 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3075 u64 64),Z7434,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z921,(R Z4763 u78 78),Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5378,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6950,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z7695,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,(R (R (R Z4954 u12 12) u27 27) u76 76),Z1130,Z1130⟩,⟨Z1989,(R (R Z6028 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u113 Z2718 113),Z7192,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4107 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1322 26),(R Z5057 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,(R (R Z6448 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u104 Z2878 104),(R Z7321 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4628,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u26 Z1531 26),(R Z5187 u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3119 45),(R (R Z7460 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4841 u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1781,(R Z5669 u27 27),Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6990,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z7739,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R (R Z4997 u12 12) u27 27) u76 76),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2048,Z6096,Z2048,Z2048⟩,⟨Z2764,Z7238,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u87 87),(R Z4172 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1395,(R Z5082 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2965 26),(R Z7359 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z755,Z4700,Z755,Z755⟩,⟨(R u23 Z1580 23),(R Z5252 u27 27),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2358 109),Z6892,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),Z7534,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1007 24),Z4887,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1864 104),Z5770,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u49 Z2588 49),Z7027,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R (R Z7781 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7847 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1930 109),Z5816,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z7098,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R (R Z5028 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 Z2095 104),(R (R Z6232 u64 64) u128 128),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2787,Z7283,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5149 u78 78),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2250 43),Z6729,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),Z7401,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4746 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1652,Z5301,Z1652,Z1652⟩,⟨(R Z2484 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3237,(R (R Z7604 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1108 24),(R (R Z4935 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨Z2677,(R Z7175 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z276,(R (R Z4082 u12 12) u76 76),Z276,Z276⟩,⟨(R u26 Z1310 26),(R (R Z5045 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,Z6312,Z2178,Z2178⟩,⟨(R Z2837 u87 87),(R Z7302 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4560,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1506 93),(R Z5169 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,(R (R Z7443 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z932,(R Z4767 u78 78),Z932,Z932⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6960,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7708,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4959 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z2017 u40 40),Z6042,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2731,(R (R Z7201 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4114 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1326 26),(R Z5065 u78 78),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R Z7327 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4644,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1535,(R Z5191 u78 78),Z1535,Z1535⟩,⟨(R u45 Z2330 45),Z6843,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z993,Z4860,Z993,Z993⟩,⟨(R u107 Z1815 107),(R Z5685 u27 27),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6998,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R (R Z7747 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R (R Z5001 u12 12) u27 27) u76 76),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u104 Z2079 104),Z6130,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2771,(R (R Z7247 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u24 Z359 24),(R Z4188 u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1403,(R Z5086 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R (R Z6652 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2983,(R Z7365 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z762,Z4708,Z762,Z762⟩,⟨(R u93 Z1599 93),Z5271,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2381 u78 78),Z6902,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3193,(R (R Z7563 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1018,Z4896,Z1018,Z1018⟩,⟨(R u104 Z1870 104),Z5776,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2605 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,(R (R Z7793 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38695 ok38695)
