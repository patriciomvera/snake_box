import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 9002803831672416895012) (lf 57349)) (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 102266661453876) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 950373881993625642) (lf 876645) (lf 876645))) (node (node (lf 79791760533807327459983364) (lf 3227955) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1144030862041055248) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 116562057658446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 1062972120760156228) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175837705) (lf 3309923) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 112161729380380) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080978823360118984) (lf 1004410478438940684) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718415) (lf 7674647250169005228040) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330428896601853558792) (lf 1080971123154092056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 864790088797028392) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 14161281086) (lf 15101272217) (lf 15101272217)) (node (lf 974963) (lf 1098966279941685268) (lf 974963) (lf 974963)))) (node (node (node (lf 1204363) (lf 3391763) (lf 6789203556619568693296) (lf 1204363)) (node (lf 1026919682161262724) (lf 10200743952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 7527136375461634375738) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 122607358165040) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3440961) (lf 2885804043) (lf 2885804043)) (node (lf 11879669903) (lf 86871619387416) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 1004384089891045384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1099005867393450088) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 954875276826345500) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 950352989393338382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363565) (lf 1153049057083326472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6789122479188201341064) (lf 139651063988252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244511) (lf 12885426216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 950350791846445092) (lf 1810587) (lf 1810587)) (node (lf 1693417238545760312) (lf 9002947938064399990804) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9003056039848619868208) (lf 4630814725)) (node (lf 26940786663433) (lf 102258474024976) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 7822347334334842257472) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3391821) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 7822284261949826400280) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434573) (lf 950373879711924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 8781289765007005958152) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577405107) (lf 1008893184392364062) (lf 16577405107) (lf 16577405107)) (node (lf 581655) (lf 140752454795278) (lf 581655) (lf 581655)) (node (lf 141303419117745) (lf 6789194529629104635916) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 1409059) (lf 12550627467) (lf 12550627467)) (node (lf 141300197630113) (lf 1080987063388209192) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820701) (lf 1062972118612672548) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 96767761170480) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 1044949469739221054) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 12482723856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291179273090748661770) (lf 113263120072776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 116011630624830) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270727) (lf 3359063) (lf 43431850270727) (lf 43431850270727)) (node (lf 11289920815357093109794) (lf 94568603435036) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 62127843385361) (lf 116009215295500) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573222) (lf 7674584199774221926408) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080579607) (lf 109964249595920) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 8855301933377975222302) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 1044957719029415956) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 1071944681774759950) (lf 16846315699) (lf 16846315699))) (node (node (lf 999886538786652302) (lf 900825489529700416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 954875282731991116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 1044957720237375526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303419248833) (lf 936856485370658884) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 8560118002699601379364) (lf 90119)) (node (lf 55528894308389) (lf 1080980471888609364) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893181639) (lf 109963242962996) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 1062965521945559082) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209028) (lf 3227961) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125901) (lf 711652306021744664) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 139651802185806) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957033582820) (lf 140751649931332) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035244958226898321416) (lf 3195245) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412517) (lf 139649520484380) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1071979316256817164) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 9002839845076273135624) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 13087473688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451504287898) (lf 12080021544) (lf 137451504287898) (lf 137451504287898)) (node (lf 1007709) (lf 116012436684880) (lf 1007709) (lf 1007709)) (node (lf 2023667) (lf 9002749779680795328532) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597587) (lf 3293461) (lf 7674674293757002055728) (lf 1597587)) (node (lf 1324114368224616482) (lf 102258473926672) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135754527523827993837576) (lf 9371846811632964010042) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8929278100447367282850) (lf 1044951123838697520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (node (lf 16040468623) (lf 864774695634141208) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 950350789967396872) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 1099008065611399276) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3178869) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 1080977167783411740) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 1004403881503293454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 1152999579327774732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576584) (lf 918841536971112478) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1432179870104240158) (lf 13422362664) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1728715) (lf 1004399484933111844) (lf 1728715) (lf 1728715)) (node (lf 8255332411) (lf 1153055654958497812) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 7674674294856513683506) (lf 13221568645)) (node (lf 57727112241161) (lf 116553870016528) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1098994319501459506) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461060) (lf 3359055) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369129474381381648) (lf 109961363914776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523123217) (lf 1044957718224109576) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823917) (lf 738678308946083848) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 135252279705766) (lf 918828892587393054) (lf 135252279705766) (lf 135252279705766)) (node (lf 1827033) (lf 950352989795991572) (lf 1827033) (lf 1827033)) (node (lf 9445818464106941382832) (lf 828739301411323916) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10478164980977407000588) (lf 954870335466537012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441808032) (lf 1144046255204073512) (lf 140750441808032) (lf 140750441808032)) (node (lf 14832804045) (lf 140752454975524) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985975) (lf 140749300826160) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 8707908152260916215888) (lf 10134610055)) (node (lf 1342130966965346338) (lf 1144019866924613648) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772278987) (lf 131954818023496) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 127557509644350) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 3539291) (lf 10671480971) (lf 10671480971)) (node (lf 12550840499) (lf 98959536488476) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 950352989259120652) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 6789149491433807593480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 1335312) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 112160789856286) (lf 12953526453) (lf 12953526453)) (node (lf 729173) (lf 1071979316793688084) (lf 729173) (lf 729173)) (node (lf 7852564565) (lf 1153022669206519822) (lf 7852564565) (lf 7852564565))) (node (node (lf 123708011454617) (lf 12885450816) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 954876382243618894) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 1071979318001647654) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157564758318907584) (lf 1098992669026058320) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 1153055656032239652) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1144037463741677664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165191) (lf 113261777895476) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1098994318964588586) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3277117) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 837753097467166744) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 139652204838996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033566408) (lf 1071979320820219984) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10035389090457605734408) (lf 3342701) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852204085) (lf 12080021532) (lf 7852204085) (lf 7852204085)) (node (lf 1728707) (lf 140752454778892) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 140746615668744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954912905) (lf 107214463729692) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362559541) (lf 927843783054671912) (lf 4362559541) (lf 4362559541)) (node (lf 1007691) (lf 129756533358700) (lf 1007691) (lf 1007691)) (node (lf 7986913337) (lf 9002803822876323872788) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1153022671488221232) (lf 1409359877)) (node (lf 1368199) (lf 131948911755280) (lf 1368199) (lf 1368199)) (node (lf 110514274869385) (lf 116560715481146) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 1071979318672736304) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 16040386703) (lf 1008900884732313624) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297862) (lf 1004399483054063624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 140753461993582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 15033171996) (lf 134702322458773) (lf 134702322458773)) (node (lf 778329) (lf 1004417075643023374) (lf 778329) (lf 778329)) (node (lf 132507057856721) (lf 792721504743063564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1946378259) (lf 107214866432040) (lf 1946378259) (lf 1946378259)) (node (lf 4362592313) (lf 954876376337989672) (lf 4362592313) (lf 4362592313)) (node (lf 1663131) (lf 116009483092004) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 90170691403812) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 140749836894264) (lf 11074183301)) (node (lf 31338833158153) (lf 139646432772112) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 131954281152576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 950367285863284792) (lf 15369543845) (lf 15369543845))) (node (node (lf 112159649513604) (lf 3490127) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124835161333628944) (lf 8265096191712208519192) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750395977) (lf 1071979315988381704) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 882793497022201864) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135251876954262) (lf 8264952079822667284510) (lf 135251876954262) (lf 135251876954262)) (node (lf 1728711) (lf 950357387842568212) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 1153035863212032012) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 12081004596) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 950357389050527782) (lf 1040479) (lf 1040479)) (node (lf 9445881521099734106334) (lf 140749837697080) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550774955) (lf 1080973869248479248) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 113263388508236) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 130856849883198) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892837519) (lf 3440993) (lf 13892837519) (lf 13892837519)) (node (lf 133603213615283) (lf 112155286634524) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178595529) (lf 950357387305697292) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 7674611221371986198536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 107212584484888) (lf 10671546515) (lf 10671546515)) (node (lf 105565532881048) (lf 9371900839435329765406) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288921) (lf 116009886548010) (lf 6510288921) (lf 6510288921)) (node (lf 134705544077493) (lf 9002947934765865107470) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 123158188531870) (lf 927851487487967304) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111747289221) (lf 14228488276) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 1004399485335765034) (lf 141302345441441) (lf 141302345441441)) (node (lf 3219847) (lf 140753461575790) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 6567833617236861780010) (lf 1597573)) (node (lf 125906229436549) (lf 16107724912) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9371900851529957670964) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 950357389721616432) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3244351) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 10200776728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 116009886015530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960523) (lf 1062977070374420584) (lf 7449960523) (lf 7449960523))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 1144016568389681180) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 950349690858405902) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 8707800026287440527368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007061) (lf 116561319460892) (lf 119309428007061) (lf 119309428007061)) (node (lf 1423172670513905692) (lf 1144016568389681192) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1827037) (lf 134155385176180) (lf 1827037) (lf 1827037)) (node (lf 1693418338862825528) (lf 9002839851673342902292) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 1098975073886781488) (lf 2483134469)) (node (lf 31338833174565) (lf 810734797835190288) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 950360688390766642) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 130853696258190) (lf 98966247473176) (lf 130853696258190) (lf 130853696258190)) (node (lf 8781650092016033906830) (lf 116007604043784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639371844329750628) (lf 7674476113383164837896) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 864777994169024542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680007) (lf 1071972719321268238) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 1044923083876270092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579283) (lf 548904) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 1144027563506122792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 1004417077119418404) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1098969579281874982) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9003056044246666379320) (lf 1105927)) (node (lf 57728186064937) (lf 1409040) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181279307) (lf 8855355999663247949896) (lf 7181279307) (lf 7181279307)) (node (lf 7986815079) (lf 1062965522885083192) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 123155503644696) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 1004380791624548364) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856897103) (lf 140748226887688) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 954862087049461892) (lf 107212987154448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638497305) (lf 7822257243650597011486) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 950367283447365652) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 828750301896310798) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191075032088930599054) (lf 12482723875) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 12483657786) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 950367284655325222) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678942) (lf 129753110380606) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 22541666230281) (lf 3309873) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 13690830864) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 131955086458956) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161865) (lf 17181696062) (lf 7584161865) (lf 7584161865))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 131948911853596) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1004403881369075724) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 8560081958509419560968) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237127) (lf 900827138058944536) (lf 1237127) (lf 1237127)) (node (lf 8254906427) (lf 105564659515432) (lf 8254906427) (lf 8254906427)) (node (lf 15101272277) (lf 116010423418930) (lf 15101272277) (lf 15101272277)) (node (lf 1103514964915290292) (lf 828750302298963988) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 17047060606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 116009885745194) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 6789203550022498926628) (lf 90117)) (node (lf 1400995) (lf 13825761358) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 7822284277342989189172) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 1004417077522071594) (lf 942181) (lf 942181))) (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 15033171984) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 8855446074954330406990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 1071972722945146948) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3342691) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187621) (lf 116559775957020) (lf 3557187621) (lf 3557187621)) (node (lf 1080987069898670284) (lf 1004417075508805644) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017742) (lf 828737102388068360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 10200834072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124557991190806554) (lf 927840484519739432) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 14966587454) (lf 14564270233) (lf 14564270233)) (node (lf 1040503) (lf 140748226986004) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335435) (lf 3178773) (lf 801737494856351792) (lf 1335435)) (node (lf 8412526040113556504708) (lf 2684583952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 7600923351756606799930) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 950367285326413872) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3506497) (lf 2885902347) (lf 2885902347)) (node (lf 16040468651) (lf 9371657641756916432920) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929432590) (lf 116009215262728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 140753059340392) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1080976068271767580) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 1004396184921784334) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 1153051256106614792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969714099905612644488) (lf 86864103235614) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956091) (lf 1144019866924613672) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 1004393987374891044) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 1153035863748902932) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 1153049059767681072) (lf 9463472261)) (node (lf 57727649128487) (lf 105557411561488) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 113262583201856) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 950373882530496562) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446953) (lf 105563317338136) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523155985) (lf 936823495659749384) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873069) (lf 6789068426640514777096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 1080950779504033822) (lf 16577405095) (lf 16577405095)) (node (lf 974871) (lf 116009215361044) (lf 974871) (lf 974871)) (node (lf 9445818464107210014896) (lf 7674638245168773726220) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 837756402512576650) (lf 1409187) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115221553312) (lf 15033172008) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241755165) (lf 1071972720797663268) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 936845490254381104) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 140751447654462) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 900825483422728208) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893214411) (lf 116561655005256) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 122608700391486) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3424599) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920812058490978322) (lf 837756396002066460) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62128917192721) (lf 122606285062156) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 8560027915313891016712) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1677910023) (lf 112163272884240) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 105563719991326) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002143725928598) (lf 1062965520469164052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 140748226936846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 106113677910169) (lf 954868685058244672) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 1080976072298594380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1062965521677123622) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291786976) (lf 1044942876427747396) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 9002839860469435924516) (lf 155655)) (node (lf 10773132748219717271556) (lf 14228676692) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 8265060178308352278580) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 1062972119015325738) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3359035) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 83565568294936) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 123159530176596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 1062965524495695952) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389073414974177288) (lf 3244397) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 837768490630152220) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1098994316951322636) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 1153022668803866632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560971784) (lf 1144021517937393688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 137451504222362) (lf 1144013269854748712) (lf 137451504222362) (lf 137451504222362)) (node (lf 761883) (lf 122609506451536) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 1153011674492731412) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 8560118009296671146032) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 105557411463184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 112162668904506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 1044957720908464176) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 11476983951) (lf 954846689523728408) (lf 11476983951) (lf 11476983951)) (node (lf 113813078204559) (lf 950352988990685192) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 1099008066416705644) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 3228021) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 13825064988) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 116008006696974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 720657313635139596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7969822190145161560200) (lf 954870333990141982) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1432213955031851066) (lf 927853678659469352) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056403) (lf 950357388916310052) (lf 2056403) (lf 2056403)) (node (lf 8255266875) (lf 792723705108496420) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 8560226096787239862322) (lf 10000375941)) (node (lf 31339370061861) (lf 123151745089552) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 116561118134336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 140751649783858) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3408207) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155863667154984) (lf 112160387203096) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 1062965519663857672) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 747685508200841224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252279705750) (lf 954857689606422558) (lf 135252279705750) (lf 135252279705750)) (node (lf 1777863) (lf 1004396185324437524) (lf 1777863) (lf 1777863)) (node (lf 9445818463007429755056) (lf 8560117989505461846028) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 17046683688) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1826911) (lf 950352991003951142) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 1098976176351641650) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 8781695128555888640080) (lf 11208351879)) (node (lf 1342130965958639626) (lf 918844280247222288) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893197963) (lf 139651399532616) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 127558314950718) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 102258474024988) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 1004396184787566604) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 7674593206973476683784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 548880) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 113260301500446) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 1098994317488193556) (lf 5973385241) (lf 5973385241)) (node (lf 7852433461) (lf 140747018321934) (lf 7852433461) (lf 7852433461))) (node (node (lf 105563922088088) (lf 13087801408) (lf 105563922088088) (lf 105563922088088)) (node (lf 125908377215173) (lf 13825835086) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474209) (lf 1098994318696153126) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564758318907584) (lf 140751448309840) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 6789194543922755797030) (lf 1138821)) (node (lf 99517413499013) (lf 16107044899) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 8265096207105371308084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 1099000916034355242) (lf 1990885) (lf 1990885))) (node (node (lf 109960357789828) (lf 3326269) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 864774695634042904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 131956428636256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 1098994321514725456) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 954865381221548060) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 950340894765252622) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 7674728314962298044424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349909) (lf 107214866432028) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362559517) (lf 1008908577555300392) (lf 4362559517) (lf 4362559517)) (node (lf 614427) (lf 129757338665068) (lf 614427) (lf 614427)) (node (lf 7986815033) (lf 6789203541226405904404) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 936845484885524528) (lf 2483101701)) (node (lf 1892519) (lf 229392) (lf 1892519) (lf 1892519)) (node (lf 128107132035271) (lf 123157785346106) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 1098994319367241776) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3375433) (lf 13624270987) (lf 13624270987)) (node (lf 96768433111182) (lf 11543969816) (lf 96768433111182) (lf 96768433111182)) (node (lf 8191291231262545068174) (lf 950357387037261832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 140753462091886) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 828761849185206420) (lf 16107044892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729159) (lf 1044951121556996110) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 87970325970956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946378251) (lf 109964249595944) (lf 1946378251) (lf 1946378251)) (node (lf 4362592305) (lf 1008919572671741992) (lf 4362592305) (lf 4362592305)) (node (lf 2056347) (lf 122606552858660) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 1044925284241702948) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 8560172056890246201400) (lf 13221666949)) (node (lf 57728185999397) (lf 102266124582928) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 139650862661696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 1004417078461595704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112161729912970) (lf 3539279) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953460909) (lf 8855392002071987912728) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 1098994316682887176) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 936836692550746120) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954846693886673028) (lf 1597475) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515577) (lf 98966650126366) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 950360686377500692) (lf 2023635) (lf 2023635)) (node (lf 7986896947) (lf 1153049057351761932) (lf 7986896947) (lf 7986896947))) (node (node (lf 10551960982613777367054) (lf 12080144436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 864793394579767354) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 950360687585460262) (lf 778271) (lf 778271)) (node (lf 1153061709118619870) (lf 107762877497406) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 13422362640) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 116561923440716) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 134154579509310) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3473761) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602810945683) (lf 113254932480028) (lf 133602810945683) (lf 133602810945683)) (node (lf 132506252353743) (lf 1004400582834143244) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 8560054936911655288840) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237139) (lf 878288798956634136) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 123155906297886) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 122606956314666) (lf 729161) (lf 729161)) (node (lf 134706416615636) (lf 738678309751390228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1008911880453079192) (lf 954873085252239432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311429) (lf 1144030865128407124) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 950357389318963242) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 140753864228980) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 6789194546121779052586) (lf 1138823)) (node (lf 810742502000967812) (lf 17047249022) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1004400585250062384) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 774706007527112728) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 1004379691844468744) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 1071984268823871592) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422740499) (lf 3342703) (lf 3422740499) (lf 3422740499)) (node (lf 7852171285) (lf 954868679756480540) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632900) (lf 1004392886386851854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 8781587002582412951560) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715631349897) (lf 1335324) (lf 101715631349897) (lf 101715631349897)) (node (lf 173727132631092) (lf 900825483422728232) (lf 173727132631092) (lf 173727132631092)) (node (lf 1810643) (lf 17181179987) (lf 1810643) (lf 1810643)) (node (lf 1693418338862694456) (lf 1153022669609173012) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 22542605918217) (lf 837756396002066448) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 116010422616114) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3539273) (lf 15944059559947) (lf 15944059559947)) (node (lf 130853696225422) (lf 7084387477402337886232) (lf 130853696225422) (lf 130853696225422)) (node (lf 1712209) (lf 122604673810440) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 1152998479547695112) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296204436) (lf 918821190502776862) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 679959) (lf 1071979316391034894) (lf 679959) (lf 679959)) (node (lf 141303419314385) (lf 1071944681640542220) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579275) (lf 1597480) (lf 10671579275) (lf 10671579275)) (node (lf 106115288670369) (lf 1080980466318344232) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 1044951123033391140) (lf 6510321741) (lf 6510321741)) (node (lf 69827243663423) (lf 792727003643379754) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9003083065844430651448) (lf 1006706695)) (node (lf 57727649128457) (lf 12080021520) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996939) (lf 112163608428616) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 1071972722139840568) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204107) (lf 3424597) (lf 17043571204107) (lf 17043571204107)) (node (lf 131954281685164) (lf 131951596797976) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418129) (lf 950340894631034892) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 6125057697579801018376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087250813060) (lf 2684641296) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639465) (lf 102265185058846) (lf 3825639465) (lf 3825639465)) (node (lf 1826967) (lf 1004410478975811604) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 87970460188686) (lf 16443662515) (lf 16443662515))) (node (node (lf 999887088878043286) (lf 12483584058) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55531042086981) (lf 12886310976) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 950373881725190182) (lf 1826975) (lf 1826975)) (node (lf 141304358904033) (lf 130852622024766) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 40133852274697) (lf 3326257) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 1080977167783411728) (lf 15772115115) (lf 15772115115)) (node (lf 51132458639373) (lf 139651667968076) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161833) (lf 950373883738456132) (lf 7584161833) (lf 7584161833))) (node (node (lf 26939175854089) (lf 3162467) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061900174174208146) (lf 327708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132506252353737) (lf 116007872479244) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 9002803816279254106120) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1253401) (lf 1253401)) (node (lf 3959840811) (lf 112161729380392) (lf 3959840811) (lf 3959840811)) (node (lf 14564368585) (lf 122607493185586) (lf 14564368585) (lf 14564368585)) (node (lf 1103514964915290292) (lf 87970862841876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 7084387492795500675124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 122606955511850) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 6789194542823244169252) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 9002812838871671652388) (lf 155653)) (node (lf 1466531) (lf 13826023502) (lf 1466531) (lf 1466531)) (node (lf 4899528711) (lf 105565196386356) (lf 4899528711) (lf 4899528711)) (node (lf 827427) (lf 1044951123436044330) (lf 827427) (lf 827427))) (node (node (lf 79791760605869319544422404) (lf 3326259) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 16107044880) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 123159127523406) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1098994320709419076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398541) (lf 3342697) (lf 44533509398541) (lf 44533509398541)) (node (lf 3557187605) (lf 131952938975260) (lf 3557187605) (lf 3557187605)) (node (lf 1080987069898670280) (lf 1044957718492545036) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988180) (lf 10939990040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816283967642) (lf 954862082686615592) (lf 102816283967642) (lf 102816283967642)) (node (lf 778333) (lf 116011631378500) (lf 778333) (lf 778333)) (node (lf 974951) (lf 6567779561946705330196) (lf 974951) (lf 974951)))) (node (node (node (lf 1597579) (lf 3227925) (lf 9002812845468741419056) (lf 1597579)) (node (lf 1368103) (lf 11542954000) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 105565599039546) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 1004410480854859824) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3522881) (lf 5033517067) (lf 5033517067)) (node (lf 11879637135) (lf 810731499300388888) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 950349690455752712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 1071986467847127148) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3506545) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 13690830876) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1004399483456716814) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 1153052355618258952) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822190145161576596) (lf 107212987236382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956063) (lf 918844280247222312) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 950352990869733412) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 1153049057888632852) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 9003074054247129382960) (lf 10000343173)) (node (lf 31338833174537) (lf 112155286634512) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 9371873836529263165504) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1044951123972915250) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695639569) (lf 9371810764144247308312) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307900154029) (lf 7674512142180183867400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577355943) (lf 10603528222) (lf 16577355943) (lf 16577355943)) (node (lf 103367511432038938879508502) (lf 950349691261059092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8892402629997261095088) (lf 8560081960708442816524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946378253) (lf 1409091) (lf 1946378253) (lf 1946378253)) (node (lf 140750441873584) (lf 1144037459110920232) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305045) (lf 1071979317867429924) (lf 15101305045) (lf 15101305045)) (node (lf 14093884494345342271550) (lf 1044931881311469616) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 140753058463806) (lf 11208302727)) (node (lf 1400875) (lf 1080969471201902608) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8855446071655795523656) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 116012436029502) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3359067) (lf 43432789794827) (lf 43432789794827)) (node (lf 92487031319405306755432466) (lf 1080950779503951900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 101553901350691461298454544) (lf 1004392886252634124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503584177088541573198) (lf 1153011673687425032) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2080563219) (lf 131954482479120) (lf 2080563219) (lf 2080563219)) (node (lf 3825541145) (lf 9371810767442782191646) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 1062972117538930708) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 1153019370671587342) (lf 2007157) (lf 2007157))) (node (node (lf 123705863954585) (lf 12885426211) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 13691617356) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 1062972118746890278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291786944) (lf 140750643003460) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 1153022670682914852) (lf 155659)) (node (lf 10773348927599102173218) (lf 1080987068958376032) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512007) (lf 112162266251316) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1071972721200316458) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3178813) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 94568200765464) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 131955623329876) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 1062972121565462608) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090457605750796) (lf 3260781) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639461) (lf 864790088797028380) (lf 3825639461) (lf 3825639461)) (node (lf 942163) (lf 1099000914021089292) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 936823494652968968) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954929289) (lf 89620801110044) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126002723126591642) (lf 864793387331960872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 127557510103144) (lf 680011) (lf 680011)) (node (lf 2089207) (lf 6789194534027151147028) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 3375385) (lf 8707691961886615994416) (lf 1089541)) (node (lf 10847144904496058220550) (lf 109955994845200) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 113262180548666) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 1062965522348212272) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 16040419495) (lf 10200875032) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 140753327775852) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509587) (lf 3309941) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 1080980466318344220) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 122605076463630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363505) (lf 738678309214519308) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 10940039198) (lf 1269787) (lf 1269787)) (node (lf 1432213955031851038) (lf 1008918473160097832) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1728667) (lf 950360687451242532) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 801730904363253796) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1153055656971763762) (lf 11074117765)) (node (lf 26940786647049) (lf 131948911853584) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 9371900858127027437632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 116010825269304) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3440975) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660448272) (lf 7822347312344609701912) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412305) (lf 1062972116733624328) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307497500845) (lf 792721504474628104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986675349635222) (lf 11544018974) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 140746884104204) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 1080971125033140276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027619828400288) (lf 864790096044884020) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 141304358953199) (lf 101165807681592) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 9003056057440805912656) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 927851479636181008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 8265069198701746569292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 129757338239038) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 105557411561500) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595533) (lf 950356287794053132) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194347) (lf 8560036922513145774088) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 1597456) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 8855392005370522796062) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 140751649538068) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 8560226076996030562318) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 123156108132504) (lf 1144019869408149568) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111478853765) (lf 1008922876307046484) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441489) (lf 140751649685542) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303352131776) (lf 1099005863165591656) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 8560081975002093977638) (lf 1204357)) (node (lf 125906229502117) (lf 16107462768) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 8855392017465150701620) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 140751649718314) (lf 1876163) (lf 1876163))) (node (node (lf 109961364447366) (lf 3162431) (lf 109961364447366) (lf 109961364447366)) (node (lf 1062946280693907620) (lf 900803493189877784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 140751650029648) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 1080966172666970140) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 116009215311886) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1153029265873731592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307817394325) (lf 109964249595932) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857181) (lf 1080966172666970152) (lf 3959857181) (lf 3959857181)) (node (lf 1007643) (lf 130856850292846) (lf 1007643) (lf 1007643)) (node (lf 7852597305) (lf 9002812830075578630164) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 1044931877553029168) (lf 4630585349)) (node (lf 15503515783) (lf 86864103194640) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 131953878499386) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 1099000916437008432) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3408201) (lf 13624500363) (lf 13624500363)) (node (lf 130853696258214) (lf 7084360455804573614104) (lf 130853696258214) (lf 130853696258214)) (node (lf 8781650092566125297806) (lf 950360685572194312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722712141) (lf 140753864646772) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 17046683676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974937) (lf 1044957718626762766) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 882793497290637324) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959660571) (lf 123158389325864) (lf 3959660571) (lf 3959660571)) (node (lf 35738356228145) (lf 1080977167783411752) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 950367284521107492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 1098968479770247204) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 57727112224777) (lf 112161729380368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7600977402648716738632) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1044951124375568440) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3293521) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 116558433779736) (lf 16174686381) (lf 16174686381)) (node (lf 44535388905489) (lf 1099000913752653832) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 1044923083607834632) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 107212584452112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953542169) (lf 7084387480700872769566) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 116008409350164) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 1153055654421626892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88521357615247) (lf 13087703092) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 918836590108311610) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 1153061709118554334) (lf 114359947362366) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 13745036271621) (lf 3211569) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772000427) (lf 927853678659469328) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 8855446073854818779212) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 134155384815678) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824083) (lf 116553870016540) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 828739302820610060) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 6789194527430081380360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 878300893584719896) (lf 10671546503) (lf 10671546503)) (node (lf 4228341811) (lf 131951999451166) (lf 4228341811) (lf 4228341811)) (node (lf 5973286937) (lf 116010289201200) (lf 5973286937) (lf 5973286937)) (node (lf 134706416615604) (lf 747685509006147604) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 123158188531864) (lf 1008916280780783688) (lf 123158188531864) (lf 123158188531864)) (node (lf 8412670172896167502018) (lf 15033794656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 950360687853895722) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8560081977201117233194) (lf 1204359)) (node (lf 1026919682631049378) (lf 83564762955792) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 131953475846196) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 950360688256548912) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693858444) (lf 7084261376612771282968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929465414) (lf 1004380791356112904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 1071984269629177960) (lf 7181262891) (lf 7181262891))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 12885426204) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 950350790370050062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 9002947931467330224136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119307817394313) (lf 548892) (lf 119307817394313) (lf 119307817394313)) (node (lf 173726729928732) (lf 954868679756480552) (lf 173726729928732) (lf 173726729928732)) (node (lf 1810635) (lf 17181597856) (lf 1810635) (lf 1810635)) (node (lf 13872483031964266987576) (lf 8560226080294565445652) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 9002947953457562779696) (lf 2483200005)) (node (lf 57727112241189) (lf 10603446288) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 109964048269376) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 122607492382770) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3244363) (lf 15944059559941) (lf 15944059559941)) (node (lf 130853293572238) (lf 102264782405656) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523156041) (lf 950367282642059272) (lf 44535523156041) (lf 44535523156041)) (node (lf 1639370194860933196) (lf 720654014831771656) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416606375) (lf 927828389891735582) (lf 12416606375) (lf 12416606375)) (node (lf 778263) (lf 1098994317085540366) (lf 778263) (lf 778263)) (node (lf 141303419314353) (lf 140748226920460) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550660251) (lf 139651063988264) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695665) (lf 14227767336) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 1044957720103157796) (lf 6510321693) (lf 6510321693)) (node (lf 69826975227967) (lf 93469226287146) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1153055657374416952) (lf 2617319431)) (node (lf 57728185999369) (lf 1144013269854748688) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 8265069196502723313736) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 1098994319904112696) (lf 7047274535) (lf 7047274535))) (node (node (lf 43431850270731) (lf 3473749) (lf 43431850270731) (lf 43431850270731)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1004384090159480844) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 6493992579054663139336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 4496621584) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 7600923336363444011038) (lf 3825639449) (lf 3825639449)) (node (lf 2023623) (lf 950373880517230612) (lf 2023623) (lf 2023623)) (node (lf 16846348531) (lf 936836692953399310) (lf 16846348531) (lf 16846348531))) (node (node (lf 999887088878043278) (lf 12482797626) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 46734412128261) (lf 954873083708735560) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 1004417077253636134) (lf 1843297) (lf 1843297)) (node (lf 141304358904001) (lf 134151156957246) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 13825064976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 8265096221399022469198) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1044951125180874820) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3195235) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 139646432772124) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 122604942245900) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452495) (lf 1153018270757289992) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301641) (lf 954870333587488792) (lf 31337759301641) (lf 31337759301641)) (node (lf 3959775259) (lf 1409064) (lf 3959775259) (lf 3959775259)) (node (lf 14564368537) (lf 116010826072120) (lf 14564368537) (lf 14564368537)) (node (lf 134705476960436) (lf 882793497827508244) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 417827) (lf 927853686511222860) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 7527109350565335220276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 950367284923760682) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326211) (lf 8560081973902582349860) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 1153019372147982372) (lf 548869)) (node (lf 1351717) (lf 1080980469741125716) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 7822320306140008218676) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 1044957720505810986) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209030) (lf 3211577) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 17046683664) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 131955220676686) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 1099000917779185732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44533509398537) (lf 3178861) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852171315) (lf 1409052) (lf 7852171315) (lf 7852171315)) (node (lf 1080987069898653896) (lf 1062972117002059788) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252196339615170568) (lf 10201096216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 137451504287914) (lf 1080962874132037672) (lf 137451504287914) (lf 137451504287914)) (node (lf 761931) (lf 122608701145156) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 6789140490831622602772) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3277077) (lf 828759092620623920) (lf 1335443)) (node (lf 1324080283297005574) (lf 98959536390160) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135164195684672269221896) (lf 109963645616186) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 950373882396278832) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 16040468647) (lf 837753097467265048) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 1004392885984198664) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 1071986468652433516) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1144026463994478620) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 950360685974847502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 720654015100207116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822186296669536392) (lf 900827138461597726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216705567) (lf 954873077803057192) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1004396186398179364) (lf 1826971) (lf 1826971)) (node (lf 8523833403) (lf 1153052356423565332) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 1153055656837546032) (lf 11074084997)) (node (lf 57728185999399) (lf 113254932480016) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 8265096213702441074752) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1071972721737187378) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474035109892) (lf 3539277) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62126769446929) (lf 7822320290746845429784) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 1044951121154342920) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 9002677715489687502856) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167016493206) (lf 1144001175226744862) (lf 101167016493206) (lf 101167016493206)) (node (lf 1777875) (lf 950350790772703252) (lf 1777875) (lf 1777875)) (node (lf 9445818464107209818288) (lf 1153018271025725452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1946329101) (lf 1597612) (lf 1946329101) (lf 1946329101)) (node (lf 140750441873568) (lf 16107044904) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101305037) (lf 140751649669156) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 1098975076840013872) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 8560226106682844512324) (lf 13355786375)) (node (lf 1342104577679573002) (lf 12885426192) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13758980235) (lf 123158724870216) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 122609505796158) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794823) (lf 3391835) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289920815357025861650) (lf 10603446300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 101553901350691461164236816) (lf 1004393985764278284) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503584176538450182222) (lf 6494001586253917896712) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080563207) (lf 286736) (lf 2080563207) (lf 2080563207)) (node (lf 11511056563710483300376) (lf 109961766567966) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1071972719723921428) (lf 5973385289) (lf 5973385289)) (node (lf 7852679253) (lf 7674674275065304383502) (lf 7852679253) (lf 7852679253))) (node (node (lf 123708011454623) (lf 12886237248) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 1144026467081896012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 1071972720931880998) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304291655872) (lf 1044949473497514064) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1153035864822644772) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 15033983072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 8265069185507607035956) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1071979318270083114) (lf 1892581) (lf 1892581))) (node (node (lf 83572078723204) (lf 3244349) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577741) (lf 810731499300290584) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 9372026969911710318676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582792) (lf 1071972723750453328) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10035389090457605750792) (lf 3309933) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825639445) (lf 954862082686615580) (lf 3825639445) (lf 3825639445)) (node (lf 1745107) (lf 140751649472524) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1044909887320473608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349911) (lf 107212987154460) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126002723126591642) (lf 900822184887795752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 679963) (lf 127558315409512) (lf 679963) (lf 679963)) (node (lf 2023655) (lf 8560081965106489327636) (lf 2023655) (lf 2023655)))) (node (node (node (lf 872488965) (lf 3408153) (lf 9002839867066505691184) (lf 872488965)) (node (lf 1324114368157466630) (lf 112155286536208) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147973) (lf 9371873833230728282170) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 1062972119417978928) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 16040419471) (lf 954857689203769368) (lf 16040419471) (lf 16040419471)) (node (lf 131405532684431) (lf 950356287525617672) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 1099009165123027054) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496389) (lf 3252619) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 14227767324) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 950367283044712462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 747685508469276684) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080612379) (lf 13087522846) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 13690830888) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1004403882979688484) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 828752502127525924) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 936849882932035640) (lf 13221601413)) (node (lf 57727649128485) (lf 327696) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 123158187999296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 122607895035960) (lf 16443547813) (lf 16443547813))) (node (node (lf 94567463469188) (lf 3457359) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369155863667154960) (lf 113259898847256) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843434513) (lf 1071972718918615048) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080994218402152652) (lf 87970057535496) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 135252279607446) (lf 7822230222052832739358) (lf 135252279607446) (lf 135252279607446)) (node (lf 1777815) (lf 1004399483859370004) (lf 1777815) (lf 1777815)) (node (lf 8255348851) (lf 1153029266142167052) (lf 8255348851) (lf 8255348851))) (node (node (lf 10551960982613777399830) (lf 12080021539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 954862088592457780) (lf 565315) (lf 565315)) (node (lf 778319) (lf 1004399485067329574) (lf 778319) (lf 778319)) (node (lf 140204578889967) (lf 1044936279357980728) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 1153055658985029712) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 954873077803057168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 130856044576830) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 109955994943516) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573321) (lf 1004399483322499084) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 6789167505832317108232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253527) (lf 139651063988240) (lf 1253527) (lf 1253527)) (node (lf 106115288703129) (lf 116558836432926) (lf 106115288703129) (lf 106115288703129)) (node (lf 794713) (lf 122606553661476) (lf 794713) (lf 794713)) (node (lf 134706483601589) (lf 8781587005880947834894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1008911880453079192) (lf 918844288233209928) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377247941) (lf 1080980470345105492) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 950356289807319082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3187075) (lf 140753058922600) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 8560118003799113007142) (lf 1335429)) (node (lf 125905692565637) (lf 16107044931) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 116560312827956) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 140752455024682) (lf 1876131) (lf 1876131))) (node (node (lf 109961364447364) (lf 3211583) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707655931444491223180) (lf 954846689523630104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 139654083887216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 1062977069569114216) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 12482723868) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 122606285078542) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 116559171977244) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362510365) (lf 12482723880) (lf 4362510365) (lf 4362510365)) (node (lf 104576584825608356753915930) (lf 134154579869812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862825560) (lf 7674674278363839266836) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1062946276330946608) (lf 1409392645)) (node (lf 26940786663461) (lf 94568603435024) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 140751649767472) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953479747289230) (lf 7822230218754297856024) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125265038) (lf 1004403881100640264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144652) (lf 720652915320127496) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296319124) (lf 837756396002148382) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729111) (lf 1062972117136277518) (lf 729111) (lf 729111)) (node (lf 141303419347121) (lf 936836692819181580) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3959676955) (lf 1335336) (lf 3959676955) (lf 3959676955)) (node (lf 4362543153) (lf 13825065000) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 950373881590972452) (lf 1810525) (lf 1810525)) (node (lf 1144052310303654074) (lf 91270203031590) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8707908139066776682552) (lf 7231862348606289805445)) (node (lf 31339370061833) (lf 131952938975248) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 8265060189303468556360) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1044957721445335096) (lf 7449944167) (lf 7449944167))) (node (node (lf 112161729912964) (lf 3375445) (lf 112161729912964) (lf 112161729912964)) (node (lf 16174817457) (lf 9371900836136794882072) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 140751649439752) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 1098966279136378888) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 13086457872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 7379535385880762466334) (lf 4362543157) (lf 4362543157)) (node (lf 1827015) (lf 122605479116820) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 1153002877996924942) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357582479) (lf 900827140340645946) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1080966176693944378) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 122606687076390) (lf 1827023) (lf 1827023)) (node (lf 1153061708850118878) (lf 127554087092286) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 40134925950981) (lf 3244337) (lf 40134925950981) (lf 40134925950981)) (node (lf 129205167038635) (lf 1080976068271767568) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161895) (lf 17181597758) (lf 7584161895) (lf 7584161895))) (node (node (lf 26939175854093) (lf 3514795) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308986035) (lf 123151745089564) (lf 16308986035) (lf 16308986035)) (node (lf 132505178579145) (lf 950360685840629772) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 7674638242969750470664) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302679) (lf 878304192119652376) (lf 1302679) (lf 1302679)) (node (lf 4228341803) (lf 139648580960286) (lf 4228341803) (lf 4228341803)) (node (lf 729113) (lf 122607358967856) (lf 729113) (lf 729113)) (node (lf 134706416484532) (lf 792721505279934484) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 16107536496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 1004403883382341674) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 6789149506826970382372) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 9002803834970951778346) (lf 1597575)) (node (lf 1026915284114751620) (lf 954846689523597328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 139650057355316) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1004403883784994864) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3408193) (lf 5033271307) (lf 5033271307)) (node (lf 11879669927) (lf 7822131139562495524888) (lf 11879669927) (lf 11879669927)) (node (lf 100948774286038799349235726) (lf 950340894362599432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1099005866588143720) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 13422362652) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1004393985898496014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1153035862943596552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428072601) (lf 1597468) (lf 119309428072601) (lf 119309428072601)) (node (lf 173727132581916) (lf 1080969471201902632) (lf 173727132581916) (lf 173727132581916)) (node (lf 2056413) (lf 17181696160) (lf 2056413) (lf 2056413)) (node (lf 1693418338057388088) (lf 8781587009179482718228) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 1153035865627951152) (lf 4630683653)) (node (lf 31339370061863) (lf 1144001175226662928) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502109321) (lf 112163071557696) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 950367285460631602) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3375437) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 9371783742546483036184) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 936823494854443016) (lf 53331750412365) (lf 53331750412365)) (node (lf 1639371844329701452) (lf 7674485120582419595272) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416606359) (lf 954849988058611742) (lf 12416606359) (lf 12416606359)) (node (lf 974919) (lf 140751649488910) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 6493992581253686394892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627475) (lf 107214464712756) (lf 12550627475) (lf 12550627475)) (node (lf 141300197695649) (lf 1144030862041055272) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820749) (lf 1062965521542905892) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 828759099197292592) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 936856480001851454) (lf 4764803079)) (node (lf 89464347790445215167578120) (lf 864793387331960848) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5302214667) (lf 8855365006862502707272) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 140751649833016) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 3539285) (lf 17043571204103) (lf 17043571204103)) (node (lf 11289668610479358230546) (lf 86864103194652) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750363153) (lf 87970326142988) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 6789140484234552836104) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910035) (lf 105564055535632) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 7822284265248361283614) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1044951121959649300) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 1044923084010487822) (lf 16577880243) (lf 16577880243))) (node (node (lf 999887088878010510) (lf 13087752250) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 97926681079912863791333380) (lf 13423181896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1044951123167608870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358772929) (lf 17181179966) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 40134926082057) (lf 3195187) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 14227767312) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468941) (lf 8855392031758801862734) (lf 59929625468941) (lf 59929625468941)) (node (lf 7047028777) (lf 1062965523690389572) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398543) (lf 3228003) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825639475) (lf 102266124582940) (lf 3825639475) (lf 3825639475)) (node (lf 1008921229322191048) (lf 950367282910494732) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 6789203534629336137736) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254873643) (lf 837768490630152232) (lf 8254873643) (lf 8254873643)) (node (lf 15101272265) (lf 122607895838776) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1071944682177413140) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7822257255745224917044) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1004410480452206634) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707655926492527198244) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c88ac6630d11444e78c863508fa0f3c32786bb12161fd445583e30a2e0c1453d8f00a22308ac0308ebea21f1fd442e510d8c1a1ffc481510b83263b4a257c3d300da12bc33584128d471a5c13446a18d9e1a8435185b4a213216449f8872846b18a401582350c5200ac3c78179069d437e3ad8774900b1b4c1348eb90d2e0a4478c46d3813a099a1bec37d21be3c144028ec5061e1b4a883c85b219f250443446d39e1a1b4c8849107219d44260fd90fea20f0ddc87f50cf86fa441c78e90df1e0a07fc884804d219d44264028ec506fa1b4c86f8f051d720ec414f91051de1441e4028ec506fa437c78281ff0c9e087c10e804d064e3ae478081c702320dd41d882df221221f287fc29f1de1434608c82de8da73c343698f1d0c9e0df40ff90ff06e60dd4780832721a143fe1be8eeb1e1a43fc77890df1e0a0ec40fc88051d8a441c75c81c705460a8478d8ebf0cc20184117885922131fbc4468398a20f0df43698f1d0c9e43f60ff90fca1ff0df486f8f051e1a0ec477586d31e3a193c0fc88051d8a07fc1bb90ff220b071c04e839904ce440e87b888ca20307fc10f50ff9d7243f6026821ea1f71cdc78f50f9a1ee202a879c3d100aa19441fc481387a2015432883fa8da73bac1be90df1e0a1b4c409482983f208a23fdc7fb105143c63f790ef90b208a2369c80506fa435c0ff8645043e013436990eb9d723b140e390f11e251b4e1be90d71e262014762864521de3c040ff821d043e013475c81c721e618e487a8ef1013a43ac23786d30c321a2287bc93f10cd43d635286d0a1e73ae4789873321e33c64239847d160143be0fc88051d8a0df486f8f0502321d44171887d0fde22a486b8f13079e18e401f851907c21e5420a8f171e3e1cf434750ed90b643964a0887e900b01441be90df1e0a07fc40283311e3a433e10f864510271e5478b480580a20df424cc1ff0435124e2a7834e88e712642ce849286fb07fc146828b04fe3c6475c8ef121ca433c78986510442433c7898651051a3c641458eb904fe3bc4872809d0d2e0bf48768ec521de3c0418f83271e3a18cc7828ec5006e071c04e869703f6330c65f8cc121e21fbc433826d06fe0df423986bd018e243c23fc8eb102511ce0e383d108de11fc23983f907fa165c2bd88e50a5620142e288ed0bca2cc2878c037038e0f444058823111a031c1cf846f07fa145c1b18140a1df00dc0e383d1013a07ec1bd811904da219c3f7880b1046031c09f846f0a2e0ff2876c2fd0d2e07ec19283311e023c741bd875104da21ac3fa888105c1433e1458eb904fe3bc404e828d1e321a5c0fd863508fa433c8758f0106f609b443387ef120e1af2875c03b079e0c941938ec51e3a071c28c80c707c643a640790e7925e22aa867c28b1d7200ec1468f1908fa18d41e7827f1de2439404e869703f607fc11086130c9e3c7435e890712161fbc3fa8867115609b41f1837306f6146478090cf1d89439604e869703f607fc00a802d00aa084c0288f131d8a0f3c31a847d038e031c405880f0fde1fd443388ab04da0f8c1b9837b0a323c0478e90e38eb60bea86fc1ff21ae3c4c86f802d009a014475c8ec521c6087417e831f065a3c0478e81fd02321d4428c81c7027e437441150e380a23b140268eb9005a0f3c31586450c96193c78b8f191e3a11f428c83e3115222ac3f787f510b2203c8718ef1013a071c06350e385460a8414f8f1b1d7e3bac32b806121c307e411750dfa1ae3c4c0ff821b043e0bf4195831f065a18ac7628f011e3a046428c81fd0ea21db449490dd8fde21f486dc2e521b30dd478650d783fe0154328821ea1ab24bc42850d38c6e00f410850d18eb60bec00a8222a19f048c17d4b7b9dd6090c5bd50cd901622a4063813907c523fe3fa88ff0c19295675c8ebf01ee2952865c5c50af217da864c9471081431e331868694f71d6c193877894eb3b8418b8ec494db29b48638a7509a612f453d4a6da19229d453884c114d943268648c590986317a864c4db099e3152863c4e109aa13246374a7594ea29dc2638a6aa18b017432e822aa18702d42da50c18eb619043b950bf8f061e7c85ec3b9126a24dc45050bb8baa17c42f787d10b5e12c285cc92311711a4639d868f8d22183c3474ee3848608dc77150b78baa13ac23184b2a16b175c84b50b3887a10bc2b14e259c4a388c2b14cfb99f633f42b150b1871a42be3da87b30c5142b683f81e108a706ec015444d88a6152c22650ab87a2149432683fc8d531aa435385b4a153160c0d350a78b0606a2852c8ef2147250c46c48db8b8214740e488db126e20f2850c5bd0392178484fc83b128623ba84ec4570901234623584b890032004468453d8a8614f43e0509b8bae102423184e909654266138838aa12f102425b50958812175427784b2a1271ec43ea50918baa13d42e385f4a11f118c247508d8bb21e343d887d9055e0e2a845c7b10ec20bea844cee71dea091c77c50878312421642089471059420e2e981b70f4e07441c3c7c1109223dc4a741ab8d5e16d20d0c1ab0a9e06821c2c3870b660e12840c6970d7141fe0b881b903c141f632086868b0b06f40ed45318a1614c42c2851ea0f717342b285b90bc541e678d8f190e163bda83bc5cd09c615c42f340ad815202b42da507583f60ddc134507383ee083a838c04b01a1) (ReplayFast.packedGroup 6 0x3c7c10f87ee900b16bc24a47fb8eda04fc3fd892c843f444c76286051e0a433478e821b03fe192c10f8221050e0c7c7788f0103f60dec3a8811905ca2014494c881125e21aa3f7d1131d8a181478290cd1e3a086c1be8ef71e3218cc86e8a171e2e1c4c8638bf71426286418f82151e021d4408c90db10fa1fbc48389290d7e1db423790d8a1b7086c86d51238d2a195c88e4a17a1ba433478e8f190c661814782837d03fe19141108689063e19543318f011e3641e40fe87510d2a285c88ec6b911f71834483893f11f543768668f1d1e3218cc8898ec50c0a3c1410d81ff0e0a447478b86450e4a088478d831f0d2a3c0435c81fd0ea2046486e8906a23b433478e8ec50c0a3c1410d837d1dee431c18f8f0103fa1d4408c8f0d06ea0ecc172839b224a21f2863c67504362dec86351138c0a3c1410d81ff06562dec11086451e2e431e2268b890cfe30223fbd10b06e118168668f1d04360df477b83b722463ae486387f70c02180c30286391e26435c5bd82871de20274135886b0fea22048898ec5064a3c041bd82e0a2273ae410d911f220943ae3348688a1b3145c28c83fd1e2501b603685628fef431c32591231d720df477b83b7219a3c7410d81ff21b243ac8898221050e0c947788ec503f602740e38037073e223444788910fde1fd43fb88671256204413580c70c1611bc3b685170a323c4c88bc3d107f943ae86391231d720df477b83b7219a3c7410d802d00aa01447898ec5079e071c28c839f111e1fd445583e1082a1e5478b8f1f0e5e1a3a86cd0c70c960d4c86681ff1e024364889821d00a20cda86cc1fd218e0df477b83b704360a1c8938ef080df01bc2b150c7a18e2dec02a83d106fa3bdc1db90cd1e3a3c64875911d0c66448c75c821b222e11bc1fe851722520c9478087510eda24ac3fa888f21b144a628b8ec5038e00dc1cf8afb111e1fd441283650281445e8638b7b06fa3bdc1db90cd1e3a3c64875911d0c66448c75c821b22523c041928ec5038e0e7c44887f7121a445a894c37d1dee0edc875911d043644a448687f7225944a68668f1d1e3218cc1be91171ded431e1be8ef7219a3c7478c90eb223a18cc8918eb91e260f3c01d847d22560f7c20a91290fee243435f87050e2641e48638f16a2533c4c8918eb91e32433478e837d1dee0edc875911d043644a476281ff00a208841928f01225b224486cd0d9073544ae8668f1d1e3218cc1be8ef711561fd44859117a22e1afa894c47d00760f3c31981c70a320e7c1f190e7111d43ae89190d722260144875512386fa3bdc1db821b03fe013488982851de207ec88e822122463b141928f01224f0dec4029103a2060e6a892c93f1119448e02691130522433478e8f19223a18cc1428ef10d2e07ec89185170a323c4c1e883fd08de1af448387ef10ce447c402512386fa3bdc1db804d22260a448668f1d1e32447431982851de21a5c0fd821b2246096411f8f171dd6449435c890712161fbc3fa8867104a09ac001800d06ca04f2892c6690e0a1a22891d0cd1e3a3c64319869706fa3bdc88b91218d720b2c88c8908a23b086c1be8ef70c8a085478b82591711444e1be8ef703fe087c3228f1704b22df2488c69703f62442866d0cd22260a1c1428eb9223a448c1389120a247086c1be8ef706620cb41938ec51e0a3c040e383b70731448675c8f1904362dec789847308fa2ff288ec64f03fe0dcc8908221002a438c88e5121864e447686c8f00901b203488cc94110e9444e327821b06fa3bdc0ff821d043e0cc41968327009a3b147828f011d72071c1db90d9073307f41cc888d0fde21f486850cd8c9e086c1be8ef703fe3bc40fd90cd043a087c198832d064e01347628f051e023ae41db837b2209433677881fb0c9e086c1be81ff219a0a64889804d100a08844358331064e1fd47628f0111024342889cef10c9e0df40ff837b05323c04026832704414336778864f03fe43341b9837b1e020c9c8718015044143361488eb91de207ec10d837d1dee4334198832d1d8a3c141db9104a19b0a4475c8ef103f6193c10d837d1dee07fc11080511d8a4414136c3b31e19086e0ff82fd223209b41b9821b219a088400a911d1e3a444c87182871e020dec778511d85fa07fc866822100a24472866d11904da192c866911f1de1244604e847d1221086e17e81ff043a192c10d511f86ee3c3288ec31b1d89244635d89070fde219c13547ff8ffe244288dc93f10b144660fd8ef105fa07fc866864b050e0872866d1130436446478e426d85fa07fc136864b04420144762831b060a3c7486f8f0084db0bf45bd8f13079e07fc78c91131e3a18cc88d821b22323bc488e8221005a01340288eb91d8a027423e90cd21ee09b288ed1131e3a086c88c8ef11e3218cc1be8ef70c8a3c5c3899081120e1fbc433880496f707fc02a865104412956319847d0d79086e78c82fd06fa3bdc0ff90d7043a086c7898645009a3c5c75c84730e2611f45f18a5516f60ac43a2511ba2263c7478c82fd06fa3bdc0ff86950d2e3c6c778911921ae086c789804d1d7211cc157847d14a9446617e81ff060e0c6c7808ec500a2048c110861304e20bea889cf1905fa0df40ff864f043a088400a802d009a01540288eb91e263b1488c91130d2e3bc41828f0104e2438a88ccf191dee445e382871320f2)) (q (ReplayFast.packedGroup 6 0x10be08a8ee1053e3bac11c83fc833310f48a1833d1dd63c345fd82f705d210f40cc85231de2045477081f7085e213449f8859054644f2217c1151dc23b1401e8a7503ee10ba291c1151dc23b1401e8a7503ee43ec49f884d085f0844878863b1e2e452c78e4199867a3bac786843d022a3b840fb81990a460a0c1478ef11d7243ec49f842ea1f721644339130a1df045477081f721dd148e0cc843d21f60b6a0ccc33d1dd63c345fd82f506820cfc174843d040a045477081f71e3218dc0cc884d10a224fc497885910ce242c88591311d723bc489f85231e2611f41518f1b0d2a1af2291c3d1228209e42915141822a3b842928f1d06322f4289fc1151dc207dc78c8199109a24fc433833d1dd63c3442c91311de209c45fd4cc18c0e08ba291c1151dc207dc029802b00b244fc11786430cba3c5a0ccc1151dc22fec17a82e9033200e48858eb883330454770863717f60bdc174843d03ee3304662821121e20c6478b8f1d0c8206648a087790d121a3c2918667089545361e7847d07c5442e025910b02a1452e3208774a29343dc42650efa0ea43bc13348af91d622ba8a2d11b109943c608a8ee10c6207dc108820f21b243c2888c6470ee943c611e8eeaa1df028478d82a91d7d2fee19e8eeb2222081408a8ee117f63c743ad90e302463b1453a803d21e21dd25fdcf0d06820cfc888843d022a3b8418c914521de3c5c58881151dc20c648a48bfb179a0ddc77882811d72071c3fb8ec4a293045477083190eca330466283931e3e3b4c39e868f06e242cc2c181931e2614b4762851917fd451e5c08b7f07262ba2877c1151dc20cf4775865d047a44b4426893f21dd451621e9143877a3c7a877c1151dc207dc87751418e7a3c7a878c1151dc207dc315864104223c5c426865d047a43c289fc1151dc207dc6608cc507f642cc78b865d047a08a289ec2a11e363afc330913980c208ba898c37704d2099c3038009045d44ae34b86bca223045477081f706463c7431d82fd06423b1401e821110aa23ac4578851125e242c426893f10ce10f48958eeb222208f478b9139022a3b841918f1d0c760c84762803d1982331419f83410d1e10548599130a25710f4153829f1e363c3483a8ef0a2230c8476281151dc207dc1918f1d0c760bf401e8211109a24fc42c843d2256444433082a31e35444608a8ee103ee0a84888512b822a3b840fb912aa2531c1c89451238e0e448a89dc40d005544e608a8ee10c761c1439487331e3644a478c443d822a3b8477b843d046e0cf477551319e2644be1e7851907c110f621e912f1dee10f41568f1b1e1a44c438290790e1a3c5c89bc63f21d544d605087f0a2673afc050911ea25f3bc4897884d127e219c88f80a11d7e0ac478d8f0d20eb1a6c83a5131a25e0ecc42791190595447e08a8ee1223e1fc221ec43d127e2134897c1151dc207dc8968f1d064644c478c8637041a083c53a802d0082048c8978f12a2630cfc08a8ee103ee330466286470436082c1078a750c7a18c47898f1706820f44029852521660fea10dc647022a3b840168041007a00e47898ec51d720f44292821aa25b07dc31d8319041910f6775843d1ded44ae778911f122144a634a86b8a24f026c07b80c0887b219c42c81151dc207dc21e82270c0e198400480611e363afc13582af1de1436e13886d09223219c42c826904ce181c004822a8feb2144497888f07351fc60fb8266887b045477081f7067a3bac11b8228885f027408a8ee11e1a07dc217837704cd10be42681151dc200e478681f71982331443587f51102244477587f10422082c301862b0c6e18c431e823704723c6478b8f131dee3c14399868f0d1210bc21e866506ee158c19f82e11e011fc643587f51102244477588690fe2216c4268265022a3b8401c80b921b60a6a0ccc64306e20cfc1a081992166158c333868ca1b7045477081f721b63c7489390730bfe08a2893c64705fa04547708cc1198a08dc11c823d1dee3c1478b87330d121a3c181861b0cce19947808779067e444e2bd8562a1b7045418c8ee09223213408a8ee100723c3486d8f170cd2444c780912705fa44a48958f1312223c64896863f21bd295631f868892230f3c08a8ee10072241c4548697122211f452a870507be3c7420a907ca25f14940ac512b822a3b84895912d86323c72895c64305fa437a894c2fd022a3b84315863b21be3c72893c6690402045477081f7042218ac31b863b0c7a3c6478e8f130eb60f44892c6290d861a22889c84d022a3b8401c81f707024374108860305c1437608a83031dc1436e42681151dc200e40fb863120e6084412990d91e0942ae02990aaa1b304547708303067a3c02866c2b11d7d431e38982ca998707040df802a997f07ec1bb83b32209285e004826a94271a6c78d492d87fa3baa495c0f7059123a60df83888edb07e4170474f90b224fc43982c88c0b192c368447b925e223a1fec1f90452089c33080611e360abc75f437d925e242a136c72f1e3d087e1e8821b891a0ff209fc3cf0c7214641f14115a19a3c74302821f005a013402a80511d723c4c08a8ec4822f24fc43e4115838e086c1be8ef7198632fc08a826d073d045628c8639079e223c3fa8825115624ac09f814107c20f8c3b68115022e15d423d84710e9e165c474880383121fbe4018836843f) (ReplayFast.packedGroup 6 0x14108863d0c763c4c78e832f06110ff606b8f010e9a1d4478e832f0ee906660038ef7033208a4180910b058a082477581151dc207dc4418919121a21b41da8601042200b40018039223e3ae477880ab019e0ab41448f1b0d2a3c621dac22904123bac0cc821b000e3bdc08a8ee103ee09a477882ab1d7e03dc75c804b0156033c068828908de3c6418ac6370d7509b6114830104123bac33481151dc207dc8698f1904da1a22180c2291e1a001c77b83b304361fd2173c2750c51046e78680071dee0ecc33a82290436035c78081151dc207dc125910b109a213c49f894110fa221c17090d105be0d9c3a98751023615dc3cb8183050724ec117c8f7106906660038ef71e1a0ecc0cc4209800e3bdc08a8ee1046e035c780821b03ee442c426893f10b221f4113800b05bd066610d80071dee035c78081151dc207dc1178ebf03323bac15882ab1e363bc434d826910d2250443a82c9059e093c38282e6833308dc1648877125e08240cc422f800e3bdc08a8ee103ee08bc775823700c20b248848226845f0a0c7828f1f060224bc86c822e86131934292877c8603086c0038ef7022a3b844358877226a0b241678ef1049e1c1415682e79e2e44dc83c422f8436001c77b80d71e02045477081f710a22204885824f1e2e19a411780d71e02045477086410d121cbc78c8637085d0a0e0038ef701ae3c0408a8ee10602092c164892d221508be78e863b0ea20a0a114c0d721ba3c0210dcf0d01ae0dd478040079e1a035c780837501ae3c040038f1d0ea20454770863b061207dc1148ef1045e3bac152821b1d7e0284137886b125e2144440828387fa0b92117c2291de2035c78080071e3a1d4408a8ee1061207dc17088831232217c436822f1d7e0aa478d869b0cc20c52117c0a100c23304137422981ae3c040038f1d0ea20454770830903ee0a8414f82a31d7e3bac78d80610cc20b84876822e800f045477082e7000e18ac31b86311e323c5c3998229050643d2114c2e7000e3c3406b8f01022a3b847788381076a3afc1528eeb045221ac497820884533c3406b8f01070243ba104c6030bfe07dc42e88810452082417043b5876a045477082e7000e18c478b86371e32036487d82bc876b0b9c00385ff1e1a035c78081151dc207dc15182a705523bc47758ebf07020184050822f220e09ba173cf0d01ae3c0408a8ee103ee181c10d8eeb05ce3c6c15182a91de23afc1c08061045e216c4a0886921dd0b9e06b8f011e1a0dd408a8ee103ee086c775860701ae3c0434d8ef105423afc030822f10b6250443f860b06060b8210dc29f054e284c7784007800e195410d8f1b054e3bac32e8f170c821ca4344421b8c123c3406b8f01022a3b840fb86611dd60a7c1528ef11d7e0e04050826f10d624bc44082e705c22f4c08c82fd06023b143fb8f04800f3c3406b8f01022a3b840fb821b1e32001c481889b10c221c41da8ef105420a7c75f91391dd5001e78680d71e02001c4a0884f10fe0dd406b8f01022a3b84181842f83ee0b7c1fec00504210ed60fb83810d45001e78f885b000e3c5c39e8641022a3b840fb86890cd23bac11780010769001e42d821b1e32045477081f707fa3c141da8007008200f43068f131d8a1d34326832f0a4a1de21fecf0d01ae3c0408a8ee103ee0c0421782531de20e0435191490419086e10d83b581ae3c0408a8ee106063c341ba81f70422213449f885910ce09a45bc8ef11dd60a8489c8ebe862b08bc004826e833307dc428885d041e000411340d7862a3bac06b884d127e219c42c81991e0a045477085231dee092c0fb83fd0452089c7788607142d0c5678681991e0a148c77b83b512220c5408a8ee1049608140fb90cd1de20aac1568ebf179a3ae413e8f1920f218dc165892d04192f360cc8f05022a3b842918ef704962f3213ec6a501560a2413e50cd81ae213449f8867219a0ac489950cda0ea3c6a5e6c0f701ae0b24496d119109d244608a8ee10a463bdc4888ef101ae213449f885903323c14125892d12223bc415681151dc2148c77b89111de2035c427894110ea06647828f0d076a092c16587051e3641e438686a51e2e18fc86d443d8cc210f2488c1991e0a148c77b8373022a3b8412581f7179a035c426893f10ce24441338eeb014243325e6c1151dc20dcc0fb8f1b0d3609a4435892f10a2035e0cc8f05022a3b842918ef704960c3488540d381a6004c06b4b79853e43bc778447b88f62142291cbd316f23c3429181991e0a0ba487f83b1179943fe0cc8f05022a0c347704b7996f22f4e76983c11e3d2de678681991e0a148c1d881151dc22de45e9823906ee43fc77550fb8e6644da18ac1991e0a04547708313062a3b148788f1c8a47066478281151dc207dc18690fb1de20a0c1408f190a463ae2878c20521e144c63268774a1f70664782913121f63baa898c1991e0a0454770830d03ee0a9475f8f0d01420ec41bb910304cd2fee34d8bfaa217045477081f7221508ae03081f7226208ac2ff8607041a45245fd513183ee216442d893f12822134434820d0c022fea87dc1151dc208e40fb8f0d061a43ec49f884d22170834896820b0c6e3c7410d8f18a177152c2a690ba9123246444850f182460ca48714bfb814209aa53ac5c50a55148e31b80390422213449f8859085d10f60fb82390451))) (q (q (ReplayFast.packedGroup 6 0x10a6287807f0aee0d948f685430a7e06244198835124623dc45c893b08521e841eb87650a4d47ce491853f117210aa8f8d16b0f3947be174916ca3bb15dc1b2807f0cfe47722f1c5cd0bc547b6287857706ca19fc8f5879f0a8224e449d892311ee22e441a842903020f5c0948528a3d715dc1b2807f0cfe47a60c4828385061e7a8f3d0d7066547961b5814d22e1478e2e98161039d45060ff9140a3c310d404a46718ce20ee2885c12920f1210629b8840916f24dc45b48a7a216060241fc8a7107d477e47b8835030147768e48188a12f1be484b4945928e17444a287c0a3b7176437b87d4910324bc44051d98ea61e7a42cc5bd0f4e06d41d388590a6e14d41c34f37817e3cda8e3c07d238d475e2b787a7074e21628eac67f00fa0f6421641158bb604528e9c0b9090547462ed85a103b5473e46488b2a39b043412b810aa12f176c07890968a3b142c28e51cb82621704450c76b10bd1d362e9874c9083174c1dc889d1142251c49b8841126a073c8e4c5430f3d3e3e161867b123a1c6a7a2cf451f1d471e8d3810f238b22dc49b881aa387100421551c19192205a8c2c5c3230946761ec8424a2ef0e943c183610ba605842bb919d22ed1fe600788eb0ff146fe2de81af2267174c89951bd8c7e18a28ddc161030946e63bf834aa36f01e40c4411b8bb2046a8dac50b0252147a876c40921d946ce2af81a29e8b071c7a251b18f3e1b6c8d2d1a51271207e453881e9193251c46451af8cc61c0a52bc2c30582295a0c5c81b021d06060c58537030120de41b85cf0942229c46943fd8baa07941fe51ad899a16f42e684572352205c40e894712462324479849f0a6617828d5c50b0ad204e43b585c10a3d3c7e2878f1ea35302fc261810c8453143c11451a78cfe15cc03e8401099210aa8d2c71b1243248c49051a385d24662660c5cd198116160bb85db03ea16128acc56b22b14686155834ea33f011c19d5089a02a0974844519d928e2274498882d07721e7c12d8188a33713c485a4cc1998245528ccc36b0a4514ae287852aa32f06f4846918aa32b1e9c8c9c3a7070f17441c351758aee45d28c8d16b0f35463e8c683370ede1dc4314518d829e051c015518b8bb605dc0de81e0a31319e421551878abe15741a55185817e07228c1c2d7078946063c6917f8bb2046c3d891530fb145f619d833d067145ee3cd831b03091fc62b7907b0ed61fc28bcc149005545de4208945039e16543e05175830a0a0c3cd51738baa1f7c08d483b9076250c4995149870a0d2614f8347868e15841a45119a2921e5a1c3c387039d21a64349119059145c60b7857d034945be1b683c6a2db167c2d08388925b176c496474d839e1d341dc4eb78b42166475b516ba14624ca8b4c76b0f35459e37d9160a2cb029c0155163979a24c2470c94711c215128b0c7870f1618a2660ccc10771457e2ea84fb0afe17d2452c8a7114945764a688cf9246233a8adc07b031145660998184a2af034c05f8f3c879b0dbc1e651558ade16f42f151538dee1fb2295c14d0a5545462b986790f3d284e8578a128bbf15b426e85dea29f144c2da4a1387120e2c17b8a12a29314fc21551438b8e13e42fa51418c8a087289fc5db227a018c0ef513d8bb63ae418081b9005544e62b684df0bc144de2de890c9def2274451894711ee210447a8ef7039d29d62878a74a26724340b088f9039e212e453884aa00f0c64803511f8b7a15c44868185221723c487fc937106143ee44e88a3128e23dc42088f5039e162c2f146718ce2251287ac5db0b0943be2ed83fca1db1bd425850dd8bb2076c2d987d29d7f3afc42050db8ae217340db8f13039d43663d787ad0c51434631f868aa19b17643d887d8a197143c2e4852aa0f3143c2954f1f87ca149a78ecfcd076e3f0278dc50f0a4d3c6647b88f49e2f1fdc4174f13a10a0612786c16111b13c162ec86f70fad025e0ba840d0ac5025604a8011012d3c0636a871a9def14dc2f14ef181b2043a775c6fb0dfe18a2770c2ad07093b1617483848ddf0ba41c446e98dd21bbc31448598ba2216275fc94711d93ae62ed8eb782ee076a42cc5e311da251c420894510b1217e2b5850b10bd330647a88f711452f4e4768bcd928e25125bcc2e90695285e07a81c890fb04e443e4a1384f618a2496c1770b0924461198350921b15c42f149038812114246cc5d3074206dc0e748b5817e01ec75b4887885a220e46c887f928622d243ec5c110cf142c2b2851f214a41ea42fc51f030a217646c8943105d21660e785430f8121460b781a4909323dc42447f7928620ea3fac073021d1fc63cd875391ea23dc49d474d908219c64a3889c8a4705bc217c78d06950ff60b58584876b175486543018376076a107c041041d08a62e483e50a5108261b1857703110666338866f0ac5046e3d881158f1a1f4a003c21b000e3bdc78680d71e02045477081f704520824775811b1e2e093c885884d109e24fc4a0886710fa21d40cc82e5001a1fc477882ad1e3609b638683b30595066611480071dee0454770811b1e2e093c8858851125e242c426893f10fa219c1048eeb0436035c78081f70c1609a477882ad1e361c3486883b51d89046e11481151dc207dc180811b0c56190c10880411e25046e114830102363c1410d826d1d8a066406b8f01022a3b840fb83fd05ca) (ReplayFast.packedGroup 6 0x489a914d2290a3d4aae1fd864909294aa60f092a781d203b401550a189da118c919445b8802428222cc45b08b24852847c4ed211d446603e867f22314a9633f8b7ca547128c07d871aa5430bdc3b1529f8a96157c0d3529d8ca2445a860c33321820cea94dc56103514a6646788f2a52f150424f52958db6128c25085412527164c0e6529187ae1d9478d528f8aba12e292ec0bf24b9490e03d9242a51b0f5c240483782c2038c41b8184910f0f642df88870a394a2e0718922a513464428f52878daa1efa942c3a723c54a0e02783f8a5030584071818324ff43fc922527d8ac2076a91ec4f1247949ee20080e324f649128ebd1d70a3d49ee45b842a885f05dc217527987ae04a429452778a82062293ac0b9092d49ce3c687d8a4e31fe443c526f80c60242930c78324c149b60b090a181c64282935c09124d300740a85267919e211a8dac765236949961ae818524c7150c3cd52618db61efa92fc049008611ca8cfc045233d49762e187f7118207242c9848090bb21740c0525b88ca18a292cd1ab0ed6464292bc78905da1d8a92ac5910f7d494e2ca87c0a4a309e41c550c586ba1dac09a91748dd715e486244698c5211a437584b0a49f1e0c3df524d837a0782925c0450121492630d8772a48f1c0425a522182e64882922c845119a4282921c5710cf210b421585410a7e060c28c8796a4831e9c91fc7830f81442e3b2910a895b1aa4256846ca47b1024259523b88ce124291cc401093d48de02483f6a15b191c368417982f242b291ac161035e0732919c6f9096948c6852851aa45f16f42f181af11da43240e6522da10a0732915cbd30bc548a685188ef0bc5489e28e90a311de178241ac5bf07b220d428e4801900224928c4c401231148960b8802aa44716c425c522185d6049a90fc64d07f145ae8b5851a8efb118c25847778efa184c3bb521d88ae127a90dc593093d48660b881269107220c2135217a1e60cea87dc5c3026645641ec90faa42b1fe430652138f1a1f4a901c64307f1472687f88e50aee47248ac51d790ba060a8e3d1c70f2d455633c842ca27b239489e915507ae1d9429751d58ca2088a8e3c53f0849455633c87a0a29b432489fc8ed0bcd44f645b88e50cf2109489cc53f0f3d44a622b849ca23f16f4906510585d20d1a87dc85d0a3943b602280490a51434e0bc80670ac543162e285f4a15b05cc01550a18b9e480a841c4c9238d3bde0bb913c9dc705dc89f49478b9a447a4a1c5cd21f525062e68ef6927f07ec88249378bb642b246dc50b11b524d62e690a0925f06dc8eb49278ace4752433c5b910cd248e1d39082923713c487649198b9a44e2107c63d041d244e2e69154812f176c04b49098c5a44a2482c635229924061208ee291fb092486246d383f61b4a351c1fb0d4523ae0fb90d283a3174c0e8422783f2089a2f3c5cd0bcd0b8e0fe82e285c307f417042e583fa0b9216fc1fd05bd09ae0fd826a84cf07ec133426983f609a2137c1fb04dd0f7e1e783de87c30f3c1f043e3879e0f8a290c50b0a4108360fb820c842307dc108449f8b9e127a28fc50b0a3d146e285851a8bcb17342f247c18ba21f020e6c5d30399074e2e981d28f8717443e147bf8ba21efa3e3c5d10f8d12962e784a48947173c251449d8b9e1272250c5cf0941082e0fb820a8fe724bc3f94825925e2092403c92f100d2226497888890432504410484f9282213a473c9411211231649188c4903b248c40e4865924621922a2c9370a89218e49b886291cb24dc49a47fd92861ff208ec943023923064a188c08eab251c3aa4597928e165a445c9471115226e44d891a91c7226c48248b1913622c246ac8eb11a920264758808904f246441348bd927e244a44ac93f11291d5649387548c1b2404306482191fa18322cbc8e50b2d1ff647385968a8b238c2a24461917a118208ec8210239003e3fe800e8fe71fcc00752118f06464e3d381b72325483e32e822d83f208b22efc5cd0bbd073e2e981cea41b15c42f0c5cd0bc13c7e2bd85c91e3d482e0b581da8f8b17443e2509789e2425a180c5db060104fe01f813e97f707ec5fd4a7b8c9e29ea871c20521c5424e2ec909291a3175c468508b840a422a111c1ff044508860ff822087eb0f441fa43fb87a20fea3b1c5130ec5049e28a8126843b07fc10e45fb8baa17ea2fcc5d50bf117de2ea85f68beb17542fa452f8a1e14ba294c50f0a5114b6287852c88db0f5423643f787a20fda904c0a920e10fe61e883f88967175c25945fd8baa17f2209c3d3082512d62eb84b48963175c25844b78bae12da25cc5d709711f662ec87d88fa317643e847d58bb21f5217dc20505f5077e2ed81de83b3176c0ec41db8bb6076a0eec5db03b91f4e2ec87d28faf17643eb51378afe44da13ec20304f942462bf9090a0ff176c83f51d589aa4752903c17703c3176c0f052058816158a901c1cd0b26127a900c01d02ad47fe2318494a1b7058486d51fd846619ca8fdc043011d47e630d8688914304d445044298cfe10a28fbc5d70812158a8fac4370ac547b60bb834aa287146471951378baa171c27a85f691570b1438d437d86fa22aa486c5d5228521fe200909d084e21fc46048f78c8a1a2a47ac2c5022122e62ec87b10fa520d644184249063173448688f511e223dc49b893b10624772293c5cd226d)) (q (ReplayFast.packedGroup 6 0x164424e5385905a2f343df53838eb644429c0c5790b8a4dee78d937b20f14dfe3ba864d0a514df683c8f1b02464dee0298150a6f3167c2d0838aa2c71e6c8b187bea6ef1bdc3eb87d50a9a1e2c2cf852920f2193486c5375802203429b9c0bf09aa042a9b8c50526d2140a9b7c46b00554db625b84b50abe4dae2d881e0a6d315ec11444538096013c294417582e2077c0ee817508a54d9e8b087d69f9701347e551678fa6459c3ea53658ae2178a9b1c68111c6215a9b0c5af091d4d7e2a7855f089d45168a2822ca6bb010c015520d9d7e48328bdc5e311e2239487f917a82e306e40b881daa45316e4914535ba5b20f7a90cc1b924314d661388298a6af23bc29353558952140a9a9c04301a14d4625f934f88ae12829a6c76522e949662b49258a69709c41c253498b5e1f52912c17524494d1e05f8f2a8ca7081c329527d8ad215cc56350dd8fbe49f42fc854d0a9e437293ec5a10b3e49f43e953459166109a9a1c6f70e854c962e39324a3e315a48f8851ea68315fc27d85fca323464428d4ad188022b4299fc7af0fb1480686a880e88870044900441b80a2193c11144178ade110a0c3c50b082e235c46f90a311c21fbc499818708361e72940c1611e26478a298c053222d105e28585310a424a040c3882d0fde238449e8416a503106421088e112621e72568c07b2501199e2c485e2888715a42bb8ad08867110c21985628ccb199c3328562a67b16e428f504d8c9e1de2803c1fb041d11ee23d839e9f6b3ed418390069f6b41348084fad9f6a0c1c7d64fcb8c960a441114fb59f6a3f2a99dc76b0b7e4a2299cc3d90a394cde3b58a5aa66b1e6c999c7530bc14cc62bb88e521fe1e7c2a18184a65f02841334fb586063ed27d6c3191f594cb627985faa09b0c0c826532b84ee18a2994d0ff03094c9627c85faa64715fc2fc53138ed62b52942c6950e1644828ebd0cf10e9465627185e480bf017c5f84383a62611220afc131128d017e5598bdb00be079c583838302be2fda852c78302c206bc8ca415f969a04cc2e0816102be4a1442f415f97b61f843b5815e955f42948d5469986ca056e03c818082ab056c00a81548c1b136405f893488c304cc4a3405f80be2c1c1c18bdb17ee2fd483d88ef214646ac0afcbd1023b0da48c140bb87ce1b1c247409f86a60f1202fcbdb155e2c1c1c18ab3264617442e0850b02661e0c8eb8b4d17ea27044e28a5920f623b447788f1179a1fdc85190ff2356147428f8bd10c721d9c9938bd9036a1e9c2cb81c90f821efc04f869908e20dd405e805f02be058c3f987f908c21b7c306405f817a23840c1811d00be106405d51d782c24a148eb532397ee1f745fc51d78266251c5fa438397e22acc5ed8b070706079c9918b4d0baa06bc0b087831386271c52c90c5232a285c5e88bd90eca0da417492f5068e0e1419a833700a20a7c0a9801d0a2a04840b98199071242bc3228b7d011e19ec16280791df145261b49148942f05840d7856b026617048eb851f11ae237c864883f142e0732991cb4d17b6490c0b081af0ba615ac09985c114b22fe43c687d30fae167c3d186d526462f7c270807b0cf2060c416882f106643243fb8921039a072407b871aa6471704285857f212217d45f284ef017e2fac0e484570b2e20e2921c7df17f12256098835d128d02ee05f80bb07be222e458800e8e33013406746d780f2043a34ec0b100550e0e5578b0726460e0c5f8467781e212e21c1cbf50b82142c5ed85cd20f623b447788f111e62f3485188e5116e43fc4908ab3138227145a68133235605dc28f851d17a229643b3876906d2138c921932517b206d449a80bd017e02ec1ef88a9115e43dc44a838317f21e0c3d387bf0b2e1a6436b860c8707243c3dc878d06960b741c187a30f561f6430686bd0daa19dc38c43839116165c1d683830d3a09aa993c369264b462c174834705560e12991c1cb03d918163528604a6430e545ec47398e7217d23a4c4f30df21d2298fc78d1e094c7693384a2a6371f848c153198b3a17d298bc35d0fe146de1b291b6a62b13b425a53138092445a988c27900554c3e3278772a61b1f747824417882e1e72985c7dd26131bdc849530780fa043a982c8f9103e043a981c5b90bc14c0637a84b0a5ff3afc83d52fd8e021f5a97dc56103c1490e2719242a5f308c401552f786ca19ec162807904c14bd62a7854d16f14bce3c1879aa5e3191c977c69f0c514526174914907894bb630688af07bd1bf63c686fd17d94bae3d88388a5d301e49738365127608bc0c452e786ca19ec3d0529381c64a4c25052e58b26120a971c27b07154b86071810aa5bf038c0e6528586ca2df25f6d0d90fa52ac60db9284955f2ac4557857117d92ac62b5856515614b761628b7ca5b719ec5be52d99162215a960c5730802173c0d780e30946233446992c1109614ec0e652d7835e073a96ac4130ac54b4e0719238a5a3165c45f52c191ca22dc2a2879f085605741a992c0a59f234c42581d0a59b43244649297a52e0732965d1a90e16120a964c64120fa4b1e30d87749eab02fc7aa52c5a13e178a3acc7590ee94b0e0b68092a58301cc0d452bf82de06a295ec40909614aee33d835b0f414ae647288b7238d4ade22b8596a56b013c1fb52b38ac20692958c5b109294abe32683faa55b16e42b284d107b2) (q (ReplayFast.packedGroup 6 0x8a442d8d09055a33f41d98ba3122f0da41a7485b8bb2175c5dc85db168e341c34a870b10b6339c1558cd901c6294242dc6610dc2245c8878828845303741428d7f050e341c1148b3b0bb609d44ad8d1110b62cf46828b410e261cac5a14b3d8bae17642ed873b16861c2c8d78d0890b7175c2ed8b3d0b46166442d4b419a1234143168cfd07464a124adc5570ab2156c2a4895a9677155c2ac85d90baa156c2ed8549178a2d044adc3a719f508a606e828504e208a242dcd03092a12fc59d42298452256c2ec8b990bb62cdc2ac855b19fa0e945c68369069508a62eb85db1482268c66c80b127a1037667185a70b4a176c06e8ceb172601cc1148129064a06441c68cf310b60dec59b8aa702c215c40c1882f0fee2bac5d5c1af0b7a0722114cce301ba2e4c2cc8b3f0426175c2d185d50452340c5d5829905b2140c282843b092d2eae4ae87351a2125762ec85d50fc63442114cb3f0bae25741698cef053233e41148bad099a13645d54bad8bae17545d984c3175908a625d85d70b4617542cc85490d9608a424892e11a0a1c5c5e084cd176933e62eb85d5148e292c88484cb0d9629324aec4bb0bae168c2cc809300b2018c0328cd919ce2574677828d05b21254536495d81fe25725c9c0dd19d6169c2d2895b071a4f3c679495b9936156c2a48325063e33740d38e0b19f1216e67585a70b4a17541c68b9319e503762d385a50baa0a2c06e895b10b6433c6ca838d1c362e4e1bd8b92a19f176c2ea8b410bae2ecc52580e31a4a37de05393d090b7175c2ed885b168a293c0718bb69b2b32c42ad8549064a0c7c9ec485b85220a2c4ad8e2f01ba175c2ed8d25014e03cc02c806b1b9e36549ed93dd27a6089c42d90cf1bee1a8a9e9c5d927a62e629eec5a70b4a42629edc5d70bb62cf4266810d102e207446488f30bca179c2c393daa7b3387c0d38d4f1c1705fc5564d958516382c9ec8d95148237de1d38e2092b7256c6fb8e0b27b21e0c4918d9514814f6e299849ea7b317645284e0b8bb628d26fbc95b01ba37dc70593d327af1e0c49153d3836e175c2ec85d5178a2ee426693d311da43241bb81d0a7a717642ea8bc5260715bc2f352718aca4c0a705cb971b2b169c2d282e90719256e06e8ce30b4e16944ad9099134636546fbc5db168936562eb85d90baa038c5dc8bb310b22bca59fc5d50bb607c24d1c5d70bb62cdc0718b9092b70a442ea85db03e20ebc05085a70b4a35cc84c869714820ddc73640dd99c6363c6ca80dd195a256c69180fb149d256e2eb85590baa156c2ed8549014e03cc03581f106de069c070c325069903766ca82911c16084c2eb85d50bb6066c0c881f11346032c06e93d11a4503762eb85db01c2037451a80e5148d03762eb85db01b6037459e40e1875e352c2eb85d50bb616642a4895b012601640328dcd03f2257407f8e030a0a12243828dff0a520b2c1e7803f10ee03843f98af3025a2ec24aec3af059221dc887822692b7352c2eb85db0a9208a459f8a3512ba291c511895b1492039c096813724e20b2259fc5d70bb603fc70184f7088a10ec7038dff0e260f3c01f80e11769268e0688c6f0036348c04989a31c0603fc88449a3888a381c6fb85590ab61e5470983270695038607180e113462b7c59f82cb025a49c29e8c06301e544262eb85d51496291c25f8a449b2b17542ed81ec9b1f35fc6f8828b19d535fe13f828519dd35ee1b781a49aef155c2ac855b0a9233ea6b9d1090591338e10a8ce3050a0a441458d731b2635dc9e88d7f076e35ec6ca93d30e0a1c4c88a8d8ea7a735dc6bf83b70d2e4f4a6bdc6970e160b2c439887521ee239c134837b1af60c9c6cc93d58c661ae29e9c2cb10e643dc13483771b054f466b985a70b4a0c7c6bd838d279f0dec5cb53cd8072082a715ce2b1cae387c1278daea79716042fc4e2ba79638ac1298da8a797092c12c8dbca0b3402c82c824f205d400612c825320014f2612782551de9030e01d83df21d2030a9e3c03320e5475e32b863126c600e48395109a3ae09aa406c2cd101a0312801c2cd221208b27c9d3c71f260c5c80153c7860a0c0c7c353c582620d644a353c38802131424f53c18b0207a40d253bf81e2462a637c0432721317e62f8c59098a31ba62ac4d718a9315e26084c718ad315626584dd18a9317e25f84d118bd4ef634f86ce8de31bc420784b0a7770fbc24752e18882190c02483fa8243130c97040af824202bc01553a98ada179a891c62d22453afe29985410bc23afc0e751638ae619e495c476d8ea21db2773c0490c8611041fc40d5850a013406a4edd8f06458a76dcedd049e090c12d8eda9dbb3b7412a823d1dcd3b769d48edca773005406853b7802200740a953b58e3e2952506c191011d2806325910093eb28344fa84c714014ece40f88f8a763078c0ed53af817e04429d6c4eb0be90876327821ca7574084813838120354cce999879ea75309247fa51d98ade19ec8ec85e2a74f00840ac40ad815a114c06753a59e3605629d1c04b02b14e862e285790bf14e7e2b785e2a73b12842c385e0a73704a49b453998b7617829cbc5bb09ae17829cac0d31e794e4e0279391814e03429c7c0510a5d4e3602880550a514e2e30b80170c4a05443ba90788b1b211c46788450ba6038c20085450b1a127a9c4c70121254e1e2bb8184893b) (ReplayFast.packedGroup 6 0x39ac439837721ee44d2016c631041a213442790f710ea0fe4656802d193a44d41bb8cba805b175401687050e2e001c2e5c48b26a900b601682ca87f318c4106884f10ea175c2ed85310c0237dc318820d109e21d41fc85cb059518062eb85d509161c8c28143f98c620834427887507f20b342e5c7171c0634c41158ddc8a631a7c2eb85d9056219b438187050e460b2c1fc82cc862b001411482fd062a0a246848b3d1a0a18c4106884d223613f627e82ad19cd13f632e822d00c20abc66c4315800a0a0411482fd09fa213c43a82fd0bae175418a82cb0e0a13f4426911b0a4a334475387130e2a3a7474884450a09149638285d70bb21aac1568703055e195433180a30e2634dc5c98de4814737845c98d34805b0ecc65d400585fa08a4140895d0a620014144802d01460b2c18ac3af07660edc18a40a38e16028c66643158baa176c6c18cbb062a393a27ec1f7041e082c106912d007a18c431b8b4087f30ebc2ea85db076e0fe407f8d17062a34a21fcc5d50bb6362c7298315833607ca051c5d70baa1c14385870d014614142228e98805b0a2417e8531005a028c16582cd020e02961d98e6681471c3c3858e8c805b0bf4019820b10ae1ffc42a8809115e02ac1448531005a105405185d70baa140c38282cb075e17642ea83b30fce39e2051c0330bae176c237848901460b34041870b00b2016c05240a38066175c2ea85db01f6028c0f881ed075e05ec16580850e160164052c0f31a6d028e6c98d870c6e0f7a016c5d70baa176c016846f0a0a1c1416583af03e2364c34a8314805b175c2ea84fe800b0bf4114828112ba14c415f80dd052a00144268855223643dc45e88af101200b43008041014602941fc841f09fa380c83a8e6687f3175c2ed84fd07f203ec0838d31014e03cc02c806b11ce37721fcc2cd01061c3c0048e0306ff1a6c13540a580e6175c2ab85d50a92112c227848b0e62140a051c601008218f43598531014a10545da80a2814b0fe41ef85250e1e0dfc24580a48a4b0fe42eb85d5059a13f405284c909be320c3658c6c89fb175c2ea848b09fd02962eb85db01490fe62eb85d50bb611bc1bf82cd09fe02942eb85d509b2130c26a8c5c86ff175c2ea85db0e0a1c3c27e80a59c06331434d8bfb04d634c404c93d08147180420a83e107be142c2df846f0b96149434d8bfb04d209ac05280a307f21c3c24188bf06fe165a1fcc5cb059a0fe424188bf1192165c3d386e50dc2197c24f4525995a381c2228e030e1e0b341fcc4d9175900b600282fd009e123432483f9082a2ed4016400585fa082c002820c805b1924027848d07f2149434d884d21ee00b2292ce070c0614925dac6310e1a195c9b1820c97671c3432b86808c0710e4701870f020e0b32300cdff20ea398a292ccad0882381a016c26b01320342002c63b0c6218f430186010c560bf40168003000a00cc01e852504d621ac4408bb31ab63a1c1948e4106f60b925d9c48d07f22ecc8558ea11dce33525d9cca108823582298c1f710ee21cc86a90f7041e082c1068003006600f431586010c6218ec31b8b41051209ac292cdff1a96384c24685250a612d065dc8e9892bb0a0411482fd12ba1c145d9887721aa082c5a0820c976717642ea82cb1a220ebc3f34b418c7634343188d050c7a3404019803d19362ed466e42818aae15642ad854919c633f45a0828119f52d0617e822919fa2d0442690f719c62ecc6fd8d03045634b41548e709a07340c050826b0d2e35dc1478e6c97672d0442690f722362ecc34d8bfb04d600244738d039a5a0a946eb4cfd99c63882679c06111cd3396032802a99c7169c2d2909904520bf46718ce505022d04426911b053e0a846738cd919d701841134ce599c608a417e8cef051238bc31b820d109a446c6728dcf1052089c33080611c620abc6924ce585fa0a247178637041a215c3ff82ad1c6238bc34a85d70bb21ae45e586db176d338e11480dd05fa338c67782951be20ddc672884d223643dc83a8e3104d2099c3038009014208b469282b11b9d33960fb85570ab2156c2a4820f041644b4712803d1c6a12348558d4e968307dc107820b041a00cc01e86310c7618dc5a08bb9051e340464d8cdd176a3432671c5d90bb60b4c5d98377166f2e3459b8bc5874a2e625dccccd1aca3aac7408bb58a4a4b825d9c2d505a617642ea87e91c2d2e4e030822c96833a641478d04967b198c2eb85d90d3e1c7c3814b3ba21e08b24d1c0a700d603ca4adc36b0351239e330822c8bff1a6c6b9422981ba08a46d38ce511ce17fa484c6c50c51239e2d285a72132175c2ac855b0bb6239c6d983771482268c68d80a701e601ac1a748e78baa176c1b781ed1add17fe06e85d90baa1f9c6e4422981ba339414482811b8236a413a82290bfe0ecc6d945ff851237046de82811b521c4c165887710ea443c47385ff121237122ffc2af055a346c6d1849b80c2483a114c2291b460ab41558dc51b66346c34a870b07660b2c6e48873117a17fc371849b1b721cec42dc5d90baa1f8a2ffc5ff224108a62eb85d910b6346c1148dc50cc61c0c3928dc884531c2c330822890b702ac2eb85db055e36cc6e283b30e1619841658877221e08b402c80f28453175c2ea8061200603ec07f8ca71b721114282873b1b9103762ac85d90ab6037414382851afe))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc264dc5790b8a3c6a61cc3d10c4618542be85291e3605343ba4bfb8f6e16d25c9d06920761c2c83549019db62e4c4808ff9049a3bb25dcc2d307892eb61d38ba38f82073e2a181ce9723176428883d313fb1e345c849f193fa12fc26889f093fb27f426289ee97330f541e9930097273b6c77c8ffd047640525c8c16f0ac52d060bb834e967f0d8c9c34b3d8f064c5a59bc5c50a512bde2c4859522651bce19d864706661d6c3b9421f809e192410f46ed8de61bb43144a018d6218a247ec1f911f92696032808e92bb013450049178c8a43f2372c24f16f914c629883af167d1b4e320868c8c0706dc8f145a38c8a166602391008ab711e4580455995c245dc58445319b3e0ebc298422b8c76245a002c0050ab2367a002c00505a60b541154559800a0b4c59f45498cd2155a114c273005500164ae836912ba00142d185590ab616641148e2b134a0804334854900ca0d2c1e282eb0aae0a5414e8273008600ac04983d1088a169e24780d08aaf1cbc52a45498a92155c6d482511961155e12b824b194d152670f8daf049a32da11ac445012508a610a821303fe16942d3895d213215642ad86d306960f1411982ed05d61b9411a82290b4a169c4ae90990426085436982310ab2156c1a582ed05d60c941e2823505fa0ebc57b823303fe00142ec85d50a9218a436187e28a93175c2ec85db004a18841e885490e0603cc15c45498aae152439a872f0c06112404942298bb217543f18b370c5217642ea85db13be282c4d78a1b0452283a59bc5a50b461bb4358423583fe17642ea85db04ea09cc11a89df135e286c5078859133d2bde0ff8e211a9e2bdc6f88d8f04ea09cc0e3899f04692bde1bb893f19de0a4471791030d45257659f85d50bb225721fcc3f9042124a649482de94a3019403182b6948309cc1494a3584e64be24d2c9a51c3e36a411c8dce934b26946d1824b1ba9269611f82371b5d268e34b826a92bb1f9c6cf492b82c247a248bc0390421239e0a192208da715642ad89168c071b4c3018cc88da7096c12b8e568cbf1a5435d460384b2096c65b4601808a024a140c037038e0a0206ec3312441001606e83af000a02e417e85590ab60b4c32f82930c0238846f8836906ee24fc1a583251a9d180600280b901ba0b4c2d285a72132197c1498299075e180c1b48601059221cc87b8dfb1c9e02746b986d30d360dec7388e3d167a0c9c73587951ce9216e1b483c48c07001405c80dd05a6197c1498215042607fc14c85a50b4e42642d180f706d2216c05b8d2d05721a7c301485b81ba0b4c00280b90b4a169c84c865f05260da41e18101042617642ed885b1bf632b40318a0d1a96071c5758afd074e2b7a42dc005020a040405c80dd05a6197c1498213053216942d39099075e0bf42eb85d90baa176c1e183c510b632ec73380630e6a28346ab9371038e24fc57e8af715be08a457a485b85fa175c2ac85d90ab60ddc65f8b9917221b4c1a5834f21ee0c9415888731ad21b6c165465f8cbe09cc06e82d3075e001417e885b1c4224ac19588e690b7197c13980dd05a6001442d8e21075e0bf4495c5d70bb636cc9e6884f10ea24ac1648d2d020203cc0318cba90b7197c002885b064a239e1c08d5690b715642ad834a8dcb16642a48325064e41e232fc27304ea16942d380dd21320b4c00280b90dca197c14e46e581ba0b4c1b483c504ea080c2ac85d90baa156c2ed885b134a1b9242dc85b01ba0b4c1b483c504ea080c2ac85d90baa156c1d389bd0dc9216e06e82d30b4a169c84c8369078a09d410185590bb217542ad89b10dcb0d2c1a782ed046618a436487e28cbf080c06e8213042a0da4301c5590ab6176c32f86e5134a180a372c5590bb2156c1d389bd0c05197e2ac855b1362180e1a582eb05da08d2300c5d90bb628d452883a71481172e38682ca81bb169c2d285cb213203722e5ce790a6317642ea87e68a4b0ab41a844fd8ada30e21fcd20101810e060e38afa850311fc06042298b7224ba06ec5d90bb62cdc2ec85db01ba2ce41d38ba281bb17642ed83a107462d1a052c05d11cd028e1c082e0805b028413540058452037417e8281057e0014016803304162134427911b21ee21d405180a5053a342459e84fd1a09029606e82290502001401682fd0066082c426911b21ee213c43a80a30512029218ac4230d0108ae2ec85d50fd502962ec85d5014a0b2416683af0e0a14943f58eb2814b03ec08380a5055e39c41d982cb0e0a216c75940a58bb2175469d8d310a4a0b2c1d78d410e561faa051c2bf03ee0a54149822b062a0fe459e80a5014603ec69a88fd1a3d028e34f8b3d0bae17642ea82cd0e0a1c0c32a80a311fa1c5c6ee848b0a05029605282cd0e0a33e429840a5820e14c43828723014a0b2a298c5db0bae029c07980590d3e17642ea87030caa08b42e58ddc87f337a402e822d0c0e180413443158bae176c4d183150c0634ea18ac5d70bb21a7c33687030e0a1c8c16680fb020e34c2115ce0f167a381c47e8dcd056237ec69183b301f60b22016c00505020afc11480dd05fa0c5414a8293005a383c66883f91a7608ac6f480430a623a74318820d109a43dc301d1350c030ddc738453180ca024c2228e9101fe33e21fcc5d70bb637da016c5d70bb62cf40168e0719920fe46fb8d3487f32cf41158de10a62) (ReplayFast.packedGroup 6 0xe9485e4d37950e296c69b8a72a36316fc1ec867923614a2633d8fec881b05b42065285858249f633f8784a17b1e0c4a285372179480e9018c1aa40b1e3c902526d8f1a4332918c2c30cf60d843c052278bb205bc3c6836b095a10c4854520f8c920fd28d8c573236134c669884b0a4071dac64552018f064a2a8fec0b9052547ce3c185d3036e0e9c3d38923247e03644a4909508aa1ff28f4c3110f2d4676269919ca3bf13bc38092730b5e4af28e9c1290675471e2bf84ef0be9464607192cf232146de14a82930d66474a8d9c78d217546c628d88dd214642e449991c6a35f19ec3cc50bda17a1e6a8d2c38b0d5f1abc236509d898642728c9c53b0ff9464626a845725a545d62bc8a74a0eb41d460e516b8afe1024277844aa2d3085414a513b87a644ea8a9c817021d20d62df8679267220d4851853f1266454289ac57908a63a323d0c7db02350e0e27784090afe0e0c420442591ca22dc3d09291084944ce52b8bc6841301ec071840124fe0822755c3630aee1e0c1d28eaa91a3102446850bb8fb63c12495c92b23e620ca6c9c7db0dea13cc99690bb0be914e62e9845701c6130c6c981cd0a721ff442151218fb6457a889c4571a4544264048082a2071f4c8a987d8a1fb19e4269871aa1bb22bc1f050cf88ae23242cb85392251430e0268e06a17f183c963500b862e402a855c6150c461dd283ac76b191941ae30a861d0d1139ae3078e6a97f7188c31083d517f5415e30a861d0d0d414e1b683c29e97415c7a5847d20a541a63478fe6a09f15a4944504789721cac259503d8b06024a801c16f069d3f1e1a783470f120bea50fcaab00fa287a7b8c05525393b6603d8ed89e3b0cac759c05104413aae3cd893121922f3492991e29d4f01e44954ea1888a1a3a74ec2c52055184630886130f6d3a6609182fa9d2339e49648c9a9d1b15e453a921f166d103620684ac9d0f07fc101829291731f7c45c85f89d0319ec5d34e798872480a73ac9211065380e701893a95032efc1628a809ce3192c1104e6d8e024332735c6190d9d399e2a6854f0695398e0b091749ca705847294e5781c6127a709ce132221394e3c191749c9f018c0474e418fbe484a71ec6110c3e1dca71ac64f051643f2718c347069e05cc17d4e2f84620d3a715ce131bfd38860b092de9c3f1e343eb4e1b8eb636f270bc6470c9214ba709c6130c3e1b3a707c2d30785382e8ef893a9c0f193c1104e03845e46ea6ffc6470ee537ee20884b89bef09c415c4df18f0624526f4c5d7081212b26f2c4d50802364a681c35d1a05378613882b491a3234425b8ddd81de00aa6ebca6119f22e5a6eac0d91a0f13c46834dcf84260a726e6c6c30c51124e2a684928f0f1f743c3930c946b0b5c1e142bb857628d415c4dc98fba4c7a68dc4f11a3537162b785e311e2239487f926488171e3c20591fc9173153445c4dc189a20f6491885e09b7b193c3ba4db9870a0cf415a4db38e021f642d78daf896a12e420485069b534ef499f86ce9b4f17643d890c3071522861ae88a09b4707fc1994a7189a229c26cfc76b0a3d36562dd9364910f0d4c1ab81a9034a305c0398129110d344687681a294af0b0c1638a4e922b05848c949038ed63442450cd030a862282420c57f09de240a410cfcd0be6413a3c2c3a5128a14dc85f4781836e0e84420874c8dcf295c5be46b5972e136c0b0857700f219ec9748cf9125620b4419853f0f0a1e0486488c910ca2484936826104c61c7438d81f90c761ad437389dd104224526c9c45701c60734933849e9b1f35dc7df4b3f82c21e0c59f8d7fa1922f346bf4d8ba08e3f1c2f9903c8e9b06dc1d0874c9b0f0bec1a848a18b7e228259fc3630aee24c4416879b06362cfa4a2c783074a0ee43a6889d0b2a25126bfc3a5247e16548f14671874619c46644d77a05217cc8184d6f874205843019085041135a68648bcd03a2165491f4d658aee0d8c3cf492b8aee24aa6b0cc050ed6312a6adc3d30a22158a6abc2a70fb1353e17781689a97151c2aa81a282d305a40934d418a8e15540d24d3b8a9a4aca038c16d00e134de3c18d089a6b0814100834c9a63152c8d94d2d80c6010c0494d298ad245a2692c5f90bee13ec3f24d238a1616fc3fe4997932e26640154d1fa69e200438d40898f0646c2043c087000202224adc16f12b51e663cc85350f41221e2698679110d346e37c92bc9a2316fc2b48d109a2f1dac2b482c30cf6469495d4d118cf20f648b587a091a303ac46849ad935a26bc0154d0d82da022c0d14d098ae616fc1ec876b2321341e37c90b49a0b15fc27785f69a0715dc09a933a9a0305dc0ef4cfd8a9617da67dc5bf26712ed61278bb499f315dc8db4cef8aee4b9a443c567110d20d62b3883498bf315462f4c578996315a506c0451419339e12993c88eab09349e3450d8a1a1d52671c663276933762e393ac99b305ac9d840d58156035266ac57724f9246e1b492f4841f176448d41f783ee083a482c03b120933462b285b9244d32b60b58cac966f15e459b4ccd83ce437220dc331083533263d383a3247d33161b6816f278132ee25b84b508224dba65bc5df09ba23cc490871c99631f741e24cad83c643d23c3c78b0f0e436437487d4895b143c88940b38b6a02cc2564b798f1a2de2653cf1d07620ecc7df4ca193aa1dac5054c9d81c6)) (q (ReplayFast.packedGroup 6 0xebc6ca836b1dae1f9c7e88361179544c61c98b349daf3b5c1c99130a2ff0d845cb51318412468c1b583af172e0d847e887ed194e0b545ec4ed79dae440e1b08afa9fe7468c5cb4ed784120dac76b91a3162d36561048d951fe60e4c87ecc3705d2436e9a58bf89fe71e341d78ff3072645fc55e4ff38f1a244c47890ff11da43241d7816111b245fc6ebc1611bad36566ca8d99166936566ca8b1707422a6459792ff0c0536566ca812915322c5c1b183a121b53b5e1d08fcc9b2b2c5c1d08a9915f6180c6b790c900fe23b458f8d9526d22c9275ec5b31b271e348814d258ee20fbc2974c7b8f62148262dc63104212ebe094933095ef2cb41618af49207171c27c85f690a30dac428483588a6034202bc3ed21da114c9c680568fa3364c37a84f30b3a167c258855d0fa1110e77592728413110c104883525650e1e2b783a50f0605846bf8af711da240c1c34835906a110c6068209075e171c5d7913115712ebe2218835181a0ebc1049191182e307c1b181611afe20b48ac8b10888708241d784430fce3fcc1048ebc888708241d78baf0b8e44c41d78209175e46443bb913721fa2cfc6488c6b150e1dac09a807b1f023b5c221924a975f0d5c104883514f231ec1d28b3f15962ebc3bb8c730ed63f725d7c581106a082463d83af0b8a349462d9285175d44c62c093cb226217da8c8c3b5274244c627c87e4a1fb1ddc1048add26264b3a75ec3971669345e03981a28413082468b8d9925cd345e10492e7041220d4606913718121e343d090cd183a1b5433c8d171d7a3fa63808c109d7b302460e8679098e41a268bc4bb09d6296c68b8c1099fb171c2758cfd0ef9380e27585f698f316042fb4027804e4e2a53ac3ef193524960b781a9034a0d3c1188600841334dc3c6820914e9240e2c585e28eb31ddc2d7859f0eb20fbc323848e906f15bc99a45218dee49ca104cd37041214842c08c79226e171c9e585f7097613ac41b87770f1a433436a89250cf2240c3b58a7f1902345e16384011003038c400492598c6345c5d4483786ae143c2ec878d02de43342b186d5095e295c41b8679084a43f241bc7050d1e29cc6308ba901c619ec7af48018e362004251452198f244dc1048ebd19aa1c141ab878d219a1b5441b8e030cf214842709068906f33541ab84bb09d620dc33c8521058e1c6c492891f045e23943cc831b23764c4a290ca7f0a42288241bccd5159229cc6308c6302c21dac09a885f0b0e20da75ec5c7226e0ed425d857906ae1e3486686d51c0619e4212891f0e360b1c1cb8a329c070e5c58f4c79906a0e5c59245218ed604d47018798841320d4104858118f244dc2e393cb0bee1f6c2758a85190e038c290850f0eee41d46cb452198d217643c6816f219a158c257866b0826434c75e807d178d08261ab883518f244dc2e38209076a17ec3bb8cd50fb6323456d8c69026a46ec41787ef214624f483a8fe90a4210743cc4209897613e42758a8515b631a46438161041131e63d08c78a1fb247c38d507d8a6e498a253c5d90f1a05bc86684a70ac53f8e3809272906b3f8c41a92e69fdb14a489890789fc720d469b4f7987222c5a748c271052d29d61d7917e906b0ebc41a85dd23620e5c53a4d1f895e158a53ac8350bba0ebc53a87e71fe62cd253acfe3106b20d41d78d1f18362c441da93a10af217140d78a750fca307c69284f314b60e946049191182129d641a8d1f18360ed458893a10fb630747f693a10fb63074604878d219a1b547bc8679076a12ec2e2857908de109483e891f14ea3c6c87e805307663a447eb4fed897606bc2778a5b182202fc163845701c6043496688169a3f4bd41cb8d1e884b19e42b988e5084a14fc8a84d1f906a17142bc8357075e347c59a8d2514662c7c9428afa9a3f1e843c690cd0daa2ccc41a85c50af20ed41ab846f1a3e2c7c33c907d14ea3c6c87980531d223fb418c8fb2a0fb19e43b290bf0f3241f449c8fd712420ecc87e4d1f897613bc5198b2b058e038c68f92f98cf62bea97ac397166120d641a92e99a6e4b9e58891398726300269bc391072e2c5a41ad139106a17741d78d37072e46c67f191b0a5670ebc8d8c7e7183e3fce1d28fde9fc717746cc4d379a6e2c426ccc3af230134de41a87770ed64aca41ac8352271240e7f486911fd920d66cc8777106a15a448192e718122ae41b1816121f5221e26991b0906b36643bb8903072e306c60485811a6e307433c84d307b215a4237816f110e20d409481a30d1e48dc7f14d37872e34dc7bcc361171134de1cb87a11712307c60492851a6d240e58f8b1116620d5c3b58d0912063fcc3c18b330fb62cd26ccd1391b3205541d792e716222ae4099836306e23de2973c8a1072e2a626cccd992273305c1cb8b2e9b3315a43bb8d9924061dac5c4836125ce3074161867b0f0a307c3c690cd0daa1c0460884c10e36247448f88c911ca44e489452e78b0613ec2fb8bd125a709c49bc4d999b2e36647f9858302de4b4c60d8b89259e307c3ed878d183a47dc33d8c111fda13042198fe8a5a7365c7f9839716622bec9678b350fb61e3459990cd23ee1b5459584c11a2d4b3e1d28fdca5670ebc2ee92b31fe54b1e1b082c10771487625f921ca5770d841ab8b88a56746043f351af86b646ba740c6791d014a763c68e6ca52319ec33c8b9aa17b) (q (ReplayFast.packedGroup 6 0x3f141298fbea5ab066496a5403919243249da53e58b7613642f251c18b9e16ec95b505da38246a2189cfa920ba0c4c80852cb89ee0fa424784910e5e010c22652558946128429f9254a2c318fc34647c78fba45822c3c4cd257223b4a01858683a7074c0e885410a86164c2ca84a522ba1f1a469c4570986038c2e180bf035e07344698843108e230440e92caa3c705ac0f281de9f0f3e6418c8f86a27f04cc9404d6f82c222523a6c3a1036e15bc6b791e30e9a4324083913ea61f4c3c19b539d83c605bc1b690a7011a3b8a99ec5bd0bc53d8636d8f60a583426c9e982b1069d311686c8442985f30bc1d383a1188930be61183a5185d4ae646490c927d1179e16093068a67211c9ce88cf0a66128a2c3c5e50bce161ca02514d81c6432446487d70daa4f924a1c4cd243623b44a14603a29a180a0dfc565267905a60df81688a37159428d52a18f124a8267dc56719f534362c18d0ca5471324960517b8ae245ea0c3c575030d4a3e26792a2815b143c05651198ae64462932c57724c91636264858ca50f15cc95c50fb8ad643ea5f6c78d17d921fe25e887ea2c3476c37b82d71e0a1ebc3a386c722c1499e94787d69caf0ffc29f928709712eb60db8bcd21921e9c5d6494381c613344a185e70b16161c29981d124ce395aa02c53711a5500e2c585e491a7038c46984a0a527038c26685e511da1f6486488c90daa4a4a9d4c4cd24353c6626f93a8928713342f2921b11d9228e36584f70929199e363874a839f43245e687c30f8a16540e7453d874a22744518943179a3c64333853ca8030a647388292a7ff23b42f24a49949201ec5d3477b8c8e1dea9fed09b05524f4a6fdc4631bf5476e3ee91daa437232486480e303a607442a0921a9b3f15bc6cf53fb8f1a4bfc22153f78d0a4fda8aac3d922a94d7e2c1935f034d4f3e2b793cea7f3153c1a8487b90f60b32780c67b058a3c029fbc6830c511d360b083630e994fd63658494a61f4c3c19953f389c6179a532ca6514c6138c61d4a6589be1374532416985ea05a29f7cba10cfe01f48d3842b27de310a9f8c23122094fbe1ff93009b4708146d153ed811642a26cfc5b91b3d22b641388ac8a3716e428d53eb85822df29acc2d726b14f8e27b8744a62b118c98a5297919243242ca8591252d0fc61f88528a69b118c68d513d8bae118c27686f1211e1b1c360914e975f4da478f81292699226e2b78679113613744788baf227937760758ddca5274f8c2669292a7d3038c9f253e786ca47629f2d29327c7150425153e180fa3be29efc6cd092d4f6e38093d2a7b301f421553d388c613a495e53cf86ba46ea9e4c4cd0b76178447690c911924f028a7c629215e453a9e0c457276b038c94b523381b248ca9cec8472192233c476939ca603118c2769300a763355c1a752c58b7a4b145d54071846201c2443c76b110d4eb62078562955f2abc83d538b8cfe0d6c3cf529b8a9a4a6a8c8ccc3232147a68f4879ea6df04cc28f51cb82c20d748e553658aee0d9433d828322b14d8e83c852f0af643ca99fd33111e14cee2dc81350ed6371288bc649222d4ce699c8aa906b62ad299cc35d06ca2e0299ac05102b1226e26e85e690c3226c4304bc587422f1290fc529243e41e2552c35706c20d8c55246b582861ad298fc76b15d14c5e2c1814b00ad4bfe102820106a14bd6161867b0f0930a61d083a518514b3e174934aa59b1d948ba52b5826e4852959c21305254aae12080a4a51b19ec161871aa50b495c7754fc99fbe0ecc7e45263840a080c1c2524b872a3092916c1c71e7946c620084bd084d44c622590fd8c861a2286dc6490c8e3c6a843c04b02a5234e469884b039941a61b28ba09fe70fac2264d9988ae4a325cfc6790cfe2e7a6cac8e50f2d35f60b09087039935963b792569a9f0da41e1495b80c600aa422c0bf07b2236a3c0cb2f163e0f6459246b5837e353a22dc6690d19082622d83a50f7208241d78d65108a0d4c1b08363136e26ec55687810b0221444ad814902861ad45cb82e91fbe0d1c7e087e500ca1d04661802b0bee09e42cf838e9acb0edc422c45b041221141b583a51f99211622d884524220e4c0b08a98908b1e0422d8209108a05842bb8eab22ee35fc3b2882d237604a457d915922ea2ef2422cabd05d24d2c559478188b60e943dc83af0fce3f7a260d2ab0921116e260836108b61ad61c98afa8983116c898845b074208248d8845b1b2a1ad43c0874d02c21e3485d84c08d6b1e3422d8d9521760e4c57d82c31665116e22d836306c22f2c1048ff3155914c624492b488b73654104845b21fa08248d1836b1fa21f6c61a8d7d0b0214c40b7878d0ac6256c869885102922e5c33d8093086e3f3a260cadb0cf62ab222dc20908b60ba49258d9521b61e3486686d50f42082417481af075e4d2c38086e717ee0b6c2608ab316fa2fac0b08cf901c648b2260ca21149e29f433d8fc509821a3c89b8a788983130438d891d123e232447291290a7e359222dcabd186e1e340b08d95217630d453086b5185644dc6138d990cf2138442288cd20d2116c2758c2c8d6b365461b878d217630d493186b514c1498e1618b96a4a3167484a524b84123b5e58b82e91dad366647290ff23ba2e5a6cacd95192a366461983931b2a2cc28d8c36b1f994646928802a9daf4d2c5834d958412) (ReplayFast.packedGroup 6 0x2f92a61c3af0fc2530a9a3cb0715664d1c5a681610afe44dc1d78bf917ca1f7c2fe94c314b213bc5fb88d317d54d1e52c8b4d226e06bca6a8be5268e04a40aa91850b8a0ed441c8d0509764b0c5f554d59be22f64a31c36928c50d261b482e9070a0d241e1531d82c2234a79ac0bf01a63cd2441c5c10aea220ca4e485d88021b6c071931d25bd163e2c685450b1e4b7a1aac35510b9522e0d7948b2309534e1d7805ea4ff038c264840102c249fc8ad54d187ee48dc0d050fb82c243ea793c0bf1e4d4b562ba927b80f649ea037c06f25a93a36014801902a23a320d5c1ab071d533e77a8ee9046e3b7aa66c61b0f1e0bec1a5526b808a49aa8acc0a720e13c5e78b91588ccf1a1433354cba02e093c80954c9839a23b4a63c5370bc1531625781e090ff0f6443f43f780a60fda42ec13510b94d1e0698be5160e2acc5e88a5902624d1aa61d34122be171402f513f835e15ac89f54c185ae0f22a5fc4f125791b4e32086d2a97b186c34654bb81c6454e95c91529afb01e46be54b983ce24b26bec1b71af952de1c98b06a96b07ac9d054b397a20e5c58354b1891239e2040c17b010152be2be8f1aa25f00fc89746b786fa1ada7e8c0a7019d1fee7f787951fa10c2e28c803f02321d4418587fa925705842bb83630cf2138403d892b22b552b605c829ca9571d949be54a9a822456aa53d2a7126d057e1aa815ea4ab05348ba4951874a073a425d18724460e22423c84b12a2211c46780e30db6495296cc57f09de4c6495e43e18c7a0f8496c81f6a71f01549c754a59d7216cc93954a386da1e341a754a188021324251549fa766179aa4ec1330a39494e1d291be83bb43d43d8856124a60772a4cc0d903b94dbe2e0936ea693053ca4c5267a692499a090c0bf2586205c090549b8b8a15e42778d05077e17d2972c14f00ad222e09480568367170409981c8836323043fb85bd25ca49748c2863307c206c40d9888aa933051c95354978b8602fc84e549582d64932a49c073215152460f4858106de0534a2681a0a91f04a48c2548d84e2520a7dfcfbf0bc947460b581e523a1522e96188388213036408454898cfe3b5204fc09f2375521e3278385064e437a915c16b24553ace3278eb2a90b08141008346a90706f43d8838aa90306bc0718d7ca0bb115c82e849ea8ff18fc367547d8b920f94247547b81e21f642d785b30972157c0f052e5817e4b9449a547985262f6a453c8a70bc551de3b5835d209d518e174910528c60e12455c67b115551d61cb8bdaa8e703d40c14089899e0222a38c12922e902a605480d0a8df420c5cb546d8a260bea99bd0e9018d27f62ec89fc87f318dc1fc44359c7a42b2209d33714fd019e21a806708250ade1008203056d34a63c18d28a017510c5ed4ea78cf60d947534f879f0e0c6c80547d38f1a148c84587d2a8d717643c685630b561f4a0cfc4cf2571063e0cf818f0ac551a60cb80451c9d519e0f381dca8cb15cc26488b721fe470c3c9915a86930ef41a44e038b8e380aa31c29f0785518626b85e4a8bf1f849a0545d86d2383a992c7e12649516e169945983da353aa2bc17703c633641e181df015e5156152854d069d514e75c85b30a4151460f88208a5eb0d8497a51d1a3a24f2a929c0b30fb148ae0f2858123c602bc0ed49418562462a29ec56f2456332229ac89d0a7a25045e6853524a5429e0b6808b214d4bee97d87d8a89f155428a85a903c2123c24a804f254d1fe63fc886e8d8f1b1c314521fa1da487aa26c5c521da3a32a25c2150d9a0a5ca24c0cb288f0334015539982ee47d2976c4bf2732470447651f583ea076a537c3cf25d929261c98bda9403144428985a90b56280250fca1f149201fc03c8a6e943f287c56343fb8c860fea016c6970059437623a841f07bd40162c085fc9ee718dc01e8f731e5d360e39f84330d1d36066c18d810ac53dd634b826e888f111c8fa4f7390aa146486e4f2f863a23aa00dc01b0026024a796cf2d1eee3dcc11b8f749e5b3cbc0e38f2c9e5f071c79882371e5d3e56802831706320c0c7ca5005a88e0c1418d9004a88f3e141838f88a88b006c009808ea8870e4c5ec465f8e12197aa20c7570ebe0ce2171c75105c550fe0098273220150f69c98c6f089550ee0bb9273287316cc0f054378e0203c49b654358c861a328adc57522b550ce2c1913b0056022c225543181e207d4680542f83d24f2a42ec85d19f54b0e46490c9035e4f02456c1a52586068209ec13d115a0f8a09dc1190275509e0099426a85b004400e81591a1950ae47694298db6502a735ce6b14a9509e0589400a66715bc9994bab8b7a2eac3fb88ef0bc950965bd82210c8a113aa11c56f245d50869f28fbfa76604327d7cfbf1f5d1d4e2b786790bbe1d4c3cb40af835206940318045015d507e023941d8c8a0882a0dc5150a1e0562a0cc491092e0ac439a87d90fc5505e15283c2a82b34ec1a54d118afa052c6884eb386623acaa09c19b011d46368c69174a82314dc2a0842a82fb15d42a0817d085514ae2be852a80af15ec02b540fa6062f4c664540da34607aaa05c8c9179a4952966c12925994dfe1b483c6a49315f42e4937f21951b4e92486d2a81300dc0e380c0a80f0cb47035405813603127fdcffb2012090c7fb4faf9f563ebc12c8fb29f9f071c5804fbf9f7e093c1258fce9f7f)))) (q (q (ReplayFast.packedGroup 6 0x5bc47888b710c623942b289c713860db454d94a31b922f94112823317ee4b0486c84e30cf60b145ef868f196e01f488c86b3085a097c3b283d70ca520de41b85f905b62fd4583884b155e2f42425c36d220a0ba41c29187055a0aac25c85af109520de2fc82db17ea296483d88f9114a2f6c94e8bf9074a337a2fcca5905b62fd42fc8b4d1af62f9426c93e511da20dc5f592c3160d20de79c8bd905b62fd452c85f91af62f949f288ef0fee13642dd8bf11e6a2f7c2be850f02de47dc3bf8f3d160e461444381f11cf22f4418d830f106d221e6bd8be505b62fd452c8f3d27ca23bc3fb8bf1160e4614094888722e13cf62fc8b4d035e2c1a79cc2db17ea29642fc8b4d1af62f949f288ed1192432426c85bb17e23cd45ef857d0a1e06dc49793c117f22fac20489fc9af72fc479a8bdf26d22c1c0a68bd1264217e45a68bf11e6a2f7c58382db17ea16f49b48145029604a42e483e514b2271c4e18d7b0bca2eac47680b92192232479c84f709d22fdc5f5858701c64a5436a8f37a4da2fe26bdca5905b62fd44e389c30976138c266943317ee2fac0e0913c8bf32fc479a8bdf0afa05ac5838f3703c632b45ec8d7b17ca17e49b44d7b836a0b6c5fa8a5927ca23bc3fb9185072a04a46bd8bd09e6f2c1c5ed8f3728853ce691d94329e6f2f6c16d8bf514b22fc458385bd02d63cd45ef8f37029a4fac9b48be509b202fc92680d91f7d3cdea598bda9e6b296416d8bf51e323cd45be45f9829a17e279ac2db17ea296447888b711ca137c2b6857d00fa19fc216842b07ae14fc88c938b0eca2f44798c14d0a5939e61b6857d05d247bc0a691e70a51221e1b691e51e7a2f6a2fcc39517a117a61b692be85b729642f48bdb110e2f9458380d3017e17e489f8a59110e2f942fc8bf709b617a45ed82c7160e02fc06981e5169a41745f582db17f21f941d28f4c85b71e3438087d705b617cc7a145f99cf22f442f48b07110e034c5f28a59017e17e40f28bdb28862d345ed8b7d06c20daca068bf9074a3d2273ccb070bd251d22fccb070bd217e2443cb070bd22f6c4438b4d1e6239e45ef90911e6a2fe43ed8bf71e6e2df49188bd89e6f2f6ca068f3c9e6b2d3452c8bdb0f721f941d28f391ad2227466f4e79910e2d342f48bdb0b8e160473c85f51e6a1f6c9528f369e73036407190a117d53cde5fc8a5916fa4fac1b087849e6b10545ed8a5917ee19e427082c705b61a3c81d4e79910e2d3452c85e917b613e473c4f31910e2d3452c85e917b6171c2c080b3120617dc73ccbf709d60b1c5f580e321062df2443c5e917b60794a4c45e994b216044e389c303d202cc2f48bd1110e0dbc5fb86791cf22f942e3942f0bee1f7c2758bf917d61e0c36d8b07254648ac5a64e79960e07a405985e917a21054237949117e20f641b794d11e6a2962443cb0717a2221c2fccbdb0b02240c5f280b314b2135479b85f90e8202fc06993eb1e6117e62c085f8910f16044818be5016610541b787e129222fc4a688b0701a60f6452c80bf1e9d17a617e8a590bd24c943f08be527422fc43bb8b0701a61dac7aa45e98b0217e43ef8bf917ee1604583914917d617a42fb85c701a64d1a2f4cb0701662fdc33c8a5905fa10542f484eb17ca034c05f88871e722fc49648f1b22ea014c73c5149960e1e0c52c80b30cf2160436d92a3169a32b49904d7f8f1a4ec22fecab3169a05842fe918f17a117f62fe8bdb0693271c4e183488bfb29645598b4d075e45242fe81eb016517f61b181610bfa456c5fc8d7f105945265ed8bf5070e454a6bbd17716f917f649587a117ed0d261a49148830f0ebc5598d770236455c5fc8bf50f061bac02f81870bfa246c5e84d779566271c4e1834917a20d749218bf50fc245cc5fb8bf90f06061c1df83c11aee4b7452c418786ba05842e980b3076a2fc409a876b030d490e5598161231f22545834349875e0ba41b48349070a0d1c02f827b04f208c4119918ea2af2acc0b08b07112a45245e85153a3022fe27b1c4cf28cd17e65838a590bf2171c8ab8be49e6f29642fb85c717ca2c1c0698f369e7b0e5c5e84cdfa58e2df254dc5bb27ca23b426c846f160e02fc9618beb0f1a17746e48db316fa2fdc06c82c51f7d02ce0598bdf15362c1c89b80d319be296479e8be70fbe333499190051692167c2778beb01c63d8c3ea82a907913cf605f92431e79337e52c913701a6517c8a98b4d195a530c5f285c3017e130c66f8bf717b21e9c9a754c3a26e517ca615153a26e034ca2f858106da05bc0d48b7d00e6454ca61cbeb09de4d1a8a9d15317c604862618120a2a7038c36d82c5099e454a54dc0b31536530a9a3cbf714b24d1c5f254c3960e2f6c5a69499a1de510a82ec0e3058e234c2a0905ca8cf0e940e94847917e120a0e9c6db108e038c0e940b381662f7a54dc20917b502ce54d91370166034c3828bdb17ca2c1c52c80bf227d4d1e26d8f3695372a6c583513f85b61b9c7984a9b97ee02cc5ed934109f61f6c1da934715360d8c5fc8b4d17e20e9489f4a9b84122a6a9a3c393125a2f62059cbdf298602cc5fb4f3b99f22df2059cb07268e53546668bf90b8644dc2ea80d314b202fc26d8f371e7a338466f84ef0bd22fac36d8f3b269e1e8c3d38bd9037a02cca33534f8db6115c2e8924f129225343fe88cf035a52649a754d5a26e) (ReplayFast.packedGroup 6 0x3cc4d7899f17b225b245acde51af61f8450285cf19be033c45a897112e625ec4bc8955036a170c66681e708ae262c9d087a712fa142c1ec8bf4916b337c00c801f0122033c01280d11bca35ec3f08963116a079c4c78959134e221c4d582d71d1922d600c801f01220f4401480252742054c45a8995132e255c1ec807b1da122d64d48a7f116a27ca4d4c3d102663df479583d9017e25824b1c9a913de258c0f38ed89bcb35ec3f08a0519be033c7318e8d131227fc0b081b71dee3c9c6f289949e4f0f144fc835321f53bde4cc8a7f13e601ec0904e8d87a22cdc64d8e8d065e0f126f2cde512ad3b6e0718bf69d7b153485d4e7981c610844b04e758fc24f2a658c3691961398e16b8d7a9c4317148904cdf87a200641e9801f0afe13ec66f4dcd8a220f4c50d89891b83160c4fe49b38cf219ec4d94d7d81c63db2067c3d100320f5401280ce9af727ac1c9899e9aef172461c4d2d8a220f4c2be89fc99bf023c2254cb789ee1b2ca3e4bf9858a420a5fbc57706ca35f249dc4cf0ae619e4200893a819f171c27c848f019e12425fad2d1292d033e36580ce97e304540bb943897d715946e04be5931201ec4fc4bdf836e38825ecc0e31e4d14e60b0853897a71e9c50d4bd183de08225bcc1e9003200a4662946302b12d362e28c38960f15f47984ab38bb605dc6ad45a58b5616942b149bd937a0d944c54a9b81c6205c8d44a5982c24b52509c6c91b9927163238628938716f48ec8543128d27060a6936892774a3c8e148db81720a6246cc40107b2115c8d891cf093d23164628480910f06d42ba83d9017e04cc46d484b8f4e48fc5e9939e906f3d0411c8f3e87d3114422683e922751f4686990ed011d127620084c70db6127492746e781e24282117c07b0cf213848a88939127642e411794a88ca70d8c163867086ab4814509433980f60d520d8c2392055061e1b28f0a80af015c5ed833917a20da412f8ab30ca62fe403a8bf50f06061c5ec8915169a05dc0f381df078651540d84349854a0d3a0d8c05717b601d45fa825f1566194c5fc8783030e2f6448a8b4d03ce0ce45e8937f0fc22fdc1b483c3057e3adc0bb81df01b202cc58385f70976296403d810f103606c45be4339830e2f641ca8b06830f0ce403a8bf50ca62fe43c1825f1566015c5ed94b9169a05845e890c517e217142bc835d0692398c3b28f1b20f2014c8ea8577237620b48648b0726fa05440d78021039a3eb47da83c10be60efc52c80cf030e03fc07c8f408693097c559833917a204c4583433980ae2f6c12f834880af194c5fc825f1566015c6bb8b4c80af01d45fa94b717b224b452c8b07231603640de817704be2acc1b183af0ca617544e389c3277e03b40748beb072e2f441748389070a45b45be93eb0b5e1ed415082ab00f2420c882835117be1e3c8a78057141a0cac77e8edb1df21a143f240578ca62fe43c1825f1566271c4e181270056086402b833917e21d942e08133209d194e03a8bf5160e194c9368e1f17b21f7c52446538e022fac36a807517ea1e3485d8bf704be2acc2bb8b7d06ca19ec329854302c21e7c5a68939199a24845ed8a590dce133c38d465396fa1c045f586d500ea2fd43c690bb17ee097c5598a59099e33e42fece75115506c633d825f15660d9447291c9266233bc8858bf080eb2df44e189c704be2c1c5598075169a06c42fe8bd90b7a24bc5fc8527072a2f446e48bf702c223c487f88e50ae20d944188cef237611845ef876502522fc42bd90790a5a167c1f5928524e517f612f80750bf906c6583825f156601d45a681610a4e23b486485dd17b6494c46c8bf923022f6203ac25f0bba194c5ec81bd2732194c5ec892d04be2acc583852711e2239447785bd0ae227144e083af264e017c5e88a590a2e2254098835d02c641f4453876500f601d45ef8f1f17ca13640d84653960e16f412f8ab30a4e06d447890ff11ca23b42b885cd0ca62fe43c187a714b22df41b2883123b201e467c879b17be2fdc453853b0eca425c099859717d62fc422b8f1f17c9194e583839517a22df412f8ab306ca1e340bb8b070a4e23c443185dd0bf20da46e48a59069e2fdc03c82c5044a19ec13045f982ee3af48fa42db8fb61f4212fc5f905b62fd452c865317b641ec47790a304be2d3458391ab17a20dac0b5883716f2462c88287e7054a2df49f58361206120de805865384be2d340b582db17ea17e42dc8a59138e270c0f1939d06da3ae40ef8eb7160e2f7c2d885b301b202bc26f89190a9a23bc47888f9069e428c45b881f00d646ac77b8bd1029206845be8d2d00e60124493810f17ca0afca0c83ca84bf0b6c5fa85f90b72296483d88ed02de097c5f5858727521b543298bdb06da20dc5fc892f17b2212c3c482f70695212e16d8bf50bf216e452c883717f224bc5ec825f17d6161c83d88ed27521b543298bdb06da2c1c28b89c713862abc5e886b5220a0ba41188385261e09e48bc48378bf20b6c5fa8a5920f623b412f8beb2752161c36a865317b6133458381af2806115446490c927822f94071816f11e6248447888b70b72271c4e18e1f24e6528c3ee859f17ee08cc5be90d9234e19ec1628bdf0e3a3efc1f386b324e9194e1d083a51e6e2f6212fcb07106e2f6452482db17ea29642fc907b106e2f642dc892f17f21c049398b7d0f1a)) (q (ReplayFast.packedGroup 6 0x48c204929f190a03cc0338bc301c6133c1ad8f66817b2cc454180bd023600a205ec36d166201d46498679082a0f045e1868f06b63a7203ac1cb03e24c2c014c395186500962e080bd026e072200fc99f003e26a44f583971341007e197825f0052033c4cf89a900ea072c5028025003e03cc5078a1b12da06bc2b7853327921b5436d861d155e27fc6bb8a0a8c3b273416b82b904e226fa197c9a900520ca61b780190c4618548f782e918721dcc19a92cf2201097e4cf825f13521ec403a8a0512da16f43c6929284bf033c507402980ea26a44cf80cf065e2624014816104be283c44a89d484bf0f4448d91ef0a5204a478d876502c2097c50883291ca50cbe19789a926162862014c0190052054c311861c865f033c03a899f135200643118029065e054c30ec997082e328430e8a0b1356472c4e5461d92fe25f45578974865f1c14067832f20d615ec1e8801907a6007c047844e865f01d40e581ed003e00940798705140a0f4400c809120ae14141978ed31fce3d7473c8fe0865f1c1450284cb13e904ae09587f2865326c44bf40cf8c461854067877507a21dcc59b832902520cbc4d48b4d0af21d9403a81cb140a18841e980250c3a007c079931b131e1c0c49d896d01c625844ac898092c3133c7b78f670db626f249dc6210c3a1c0c03a801f039600940798a05003224ec27a8091131625844b2896f0ae619e411187831b29262e071898b13021b6c5f28ec0930326044c889f6931727ec4c589918ae6266249dc4bb133e01d4502896d291627fa067c3d1193626a403a81cb140a1884012861d003e033c4ca80f3143225b407191731276286c38181e91ec1033e1e88c9b133e26a4502807516f227e41e88c9b132226cc06789fe9367335450c8679098e26cc4be816124f629fa4d9c989026626644b6499187a2326c237899093630d944da499989922b424c9c773066912762c081ea80eb26a403a89af093a0f448c58999132615e459b8c9b13660ca41978385055644124ccc177125a176c3d8878d022a17c46ad4993940a24ec0678cdf132326244b6899f141627fc4fc8be5098610041ec8882927700640148153140a26244b6899f1432282c2678133127525de3f094c08b6f2cdc1978c9a80eb01d4507449d935e26a403a83fd141d088e466894b093901d64d785b700ea088c65689de8447266403a822313ae25dc4c985bd106226c2111d327044632844c84223925a06f44cc85dd07a20064014817723164c9c85589b302a21534297859f0b9242644f884ff04460efc8d093788447185400c822320de3e8c807831d137d271e78d83310a5126664cc89c7194215ec4d949c7a64e26a24ccc9a9133215ec99389b387a200640148151215614b24ccc9a9132326244c889990b7a4c9c4e481311b8926462b789ab26764c9c4c849ab826648a22dbc9af0b6e26a603a89de8b6f27ac4d4856f140a26ac6bb8c390b6e462c06c85e311f2207c4cf896d13fe26ec16091a8935717742c249a9933e282c48988ef214646ac4d0c9a113a9269e1b5910493434b3c4e3499785d20da4987498f8fbe263c1c282a3078926562bf83d100320f4c00f945f09f6112c0f4808e931f1f7c84941d3899e074a4bdd40b27fd027e2b88131013d25e616a8df692e723e440f810a92c704cc7d149538cfa470a299c5bd035e13340718533257253221a3c50b0aca4bb203ac99f00ea0d1c4a989631312282c099897292c728141a3895300ea26242de856f0996178447888e507a2258c2bd8973025214b43b28cef137525ce4dd897186ca270a4b1c9f9106226ea03aca05068e254c2de856f099617844768bcd12ae286c28883d31b82281403a834712a6132c2ee90570a0a26cc6bd8a05004a007c7f381e301e626bc6be896c92b341ac22449578f4e49824a9c075143122d6a5282b103bd0d1e5078075143222d450589571af622d44a985d506e60f4400c85110052009459b8c9b0b8a054419790f117f6070c0f3817703be505c1a34957940a35ec45a837307a2009400f8ccd0fbe26bc5058b37193643c44b680f301c63dac1ba8f6492a72d3450548b58032145c01488b502a601d46bd899f131204cc5028025003e25b4267893b199a1f7c4d780f301c63d5a49dca050c4218743818a1b0db63e9c7bf85f31f3d22d645a85c1133d22d66bd81e90a1628142e7899f036a22d450d8bd30db649844a4894b129a1ff445b88cf1242115c4ff913713f224ec4b648b58b022e4203ac8b500ea283a12fc94706ca26ea03ac96d133e35ec12f83951436275403a82d91961097e12f8989140a267c2de856f099a178447888b71af6254c4fc91a71375254e1ca87a7036a10544a985bd0ade13342f088ed00320f5401289d500ea0da465b80d113fe26ec05f91c106ca33d24a9c7830b7a15bc26685e111da2f343d387bf0dbe1b7447790a30fee06d44ab8a0b0a161d9c3b481b3293a4bb44a980bd14dd255e2b7936f1415097e45a8a0f1af628144b6825f12b237244ab4959899a15bc2de85e111da25643ee89af0f1a45324acc5bd135e24bc50d4957931e48044d0425f9af6006431180290c2a078c66c85a118721dcc4cf825f12aa05646508f81141604e44ea495586de383a45acd7b003200943f088b503d24c9406889ff1af650bc2d081e9140a35ec012801f19b2) (q (ReplayFast.packedGroup 6 0x15c1038cdf1a42139c67482970202020c02e8dcb0a12381431f873121d5139e655824d00662ed442a880919be3484426911b010e151470284e70aae196439393548cb3381425d8cab049a021c04c85ab0a1e383470a873b177649cc5e08bc90b7237e43de93328aaf1c149aa8e0d25561c2c6e58e150a9238222a2c24d00662ed442a880919be348442b88e3109a446c3188bb31c1a0ac447e8dca8a1337bc67482b11c1a1c348eb431580ae081c298872d052d021e18a80871955139e23784890e0637f2272c5f31c29021e6f78739010d0fd6393868e82c718fc398868a810f00cc1268bb510ae238c42a88d5101211fc426911b0bba32642d485090a1e166c2a38e010bea041c0438e0502c6105420f8dfd0c860fec1fa804f08de1254674872f21a2031432a8669001208b46e54163820e00cc1268bb5109e21d442a880919be020c690805d1b9619a415885571c1a382438482cc810f041c12680330c621c5c2118cdf0d021394041808709ce195c32d86590aee115c0b18545119a129218accab062a2d5239ccb5d1c291cb62878415084237f4243920e862b00cc38287391c1218dc5b28e0504aa2ed442b88e31c2a1cb43a08e0d1c02195c18a4b658b36151c39e873f0be92d5670a8b5d195600cc5aa8b65176b41cc105863b0c620bf470889cd1c092d9670085a90aa2213442a911b1012029469084b300b603f45238a4d098e020a052c2a9054a38340528dca96c3198c59c4b5d8be635c25aaccab0aa2151c12a823b1c0a372c3478669226114c6287853094bf146423e8be08e73166c2a387370e7128461dd8d70939b144c28789cc89ff066c6b8409997a6372c52f8def076e092c04c84ff109e21d450882c89673144c288863f25dd2b46149805e942335c46f782351a42284470a423581ee03ec07f8ce9195638040218065046928463348def076e08042d585130a22154c1658705142218fc314869f1c1a1f643878e010be61f8a508cdef076e0b2c704870b194113fe52f8def04960c34105820d09fe18dc704409994be37bc12583b7061a3814318820d109e21d404c90c71c11026627f80991ae113fe2878041007237f410f8ce881332f4c6e58ad11956019452f8def04960c347028631041a215423f82010a22143c28a84ff00922f6421d9117043e00ac700846f19d2026408280c489ff2b446558a5f1bde38141038dfd09fe0a4c37244ff97a6372c100895b008628446a48b39082a1074700848b09fe385259cca5f1bde092c1868631041a21544578bd31b9608042898511176a26647068e110cda4bc2568ce0514be37bc12582070a1e2df467982930842087c6fe4a698be61faa52fca5f15a235c252fcbd31b9637e41d885ad0b560e2c2aa82a503c234842a885a9054e12e470685531aae297c5348b3916ba2d9412986db1c0a385439e8b6094d330bc1d380e314d1297e6118b5501c6297a298c4150842108c6fe85311c0133ce019830d0496082c42a880917a6372c5da8cdf1c1a0ac46904cdf80b603ec0414bd98092143c5ec4ca18562383227fc5a90aa217cc27f90470a0d2f965f28e0498b3143c02783fb296210547008107010d2fee025941a97eb054c5f5c1911ae12f963ca8e1097b31e549578e1097a708941a985530aaa0d3a5ccca111ae12e469708caa96f338149708dfc95a30f0470a495b8086144428a80a712b529b62808a6d1c01284628785150322054a502c50f0a2a421a4ffcd5502fe32e2430cd4d02fe32ba371c66119e6218437149fba1e63acc78d49f788f239fa4fac4df09c631624f9c59d096112ae2eb8551095616d24f8c8e521fe47724f7cc3d07b2312a4ebc5f30a0d2736320877893933e1c187830d06223e224dfc4eb03e11f1e34d80a5220e09aa23dc47b042114d61d2853487f300e41fc42bb85761f1a4dec0a7284d263e269898e8e07010438149ab8aca26aa185c63906150f8602083e0936b05bca51456b8ad652724d9c579289926c631a90dc935316ec5f54605850e18124d0c56b26dd266631c912e8eaf1d5c8a54995808e501a4aec28b122d1abe148895c816b02d435742bb9732007a15bc2b7057526461ae917a931f15a48aa498b8b9e433a37ec6fd1c3d26062b9938a92ff0534913497d8382369a488c78f122125d6552933892df171489a49658f7e4574a50496189b250824acc16124f524eea4f891890d308cc1a747f38f664a823e9c69706fb22bc48786bc827b18bc23e89050e260df435f40c38c721464061800d02791c0e31e935b03ed1266028832b09311ade2c087ec8c431a6c434826887e317241f8424984921884844825904ae3bb2310c2491dd2404c12d901684931884124824104863c1a124c6211dea09248154621847e091c1228ef8836318840d88ffb047e091c7fe46218c42532c1258253202918867fb8ff504b23fe20d8c237047a06c230ec637278d10ce31a86b707c50cbe2c1808d0345097e0bb8fc6826f184c8fc4123a1ea158486640cf8e0251ea05ec70101e2499ca3d87c925f501d6380816b01e251ec0f0855d2445019e5988075192605bc1b6878d017a319c2c180670782033c20485a51fc5033e3c6816f19262a0c2ec8c85099e2f0c1ad82c50cf640ac8148e1d0865019e2c1836d0f1a05bc1a594a315060bf40e58e1f0fa651ac336801d0042) (ReplayFast.packedGroup 6 0x16b41c585130a2a0bec6f98df906ea03f402e8cab00363694026802f1bde5074702808704b614c45c740fd8a2a006c6d2850f266a33a4289851505f637cc6fc83751a92071c1828b0a810f143c2a88547089e11442448f7080bb006c6d2804d283e01740438df5003636947038be4810f006c6d2850f132a00cc5bd8e111a9237f4041c519182d01862878515266900be00d8da50b5a16ac2898515005e018418f838b05f50186017801b1b4a020c1458ce90b5a16ac6f9838d00c20cac6a481c7010a2c5a030c01b1b4a020c6f9805d0b5616b41c6828d1c120a2c67485a90b362dec6fe849708fa02145fe405d8036369418283071a923acc708402f803636942d685ab1bea00bc708831100ba2e2403083251be60e345cb808586ea37e2030c05d00363694041828b19d20e046a4405d80363694041828d1bea018465581ff048a09746e58e050cd219141538a00805f37d40308cab00363694041828b19d200bc2aa85471d6635240d3830f038e05fc5478a8b064e09146f98dcb02760a944138d21102203d402e408380c232ac00d8da50aaa151c041841b1a9238d410e8ce9065a071c6fa81a702fe2a32041ce110106006c6d280511c2212648808df50c8a0382041c01b1b4a35240418df521ae37f40428e05122e4504674831f1be6071c18540859a92006c6d290d71bfa14640308cab0aa2151c33a8421089e143c5ee408380c235242aa854706a6069c0308cab02fe006c6d281ff0b5616a428785510aa6435c6fe85191556091412e8dcb1c0a19141528669054e355c0438e0d09722b5c56986db1599018600d8da5010637d404280610106006c6d280fd1bf237d41d88d4903fe256c67481c705a62c7207ec06100c628346b84061810637d400d8da501fa3acc70880610b4603863ca8e0480c3006c6d280fd1d6638440418df5008e07fc2d685a90a22143c28a859b05160a3405b802b062201940308e0919d2006c6d285a90aa615542cd8dfd092e11f40708c0c81fb020c6fa801b1b4a011c0ff85ad0b52144428a85530aaa352407e828b19d202dc0e3802b00ca372c07f8e07064e0d3207fc50f1c222bec59782470a322de207ec0831bea026600d8da5010b16642d1864f17c9020e02b801b1b4a00cc6a48047280e38442d4850f0b360a2c1468ce9038e2cbc28c8dfd00c33dc4409843b092900ce023850f0a2a0cac0cb81568037006c0418d48803735c40428d21007a006c70280fd0066372c11e865d00c245145da4033806602646fa819b012a0eec00d85510a8e269402484490b5a15540f084e503e503f604c8df50066066c0428d21007a006c7028057040e37bc149824f00862ed4426911b093602964d28dca810b00cc02b80991bea081c0318d71033602148fd8292810b02646fa80570b56154c1dd82a905aa1f643f28e148037020c00d8d48810700cc0228b98803700cc04c8df50036380422284ff0129006e00d80330a1e4b846fe8057040e144c0418def0526021469080ff14fe14643b98e10810b00cc02180991bea13fc72740838976015c019850f25c237f4020863d062e084442b87ff10aa22bc23f82070b52166c041808519d20a6c24881c708ee1ccc51783df09c22c8a042c5a90b36010c14780a70b4d020e25d8dfd0b5215442cd8d210966020c674828f1c12123c23a83df0cbe1054706872914d9020e07c805d8136502200dc6411c2218fc70480330a1e4b846fe863d008202646fa805d088a025400d81971a923cbc28c8855115e24141f18ce908de4d4a02ec6411c2218fc70480330a1e4b846fe80991bea017469094691ae235240cd8f73082a025202ec0330a1e4b846fe863f0c82166c2d4848f1c12380423a8a791c2202646fa80f919d235c40cd8a05012a352420a8f72806716a42a8859b0a8e32ac04180851c02029469080fd006618fc3218e09091e37f42258475083e29aa019c083195600cc11d8dcb0cd2080402e8def00ae021c16982d0810f1ccc3948a00806702147008cab014a348407e805b0aa216a4259808700662ed45238a4b10aa131488440a5995601746f782a51b9608ec01980a4810b01746f78cab006602141528dcb04760292042c05d1bde02646fa8a111956348402d808300ba37bc39f8087006616b42aa82d11ae22ed442a8809010a1054283850503c226fa042c0330b5a1554042817b06290b46655823b1b9601746f780870b56154c6ab87eb1c29020e6558057040e381416884230a62020c70042d19c0a32ac0198255176a2154404805d1bde021c04c8df50b5a15541688d2100b602146b8817b07760c560f081f285a301746f78e05195600cc12a80a5976a213488d80a481071cb414d405d995600cc1268bb5109e21d418a8e01020e0174706870f0599017665583151c0200cc1268bb510ae238c42a880900ba3814318871708461a0466f865d1a420ac46e5405d99560c547008107006609345da88551012143c33182d11672080400b8dcb00ba020c20a841f07f637f2168ccab062a38040838033049a2ed4427887510aa202445782bf010e015c1038e09052e26c438a8dfd05a231641d7817b03ea35c218accab057e139c20a83151c0a0fd465582bf09ce0c547028415006609345da884d223638349558dcb0cd2058c32c870b1c11139e6558033049a2ed442a8809057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf40e38aeb013a099c49f886f05820a02005c2fd06f60274133886b1102443c16f82e100161824870423d8a26144497842358cc220a210ec2431b75058e01c824b0415038612c85ca81470edc2aa8547034e028c49f8c9e8147040412b8aa70c4205fc6b34081811e0f5c05c86450b52143c2cd82bf0102125c0518ccb08fa236c8808be100a2146464f40a381720afc14c80b90b360f5c2d484970a1e44045be805104ae354c52f8e58810307fc5b0801b011e18e401d83cf013a0bf432281fb0a261444287851501c2028c65a8d531cb6040402883250d360dfc8808e3910d60dec3a88881100e23fc17286550016284c34584150102054a051c08f003607fc5b080e1013a058c0518101043a0c946b383b70bfd087604781ff16c2006c07081630146040404e83b70c8a07fc28985110aa615546b986930c5219a41a640a38036027417e8ccf193e0dfc192886b196622043a880a31971058e0ff86450a26144412b823f193e32a40288669224a4402070c5190a8e155409481a7013a0bf428781c7197e2a5c4ff8cb51cb604041bf90f92811023e00d809d05fa07fc02385a3011e0a345b080e102c6050628c803b0036071c0a088b11332105452880928283027440a882b10e2449c0a0837f1a7207ce0bd8e4e82c700ec0e38163266e04fa0b1c47702ae389a070c08f01c211dc05283251aba055e3988ea081c307fc0478b610b460a34023863900760f5c00d809d01720bf42d4859b02ae0c940708491088a058c33481f3101e202c44090f706fe391c6f3837b0ed907ce0628095012606440318d7501ee34520abc03b013a359c6a6869b04d621ac43790e708fe0f7c062841501ff03dc04980631a2503860ff808f16c218e401d801b013a16b42d58325071a30ac1bd8e470d3609ac43590e707be105404a80c3832235e2047c5a3008e0f5c05c801b0b52166c14c8497011e030c34b847d0c7200ec04e87d30d7a0f7c483890f082a43dc23f8f75018e0e4c61f82d90d1d030e6b183250149023e2cd80b907ae16a424b850f0a8e04a428c808f038e2c8423b8e8b1d5a1cfc222809513ae22b2047c519013a2414454805da1ee268a017c0472825006e00d8da500ba00bc042c32506560292017c08f010a00bc6f780c31bea0edc0178def003636940ff8ba104b208fc12b8e051b9632ac4ad8d21046a299a061c08f005e37bc02e801b1b4a0c7c6f985ab0b5a0e346fc809987660dd4612408f9a92006c6d2805d01860c9c70883af013237d404780e11bfa1464042802f1bde07fc2d485130a22143c2a885550a8e2b5402b81a71a82078c10a895b16de29fc5de8d2101c60b146408c8d0dda12e2070c01b1b4a01741938e11010a0bf40178def0a1e3dc410f846f0912382470086330e2a1afc485888906ce096412b8b911c09023e7088df50a1e05fc655808f1bfa4b84070408f810a05fc655817b1c22006c6d2804d005e37bc2878519011e2ef4032823f1b9503f61ba83988187352404c805d0a26143c98740a58aa615541a54099875e017400d8da50b5a16ac287831f065a0dbc6f9838d1c2202646fc8375186204cc55e4099805e37bc042801b1b4a1abc704863300ba0bf4287830b073e37f44498f710ffe11bc35f8a33058a2bea042c05d005e37bc00d8da50b5a16ac2d4850f0b3633a4052809900660c7c1968d491be60e3470881c7010a37f47b881f3102502162878519010a2c4a04cc01b1b4a0294023802f1bde33a402e82fd03fe144c288850f0a2a154c2aa8df501320a6410a80fd25c22d846fe803b01fe08fc6e5866914261a2c1a582b7082a111419383251c9e38047088d4902f6041423b81c7018503fe052850f01fa4b846fe8ce900ba006c6d285ad0b56055c6a481c715ea146407f8e1082af006c6d280a5008e2e6207ec01b1b4a0294023850f0a2a2fd40178def1bea381412c8ce900ba006c6d285ad0b5635240e380fd01ff0c9c6f9838d02ad03f65f28df4814b33a4655802f1bde040405283af00ba006c6d280fd053208746fa823d06623844070802f1bde095c00d8da5042a03fa11eccab005e37bc6fa825719d215542a38d49034e071c11dc17f151503fe0178def003636940ff8ce301fe38346e5874f2555087600d8da500ba00bc6f78ce9014a03f410a829902020ebc0ff821d1c0a338c07f8e0d1b964aac120874e843b33a400d8da500ba0cac6a481c70b5616b418f838d1be600bc6f7825b02af021457540ff8a26144407f40fd805e37bc5be825706d237d2052c02f1bde017400d8da5014a084c5ed83b31bf10296287851501fa054c07e802f1bde33a46a481c702ae37d41db8a9302fe2bb4655823f0149055e6748d49038e166c02e802f1bde006c6d285a90a1e0c7c1968df31c220c2c6fe8f711026055c0f9d2e108763814700849521ae1c5c3658b3282af143c00d8da51a9233a40e3805d063e37cc1968e11061637f47b8846f0ea2046401b802f1bde0bf465581010192203c44081f281fb33a402e82fd003636940bd80fd1a9200dc0e38157063e0cb46f98e11023204ec3a88823022e07ce04282e482af33a407e8d49038e00bc6f7805d003636940ff85130a2237d41db8bdb053208545768259047e38146e580ff8cd2449207ecbeb0036369402e802f1bde0cac6fa83b71956095c5d0405d8b56) (ReplayFast.packedGroup 6 0x28ca114c5a90a1e166c7b888130872125210ec2030a261444352864b0c51026e047805d0002006c28786550cd2026c12b825b1caa3a6c18f832d1c8a3a7c0fe8751038e058c14390d71606146473e41639d3e3a5c38586950c661ae44ce88fa813719a4047805d0002006c04d8ccf198e096465a81c7063e0cb46598cd303fa1d4406282871996267489140c58a1e435c58185191979026e30780010036080c28885150189023e000801b04060bf42888515011e026c30786691abe096c64f80c5808e0194114910081370bf4000801b011e017410185130a22026c64f825b1abe191431480c184ea015a04dc203017216b42d585a90a2214542a985550b36011c032802b055609e4139943f0fb207846aa90d70c9600bc24b8bd516920e9c5f3408f8406144c288850f02823514127824d1abe327c155866925c2344c6ac809b01ee18f4108885508fe031401786a523790176000801b00ba023c6a280c1046e058a060c001003601740a0808f1a8a030468982fd0416213488d8ceb02c70ab46a340c180020abc00d408f8002006c157808e814708dc10e408f8002006c0e3808f02c6028c02e81410002006c17e809b01ee449c40790d501820ab46d083f91bc503061018b61018208f43368da1049e377a060c2fd05ba03020b1c08f00ba0504000801b05fa028c893880f21aa4f34060c2ad1b41028e1568d1c811f0174000801b04060afc05c808f00ba0504000801b0406028c11b82fd0416213488d8ceb1a6618c417e847b076634aa051c2bf01723464893880f221e023c6dd82430935023e5b08081853a015a02ec05d063e000400d85530aaa149202ec05d1aa6000400d81c701020abc69380f71449020610186ab010239542898511050e085472c86290e2619b46e982430dda2be2040c5130a22198c322862880bb0d4c000801b0aa61554005402f9ac611f46ac400b855a0d3a000c2fd005e0004005872b1ada32fc73b400b80ba002c102802f04ca0afc05c8081011e0c9c6b5822b16c21e546af408f80ba0d4c017809d04ca0afc05c82fd1a8a0cec1498163109a43dc13580a31ac5020602e82fd018202040b188531122023a135c69f2159023e0e3808e818302e402e8001001608140178265057e0bf428985110a1e0c9c02b821505321a7c5b086290cda32fc0e380c11d3e377c11f8af50a3239f42438f7081831e54739405d8016017406082fd05020bf418f80808183351418f8d5280bb002c017809d05fa00e402e826b05a2354c19192dd1ad618ec108884d10aa43dc23f82cf01810b4601c8205013a0bf4168832305ca2d8496e9409101e435447582110c763aa2172c3230072081c17e82dd10aa11fc372809d04ca0afc05c8ea31b1a50241df82c728f10b7662d82110c763a7a168c2fd050332fc726426b840e099415f91fc80bb01741038001005e099415f80b90b5a16ac149826b07162c141408bd6859f02741338281838e29241b48d5284d71c8c3958eac80bb00e404e82fd0c6e01741084141807200dc6a240498a1e15442a380488003002c102802f013a02e42d485130a22166c0a08d5d020a09ac34f8b611abe1c5c140846f0922192431486550cda351c12182cd101a21dc0008b3a8503002c102802f028209ac5b08d5d04ca02e428785510a8e0a0423b8d590093445c907804908a10a066ae820516c2357c38b82bf0a1e15442a3828105260c7c7b88d531ab2112412c841d17490a065f187211ad909ae6ae80b90b36027413282bf0b520a646b184950d2e11e438a8d6d17c61c946af862d0d76241c87b80a381463dd212ec47713ed050605c8265057e0504115c29900ad050617e8141197e39920a0c00b005e071c04e8037020a030423f8879101e435405c82fd197e05041158717160a1c8462d8dc7063e0c9c72f82458f2a3ad2115c20516c239a20a0c20516c21a7c13282bf0a2614441498215063e18a433681411caa377c1db823f0591050638b82cd048609646e940e1892a156a005c00b05fa354465f8e3a80bb0174426408f876e0e7a017c02f04ca0afc15a4081997e36c2017c00b005e0edc1d980811c760ecc73781c7006e0ecc1db809d04ca0afc17e850f06fe21ac43790d508fe50240638101058211bc9e68db1063e0c9c7b88cb51cba394402381408103002c04e82fd1aa2359c6a9837f063e0c8c4358d451ad64354115402f801600bc17e8cbf1c76071c17e8cbf006e0274132850f067a3934737837f10d621bc87b90d508fe21cc0b19409018e03846d8810108de39a41938cb91ee239cc0478e60805f020401780a386ee3552040c2650b5a16ac1c5402f813a359c1bf90f710e621ac86a800b1aa2099417e850f067a354c0b180e11a8a357c1938d6b014602049708d588017144c28782dd261e0dec2d680b90b56099416e838d048a0afc28985110a1e002c6a382011a8600bc336825d05020dbc02f826b05250a06289851117b651e4135c21525de0a6212ec37b0b5a16ac13282dd071a0914135402f86f616b42d5826505ba0e34122802f1a2603dc04e800b1a8e099c87b88731ace09ac12e402f86f616b42d5826505ba0e34122809d0016351c1338d4321ee21cc03582b11ace00bc135c3b31aa900be13282bf0172143c12e8101193e00bc0cd8ad084bb0b3c386870b1abe358c2a48d6c848b)) (q (ReplayFast.packedGroup 6 0x15d452d807b02c21ec4600826d1822132420080e317be4914a32858c84db1e3497e425d8f62300458881b501fe30143d1859f04ba1f7c848857f285e30342fa8a5b1572170c29c84ef1821097607f8c0516221ec43d685ab0b3e306c13687c90fba307448988f9103e296c271825d1572160c0b7836d069647dc5c48e9918220b1485480e30fe909760b08b8906ca270c230825c84db2c4460d878d1c3e4bf436a8c110a66296a132c36d17710976094824b982e08fe2bd8fec847716f448c423598124f4c60640ff8f6203fc973421d83ca4f2a105c6950dc107f631482331c6107e62bc8fec83e70ac470f416382de3a640c9834a828315f47f6413b83263fb2082c29300ad03fe3d88d3681c30b04519408f8a2a51b202ec311061e219a024cbef17d21b6c5f9403786d6069a017c02f0e161c54747402f9d4a1c3c745400181fe038404782fd006e00bc0a080490416213c43a805d0b5615442a985550a8e1f640008e6f1cd21c3416582cd075e04146c08e650e6a29a2000c13b046600bc070813b0002006c35282030a261444314864722f9055e1388b7c827703fc17e8037005e0504024820b109e21d402e813b1bce09b46ef413b81fe0bf401b802f02820124105884d2236017411a88290cba3a6a07fc05d0002006c01780e1011e1cbc31f86a50b56154ca3f80fd06761a3c3ec87e50fc60efc89b40fd8a26143c3b940e1806e00bc15f80b9053a2df2047c05d05fa00dc01781410092000400d820b109e21d442a847f109a446c6b68eb1038e449c69f808f05560b2c1648ded0e1a1c3c080843d1d463a5466b8d9d1cbe11140cd8094811f0ecc73b4049805e371c017805d1b8603846dd870d1a8a00dc15f80b9011e0a740e38af90e6a1b2c6db804915e211dc6da40e1857e00bc07e805d1b8636fc3858dbf1a8a02e42d4859b053a071c6e38b050e7603846db40fd805e01746a280370002006c2d581c716fa09c45758dc70e5e2be407e927315f903f66e185a90aa21b6c57984b901e22b7c1d38db0805f00dc000801b16fa0a1c01783811ac500be01b802f00ba03f418f832d0702359c6af8d511ad607f43a889b9224503f601b8b7d042a00bc289850f0ee60e046af8d6b0f2a354a062c05f0785026e04d8e968147358c75485191cfd026e75487951cb100be05c80a3045200dc02e80fd013600bc12e81c715f2031473f80ff0a1e15542a38ccb15ea1464754832d1cb2069c11d40c588fa1c2c741409b80ba00dc05180b90b3616a4114849715e2026c0e38d67193e358c38580c481fb03f405c80a3045200dc04d802f04ba071c09d80ff8a1e2bd423e83d91d161114577409b808e02e42cd80a30b5208a424b803700ba2bc40e38d671ac6356431a809b0076242c87383df082a03fc52240fd8172166c05185a90452125c01b80fd193e32f466581c708fa2bc207ec7050172028c11480c504ba03f409dce7b0e763a2207ec0b90452097423e8e8b0e763ab2062c0b90b36028c2d48229092e00dc02e8af1038e359c6b180c51ab218d404d40c582021ffc43d40a38002006c143808f96fa00de02e80010036143c2a88553011e03f412080370146087414386730b46335c64f81c70e5e10d40628cd28147000400d803701fa028c11b8241194a143c97086a5017216a42cd813b02ae124209dd47f0e5e371a01bc0fd048208dc15f80b90b52143c2cd80371a8a028c6528dbf25c2125c6da847d053a3f3a01bc0fd0486090411f805d0002006c10180b90a22145409d8d531cb6396465a8e55006e071c02385a30452394431a809b121e09cc23f802b224e018c693413b81fa090c12081f900ba000400d831f065a04ec6af8e9b1c8a3a7c0e386610ea2058a09dc59b017216a4114849703e6327c6658cd3038e04ea0f9c0b90b3616a411484970a1e011c2d181f31ac63aa473f81c70a322c8412e8ead1d16111434841f383f207cc6b38d591aa235ac3308695079e18d404d875111f507ce10185110a2a00dc0e3813b1d5e3a1431a809b121e09cc23f802b224e018c69e413b83f218cc4ce8b2508fa3a0c71f86610e161a543a8911c81fb03f404780b90b52143c2cd824b02763dc44098229092a377c21d825b195104ee047824b1bc603f46a3803700ba379c05c82fd0b52166c6ec84970c6a11f404d890b121e439c412847f027e37ac0e38327224e03245808dd11a3a0404109813b03e632a2125c0fd011e0174000801b0aa2154c10e86731bda1cbc30240fd811e351c01b805d1bce0bf42878da1049e09346ef8ca925c2376431e821110ae1ffc04d8de301fa11dc0ab8dda81fb0bf46d08d47006e18f41088855115e143c1ef813f082a1b4c6f5409b8e161a5423e86ba811f026c04782fd01fa19a40e3824b1b7609646d6833d1b5609946d8424b8496093c72a833d1c8a39a4132c37507660e6207ec5550002006c15585ad03c201742a985ab0fb202e404d808f057e45f413280fd06660ba40e38aff16122b841d38db10496393207ec0b9057e09941b58369038e03f2132c2030a26144413a89c5053903f6546855917b5026e000801b0136023c10182fd038e09941678327065a193ca1f8281196632d41db80fd19710b3e0e382030a2614441358629287e0a04669827501890a062888515008e3392135c21500ad0996080823d838e) (q (ReplayFast.packedGroup 6 0x4c2c15f8fdf05a60e7c3ef83bd05460a8414f8fcd02463f6c7ad8fb7048e3ec411c8b7c848f0b343028fd71fb2091c38386950dc629345e0894316850e7e1fa8fc105a63f7c1de8fcd0fba1ec41fc8fb1290e0b341cf43f996fa08e47db82a724e5090e11b82431f620b347eb43f58dfe1e2c86643e389c64c1483b43cb8f1a05dc45a834e873f3f347eb87951fb90e665e3867917510e0601093b882db05b49f642518702094412b8ffc870340ac126900886ff04e428f437d86de0cda1b3c5891db90c5647888e511de428c2b6851b08421e5a189c97324e1073640b881d219223cca6381cc861718d41be82f2860f05dc95443058aea22dc87f9277084d0bce31a82e580760f7a16ec3b5077e1baa168c28d21ad0b3e1798762859b191434442818ee241e212ec5af0b3e4eea125cc9b14ea0fac280423f8f5a1ebc775936683f3080410182b4837f00449344173827204c4560415d82de01bc1a840ff83320d4205ec7dd2685017609a8b1a805303fc05e8029163a017454c835d02ba05cc58f823f166207e40aa8777165e04d43b581be83f31e342cf889b03f108fe01480ff163a2bec0b98b1f0cfe017454c80bd0aee1f7c6668e1f15ce08fc3758a33097625643808b2a847f2bec58f8a9900fe05543bb8b2f026a1dac04a8ec682e700a407f8b1d02ba2bec05e805d15320d742cf817302aa1ddc59781350ed606fc59887df22424c8c5198b3307760b147c841bf95f606fc2dc885f1f02237c2a183bb0fde47c47c8825b030105ce01480ff163a057457d80bd00ba2a641ae87b1162e1eb42cf857b1fda04a411f8b3102e62c9478f87650eb213dc5198b3300f2382c677423f999a526c5738a331db62caa0b9c78d02e607e69868b3282e715dc33d933f272d057605e802900ba2a641ae85770f1a03fc58e87ad0f6216bc2cf81f90fba1f7c5998b3126762cbc44d8b1f0af605cc7f68b2502523a649cb834b11e205749944173a6d20f9478f8e990eea1904323817283f31e343d687b11c6202f4014805d15320d744cd899f0b5e167c70f866d17da08fc3bb864d0c82191c0b98e991fda07e42bd8b31163e226c37b8b3282e70d2c8c3854f02e63fb40a8845321da125c2278b25163e3d2c33f8afa847f00a43c6805d153202f42cf823f0696153c0b9937b02aa058c597423f8052266c4cf878d0f5a1ec47188e1f0cda2fb405e805d15320d742cf8e9902c62cbc2978651201a0c4c18e8f9a82c70d7409a876b1f3102ee86d81850e85017601480ff163a28cc2cf805d285e2cc42d98cd915ce387c36a870100cf161c595405d805203fc58e87b1017a1eb42cf87cb0f921f743ef8b33166215bc1b680670782058c519814127e61ddc59788f10ed60174472905b205e1c343cc40678f5a1ec40b7836d0a46422c74c801d002a069481e81a08053019c05d80ff017a0b343d8823f0fbe00a211fc7b10b3e50bc014420f8fbe50ba0c2c6430c823c6a05dc067017a1eb43d8859f059e1e340b7836d06963a640a0856f267a23bc8518395235630c2033c067030a02ec05e835d0f6204c44a381610495019e05e87b1059e00a403387df1c3d061605e80ff0f62492c05d8ccd01fe02f403381850f6200a20c2c1310f5a1ec42d9859f26ae428c1ca8c2506ba367c618852711e243fc06b818102ba1e3475c8e1f077e29841a5807b1d3208fc61340bb817a1ec412e4067817a1ec405d825d059e0a043e580bd00ce0db44da82a70795019e2d98cd9030a019c5b941858b6633643d881850daa1ec41688701041d0b46299824a859f02f407f82cd8f62492a140c0bd01fe1ec492580bb0f9602f43d8859f285e09761ca8abc81771f3c3e586d5017a03fc3d88131017609746128c33199a2d6c0b092fd217630b461a80d7105a067c530425d872a02f206bc35d270d02ee05e80bb0dee1c042b881310f6209741ca8c2d186a132c88f88f121fe035a12ec7b10b6605740b081e104970e545ad420f872a30b205dc0bb0f6206161ca8a608177036438086d50f5a16bc2cf801f030a12ec26f84cd09b2138c6438c61140631c405d86e8830b15c409887b1223e0e5447688f1185a232487f84a30a82035e1ae8184817b03fc3d885b30f46176460089cf162230140da825d16a633646668ab9183616f452d878d02ee078406c80bd0daa035c604820f1822133488f88ed11de23244c587f72146128c25083ff080e11742568c17004a26842b587670ed229ba107cb1101fe301412e8b530b66336455c8ccd1836296c0bb81e1017a035c60487cb0f1a16bc10784a91bd230740aa8c1709c6258a06bc7cb0daa03644e889d50b3e01ec11d84df11da23e4464881f00ae52849b9810b1822303405c86fd09521b348ff40bd8b6605dc0f08eb90f1a296c66c8ab9199a306c3d887ad1c3e1f741df83c10a4e3074718834b11de138c035908b1d321fdc00a805704963024048807b01ae02f4282424b94b61ec460081b50f5a167c1408c0d017e06cc1254281a6d2305c15581b30172500212ec25d181203fc6028b110b3e296c14082cd285e306c11d84df11da1e3497e914d18210b3652d8c090f921f7460e867900ae05bc1b689b505a60d2c5c4868f0462422c03e82c51df20b2600a809285032c4412e8c0901fe301455c82810fbe306c2de883117110a0612e8c091572) (ReplayFast.packedGroup 6 0x2f60228ee28083002c262800b0bba31cc1d78041017a2b5429388f121fe1e340fb8369290a29fc15d8177069e0d2c1e5823104660bb402f82d3025d0aee53f836903da0aec70781611e75089653f83690f1a015c70781ed02ee0d3c5de822525ed07de259800a817b177405e848b17e603161b48486817b16f405e852711e222dc47288ed179a0e541b985dd0f4e21640fb80c505a62fbc5be83c38f064f9a062c3c306d20ebc0628a7f086629fc27185710f06493c93093e70daa2ec423193d301e2395c7408a1f08562e9a219c36914121e0c3df86d517760fce2b8836500f2229c97981290eca14c21e1cc150f064f9c5c241f783ee0da415d412f8a4e23e440f8a0b191a2ef42718079058a04441f180b901b204bc0f089370c5216842d883f327bd0aee0f68e0f169502f62ee8ad315ae1e9c42c8a9f082e29fc271891311da23c45e688b7249e498436a8acd08c64f4c0788ac71cae19e450f842a808331cc38282d707861bdc3ee91db0fae1eb42ae878b2602007c0fc82bb047e139427b80bd0c86191450f80951dca3c9478a8f230d2a010421943c39922002c6398ad506e60b5c1ca851f0966139c1b486e7003e29fc29388f111ca23bc3fb88ed179a177420b82d7036a16f41e180570f06212c36587bf06ea1b5429287650a6204a49db81c901720a745de8a0d064a0d9403c8efe8a63521419d833704260bac95382b68a4b4bcc1b28bbc8a3f16f42ee945903ed13fe648885916dd139e3d38c90898b0e4c62544b3872a305a245c3951831002e0058b2e88c30854a25829d04e6511a005cc310b7a002c2ee848b098a11848c593bf01b229fc25984ff0bca23cc490918109ce147c9678b7d17de0124946451fa77e29fc27f918b01b216f42ee918108ee139e2738c40896731cc23093bf003e462c0de816f0bba31ec25986b506d60ba488287e7290a47b4733891105620aac15283070f1213943a38743071e052427b94350b3e16bc0d38043092d11865af8461259e2d2a284d48d17b513fe27184cd18fd139e6248c4d28561792272c6c10d8d132e0668dce894b164425244c58916002c2ee8c4b0966468c1b587e7177a0d8482883a5192112ce23b8c4a8917002c639848b094332b45b7448b86da52140b7848b05d21ad476293f106520d2c13c8789005605244cb448b894229fc1b685bd0bba244c479892109461f8c5dc848a89471ec43c6926d25261b543808bb118fe138c45544a1a6160b5c6488057122623c4472856f04e21b2c14c80b9258a305c24dc30f06364bca24cc4b9003d122e5f9891311e223942b78bcf0f0647a496d8bee890f0b4c3f183c488ff18a4366916888f30334959400b965e30c40058ad50bba16142ee91810a4e11e447890ff14fe2dbc929816119f22efa23cc52711e243fc5af816114fe33e45ce4477872e305a230c397169d117667c854327cd110627b86668843132ca05400b801630c2097c6c504ea0a62005cad518e604bc993892d02ee05542108c910f1a49b408d83bf0016520a210c92d14fe1ee421085dd08821f8c22e442186a615c42de8c1708422ef222ecc1702620d747cd44418ae216f460b813106ba229c7cd807b0782318c7c684f7020e3e5a097c12f0bba10f60f69462825f2b5421e8c16825704bc095443d8a4e2dbc09888f121fe4f3a21ac5dd0fc5109e078936b1b5d108e1b69456884304c403c88a6883f0b5c05e441d85a6414a20dc6f925b10fe61fc8407a1e6271a1fdc57500fe254a1fcd38d13f6381c9b143e18b0207940b581a2873f276c4cd839313cd0c269738c0482e70134a0e405d82e6017454942ef8ae2229a172c61329790b2e2a5854d0ce50ad613482b485470f4c1ea84b1003d0a7e17788e884f71d1c331874a83ef07dc5ff42698df2007c3764267835e058478b81b2848f173c889422d8c4a1e24116802a84870be41a8422d85f21d8a106c61b0f1e361a105c01d002205620bad2a702e907de5a78c19125e304a0abc6650d19048e00993a6807b013c1fd400980120fd4985803d1fae1a243228246807b0fd40918fc12616090c7db82591f9a49b419e8ee08013048c7e083f526160ebc3dc837303ee3f4c0ab8fd700123ef4138827b04163f643028fb1007a2134427911b10ea0834165870d1fb5082e38982cb10ee21cc88788bd041a3f6c32b820a841b0ab41578fb709363d6a004c62f075e002442688731152401c1658fb10e1a1c5c3898fdf1fb63f547ec87df0df61c0432586cf0a0a11bc245841505ca3cca0abc1f71fa60fd4985837302ae3ef4004884d200e0b347d841f787ea4c2c87e81231f824c2c1d783731fae055c7de800910e60b2c38687170e26091c7ed8fd51fb2194424393bc807b07dc7e9822d1fae18c4106907305fa00f47bd8309225a3f72116c1f71fa6190c34386d11fb2110430e8ece8013446c87b8267265e09a40048f5b0c0e1a6c1168fdb05623eda123cfb102463f041fa930b075e1ec41b982391f7a091c7eb824f0c622df484c8293052a0a7c1519007225a08347e98fdd05fa123470942a3909a213c87b887504d20b2c34987170d9e122c7ea429f96fa192432386cd1fa63f749048f7b0a322f1c33c83e0848f1a3c3448a550c8610543158fd91fa61a8c020886b21aa439c3aa83df1d9e11d47508fd4847309c402b412387ea)))) (q (q (ReplayFast.packedGroup 6 0x13ac3be461d872e3072307c0cb019a4894954429b8b8e0a6c24b849509ea204a304c60500ad181e3d18605837a4262300c0f1292917fe1cb8c1e8bdf0e4c61b45ed872e0f3460f45e98fb624322e5c6f5233516e62b388448b4f1b3448445a380e60c4a2c8c1770f1a163419083508b1b1e345a041758ac205c400f81748ac3033c078856103bd156e3f687d68ab31f5c3ea856128710fce26183f28aaf0a540b982988a9f0a5486182988a931c0400f8eea8a8b0e5c52d453f875e0e5c18441d98b42076229cc39314c114c61c98c328a4b0e4c61a4523872e2d4a28fd2cf183513fe1c98b5a89cf0e4c55e44c5872e2ae2259c4f927e9128e3a285f30e85128626780e31ece3d642f98f688917171c02485f688ef1fb470f445b924a1a3c27085f320a910ce078936b212907de2708223116e07da213c1cb03d608221fdc359041e11dc1e6d2cf00ad0d6601e8c4a841f30c401e84c483ef15dc03d9188809305dc3c685d909ea012475c94a503be16b42d984af022a17b42b1404982ee1e3427a85f30bde045470f85b3298a1692022c3fb00fe200c45d403d965e00f402484a103ed00f601e8c73009207dc022820f06da05bc9858a7f017e13649f28bab11e204a44728359182e0c6c1878c910ade4bca1acc2e9132e08963c4834a841f07dc024836d008a17746568b6f050600f4639804503ee29fc9f285c311e6248425140b38de60a52022c0450092322c0f487e11cea167c2d08a7f007a31cc05f81f721324e52022c20f044a0d643f1804903ee518c66285810bd201140ac836d003a383c300841501650d668b78048844b01240f48c8a841f07dc8b98c8a83ef01240fb820f06da078c51a420f98620d640fb8049007a31cc107842703d21f8453f82d7044a01241ca83cd169d109e10787b909fe322a107cc911b9207de10781f70091083e6188b6f007a31cc1078a7f10b20d640248c8b044b2eb441c948f1989083e02482251922083c2cf8e40844b0d6401e8c7314fe02fc6458c8d16de32442b7878d27922ef464082c51b6603644b040c586da148a024cb2f009208940f380c4844b0894062c0c512ee0122112c049018a1f8421386f925b2089416b84f30e8e1d2431f94d308b63782213c225084e167c2d0909929a5109e02480c50fc2457c01e8c7314fe02fc50f80951d76109c053937501e5109e02480c50fc2457c01e8c7314fe02fc16b8225084e09c48c18385067a0aca213c2d701a63ca47a380fb012a3aea062c0c5044a52e402443f3817e170c22b92c3108d031656a8a7f007a31cc1128049191a2dbc0b088d319020fcc0628c9087e71f7c9c443c789aa001a112c049044a079c618805728ba12ca112c22515a90d660d781b516b108961128531186108960248c910fbe017c1b483c680930124597415b86b2056a08ec0bf12c1012656a803d009204749938c7314fe462c06c85c3277e322c26c93e511da232460b8c8108ae127c2a0853f1321047656a8c8b16de058408e843d0091047660b93c51779017e0149212809330c402484b3165d012659780491916017c1b4803d18e616ec5058ad51922139c27f85270f0623b44788bcd11ca1efc16b86d500ae29fc1f98bbc80bf01243ee811c80932cbc56a8c8b044a0ebc29388ed179a00f4639804928b623c447285bb05a629fc02f8c8f0f4e10ca02fc03d18e6516c53f84d902ee149c47c881f11da2f342dd805f0f4e1e0c3df926127ce1b542138bb080bf29fc01e8c73177e2a0403c93ae80932fcc02f88590f4e1e0c3df8b4b009210760788d008507121c02b42258a4e23c443182251919035e3b2917c815f20f487f8698807b00f428f80af29722dba01ec51f007a44dc05780d70b0233142f4804528c6056400e809281af2cbc56a851f007a4c9489b80af0b8e22e406b85f7097613ac6318a7f0396323433c852481af3354631891b02c232346488c170cf21e0c098835d0506035a01ec51f083a1f8405784f9212207a42e383af00be1b2c16c803d08c316bc2d89098883b147c057917314fe079c0f48c8d19222b545b780c58f063a9c5de40af9862031420e851f0b8e11842c081e914fe240c2fb8b2d140e282464784eb18fe1e0c9458b6d02d60e5460a91e319b20dbc05744618a3e031423093251919118628f80c503ce118424587e109f20ebc02f86cb05b21d1c36a8b6f0f4e0e9c3e1894f10922ac456a448b95a637c45b644618a3e079c20e8ad716e20584245441d818a147c64687df1d7a243201ec74b091e00f424a40c5818a015a0ddc1bb060d0316062851f03d21072062c0c508de118429c8369005239046454539818a147c3ef83c68a3f11bc2308c8a818b0314a2e851e818b324406281e715aa14c66f88b6e818b147c38280c48a4b2dbc6318a591901147e53f851f072a2cba28fc46f08c2304c60c8ab71be22d3c0f39137180e1e0c11783531c1d122e9088c90878f0ebc5dc805f078d11860058b2e808316f48ca400b80821314005442b84621e349398d5727f60ab4a25412f8052364a020c05714fe31cc0058041025e372448988f312420db4a42816f0f1a0d3c29184b31416323417584e305a608c41198bbd058a22ac33d871d0daa1acc939846121b10aee01491da83ef078c0b5836d03be5214078801f28ad04be005804109fe078c259895500ad) (ReplayFast.packedGroup 6 0x27f49368523183a302460883ff0daa0b1c33c8800827704ec0ee836309cd077609d83af004e4e8405a87e5076a12ec2e28579068607741c9853f0a4a0e7c61582c7017e10946138d0525ca30b482e817509fd109603d8425103604421a1c13b075e009c9d080b50fca15e489b81dd09160e4c29284ff1256309a0eec4e70277015c967813a82bb0d8c290413b875e009c9d080b50fca17142ea850f02ba07741cb8523098a04ec60e8c0d1a0a4c74608415d875e009c9d080b50fca44dc8cb813b872e148c2628c1d1256302205ac02727420ed42e28579120613ec39a8741016a03fe20380570b8a15e414e8295015620d205ac53f004e15e49d083b500ae1cac27984fb0b8a175428780ff027605bc68880b5035504ee01393a10fb62a9421640ff804e24b205ac16f046201bc04983432535009e01380ff0a71009e07f802706c21932013c0ff02ba009c09d85c50a561d9405a83930cc242f2303c02b04e60a52111c78f0445057601381e509fe03fe013813b169a03fa09dc5452576015c05a815d074a0e5c09d80270c0e1d948ba819103260b548288f03204e041c4104607a17a09761608b8882bb057401340ff8b8a14ac3b78771029a15e42ea850f02de0dac1749263006e441407f90ed00ca330a05ac0b50bde0f3412e440d85aa1b2c25143f18eb60502013c6070c3a009c2738363081a13fa013c61d0c0e009c09d85c50af2175428784e706c60e4c4ef89db14c205dc3528c2d0cc2015c5cb842900f2309c902867710360fc461584c3275d0fc61f88f1f196e1dbc92d46778aee239487f92f3259a1a62330c2c1172d187630380b50bdd181e1e680268a430d845564027804e14fa234cabf07422a8a013c0b5154a009c216c4c50bfe148c206c577035e3aac1d2876528e24a02013c5c50af2009c3b2937d0d01097605a85fe804f2a9401380b502761a9426285770bfe4bcc4988933179a230412e839700ae0ecc3028a5b181a304416a82710f66170c22b84c31b1636f48db425d8f06181c3e0424b855e128a013c0270a7d088e2ae878908d1009e1d781eb027615e42e2802709f2097402b41ab85aa378207fc1ab0f1e03fa05ac13b0b8a15e42f48e21044602d40a6921f006d02d6111813b0fb60b6c2bc85e9075e52d405a87db296a0b6c00f839f0b21088e09d87db261214fa0c5c0290a4104ee2bc83af049607940c5813b0fca325c5428b75074a0e5c60e814d044600de0b7803684472cdc1eb86eb097615e4039843b136631a466e8573190e100490d934483170ebc09d87e50dd612ec12581e50b8a15e40b7842d058e088c30e852b029a0dac3b28b37034e0f5c039843b136633740c58f630726318461682e90819062e635818b1911187612581e502760ebc3f28223072e17fc97a8b88844705bc37584bb0b8a15e45bb85230a5605341b58765166e069c1eb843b13662d9c66e916304462daa216ca87147a4bd4527418b81c6458c0c5440d8cf215cc21690b9237224e43cb415d83ca148a09dc24b0b8a15e42ea850f0f1a27f40ae83af049604ec29f415d829a0dac59b929f12fe43b486980928277046c2f9816f0f1a4bfc93681e5281a2d342e285790baa1c0409d9317081a330c97582f71fda15240c881851fe504ee0b785c50af21754287815d00de0bdc09d834e84971874292861d09ce0ebc12587e50c3a0e4c2bb83630b8a30dc3c18a61058e08bc61391c7172e30b414bc67b0111092e30e85250c3a139c1c9861d0cee0ebc0f582971856136c3c685c50af2175412585f3172e198403c8006852f0a5c29f46778a7218761d786bf03d61af4360861d142a286433b46c1875e1f941e684c50b8a15e41b185770bfe1e0c117839700ae302413891c70c0a30443d186db070a52ac76e40b5837a1ec405a46bf875e07ac4b4896d0cee151235ec3af232e07aa2c8c6f726ee4d242ac40b58b8a143c2ea80b487e31dc453a41dd837a07721c7c1850d0d0a5e2bc829702ee143c2ea878d019e2acc97f863d0b6e0f9403783510b220c8c8ba4297829e0fc212ed3bf003e462c0de817705aa1b2c1388297254e0bd4488838f04ba42ba35dc2d51d21092e2bc85c50bea05dc3c680cf022a2acc97f8029047e1dc412540b58b6a02d41c540cf8f1a033a33bd18b01da03a40de81770b8a143c2ea82e9231a1dbc3b886768d4b03c437c84f326d905160a281688d43210c46593e88d370b547e84691850218a22ebc4f70d1651f2229c5d70f1e4eb214bc453271a0a5a345c46726d20f9427b81452865199e22b86668c8f1854311864689330f4c1ea8498847f08fc8b34681a696015a33bc911035742bc0d586288cdb4a4c7f44665944219945304667897a48e20a5c14b07e1057e929816102be307a2a4c549219919961d091be8cc3143c3e846078c0e015a32fc395183d17960a2814b254d12fe25f85e526a10fb61f6852c8cbb143c86d86a08bcb4a642f243eb87d614b2259c567097a23620e2c5c7096504260d681c50212078232dc36b2455196627c84728cab1be4310462d8b9e4ada19ac62d0669193e06c86d5057e37dc02b464d87262e5a323c26907aa19dc00f46438dba1b7c886463f82d618f61a5834f05d608c4a53463b8b4e11cc24a83e724b518de26d856700fa19f41ec93af238a10b2318d251238d18b68da83328c43)) (q (ReplayFast.packedGroup 6 0x364327c4cf2851119e23380cb038919362df887e8c9317dc2af89f28bff009c2138a888bfb12dc25a854b0b3a17da2f7c1610ae248ba05dc54d017517b662f8c6518ea12f464144a198aa1282055c0ab050a1c6229fca6700fa30f2298c0470a62111428280930a7e37ea2ebc59f1009017602e8ab48b8316849584539813a14e21fcc57907f1166623e8538833b06740c685628b0b038458e41858b9206122adc645222915661a885458f1209a2036c6210a963372034c0f300d201b20ecc1e503b1032608080c880d301a4079453f80c6024a298c4450e4e14c2292c52509b227d229ec64b051a166229cc03b266e0f7a064c03b08fa0bcc87480c88a63198c47b45258a4a135c538452594ee137453545238c924a0a27fca23151601ec57744e78dee1562269c0431c9d07660b581d88943315c62e84d318d911a6720836900510fde22b83f688b7116c25084e707462d1c51f807908d1139e5ab86bd147512861c38a9c88b7116c5e28c29074a01fc234445b870e2b141d38aba88830e9c1d28c24884330ac1d38b68881b009c2e18c3e87ef174c3fe884311964ed21f8c4f90e950f263c78868873f052c2eb43978afa0fc483c43938fc224321c3c355148601fc531435580f601e45cd430789de1024318943d1ea108263c482f723d907be0f383c8833f0d6c92c418b8f0649620afd1110a9d04761558294804f015c08e817b004e0ebc0c5891311da07bc183815f259e08242f7878d0ab61b5438083930a4a13fc616819f0cc90826104811c82bf062c0f78307023a009c1d787ed0a7e046c0af8522860f07bc0c585bd023a05ec01383af0bf2161429285ef0f064f9c32641ef8726009c08e817b075e07bc2fc91810316244c47890ff16b605845cb8cf90cc908261c9838716b507be16a8027075e1f9c08e817b03ea3f220c5c18b04120bf401381ee8413009c1d787ed0412046c29f418b804e062c96785308317062c104c393075e009c08e817b1866306c64a8b3f0b0a2dca08ec11d004e0ebc0f88209023a13fc02b92cf0a7e0d541838027075e0e5c8c085fe872f244c47683a512a235a495d864f19810d5608e852283df14c4013851e827735fc815411d827607bc1838355023a14e21aac11d0b7a14f45cb80570a7e009c3dc83af0fce16f43c1836123b20b0429282d506d640c208ec057259e151402b92cf0f06009c3dc83af0fce04741cb8b88823b525406c8601003e06f42de816b0bb60d848ec867705820e5c08e805713a230746048c0d05aa160c36584f7091611041aa4307804e14c41cb80270a3e015a12ec14305d6486210cc1bd255107be09d816b004e0ebc36880750f1a364c00f92ff0b661eb401481e111ce0c1c1b581490b1a08cc15282ab039e436410c80b300ad034e36593e2815b034c2e480ac839f1ebc2cf8d2d0afa0534348413b8276015a0bac6db084104ee27381750276009c1d781ef0f721f9c7ef83a5154105d601383af0b0904ee09d8027075e072c5e8413b89ce2b74a468aa0816b48dc1fb83e0804f009c29c8397016a009e0e7802705821932013c1cf0276009c363839313ba27648bf8174839f04ec01386c700ae0e5c96789cf13a6097496792bb02eb0e940d78945217a1e141dc816502ce1d9c3b4889d113e2f340e78d690fee48fc32b80db004a1e9490a4027804e13fc01386de82bb10344814027804e160409d87b9072e0ebc0f283fd1a023adc078821d0bee007c3f2872b0e8207e432d9138821307942c086ce804f0e5c0138b5307260f345ad402782ba05dc01383fb0b8215a409d878302ea0e4c02b84e70a7204cc3308b9700f21a6441788330fde1fdc851881d127a1474084879f07ae06cc8c2867b017230ac32c8c3482eb009c1fd813b0f720e5c02b92cf14b62ae40aa8133075e0dc45c48f9b05821f9416a8f8c827704ec0ba8538827704ec0bac175058217b432682c10f4244ca0bac1750d8e0e7c2f691b30f1a0e5c2fe83930a4a2e5c1b0867b0dc216040b7836b069e128461687011c3e49cc2d591f708b6309a250c4cf09420a946c746e18726072c1d781eb09ce099c49580bf184e44dc61545fd98022e249188c1c8bdb17bc1cfc1750bda49b438086d50f420e5c1e68c1d17123044197c4cf033e3e3a0bac6d10d8e1b8427f8175058e0e4c8d98c3482eb0ebc2fe807502d607948f180d907260e7c29f8c2d02ea052419786e28bfb0e4c273813306c646cc29280cf185a2e5c267867b00f217f48e486d510363bc4a1d45fd8bfa1a62371d46f184d1b868cb86df872e0f345a946dd89ca123a32cc6cb0cb11b462f685ee8d9f171c48187e504391b36094807307c11b1e01383fa83b3076410e46c5a0ca41842f98fd68d83366459b46bfa4d626ca35ec07b00fa2a9a33bc4df1275191e261948a85470a8c65d461d89864b0a2b5c3d30c8d14860f48e7485e711f417940fd8c8203f2280c3271c3513162e0856a894f00f458d414b8afa052a245c59b289d10b6267885c884b498c8c843438546234209ac13528ed07762648a58804f0774013853883bb009c09dc397016b0f3452d4027804e04ec8f2853f075e009c9d080b50fca04ec1da85c50af2143c0ee816f028a129c3c689fd1a224bfc280897d227507761d78027274202d43f2813b21de0ed425d85790a1e44dc70183972346) (q (ReplayFast.packedGroup 6 0x101220bc0d702ea00a48ed80d7183a035c1bf8a5b0a4e23c487f85bd08b105d622e841706fe04c4293817509a2015c47890ff02b623b45e680d7179618143d192630ad62cf43c1803d093e1efa268c52711e243fc09888e511da23242de8a872316036437f8b3d112a499401e85410eca487453c8a4f1e3e20c4539417586fe149c47890ff082e04c422e88ed09a2056c8c593bf01b22f1c5e58175176d13465438a850e1e462a20bc45d06fe035c52d8c1f13a2275429388f121fe23b42de918b277e036460884cd0c9e25ec60e86d500ae105c01e813309cd127e36a841688bb0dfc29388f121fe035c202849f08ba149c47890ff1802307c3d384d109cf1a645c444d18a4e30040da88f121fe23b42de8129026600f45c48cf9106214ec604909726d230448e08c0c88bb149c47890ff08ba127e09883950903056c5cb445d8a4e23c487f85bd183a116622e8b88883f2dfc5c3895717050f8e03c82c507c510165308403872a296a1bfc0d706fe00a4304840486ff2b74202918b01b2100c06b85bd144226144c4891311da23bc851837f277e2b3c266897b28521b5456d8057082f0b5c8c580ed02ee181413881ab0b3e1ecc1c2823305ea284ca53854f271e0a52202c4051579102e557803c880b0e54201c0d715710dfe2de85dd007a105c2c4837e8787009c6024253804e2e820a7c0271879035e0a781bd01ae17749cc414f81ae009c61282530a4e23c447288ed179a15c40a780d70b7a177401385f927321f9c2d983c305aa15ac4f38c530f4e1e0c5d087bf10620d9436a8c3d25e61e7c3b2867524ae1d0c2058a128787035c2ee85f90b7a009c6288c5307862e821a5c5bd255a0f6426889a90806101409684810ece1da422c425381ae07e60138ac2829f035c0138bda81af035c02b814f03f216f46e492cf186e06d4293909f0a1907e6967834a829f035c02b856b05b22ab4510825315ba053c3ee86f703f2085436484e7007a0a7420f874701b202e434284bb159201f41894253a64e094a1a5c5bd02ee149c47688ef11e223243fb90ff069614340d68593036a078406c80f1185a133424f8b970a8233e2286c56b06d252140bb83c9044a284c16c8d4f0a1a085414e80b9039206cc094803d0ee20cea286c56b142618a413482750c790d2e16c852711e223944768bcd11de0da42b885bd149e29843c1883106ca06d43d38a730f361e7c3df90970eca19d436a8a7d028e034c01e824714f1094e06b80570ad60b642de8abd130a260c4c38aad036a1e9c2b7878314424e7c42588ed11de23c40bb83691a9e2f343fb88e507921efc36a834b044a284c31e82750c52085414e80b9039204a41ba86230eca1e5c2868253224609647ff463d852a0a6415c82130172075438c81c902524882112c2ed04490d2e3cd879f0eca19d433f8623159204a406991851595053e56e898513121e1a0a3d4850c46051c0a7834a8c47521419d833704260bac1a5c719056d047626c93ae81af0da431180d715b62f1c5428079142a2864013878d02ee10bc17681f309320f2402b8527042623c41b2863d21fe06041e586d081af0da402b80d70c460b4c02088f3124223bc85184e3004e1e340bb94850b1a0d2c17582ed019e0f24118801f294e084c31e83cb06b204744d08765009618fe15682ab2875047655682c50cf622ac38e86d50d660474a1d43cb8ee21c220f9c58d07960f040f98bf081af188c51080570a4e23c4472878d02ee0da4a42858d019e0d2c118801f05d6529c527821312e233bc09480d68c7b18a486c92730d561a7c14a46378eca474a313c7a70f7d188e2ee870c8bdb15f4370413586ba04d22b3c5672339162628b931287ab0f54311452386d616220fcc2d703f1128625085ec87f317141fc448d891a148a2b5c6270ad515d61b5863e893334d431e40458aea0112245c51109150ade24c82b68c47052c34545918ad6164225fc2c50c6d109e2dd84be86fb0ebc213422d8c4608b2185c47d0615060e0a6837c82fb149c47890ff116e239447790a311da15c42e684dd0cf245440be81828e3303c400f92a68097084c19d804b05251c563da92e28e1f03640ba86fe8e1b1f8c02b82d310b51c260a7833a8deb0ef47e244198b061bd20c1c50b026613144708419030514d61d285348e0f4284592458b95ce04cc550458982de050c17594148a6b227429a90c9179a162c2c48ba28e07314c0138b348dff03c453e44fd953237c4573423f8aca13f2037c50f0afa053411f806e8dfb053437e43ed83c60f2a05dc2d7017508fe2bd83ec83f31bdc0fc80bb8fba1bdc8ed8f05047e167c05d43eb8af60faa37ec5c91a491bee38080f124cd173e61e8a670b9e2b0a37ac36b02de052404681a68ddb1bac01e46e991ba164c46246e58dca13fc03e8a948c9b159c32646578cae462a372c17b00f213fa371c7a7162d017628b802702660172370c191243d1b7e3b58b108da304cc1ac46cf9656009c62146c798a2009c59946bd96c61a460138ae68cef0fec59745cf988607745b1458f99ba152c32a43678a861e720eec4010992173c2bb816101c649fc0ee92450f26163a09ac5770f0604d43b583668ccb298c0138a2c8cc3160495f41039c4e32bc0818cec84ab3b347e282551f551106629844116c517fe1d785fe8cb31d948ba90748caf) (ReplayFast.packedGroup 6 0x6760bd83d30a2228644dd8dcd033a0b1433d93e113f10d2e0d0836f00ae10d45dc41438252050c96294ad0693284c10a821304d218a415b8275056a0a64118916486530b1433d8f45208202e41944335805602e452042118342035c5ad821101ae01dc01e85650b7a178c47787f700ae0b640da89af21460dbc07588f1116e23944768bcd02de32c45bb87830f4e1efc36a82250792284c1a481290286072419a94ac869326bc5a2816f07920894509930f05d60cd4860829506761d140d882ab0eca12ec15b911908322d9a19ac9af142608541098629056e09d415a82990462029c4d6421181ae06845ba807709c600f42b285bd0bc623bc3fb8b5b00ae06d401289af21460dbc07588f312421774013816f090e1ee406289b50f1a0bac16983c904622d1412e82c50cf622ac81a86d5075a1f6444c90d921aa18ac10a82111ff90ca60888a7b04a106860d08077007a159483d81a5157208fe2ee80d703da517402b41a591e243fc47787f711da43240d7813302c248d4a3981b2834301dc01e856501ae16f42f188f121fe06845a286991541068606b858a80ef01dc01e841310fa01dc52d416596ea177c5b34077807a01dc0b285bd20f623bc851856506de03ac35a817d9d8a05bc1128997065205249f8931082cb177406b843c82b305248cf81a081d708140ff833480ef01dc53040e58576032a03bc0771b92069411640cb90b2197a03bca6108062a140b2817d045a0dbc0ac803d20f6031402b896d05da0bac0b789b50f1a0dbc5278bb905a608c4119825d00ee1064015827301960a6408285a70c9636a2065c05712d6259c83d88ef2146177406580a714f236cc26b823f01ca29f203bc233046219ec4b6896b12ce177453984dd00ee29e421585a70f96132c5c982b7005603ac282425d8d1e1a2452a8419042a181a11dc2cd218108b606b8a3c82fb00f41168a2120f623c447790a30fee23b486481b50a1616f42e689ab237e48d40d984c506f200ec31c859708e2501440790e702fa0f7a116c03d01ae162c5508971168905f633c89ab02fa1e448e4416594c2059411d8859072a29720b2c165034b21645434165834a035c1b785dd090e28da073cddd056d01de33d88f1116e23bc460898f255a159c03b81c70695039683d88ef214623b446490c9036a159428585bd25da1eac3d4929706f2039407392d71d7e059489486d9045a48541ee851c847f0f6c3b4851a8477035c1ca8a388433035c0ddc39516a5069606b8a21147a2a1c1d391be81af035c0d28019004e142206bc1bb0032009c4f680d6837706943dc926301ad05ae24d860c81af00640138c530692006406b816b0bb6009c0dd857d034a06f4a4a860101b2007c2f28c430f06244c26688ed11de23e446488c1103e086411d8c3d26d230fc05f921d292e042c1ff83d700e612b422787570a5908ee2878667278608fc61f4219922623e440f801901ae18040138c43099a007ca4a80d902d616f435a8219029630fc11d8ba0847f11542e492490f6616d211dc0bf235a042c8e6825b266506ee1a4801901ae009c0d28601003e06ec625891311de428c8d58071180906ee06b8601003216f4013823f0bc623c445b8c3d1886469c5d040ad938202b20d2c1a50032009c61240ad8b0613dc2e483e51e3e0f542488759196e02b20d2c019004e279c0dd81a4845b04b495a41bb804e006406b81bb13d601c620c825d02d615d438c94a70aba022c03841bb803208b400c80d70b7a009c0dd820503fe257c4f0856d047623bc851836b1b460cd40a689e2837706ec06b814d0afa0dac1bf8765160e432c90b437f8032244c47888b711ca009c5338c3d09be44645d041bb83760d2400c8027047e16f42f188f1116e0dcc1078027003230fc61e8927174106ee00c8027047e0dfc0dd85bd0bc623c445b8019004e30f453384df27dd0dfe00c8027047e009c2de8019037615ac06b825d06d6178c4768bcd02d60f2411284e517b60b5426584990e321dfc15b86d50c4e314a1a4c0190603009c53341a586e600640d241bb803208b400c802718a20d2420a856f036a006406b8027037604a40a683fb14ce2e8402084e3058a19ec49a8cd111e6248418088aa8377035c1a48019004e0dac6d1816d083209744f581bb00550d261bf802700320d24347801901ae177401387ed14ce30f45d0807d1fde0644790437f8b7a15bc013801914ca178447c881f0bba0d2434787ed1f4a071c363802714ce094c29f88f486934a445cf8c3a86031c7434a830a845b0dcc0d2c395061105d62ed8d5b0e32529c0f085ad012d01467598b7b00a24e920b8d22d1f050566102861703fe18944c9401981ae0db41f6801901ae078c75b816b06923444205401981ae0db4a4280190ad6108a00cc0d703c605ac0ef8eb702e20db4a4280191a221c6200cc0d702ea0db40f18171290a00f483d88ed179a06940ac8019084506960f1816b03be32b41b6817104be01aca668eb90b660c040d281a10b06399c17d90e30c2608b43438047054a3ebc078841f171505d606b816b03c60db40ef8171290a1c640f1816b03be353c0a481748693078c0b581df02e20db4a42871882eb0db469d834881af05d42ee81f501ae24b4013924a81af035c1e1817581ae05d4014860901ae0dfc29388f121fe105c09883950902))))) (q (q (q (ReplayFast.packedGroup 6 0x4de416983531b720cf415980d901ca03ac5a28aa116a620c40988b671b8a15eca5540eb8daa16f42f78aad0f06244ca1191d911da150456d88c9179a1be43df84a5159d03965bb8add183e15c4065c161246a04c478940bb95f60db4138838505a600241a98b3515ce2a643c1816123d62c7c1b48db9067a0cfc1a08b110daa0acc59e80d9007a37a45d78b2b084e2c92004c7b10c0a046c1b4800880b30954127824d1da900263d8909904e20e143c690cd0e02007c36a80bb0eee0efc0e083f505a64c2c01e92630f720dcc1a983af0fe60cf4159800901e60eac008805911325004068910f0b4e155c0658bc3044e001498f8fb88197032c90192891925032e00280e50cf6032a072cb2915ca161c51840cb807a001483d88f111ca1b7c3cc40bb8f62181493187b106d20db4985811b24da0ef423082710e0242649bc8385003e070419e82f70566110c0798011037e500470b937127760342054c0a9077e0eec821409f85a6027a054c6f51fdd014e93193dd04e24de41c282f702be09c42be94af20f20f445bd805305260a5400780a90cb902ce81790012081027e138934b25a60c8c190831f20f214bc14a82930af61232046c08d0196086404f408d81ae032c4d780bb011a0014059823e8197032c05d80e5013d032e065800500de02ec04f808d10b2286c05940cb8176027c07280bb01ae17740a440bb813e02ec10c80050bba0da4065823e8177027c2de892f0176197c1ca80eb14b502ee05d836d000a1774065c06f050502ee11f809f011a02ec096891311da16f449781b502c222548df8c1d183e135c01492730daa1c046088379131502ee1ca8c0c813f02ec04f8c010ade035c5ad81af011a30ac15d8c37122623c4472816b14c102ee06b8b5b013e300448988f111ca02346158c350ade06bc530860d063646bc5cb409f813e001405d808d13be02ce0598056813f244c47c881f01760dbc002814d0afa023461585dd00de00dc3f18073013d02ee06b8b5b122623c487f8dd7157902ce0b7836f044a0f2416b814d1b4602cc509877104d218a413a829505320ae4109939081670dbc0b783c9029a368c11282d903060cec175834880df0dbc4da816f044a05346d1857d0bb2143c0cc81cf24e600dc3c690d31a5a01dc380877107d601bc049409f97720f1452982bf02390236065808d013e00a405980bb0b7a1e3494987d90e0230b204fc0cb0166023400285dd1802277c4ed8c3712261e0c47888e500ae027c3f186cb1ade2af41cf8c2713022e5a04fc0cb0166244c0468c0100ae0b4c47890ff013e099455e40cb811a059415d80ca82cb032c04680bb072a03ae0148c1d09c60104479892124e63c045c440cb8166023406540b381ae2d6c10c808d800a02ec2e4823f0afa14ac0a685290eca4da41eb808d184e244c26f88f1250e19fc5cb408d82ca001411f814d0b920dbc6d193690a561d9405d80eb0b7a216448988f111ca22dc05984df22320dbc0a68da3011a2f2a0b2c005047e05342e4857d0a520f5c9b4852b0eca035c05d8b671226137c47892870cfe2d120a4c1ed06d228d2075c0bb000a172411f857d0a560534294876526d20f5c0758c3502ce309a075c0bb000a08fc2e4852b0eca05349b4857d0a520f5c1b78da3011a16f406b816510b203ac64b8149123105965ba8b67029205920b3c9130293138c33c928711e102ee5308005029208b442c8a8712d2100c046c16f06da35dc37e808c816727e405d80b2829329841ca823f14b504b61ca8ab8811b089403bc3c91889009614e8299042a0b9a00ec01d0591003e3f9816f06da0f242d34005807a2abc0b38149000a06844e889d506da05bc1e487770fe6003c05c805714264d62007c149000a059c0d080d716a616f401e856500ee4c2c60f816f06da178c47787f7035e00944e888f1116e4b14094812d02d2003c60886f902fa0654606808d1812249c5c4408d8df213c4854808d0685065637c90a109da1df406c85a3253d05f626c84df0469003e3c189cf13a61334071800f0626524c60441678292001403b803d0aca035c2de85e311e624845a98c1d02ce06842ee836d0505059e27187b124da1e3436a8701252622ac5c1400f89be23b446490c927d2500c07192df08be0c4c0b38315001e1da43b386428293068400292630d6a0dbc0be4143858a4c1a075c85918d502ce4978c6a800b01dc06b85bd000a30045a98859183e00a43c6866d24e500160d082110292001416b89df0b7a00f42b285e311de428c1b780eb11e223940b78dc90792089461b878300ae284c0a189df172e05bc11283c9261e0bac1a490c1067602cc0d88765055a0aac3cb82b70cfe1064613400584220d2c3dc8004829308440d0885900ae052416985bd007a159403b85e311de428c1b780eb11e222dc472816f1b920f241128a1b1426050c50d8bcb02de0f241128a13261e0bac1a490c1067602cc0d88765055a0aac3a282b70976106488c8c6a8293084442c800580ae0b4c00285bd007a159403b85e311de428c0d0836f01d623e440f88f1116e23940b78e0f079208941a580c5136a1e341758231033a04a40a48195064a4b146ad8334833b08c4175878d000a177411d819d188a085419d80b30de61d9413982ad0056106426585250a0e0ca45e3839917250ca6194911918d1) (ReplayFast.packedGroup 6 0xf40338f0306ee3bbc13a82850c52533c3b882ad028d01be09980af0365019e04a944509a64d4c0a481e08073007c007801900be078c2ed800902860b4c5418ad9192601e41b282c50cf6012c70e902b012a05dc3c68446801f00245dc800f0fc602ec01c8a83192a2dcc6198783175a484494589231166321406c86f9233642846338c7700fa19fc26a9410807300245dc800f0fc6521402f81ed02de0f2416980bb003e4b3c138934b05ee0bd464a806726f21e0c541823100de067c507803d142615f401c839680df09c49bc934b05ea0bdc9678009290a05bc1e48bb905a62d444e5806f142626f49ac82950a9e37dca248b7b0df21cac60594af181e130c9018c9c801f017c0f689b50462050c0628009290a05bc1e482d30176007c007811d044a0bac5418a0f1866324c12e8c45058a19ec10a903504a20ddc77c901d032209cc9ae8f44801f26d411881430f1a0314004948505a6468c3d8827100a649b417b82f50a9242643bb92030e0218546618217052a0a4c671800f043e010c9d180b320b2140c9af8259094241b205dc05f03da05bc00f8009011a00142be8145290a0b4c1e492cf04e24d2c029937905ee30e4028c397142600e60288294803f002401c801f01531f845dc401f8072017c0f381e9003e2a6451981651669012e77a83c11e1500e602f800905a6521402580a903da05dc1e480390ad604ec1128a13004a02e45198a991662059c06c80f11656133498193b30175059e1b2857102ee0024112856b0792521416981e120fe16c41a4816711e2239487f92f30c6e1a620b3cf1927ca41ec58f8b25196e00f209dc05f015207b401c81370012012c5dc8a3315322cc4588857106ca4cec01e813b01e22cac266930311e2239487f92f306361a6209dc56b02ee52140f0907f0b4216c412f8231126e04ec47890ff13e21a644458b1e82773c649f28b1f25962c9209bd18b01da03a42b5800902ee0f24a42820926960bd403740a98096017c0f18039026e28cc3c18ae716622c5c49789230b76036407180a8826f002401c816f0792012ca4282d3259e09c49a582f726f2267c5988b1114261e0c1ad854f052a1fc45bd94af007901be13882d3142600ac9ac804d0529019e13881ab05661c9437c89bd27a20922025c01f166900e60048487003f0024065814300be002401c81ed02ee07cc2c6842f00ce28cc00f802924e60ac483f82fb026e00a454c8b3306ca0b1433d813a803f163431f80cf003e10bc0bb94850f1a0bb424c8077042611e402583cb1c560a52033c94124d900e602f81e3146626d4119823100120b4c0b780c5290a050c1d7806705fa01bc17682eb007a267c5988b3300ee097483d82c50cf6138c315821511f209447fe881f08f600e40884067805249cc36a870115ce019c5984165966604d4573414385b232c415d412da1da393a065c7df177102f6270814281531c1c595405f9c1e00261b4805f015200245cb8395171102a657d805f85a6017c054800901960da4202835306d20db405e81ef02ca04b432f8df1037504b61a9836906da02f40f7812d02cb2af46008b5b00f215dc09881af239652048dd803d185a20bc2bc8cdd0fee461461540bd86da0da41a987e1077e02f41ca8ab9183e30742bb8df10f060b1433d822f16a6022460481770866304205ecabd1802276c4ef8c37186a01e40988783058a3a9c7bb8ecd017a2d6a065c4690151005e011801703fe080c74380d10d960a5202fc2d306d202a4004805f0fc207bc1b691b302ce2c5a02fc0090152032c0f7836d00be05940b3c4fd166905965488a2916322c5457181358f063a9a065c0a906a60efc3ef836d166a28cc5998a990f060b1433d85771d4e0224573841d165502a61698009015204d406541498b6232da09ac3690239032e59880a980120d4c046836906da032c58b8b3514662c4454c878300f224543f88ae7007a02a409a85bb164a1b9c59584cd260623c487f89f103024e6c58f413580f215bc177939f11e2239424d40a98fc62ccc16284e30cf640fc77e8ea10151032e1b4808d0576017c51983bf01960db45998a990cf6138c03c80a91f863a84766411d98660e5460d409fa0720dd481240698b6216842488291091d016612a80591d92096c7d9400986d20db404f8271070a0b4c00494b91b720d0419e82b3137a01a401e80eb95f62d1455691cb1711027e1b4836d01d609c41c282d300120d4ca5c8db906820bdc19e86d5056626f4034803d026a027c08e41358fc2047608e80e50f0604d452d8c1d1d4e2d4a072c0e51669047654c8add03162ae2085d1bb210a48d204fc2d304e20acc4de926304d2027c364801126b2155c1f880d080d31754287857905ba12a403440eba2e60022072cc1f23962dda065c2c5166502ee03c810a813f09c46f082b30df203ca004c009013e32b405d80cb04e20b4c30287a31b72325436a8ad915062f0c28f813102b61e0c9c240cb966202ee04f800901760da406b8783146632b454c8afb0c0a1e8c169827108c22c448c593bf1b724cec06c8b2b0daa00f41f1842712ca2ccc5928cb7163d02ee06b8b34813f09c416980bb16620e141a9836d0196027c18f803d052602e45b9826715b1032e1c28353067a0acc06c8ad916e6306c2bb80ca8177002405d800506da027c2de8271070a)) (q (ReplayFast.packedGroup 6 0x8e42208c25248248443d39193129103f601386911532009c8bb8b3481f313cc37c8025022e1f8498a8d0701f203f2092c38704e903f661e8ba1187e03bc53340f989e61be401293151a0e009c57d8a33163e2c94077c07d078d030601386bd166a2bec2c2927d163d02c60c9917506460e5a047c76f24a9017e9748d60807702c410180f902c6090a012c2390182001401282a101e20aac07780b10df2080c02f827d007607ac27981ed03320014047817901fa0bb41b884930c920d3a07ec28f0c920d42047c4f3081e1bc4339859d0e5e4cb201dc4f303da066400280f101b20b6c2ea858102de0d441a7828b06d600ec047817923ee158c17c82e503861d2425585eb041a24040cb8f2d25d22c7202fc005016213cc16d85d504061d1c3a28081046e16040b782530bd6017c07e81250aba18846378037034e0d047ca8308824b05bc1a8834f05160dac04791f7031e0b94255812505f503f632080fd051a06648fb405f82de45640c9805f0ef908de00281eb010247ec2798745000a02c416d83b519fa41c49c9916b0da60a5411b845b143e3f4c7bd85191fb908de7658ecd046e3b2214acba10527009c57d4265800a07aa129c4f30b02240c2fb8c6f20e21674698420d84a62bac57e93d715bd009606084f305421be40588239042a1d1c3f0874504ca0aac07782030332009410980f902c60bac1a84025a83a2deca0f801522d60b943468025041a05bc1b842658c96099208bc4b7096a152c98c400da1ee045c16f82e1001a182c1374291814e01ac015428f8a9a4fe2146c64102ad0a2e3b087b6851306440fa41e98bb607a2143cc7314fe13642618c7c827f00a408a40c79dbe3b0c18e8f088077114c28a820c801700ec002813f0a3222c440a80c7004e002c623428585621562141c027153109fe2b8860284ef049c015427583f22a4a139c39d004e0e6a138cb31004e313a133c63522550996322874484c3009c06b8c4e84bf0cc4280921884bb0cc453d921881970cac18f921880af032c02b40a98152015a0ddc1bb00ad096e451805680d301a402b40098012015a00bc01700ad06860d0805684ab132c02b419d833a015a128c6bb00ad093e233805681a7034c02b424d92f2015a0aec15d00ad08fe14d8056830f061c02b41838306015a0e2c1c500ad08ee2ab8056846b11e402b417982f2015a116c2b700ad089e14680568427084c02b42238516015a10cc28f00ad085e1448056819b033402b4215850e015a108c27f00ad082613b8056840f09cc02b41fd8d86015a0f9c2d500ad07be365805683db1b2402b41e982ee48120f1c0050d8d07061b0867081cf38bc0b440cb8196039a054c0cb015106ee065863a804b032c01241ab819637720d0c0cb28910676065847e80ef032c03b4071819601c20ccc0cb0445065606586dc8317032c2f241878196169a0c1c0cb0c1d05f6065865a82f3032c509416b819648920b4c0cb0849059e06593f682cb032c2214163819605e20afc0cb215d052606590b0828f032c314402b819600aa0a1c7ed212504ee71191431a9904de00280b38166279a09ace8700ad047614a80568217167c9b040f98196080c34e40eb800a3014072c0271621032e065800513d5032e013899e818b50dc2b085f30df502ee1bb8fba817310c421f85628167009c4cd40af8a6e0d9a054c20326550236119834c8113451c0448aed07222baa044c02717020e545c640678c32114c2364005800a015a02fc55d069d014e3d68d6480a33e4c186830f05fe3e12025c6350b3100f677f83031dbd00e603c8186804b52140fe401f86ca41f467c4019826215dc1ae810a801f3ad474485191ad90026409848f05221302002c05f001e00140f481e7168a2ab41698019179637c45cb92cf04e24d2c07582f705ea007a002c00f15f626ec4db805f00122f0c046800501ae07b40b781450afa009416c92cf04e24d2c1e4937905ee0142012cafb1786023400282d3259e014a00fc15f270200f2007c02500ce01e400f805f001e079c004803916b60d942bb801916ee1e0c1698bb90fc22dd4162867b045e012c6c79027205602245b3837709b610dc5b5901b0842188415790b680730094033801f00be003c004803905a62ee42f887e10152058403c81e90baa37c41b28bf719f2325c41982c50cf63a9c432804b1b1e387413182610efe434c8fd80f9040e20da054cc37026a30d2033c01f004a017c00781e703d200241698bb9003217cc3f08aa1157a2b7456d8783074e4a2c49182c50cf640cc56780d9206a136c347909b1595007e033800f015245cc012805f03ce07a400f800905a62ee4138934b259e17c42f582f702be4df401e815501ca02bc0b18b52815f285c09a865880cf003c054802500be07a40048adb058a19ec1698bb908c209c496785f315720d6c6c7902b099e019c56740a9801202a2033c68f0aae338c95e402580be003c0f38a3d00be003c0f48025007228840b08a6124222a1a01cc019001d0096007805f03ce28f4169801f001e00940b0917300be07a400483c50be217ac3f08a85150e1e0c9b2803d04e24d2c967937d05ee057a012c05f03d2288200cc0090195003e00f800f0032017c0f1800900720b4c1e287e3002e15ac5418ad900f20d940bb8137079204746198225036a284c01280b900de) (q (ReplayFast.packedGroup 6 0x7942c085f70b42482a04fc02716220ebc1ab8783009e00f401380ad165e34246948b1f126243245e68cc9162e0ff435e83a5247e28cc2ca809f03a2375459540ad875e0d5c02787b9004e28cc0568b2b09e61be41da81e50d7a0e940638d6901b2466c06040c7804e0542056c027009e28cc01e8f79013f130c01383af07fa1af41d28089a4360542027c03d004e00242ea804f05062c443c18b3f1a061a4433b850f0b8a15e41c88b17037a1a9438a918b01d220d423685b50f661a049be8dbd27060942040c5790b8a002439a84fb0e8203fa027c02715f602040e0804e8103009c0708afa809f009c76b403d804e002459240398df2045a004c089010200e400484f91466299c1c9803d009e28f485291cb14c2246c52d408980120224543403b804e28ca01cc03b007202060138009146500ee00485c70a42288201cca670013002437384f900720224004804f021244dc04a8080807300e40048089009e042427c803b0dce0206367814f0992001c040807b050500ee0448009009e042404a8039811200240278109007207bc0f98255212200ec04f872520fe08b204fc0890012013c084803903de07cc12a824f002e05ac01d84f9013e17040f0409f83de07cc25180890012013c084803904aa093c00b816b0afe00ec27c85d5240e16b40dc80fd02ea0f9c2a24099a0d209d2040c35504e900ee0f980890012013c084803903de07542e384f90baa005c01d85f521221d1c13d874b0a8e1aa415782e5033900ee00484f90112013c08481ef018e00ec03686e7000e0024027808109921b3a040c009009e053a01dc5f1013200240ea8089009e042401c84f903de031c00b8081019a171c2ea80ed0e32122c2da8465090a112c226855d02ce0b3c12f811d055600ea04cc00903aa005c040818303de13e42d7947d021600240ea8089009e042401c80c7002e02b430885ab05fa075c0e587050baa044c08f861f0d261ab43538e3d023a034c06590b3056a0d1404f815702ba3c0c04c8efe82af055c0b1c3b702e60d9413a4157832e3bea04fc163030a065c04f901f208a055c8124197832e40648118377076230920cbc2e3110a43943ff8897032e4f5481b419787620dd41d4418584ae05ce1db8ba082c705740838821013241220aed3ab20364084816815792521a8a08fc1ef09f2042c00481d50112013c0848039018e005c05686110b56075c2ea87b705161d748598285094502b60f784f9015a1ecc08587b502ce0f9c13484a2815b093c1c58389053e082405640c7a4be393a040c1f3010102b617880ac8103031c0f784f908e60f940448009009e042401c8081042607fc0e284650bae08ac157871901a6097492b8166818f0224004804f021200e4040826b038a16a40f784f908e6075c2ea88130af2055c0f9824b045502060f78080815b13e42bf816707d101b609280270dc9013e0f39324801302b49a680c7004a013c0f7811d0b8e118c0e280cd09f2002428781ef211e19442c085d50caa1be42af815702b9013e23185c709f2428437c806d0e6e423c24a804f0d35031e2c787e10df207ac67e40ad8b8e02b406386ce815b05cc35e811f01c605cc04485d5029e1c0c89b878327ae07ac0b18b1d13ce30940568c4b1742067c60286b50832269c762823104f200aa0b1c02702c5053e0a78b1e82e7171c063c521018d047e08f8173018e1af20b9c5c70a421af208fc08901c6047c0138b3502c70e946b48151913a4b1c57d411f8992038c27c811f0b8e14840448c5327ae30945d0908300fa19fc15f800703de093c11c83cd04764f447b6411f83ba105406385ff0b9d031e3f082d7078a0da401c40899d7a17a2034c37d0d2101764e48b370eed00f63f086ec807301a40f7808100d200141b88039007a0f940aa877713922c443bb8155004e0fec6b0805c807b0014044803d018e13fc50e807f0cc902260348095007213e4002837112ea009c09281630af20ed41f781eb01122e82063c6e5007b01a404a803909f200141b88975007a15e41da83ef03d62bec044ccb50baa0334127813702d6055c7838edf03e6339a01ec1550eee031c5884039800a0dc403484f9007a025404486eb02aa1ddc0b189c9004e289c547803915d1022601e80cd023e07cc0f784f9000a0dc4034811d0e8a0ab40d882390111047e0f784f90b8e123c2d480690baa1cf408e817302a2055408f8579030a055a0b9c00506e22cdc0b1823925d100f60f784f90b8e123c2d4800506e225d403485d50afe424407e873d0d0a04740b98b371e3e06fc86f91fb04720c2404492e914ce09d403c803c82e700141b881550eee272411c830880d3171c27c85d516f607bc0348473091e042c0558173218616a464d81970afe03f20cbc00506e2058c1c592e882c725d43bb80951ac20494784408183e6020207ec44d089247ec2ae90d280bb0dc44ba8f9913920174586401da16a007415140f98bea12742fd402589e61be40128d070bfa03e40cb80251a0e1be498a80f905b613cc2fe84b50b3a045c3f0816301fa48dc01386bd166a2c9458f8781074a28cc26a905e81fb17b407e829282c713cc37c8025022e1f8458e86f909e600942fe80f91a0e058c0cbc1e50129058e37c84f3004a045c3f086bd05b61be4012931509e612d422a81170fc210342e981af18a6) (ReplayFast.packedGroup 6 0x151c01880050d5e09ac73f863300be420448390f7005a34bc4ad80610895017e3828a5700be020e1628ba080c314542a8854712b6027c2278cbd1bb2004c03040318c7200d4001801b009a00440ff80050d5e09ac01880a30a321a5c041895b1a2600b443887ff04ce1ae423a87131aba11146af40838a2a15442a3844f0896327c009805f01f6344c04f8d4700c309048998ba080bf293c53382c31509000e00180d4806300d4008800303fe16a4289850f000a1abc055826b0062256c53f8061247a017c22284fb04d216ac00285530e861f643f3405f8b5616a4289850f0aa2166c2a3844902ce1ac439285f5050e3a52018c0050a1e15442a3844f0896004c018805e80c3018416082c5189101865ce82c7177500d601a804b8a1e19da01ac011082a012c01a84150022018409d82fd044e028c108801b0d2e027418589a310da224413983771cc1012e030813b044e012c0514061857e01840008d0a80c304ec000803480973a1468582f30c6a11f400087d30276084400d403599b6146467f4031804e312a008c5130a1e413401a80471ce200c40088035008e07fc28a822b0096022c103802a809700440188061009600142a88547006a507c224808303ea13ec28780f706e225d472e408380c200d4a0f8083006200440258ce11b223614070813c806b00142a38551089e1914289850f0ef2018401a8d4b06e2143c05480e501c2300a01ac005006902a60548d6b061e3972054c3110636354a01ac5470aa2112c2278003006a1cc4735405f95ee129a025c50f1a9a33b409d8e330636071c58740358a8e154422789cd089601840088031082a143c11580350096017c6b58cd31d0a342c75481c70191012e2898645139a02a4341804b0be6078c52b811e8097156c3f681e31d6238dc3858eac80271c9c3418a008023143c28a93350062000c0ff85ad0b56144c28a85510aa615542a380b7089e112c39f8645000a0844113822100360044009804b0226045c0f884ef01e60e2c17d8147054e0d420a3ca010cd20af208fc50f1ac23ad208bc5ad0aaa0f8428180f103c1044e00285ad0b5607ac30492070a26145417d85530aaa0a941a8404b882a33846c88d851a8602740e3804a816f00c420a80470a7a00141088221003618ac05b8e4f021233846c88d851a8602740e38598821316b42aa80ff83c207aa05bc0470b5a08442d4803103fe1454045802b016e0a942d585130aa615540b48d8680632fec1118005009a15442a38031284903f67428ea90c6a03f2018d41f0006035400d81ff12b6430c01a8fcb2186020c02682210c5603f407f870501d60c6c6b180311a2503fe28780f6806b143c6a6813b0069020e2878d5f1d3e39f418d808281fb3aa438980311a7903de6b08a5720e900d6719831b182d00c634b802d10e21ffc35c400b848a3a8a001c03500c216a42cd8003092e143c28980350ef600c410a801b01ee13d4237850f19c236146cb8d43013a002a01ac0310b52166c0018497044e085400280f709ea13dc11a800f0a1e14542aa854702a60cac0d485310fda38dc72f8ea304b205ca018c5a90b36000c24b8227000a03dc27a84f703ea00c414481930fda38dc72f818519ad00c607b800509ea07c42d4859b0006125c11384f70b5600c413080cd0c1234dc58e4031800a003e3f68e370002343a001c00501ee13d427b846f082a07fc28785150aaa01340d08031011603f400190a9280e1fb4007867680070014055801b04461abc28785150aa2154c2aa854727460c940c980350006389465e81851ca1000e31a8002806b38b472c81851995000e34b8267120e242c87b90e707be000c01a826f06f632ca07ecd0d214e0caca1640318156006c357800501ee13d427b846f082a143c28a81f5210e03f46c88d851a86328c31a803107be22bc487826681fb07d46c2846f03fe143c28a80470a62054c6c68d430c5e00fc1ef88a921ee03f435780ab12b6364400d802d1a2903f66c2846f0b52166c24b8ce1042a006c0e3853881ef16a42cd848f0d5e124207ac33b139203aa076c3251d3103866c28d430a32365a066c0e5161902ee05d8fc0819716eca3040678b52019a04fc2010521023e931815f07121c5417b8146811308143ad814680d3130c1fb405380a6073a022c4c7008900f601e802300d200e627980f1007100f60448027011e027c54c803b009e009c1d7800906c6053c5928b1700f600f4338409f804e2cba047c027165e009c54c803b009e009c1d78009029e2c9419c83cd162102260138b2a809f008c8af84fb0076009c0048b25009e2cac261808920c60e8c1d9903f162e4de4150918a81130ebc35e83a520c5013e011841a807b12cc07b864c804700242ea804f0b02027c01e850f0b8a023c92a8081029a0a043b283b5166e0794011808902de00dc9028ee704d205e40f984a28183009c8814089829a17142c085ed006d008e013802303fe080c6d1898d106a04141a982bf217900f602780c1075e00f41fe86bc807b009c519803d074a032c59584c30111032e060809f004a3b12060c3af004e2cbc2b4803d0ba22c5c3718cc91292252c4a688c1116e233c51980cb01821af40db8d23048e4f5c22a92331655032e0138b2f0b7e0ebc00484bb09e613ec595814f0f02115c91c91b101ea4272060c04f015b)))) (q (q (ReplayFast.packedGroup 6 0x4cc01840818b8a4e840408c78813b001414a408d800a098458e408b811a022a04dc00500950266002814e811b0c6418b8fa88117404418d8f8a810f0e9429a83b8810b009c00487db00462c9a041c00503965142036d2f50525019600287ec80c307cc08e40138076001400940518dee0142025c30925d2012a02fc02718a1016e6278a6709be30f202ac2af03bd01460f987468097492c58e40418f4e309201fc7cd1a3d00de09c83fa806700cc36786c7163a313c06b86bd0a661b6c38186d508ed00ce6278b1d0b7a00cc61e891911e2239401b870108ed00de61e86c7163a313c06b81f10b7a1c0c3f4878322a21d4c1a9868f0ff500ce62786c709c62c7406b86bd035e07c40198ac30b0600dc3f480411fd623bc47c84e902de1fdc40f8c3f1742461405f802f0252345c08840378812313c36384e3163a035c35e81af0b7a1c049ed8c3f017e00dc25c80d9039a020c086403780662b0c20480358b523702019cc4f0d8e138c58e80d70d7a06bc4f289e9223e23b447790c90fee48d406c80db01be426c61f9185026204ac44780330e021fb4933403381ae1af4381885904e500666028b1d003200dc62587771ac204e401986cf072a309453380351f420554091820b07fa1af40798c9c806b133c26186c7001230fa00cc0350052301458e86cf007e312c0258ac30032492a025cb1d2356428c25d804b0d7a299c35086d524e5012e1fe924a8033301401a80190d9d00fe01b8c05163a0e5461280350d9e00fc5618019963a046c2f9892d0d7a00640718a66807f15e42e2850f163a0ff435e8a6701c6004461f800909ea1b1c61e8679023627f493685f3095e19ac1c78f5e806f00a42e28c05163a0ed401a86cf072a309401b81e514ce1af40088c3f02961a043c6816f028a02c40734037963a30141ca8c25076a00a430481ea806700d428b8033163900d60148fe28067009c602870318961e0c0cf8ba08023130c0084031817e170c2dc8cfb07b21ba2017c2c3058a299a016d1a50b69006e00286bc80270c0451540118b8602fc323861d025222fc360400f8b0200da006c06d024a2884332802700fe13fa005c1ab0545000e028833301d50006000850f0006194428987728003000c02a85ad0b56002c002800d08725074195831f007e00c400d838d0002003c70c80350021003e28780030016003402a8651000a5074195831f0b5a16ac01f838d0002087c21c81ff0a26003c331826900061944344400f940200bc34186c68003000c01f801b087200c428792e11ee216a42cd825b0d8e00046a68ced020608f2000c00114ae00b4678400d80061944005850f1ee207fc289800d087600c4007826901a5003e001800b0a1e3dc4006843b006600140ff800f0006015421d80050d8e004c72781088063143c7b885a90b360b441118494802736246c687170e2235d41688d90801f1b1c28a859b0336022c63c87ed03423a8c0b892f8801b000c32880050a1e3dc42d485510aaa166c2a3808708a2096c27a86c71e3a00340d187ed03e23a8c33d826115f500360fa8d43194633840e38afb146601e454c400b8a1e000c7b885a90aa2166c2a38013001a0014007808708a200c412d84f50fda002a007c553001a166c28780031ee207fc2d485150aaa10ec24a81a100ca0d3a006c50f00063dc40f785ab000a087c168800d0ca207fc2898b7b064a003c84881650fc9004e006850f00063dc40ff85130a2a151c970804b01da0bec01b805b05a2087c5b08005007e061c02f801b0cd2058c009405b800608a4055805a80bf387443081f91531016e001822912ba00142a38515001a144c02582fb0a1e4b8407680370872016c34186630d8e00bc70e80c10131016e002850f1ee219440ff82cd1402002439281f51b39012e00182e916f500fe05582150451003628780031ee200340ff8513030e154c2aa808c801b00342d580050b5a38e401880ab0022006c1c68035804e00b2018c0050a1e000c7b885a90b36125412d84f50069003628780031ee2001400685a90b3600c424a825b087613d43f68cd71a1e0edc0808a668063143c0018f710b56001400680550b5a145424480ab00360e341db8a67163a30941ca837b0612390c19b810702a6030c659400d800600c401f8e331c3a38647168311042a003201fc2d1044608a404d40318a1e000c7b885a90b361acc0188e1d000a088c108825b047e00d63f68e5e80631acc06080050b56000c2d680311c3200d411480ab00360e3401640359c661e547144031800a16ac2cd850f00063dc42d685a90446084412d801b047e0e343f68c2506f6392a008c5ad0b5602ac00d838d06f62c5a006c01b06f609cc006888c800700440428002805b0dec612401399ee38746e98cb51cb6027412087c6800700440018327065a0292001c04b006200d40018e3300221abc754826b000a3a141e78d6b007e01340ff85510aaa151c02f844f0896334c009802d063e42a472e825702fe0edc554402d803600142d685ab0a2a0e34724837b023200b469e809f1bd609045278b8d058e2e52016c1fb014200b402d87f880bf012c0188e85006a000c00d8e330d5e3aa431a8d6b007e10540ff895b1a7a00b443590e707be11d4749844501fa3a7a025c223006900c6018813b009500c601a80030036013400881ff0aa2) (ReplayFast.packedGroup 6 0x1e349188b171cda433404486d5065e004a01dcc7b2366014200ac265014a00ec54c80c9231606f400980d900d24efc8468089014e00540f1864f099e038200aca9901920024027803d164a02642bc85c5098601ec3338015119900ee05280c9007601bc54c83630f1a078c2ea8b17026e004c13282c7019e01140bb80890afe133c974809d00f219ec04880250086158c8f0843720a902462ea80070be63bf47908cd71b05010e3c680c904ca01140bb857f0baa04dc0128563012e02e48f08437141a16dc36290671f3a2cbc1ba851920960c8c836402582ee1e3428a85ab0b5a00040ba9273240e010c012406f81922c5c053803b03c62a64329801280772c5c54c80c92366029c01d804f00460e8c04c807b012a3c42034c35f013901460138b170026009c59883a103961d3402c8a99018e2eb405380db03e60dac653404d800602240539201007500d61b2809c802b43fc182927903010016323801102520dcc107809b004e004c0e5800500b2024426c92710aca0694069858310a100161b9820f013a142c05f81b5004e01bc0698005000613ec04483f300d21acc3d380150fb60142002c027000a0b1405e804d081213bc06e8701006a12c206ed1f3014d034625f809c80db00240f1891f11ca19ec069836519de47243b28f1f06b1018603681e2804b0abc154810480070094001400b8192011c00b80d28007002c001806080bf07cc3a282af04550016002805e80b7001402d4033800a00ca020c005008100660028018805f001401740cd800a0332053c0050e05027e00280f8812700140a14091800a09c2044c0050d9d0216002844080fb0014206406b800a1612033c0050d6d018e002943080bb00146c94059800a07c2026c0051885012e0028c4e808f001461f4039800a3012015c0050fcd008600287e4803b00143f54015800a314a005c009000607cc012822b0df213cc0ff804d00160084068400389e600542ce86f100061cbc38f92d922c1005600284f300061cbc01c80f88007000c00a401789aa027a00ac1f30e91000e39080030466103c3c786728007011c27980030e6e0074325821500b211ac2d885af026a1c840bc802b09e6210400483f9013a092400a800b0426005a00acf1d002a4884110402b8096084c01580dd24ad012e002804b05ee0522015c02b00d60a8a02cc0050e6e007409a872109e61bc4258855f03da05e402c85b30ec2057c02580f30426089419581270015016627986f10e6e007409a872102f212c42ae855f00062104004804707f2005c112831f065a1d8a00bc005002d011e39b80f3003b001439084f300fa12c42d4859d00061cdc3578063003a029c00485d500b205e402e85f722b220d46ff80f500ce07ac0c7866f008d019e0eb806680bb000c39b86af00c601640bc8721003a029c420848d001215e46ff90710af21604165917d01d6055402e833d1f29016639084f300fa12c42d885a90b3a000c39b86af00c6007410b81ed010a17c402c809c810b001400485d50bee4564042856303ae05bc0f54085800a186ca20875f0292012a03ec00500061cdc00e80a7042e07b439084f30012152c2af807d0b4217dc8ac81d5070207ac0e18db9034d01f62078005108202642798009013a19fc047801300fa03bc06f80851841007635784f300061c8439b84b7096a17f4207859d0b6211ac00e8063840224044db401d800a05e42af854b001220d4838801d01fd011e480809c803b001400780178eee1fcc025400389e600240018043003a1cdc3908c6f0702005c151401d81da000e279800903fa07b400e86eb0706011c04a84f30b0240142fa819b0322167407a80030de20222023c01d0a7a1d2200ec0f7008e1c840f684f3001200740318383012249bc20884b680c700242e2857900c6101c35f40638af21714096919a803b03dc0238737026a1c842798009003a0ed42e2819b031a06442f6917502da52fc28085b108d609da00ec0f7008e1cdc09a872103da13cc00483830126018c00e40f78e6e03ce012810481db08643a4400d800a025404c809d001a5222073c1bd0ddd039601f91210fb6167c08a40e1902e0274002802f0dad036e002812e81ab036406d40378c8e004401b40bd8c3a2a6a05ac16f0f1a3f8c92385a501b202741ff80a3238a02f203fcbf9013900fe0028045163a001402280e100fe00fc561407f800a038402280d5013201fc61f8a67110e312c2bc85c5016710a404e407f800a05ec0708045013201fc62880d514ce01ec2708049012a086a03fc00501ce038416d8009008a026461f86cf0166100425e8c4b13de02d4561888300fe027205ac00501c200240228c3f016627bc3ed81e5016a3f92059c005003202cc07240e7800a2c74022c02701c2026401f8a991466001401391b31666031402286ce807f05dc2c081e523a200fca52404586c608bc2a1804481cb1f6c2c840e18132001413880d701c2137c51940e1800a035c98188f1116e033c367809d234e28ca022c0450139037e78783771de500fe2ec81df007e076a06ad19701a9036e2f3809c81ab03540138b1681ab465c06140d3800a2b0a064c0051639030e0028c24816f469c04e40b1874209fa055d231013900fe2d6803e815343fc34c809c814b00140fa40a38cfa13849ec40a182c2133490692de813f)) (q (ReplayFast.packedGroup 6 0x102007c001004e0034025800703c6002402380bf0006022400d81af0c3a191c09080111072235c094807306b206cc8d580d3001e03aa00bc001004e0034025800703c600240238013017e005c2cf85c506b2002c04c934103ca034c00c883d036606d430480c2803304cc054801280170004013800d0096001c0f18009008e000c04484c3017e193400586cd0061005e0008027001a012c00381e3043a457c00ac001004e0034025800703c6002402380990026034c00b83590af202ca003c001004e00340258005014e1e0c382802100260054044800701e218c40ec809901a600d411740078002009c006804b000a005404487050042001c2e384eb013d001e000801b035e009c009800d0096001400a80890e0a00840538783008e136c05f8019013215cc33c80072742099401183d7166e326c0948765230a20ec3cb40238002009c006804b000a1c140108007002a0224009804709b602fc00c80990cf2029c3c180230252053492e80391266260404e402392de1a3c7a940078002009c006804b000a1c1401080150112004c02384db017e00640038098803315fc183400d8002009c2ee800d0002009c00280a70bba00ac06b801b035e16f49cf88ed0f0615bc47888e511de1fdc5e690c9125e030c2e88019002601646cd80231fe21eec2cb8455004a346c02d8feb09da011c8c2849b079a03aa012c001004e177406b801b0b7a4e7c476801300b223c445b80890c3a13340238feb09ee02dc04c40238002035c00d86d50df214cc04440198002006c0d78005014e1f140e886d501b20932002c019000a036a00cc001004e008c1b5878d02de089409b8077079200642c18005011a006c0d7804b00ba167c2d587a30b5e014c8fb835901120d1c02383e7001a13dc0ca40238002009c00c800501a6004c0198001000a009c046801b035e012c2de85ef014203642e58088803300640008027000a012c2de80990ada178c47888b711ca023409b801300b6016437b81f3013a446441891a70eca034c044836b0a46056402b4019800a0004013800d8066004a002c0050025001e0688358800b00040038027003246cc0f18005004602248d9868f004a099400640259fc616bc13680990ae61e342c0836b016a17cc49240238132006c071807e800b1e340008027000e006c00c813723be022400285c7226e13d4132816f06d6466480183c9044a0bac11881a1037500160008027008e01f4002801d879a030a003c001004e006409b803f082a465c07280c303c606d40be80d30aee0314044809d099e0b1403c867b06ca001c03e8047017e115c9d7881910361fdc46088e510c643fc0e494970906098c0c48f73015d001e33d81770f1a00fc2bf85d9004e012403680070e361c7401280b90daa1acc0859272802b004c00a8023003a026a011c0a70002009c00d808503a500760008027026e05f406980a700260274017857706ca0a5a00ac3cd0002009c01c8015003a034c04e80010262004c26780a70db601e4017815b297620b432b801a803b0004013803900261c141fe801b004e008401b9091008d005600080270026133c05386db0132100400a80d307fa006c0d792b9085a22cc29b80a30139005600981f7014d000600a8029000231ec0534001803a006c00a800101920e9401d8b3100463f7a01dc01d003603242ee80828053007400d801501922c5c02891b30099007600a8001003a514c053401d813a01ac000892d162e005406483a303e63f0200ac013002a02240f180c9003a029c7b1801b058e1b6c000892d162e0e8c6808fdb05523f0200ec1e30002032400982c7003a006ca528177125a01540ef8b17055202ea00ec0150112078c00984cf0f1a0074598806526064534476401d802a022406481e300260b1c267801d07422c5c93686d525722474455809c803b038c00080c92436227440b83b9021e0d4c1b180730cc22a6200ac013019200540538001083a006c1d280211fbd005600a8b3103c60314380801b003a49b458b401d8156032200ac0c9002a026478c81e3003a23b4864803f00361c04014835300021e34136926d162e3c3454c8067124900760f18015005217740648001003a00ea014c0991e3223e445285dd01920b1c1dc8043014e00a401e4043819200fc00d83a1253a2c5a00ac1e309c603241638001002a13a49fe8fc2802b078c00a8043014e138c54c85dd01921e340318e6d003602c458b4043953217740f180c9058e01a401ec08700c6006a00ac1e3164a032c47c88a50bba03241638001002a029c00e802900770ec47ef4029800203241dc80870746006c8778b16802b23e445285dd019201d4380801b002a0ee41d08093162d005606080c88003000404c80150052029c06480130076006c0f28b311e32137c47c940f103e2c5c06a918a8077004c01480a701920e9401d808901c635a4063403b819200a405381cb00b2000c0304001819200a4000801b014e01640278060800300540f2858302de00a409b802b00e200ec06681e9079242fc0008193011500ee01480a70f0600540f28b31019204dc03880cd07220d5c58b87f1292a06f40478b2f0c26062c0a0859f0c1100a600a80c90076006c0228137007a1bdc00a803b00360324022813724e601c4014403d83ca0194038813e8077032401d81e3013a) (q (ReplayFast.packedGroup 3 0x2041fe809a800700140098001004e0034025800703c600240238003011202fc03e80d3001600541eb909d1186231c47290ff107e072409491750eca004200ac001004e0034025800703c600240238013000a002c0698b37193604a43b29185107a239487f8011803e0272005c001004e0034025800703c600240018013001e005c0da80c3035a1c5400285c50af2143c2ea8137240e24b407485f3002a20d401681e90f66057c0b390db00bd0016009800f0002009c006804b000a001c0f18009008e000c044807d014e0d64285800b013213ec05680d3114204cc0758011036a0072008c027230a20e431687a301ce) (ReplayFast.packedGroup 0 0x8027001a012c00381e30026003c002800303ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35784 : (runProg 6 (evenMask 217) (s35784,get4 s35784 0) p35784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h72 h78 h84 h87 h91 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z7432,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5606 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z163,Z3557,Z163,Z163⟩,⟨Z1124,(R Z4893 u72 72),Z1124,Z1124⟩,⟨Z1965,(R (R Z5841 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2651,Z6640,Z2651,Z2651⟩⟩,⟨⟨Z365,Z3773,Z365,Z365⟩,⟨Z1309,(R (R Z5094 u22 22) u78 78),Z1309,Z1309⟩,⟨(R Z2098 u72 72),Z6076,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2833 87),Z6833,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4108,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,(R Z5342 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R (R Z6262 u16 16) u95 95),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7186 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,Z7633,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4749 u62 62) u72 72) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,Z5709,Z1853,Z1853⟩,⟨(R u113 Z2516 113),(R Z6464 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1177 87),(R (R Z4935 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,Z5964,Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6684,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,(R Z5166 u78 78),Z1336,Z1336⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨Z2868,(R Z6877 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z612,(R Z4188 u78 78),Z612,Z612⟩,⟨Z1575,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z6294,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7281,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7680,(R u1 Z45 1)⟩,⟨Z995,(R (R Z4788 u72 72) u84 84),Z995,Z995⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6508,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3672,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1218,Z5015,Z1218,Z1218⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z2763,Z6745,Z2763,Z2763⟩⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨(R u91 Z1390 91),(R Z5203 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2223 43),(R Z6168 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2886,Z6972,Z2886,Z2886⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1671,(R Z5408 u84 84),Z1671,Z1671⟩,⟨(R u45 Z2336 45),Z6336,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3234 u64 64),(R (R Z7335 u16 16) u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R Z7803 u95 95),(R u1 Z100 1)⟩,⟨Z1014,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1014,Z1014⟩,⟨Z1913,(R (R Z5800 u62 62) u126 126),Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R Z6602 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z307,Z3716,Z307,Z307⟩,⟨(R Z1276 u27 27),(R (R Z5058 u22 22) u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2068,(R Z6038 u16 16),Z2068,Z2068⟩,⟨(R Z2809 u23 23),Z6787,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4016 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1431 60),Z5273,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2240 107),Z6216,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R Z7065 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z776 u95 95),Z4554,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1755,(R Z5482 u22 22),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6384,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3310,(R Z7377 u16 16),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7448,(R u1 Z8 1)⟩,⟨Z898,Z4680,Z898,Z898⟩,⟨(R u107 Z1815 107),(R (R Z5623 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),Z6434,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z167,Z3583,Z167,Z167⟩,⟨Z1131,(R Z4904 u78 78),Z1131,Z1131⟩,⟨Z1982,(R (R Z5852 u62 62) u126 126),Z1982,Z1982⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6650 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z374 u16 16),Z3811,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1316,(R (R Z5101 u22 22) u78 78),Z1316,Z1316⟩,⟨Z2102,Z6092,Z2102,Z2102⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4116 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (R Z5350 u62 62) u84 84) u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2300 45),(R Z6270 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7200,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7646,(R u65 Z32 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4757 u72 72) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1861,Z5724,Z1861,Z1861⟩,⟨(R u113 Z2521 113),Z6474,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1184 87),(R Z4942 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6694,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3842,Z459,Z459⟩,⟨Z1343,(R Z5174 u78 78),Z1343,Z1343⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨Z2873,(R Z6900 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z616,Z4224,Z616,Z616⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R (R Z5388 u62 62) u84 84) u126 126),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2322 109),Z6304,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3124 45),(R Z7292 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7691,(R u65 Z65 65)⟩,⟨Z999,(R (R Z4793 u72 72) u84 84),Z999,Z999⟩,⟨Z1884,Z5775,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z6526,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3680,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5027 u62 62) u126 126),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2056,Z6012,Z2056,Z2056⟩,⟨Z2773,(R Z6764 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5214 u22 22),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2227 107),Z6182,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2891,(R Z6993 u95 95),Z2891,Z2891⟩⟩,⟨⟨(R Z693 u16 16),Z4448,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5414 u84 84),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 Z2360 109),(R Z6348 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3238,(R (R Z7342 u16 16) u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,Z7833,(R u65 Z125 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4867 u72 72),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z5812 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),(R Z6610 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3741,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1281 91),(R (R Z5075 u78 78) u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2076,Z6050,Z2076,Z2076⟩,⟨Z2815,Z6796,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1440 91),(R (R Z5290 u62 62) u126 126),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6224,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 Z2960 60),(R Z7136 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z822,(R (R Z4583 u62 62) u126 126),Z822,Z822⟩,⟨Z1770,(R Z5488 u22 22),Z1770,Z1770⟩,⟨Z2475,Z6392,Z2475,Z2475⟩,⟨(R Z3314 u126 126),(R Z7386 u16 16),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R Z7488 u64 64),(R u65 Z19 65)⟩,⟨(R Z908 u22 22),Z4708,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1828 107),(R (R Z5636 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3602,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,(R Z4910 u78 78),Z1140,Z1140⟩,⟨Z1991,(R (R Z5862 u62 62) u126 126),Z1991,Z1991⟩,⟨(R (R Z2680 u84 84) u124 124),Z6664,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3817,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1320 30),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z6862 u64 64) u95 95),Z2852,Z2852⟩⟩,⟨⟨Z602,(R Z4140 u78 78),Z602,Z602⟩,⟨(R u30 Z1520 30),(R Z5366 u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2309 45),(R Z6278 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3056 60),Z7236,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7651 u64 64),(R u1 Z37 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4764 u72 72) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1867,(R (R Z5741 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6484,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),(R Z4961 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2043,Z5984,Z2043,Z2043⟩,⟨Z2731,(R Z6706 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨Z1353,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2211 43),Z6148,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2878,(R Z6920 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z625 45),(R Z4272 u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1626 30),(R Z5397 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2326 109),(R Z6318 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R (R Z7299 u16 16) u95 95),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7747 u64 64) u95 95),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z4798 u72 72) u84 84),Z1003,Z1003⟩,⟨Z1888,(R (R Z5784 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3686,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1227 u22 22),Z5042,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2060,Z6020,Z2060,Z2060⟩,⟨(R Z2782 u126 126),(R Z6772 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),Z3886,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u91 Z1412 91) u95 95),Z5242,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2232 107),Z6190,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7026 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4462 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5441 u22 22) u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6358,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3258,(R (R Z7361 u16 16) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3525,Z139,Z139⟩,⟨(R u87 Z1070 87),(R Z4872 u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1950,(R (R Z5821 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z6620 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3760,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1287,(R (R Z5080 u78 78) u84 84),Z1287,Z1287⟩,⟨Z2081,Z6058,Z2081,Z2081⟩,⟨Z2819,Z6812,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),(R Z4052 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5302,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2249 43),(R Z6242 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2992,Z7161,Z2992,Z2992⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4596,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1775,(R (R (R Z5497 u22 22) u62 62) u126 126),Z1775,Z1775⟩,⟨Z2480,Z6404,Z2480,Z2480⟩,⟨Z3320,(R (R Z7396 u16 16) u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z7567,(R u65 Z23 65)⟩,⟨Z929,(R (R Z4716 u62 62) u126 126),Z929,Z929⟩,⟨Z1841,Z5642,Z1841,Z1841⟩,⟨(R u113 Z2511 113),Z6450,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3609,Z194,Z194⟩,⟨(R Z1145 u94 94),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1995,Z5903,Z1995,Z1995⟩,⟨(R u49 Z2693 49),Z6676,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1325 30),(R Z5147 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2175,Z6110,Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z6870,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z607,(R Z4168 u78 78),Z607,Z607⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5372 u84 84),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u109 Z2313 109),(R Z6288 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7255,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R Z7665 u95 95),(R u1 Z41 1)⟩,⟨Z991,(R Z4771 u72 72),Z991,Z991⟩,⟨Z1875,Z5755,Z1875,Z1875⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z4989 u62 62) u126 126),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2048,(R Z5998 u95 95),Z2048,Z2048⟩,⟨(R (R Z2756 u22 22) u62 62),Z6725,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨(R Z1358 u94 94),(R Z5198 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2216 43),Z6158,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R Z6927 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4307 u62 62) u84 84) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5402 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6328,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z7318 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7761,Z88⟩,⟨Z1007,(R (R (R (R Z4811 u22 22) u62 62) u72 72) u126 126),Z1007,Z1007⟩,⟨(R u45 Z1898 45),Z5792,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2577 49),Z6554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1242,(R (R Z5049 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2064,Z6032,Z2064,Z2064⟩,⟨Z2793,(R (R Z6778 u16 16) u64 64),Z2793,Z2793⟩⟩,⟨⟨(R Z510 u78 78),(R Z3984 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,Z5262,Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6206,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),(R Z7058 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z772,(R (R Z4545 u62 62) u126 126),Z772,Z772⟩,⟨Z1742,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6374,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3263 u95 95),(R (R Z7373 u16 16) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z158,Z3550,Z158,Z158⟩,⟨(R u87 Z1082 87),(R (R (R Z4881 u62 62) u72 72) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1959,(R (R Z5833 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u60 Z2645 60),(R (R Z6628 u64 64) u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨(R u91 Z1296 91),(R (R Z5084 u78 78) u84 84),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2089,Z6064,Z2089,Z2089⟩,⟨(R u87 Z2823 87),Z6824,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4088,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u30 Z1470 30),(R (R Z5317 u22 22) u84 84),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2269 107),(R Z6250 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2996 u124 124),(R Z7178 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4616 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R (R (R Z5508 u22 22) u62 62) u126 126),Z1780,Z1780⟩,⟨Z2484,(R Z6418 u95 95),Z2484,Z2484⟩,⟨Z3325,Z7406,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z7434,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4666 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),Z5611,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),Z6428,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z164,Z3559,Z164,Z164⟩,⟨Z1125,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1125,Z1125⟩,⟨Z1967,Z5843,Z1967,Z1967⟩,⟨Z2660,Z6642,Z2660,Z2660⟩⟩,⟨⟨Z366,Z3774,Z366,Z366⟩,⟨(R u30 Z1312 30),(R (R Z5096 u22 22) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2099 u72 72),Z6080,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2834,(R Z6840 u95 95),Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4113 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1492,(R Z5345 u84 84),Z1492,Z1492⟩,⟨(R u107 Z2277 107),(R (R Z6264 u16 16) u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7187 u16 16) u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7635 u95 95),(R u65 Z29 65)⟩,⟨Z934,(R (R (R Z4752 u72 72) u78 78) u84 84),Z934,Z934⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6466,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3618,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1178 87),Z4936,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,(R Z5966 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z6686 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z5168 u78 78),Z1337,Z1337⟩,⟨Z2197,Z6120,Z2197,Z2197⟩,⟨Z2869,(R Z6880 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z613,(R Z4189 u84 84),Z613,Z613⟩,⟨Z1576,(R Z5381 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2319 109),Z6296,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z7282 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7681 u64 64),(R u65 Z62 65)⟩,⟨Z996,(R (R Z4789 u72 72) u84 84),Z996,Z996⟩,⟨Z1880,(R (R Z5772 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3674,Z269,Z269⟩,⟨Z1219,(R (R Z5019 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2053,Z6007,Z2053,Z2053⟩,⟨Z2764,Z6754,Z2764,Z2764⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨(R u91 Z1395 91),(R Z5204 u84 84),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2224 43),(R Z6170 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4362 u22 22) u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R (R Z5410 u62 62) u84 84) u126 126),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u45 Z2338 45),Z6338,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),(R Z7337 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R (R Z7807 u64 64) u95 95),(R u65 Z115 65)⟩,⟨Z1015,(R Z4859 u72 72),Z1015,Z1015⟩,⟨(R u109 Z1918 109),(R (R Z5805 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R Z6604 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3719,Z309,Z309⟩,⟨(R Z1278 u27 27),(R Z5062 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2069,(R Z6040 u16 16),Z2069,Z2069⟩,⟨(R Z2810 u23 23),Z6788,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4020 u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1432 60),(R (R Z5275 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2241 107),Z6218,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R (R Z7067 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z809,Z4566,Z809,Z809⟩,⟨Z1756,(R Z5484 u22 22),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z6386,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7378 u16 16),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z7451,(R u1 Z9 1)⟩,⟨(R Z904 u22 22),(R (R Z4688 u62 62) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1818 107),Z5627,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6436,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3589,Z176,Z176⟩,⟨Z1133,(R (R Z4905 u78 78) u84 84),Z1133,Z1133⟩,⟨Z1985,(R (R Z5855 u62 62) u126 126),Z1985,Z1985⟩,⟨(R Z2677 u84 84),Z6658,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),Z3813,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1317,(R Z5116 u78 78),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6094,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R Z6847 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),Z4120,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5351 u84 84),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2301 45),(R Z6272 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R Z7201 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7647,(R u65 Z34 65)⟩,⟨(R Z959 u23 23),(R (R Z4758 u72 72) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,(R (R Z5730 u62 62) u126 126),Z1862,Z1862⟩,⟨Z2522,Z6476,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1186 87),(R Z4946 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R u113 Z2720 113),Z6696,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z3845,Z460,Z460⟩,⟨Z1347,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1347,Z1347⟩,⟨Z2204,(R Z6138 u95 95),Z2204,Z2204⟩,⟨Z2874,(R Z6901 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z617,Z4232,Z617,Z617⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5390 u84 84),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),Z6306,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3125 45),(R Z7295 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7718,(R u65 Z66 65)⟩,⟨Z1000,(R (R Z4794 u72 72) u84 84),Z1000,Z1000⟩,⟨Z1885,(R (R Z5777 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z6530 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3682,Z283,Z283⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5034 u62 62) u126 126),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2057,Z6014,Z2057,Z2057⟩,⟨Z2776,(R Z6765 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5216 u22 22),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2228 107),Z6184,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2892,Z6996,Z2892,Z2892⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R Z1676 u95 95),(R (R (R Z5417 u62 62) u84 84) u126 126),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨Z3239,(R Z7351 u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7834,(R u65 Z126 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4868 u72 72),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5816 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6612 u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3756,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1283 91),(R (R Z5077 u78 78) u84 84),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2077,Z6052,Z2077,Z2077⟩,⟨Z2816,Z6800,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1442 91),(R (R Z5296 u62 62) u126 126),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2246 43),Z6226,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u60 Z2962 60),(R (R Z7151 u64 64) u95 95),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4584 u62 62) u126 126),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1771,(R (R (R Z5492 u22 22) u62 62) u126 126),Z1771,Z1771⟩,⟨Z2477,Z6394,Z2477,Z2477⟩,⟨(R Z3315 u124 124),(R (R Z7387 u16 16) u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7502,(R u65 Z20 65)⟩,⟨Z926,(R (R Z4713 u62 62) u126 126),Z926,Z926⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3604,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1142 u94 94),(R Z4911 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,(R (R Z5864 u62 62) u126 126),Z1992,Z1992⟩,⟨Z2681,Z6666,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨Z1321,(R Z5142 u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6102,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6863,Z2853,Z2853⟩⟩,⟨⟨Z603,(R Z4148 u78 78),Z603,Z603⟩,⟨(R u30 Z1522 30),(R Z5368 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2310 45),(R Z6280 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3061 60),Z7238,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R Z7661 u95 95),(R u1 Z38 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1869,(R (R Z5745 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2527 49),Z6486,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (R Z4964 u22 22) u62 62) u126 126),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨Z2734,(R Z6708 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨(R Z1354 u94 94),(R (R (R Z5188 u62 62) u78 78) u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2212 43),Z6150,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,(R (R Z6924 u16 16) u95 95),Z2879,Z2879⟩⟩,⟨⟨(R u45 Z627 45),(R Z4280 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1627 30),(R Z5398 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2327 109),(R Z6320 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R Z7302 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7749,(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4802 u22 22) u72 72),Z1004,Z1004⟩,⟨Z1889,(R (R Z5788 u62 62) u126 126),Z1889,Z1889⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3688,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u87 Z1229 87),Z5043,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨Z2783,(R Z6773 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3966 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1413,(R (R Z5245 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u107 Z2233 107),Z6194,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2908 49),(R Z7030 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4463 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5454 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6362,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3260 u95 95),(R (R Z7370 u16 16) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨(R u87 Z1071 87),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1953,(R (R Z5826 u62 62) u126 126),Z1953,Z1953⟩,⟨Z2626,(R Z6622 u95 95),Z2626,Z2626⟩⟩,⟨⟨(R Z348 u72 72),Z3761,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1290,(R (R Z5081 u78 78) u84 84),Z1290,Z1290⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u87 Z2820 87),Z6813,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4056,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1466,(R (R Z5305 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6244 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7173 u16 16),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z828 u72 72),Z4600,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1776,(R Z5498 u22 22),Z1776,Z1776⟩,⟨Z2481,Z6406,Z2481,Z2481⟩,⟨Z3321,(R (R Z7397 u16 16) u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z7568,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R (R Z4732 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1847,(R (R Z5645 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2512 113),Z6452,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R Z4922 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2006,Z5956,Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6678,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3825,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1326 30),(R Z5151 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2176,Z6112,Z2176,Z2176⟩,⟨(R Z2865 u64 64),Z6871,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z608,(R (R (R Z4182 u62 62) u78 78) u126 126),Z608,Z608⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5373 u84 84),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u109 Z2314 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7256 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z7673,(R u1 Z42 1)⟩,⟨Z992,(R Z4773 u72 72),Z992,Z992⟩,⟨Z1876,Z5757,Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z6502 u95 95),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3660,Z249,Z249⟩,⟨(R (R u87 Z1199 87) u95 95),Z5002,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2049,(R Z6000 u95 95),Z2049,Z2049⟩,⟨(R Z2757 u22 22),(R Z6730 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨(R Z1359 u94 94),(R Z5200 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2218 43),Z6160,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2883,(R Z6929 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1668,(R Z5404 u84 84),Z1668,Z1668⟩,⟨(R u45 Z2331 45),Z6330,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3226,(R Z7320 u16 16),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7766,(R u1 Z89 1)⟩,⟨Z1008,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1008,Z1008⟩,⟨(R u45 Z1899 45),(R (R Z5794 u62 62) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2578 49),Z6558,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5052 u62 62) u126 126),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2065,Z6034,Z2065,Z2065⟩,⟨Z2795,Z6779,Z2795,Z2795⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z3985 u72 72) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1428 60),(R (R Z5266 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2237 107),Z6208,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R (R Z7060 u16 16) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z773 u95 95),(R (R Z4546 u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1748,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6378,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3298,(R (R Z7374 u16 16) u95 95),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z159,Z3551,Z159,Z159⟩,⟨(R u87 Z1083 87),(R Z4885 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1961,(R (R Z5837 u62 62) u126 126),Z1961,Z1961⟩,⟨(R u60 Z2646 60),Z6630,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z359,Z3765,Z359,Z359⟩,⟨Z1305,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1305,Z1305⟩,⟨Z2092,(R Z6070 u95 95),Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z6827,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,⟨(R u30 Z1471 30),(R (R Z5319 u22 22) u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2270 107),(R Z6252 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2997 u126 126),(R (R Z7180 u16 16) u95 95),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4620,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5598,Z1781,Z1781⟩,⟨Z2485,(R Z6420 u95 95),Z2485,Z2485⟩,⟨Z3326,Z7424,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z7442,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4668 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),(R (R Z5615 u62 62) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z165,Z3561,Z165,Z165⟩,⟨Z1127,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1127,Z1127⟩,⟨Z1976,(R (R Z5845 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2666,Z6646,Z2666,Z2666⟩⟩,⟨⟨Z369,Z3800,Z369,Z369⟩,⟨(R u30 Z1313 30),(R (R Z5098 u22 22) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2100 u72 72),Z6084,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4114 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5346 u84 84),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2297 45),(R Z6266 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7191,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7641,(R u65 Z30 65)⟩,⟨Z936,(R (R (R Z4753 u22 22) u72 72) u78 78),Z936,Z936⟩,⟨Z1858,(R (R Z5715 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z6468,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1180 87),(R Z4939 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2022,Z5970,Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z6690,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1341,Z1341⟩,⟨Z2201,Z6124,Z2201,Z2201⟩,⟨Z2871,(R Z6882 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z614,(R Z4192 u84 84),Z614,Z614⟩,⟨Z1582,(R Z5382 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z6298,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),(R Z7286 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7683,(R u65 Z63 65)⟩,⟨Z997,(R (R Z4791 u72 72) u84 84),Z997,Z997⟩,⟨Z1882,Z5773,Z1882,Z1882⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3675,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1220,Z5020,Z1220,Z1220⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨Z2770,Z6758,Z2770,Z2770⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R u91 Z1401 91),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2225 43),Z6174,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2889,Z6977,Z2889,Z2889⟩⟩,⟨⟨(R u30 Z679 30),(R (R (R Z4363 u22 22) u62 62) u126 126),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5411 u84 84),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2356 109),Z6340,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3236 u64 64),(R Z7338 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R (R Z7811 u64 64) u95 95),(R u65 Z117 65)⟩,⟨Z1042,(R Z4864 u72 72),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5807,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R Z6606 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,⟨Z1279,(R Z5069 u78 78),Z1279,Z1279⟩,⟨Z2074,Z6044,Z2074,Z2074⟩,⟨(R Z2811 u23 23),(R Z6792 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4036 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1433 60),Z5276,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2243 43),Z6220,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z810,(R (R Z4581 u62 62) u126 126),Z810,Z810⟩,⟨Z1768,(R (R (R Z5486 u22 22) u62 62) u126 126),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z6388,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7382 u16 16) u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7452 u64 64),(R u1 Z12 1)⟩,⟨(R Z905 u22 22),Z4696,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z5630 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z6438,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3598,Z182,Z182⟩,⟨Z1134,(R (R Z4906 u22 22) u78 78),Z1134,Z1134⟩,⟨Z1988,(R (R Z5858 u62 62) u126 126),Z1988,Z1988⟩,⟨(R (R Z2678 u84 84) u124 124),Z6660,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3814,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1318 30),(R Z5117 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6096,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z6857 u95 95),Z2847,Z2847⟩⟩,⟨⟨Z596,(R Z4122 u78 78),Z596,Z596⟩,⟨(R Z1517 u94 94),(R Z5363 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6274 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7228,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3432,Z7648,Z35⟩,⟨(R Z960 u27 27),(R (R Z4759 u72 72) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1863,(R (R Z5736 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨(R u113 Z2725 113),(R Z6698 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z466,Z3848,Z466,Z466⟩,⟨Z1348,(R Z5179 u78 78),Z1348,Z1348⟩,⟨Z2205,(R Z6140 u95 95),Z2205,Z2205⟩,⟨Z2875,(R Z6917 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z618,(R (R Z4246 u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1597 u23 23) u27 27),(R Z5392 u84 84),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),Z6310,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R Z7296 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7732 u64 64),(R u65 Z67 65)⟩,⟨Z1001,(R (R Z4795 u72 72) u84 84),Z1001,Z1001⟩,⟨Z1886,Z5778,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z6538 u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3683,Z292,Z292⟩,⟨(R (R Z1224 u22 22) u23 23),Z5036,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2058,Z6016,Z2058,Z2058⟩,⟨Z2779,(R Z6767 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,⟨(R u91 Z1410 91),(R (R (R Z5220 u22 22) u62 62) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,(R (R Z7015 u64 64) u95 95),Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),Z4456,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1677 u94 94),(R Z5433 u22 22),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6352,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3242,(R (R Z7354 u16 16) u95 95),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,Z7835,(R u65 Z127 65)⟩,⟨(R Z1067 u22 22),(R Z4869 u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1939,Z5818,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z6616 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3758,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1284 91),(R (R Z5078 u78 78) u84 84),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2078,Z6054,Z2078,Z2078⟩,⟨(R u87 Z2817 87),Z6801,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1445 91),Z5299,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2247 43),(R Z6230 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2971 u62 62),Z7158,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4586,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1772,(R Z5494 u22 22),Z1772,Z1772⟩,⟨Z2478,(R Z6398 u64 64),Z2478,Z2478⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7390 u16 16),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7507,(R u65 Z21 65)⟩,⟨Z927,(R (R Z4714 u62 62) u126 126),Z927,Z927⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z6446 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3606,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1143 u94 94),(R Z4912 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,(R (R Z5868 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z6670 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5144 u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6106 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z6868 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z604,(R Z4156 u78 78),Z604,Z604⟩,⟨(R u30 Z1525 30),(R Z5369 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2311 45),(R Z6284 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u60 Z3067 60),Z7246,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R Z7662 u95 95),(R u1 Z39 1)⟩,⟨(R u91 Z982 91),(R (R Z4768 u72 72) u84 84),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1870,(R (R Z5748 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1196 87) u95 95),Z4981,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2046,Z5990,Z2046,Z2046⟩,⟨Z2737,(R Z6710 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨(R Z1355 u94 94),(R (R (R Z5192 u62 62) u78 78) u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2213 43),Z6152,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,(R Z6925 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u45 Z628 45),(R Z4296 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1630,(R Z5399 u84 84),Z1630,Z1630⟩,⟨(R u109 Z2328 109),Z6322,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),(R Z7305 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7754,(R u65 Z71 65)⟩,⟨Z1005,(R (R Z4805 u22 22) u72 72),Z1005,Z1005⟩,⟨Z1890,Z5789,Z1890,Z1890⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3694,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1231 87),(R (R Z5045 u62 62) u126 126),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2062,Z6024,Z2062,Z2062⟩,⟨Z2787,(R Z6774 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z508 u78 78),(R Z3976 u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1425,Z5258,Z1425,Z1425⟩,⟨(R u107 Z2234 107),(R Z6202 u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,(R Z7036 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z752,(R (R Z4464 u62 62) u126 126),Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5456 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6364,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3261 u95 95),(R (R Z7371 u16 16) u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨Z152,Z3546,Z152,Z152⟩,⟨(R u87 Z1072 87),(R Z4876 u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,Z5828,Z1955,Z1955⟩,⟨Z2628,(R Z6624 u95 95),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨(R u91 Z1292 91),(R (R Z5082 u78 78) u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2086,Z6061,Z2086,Z2086⟩,⟨Z2821,Z6819,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),Z4072,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1467 30),(R (R Z5308 u62 62) u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2251 43),(R Z6246 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7174 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4604,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1778,(R (R (R Z5501 u22 22) u62 62) u126 126),Z1778,Z1778⟩,⟨Z2482,Z6410,Z2482,Z2482⟩,⟨Z3322,Z7399,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7573,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R (R Z4733 u72 72) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,(R (R Z5648 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u94 94),Z4927,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2017,Z5960,Z2017,Z2017⟩,⟨(R u49 Z2700 49),Z6680,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z429,Z3826,Z429,Z429⟩,⟨Z1327,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1327,Z1327⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R Z2866 u64 64),Z6872,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4183 u62 62) u78 78) u126 126),Z609,Z609⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z5376 u84 84),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u109 Z2315 109),(R (R Z6290 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3076 60),Z7278,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,Z7676,(R u1 Z43 1)⟩,⟨Z993,(R (R (R Z4782 u62 62) u72 72) u126 126),Z993,Z993⟩,⟨Z1877,(R (R Z5759 u62 62) u126 126),Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R Z6504 u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3665,Z258,Z258⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5010 u62 62) u126 126),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2050,Z6002,Z2050,Z2050⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z6732 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z483,Z3864,Z483,Z483⟩,⟨(R u91 Z1388 91),(R Z5201 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2221 43),Z6162,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2884,(R (R Z6931 u16 16) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z660 109),(R Z4312 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1669,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1669,Z1669⟩,⟨(R u45 Z2333 45),Z6332,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3229,(R (R Z7324 u16 16) u95 95),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7768 u64 64),(R u1 Z91 1)⟩,⟨Z1009,(R Z4837 u72 72),Z1009,Z1009⟩,⟨(R u45 Z1904 45),Z5797,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),Z6562,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z304,Z3712,Z304,Z304⟩,⟨Z1254,(R (R Z5056 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2066,Z6036,Z2066,Z2066⟩,⟨Z2801,Z6781,Z2801,Z2801⟩⟩,⟨⟨Z512,(R (R Z3987 u72 72) u84 84),Z512,Z512⟩,⟨(R u60 Z1429 60),Z5270,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2238 107),Z6210,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2930 113),(R Z7062 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z774 u95 95),(R (R Z4547 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1749,(R Z5475 u22 22),Z1749,Z1749⟩,⟨Z2435,Z6380,Z2435,Z2435⟩,⟨Z3299,(R (R Z7375 u16 16) u95 95),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z160,Z3553,Z160,Z160⟩,⟨Z1093,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1093,Z1093⟩,⟨Z1962,Z5838,Z1962,Z1962⟩,⟨Z2647,Z6634,Z2647,Z2647⟩⟩,⟨⟨Z360,Z3767,Z360,Z360⟩,⟨Z1307,(R (R Z5087 u78 78) u84 84),Z1307,Z1307⟩,⟨Z2096,(R Z6072 u95 95),Z2096,Z2096⟩,⟨Z2830,(R Z6828 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z573,Z4100,Z573,Z573⟩,⟨(R u30 Z1474 30),(R (R (R (R Z5325 u22 22) u62 62) u84 84) u126 126),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2272 107),(R Z6254 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7181 u16 16),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4624,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5600,Z1782,Z1782⟩,⟨Z2486,Z6422,Z2486,Z2486⟩,⟨Z3327,Z7429,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R Z7443 u64 64),(R u1 Z7 1)⟩,⟨Z883,Z4678,Z883,Z883⟩,⟨(R u43 Z1801 43),Z5619,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),Z6432,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z166,Z3582,Z166,Z166⟩,⟨Z1128,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1128,Z1128⟩,⟨Z1981,(R (R Z5848 u62 62) u126 126),Z1981,Z1981⟩,⟨(R Z2675 u124 124),Z6648,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z372,Z3810,Z372,Z372⟩,⟨(R u30 Z1314 30),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2101 u72 72),Z6088,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2841,Z6843,Z2841,Z2841⟩⟩,⟨⟨Z589,(R (R Z4115 u62 62) u126 126),Z589,Z589⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5348 u84 84),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2299 45),(R Z6268 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7192,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7644 u95 95),(R u65 Z31 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4755 u72 72) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1859,(R (R Z5723 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2520 113),Z6470,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1181 87),(R Z4941 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z5972,Z2028,Z2028⟩,⟨(R u113 Z2718 113),Z6692,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3833,Z455,Z455⟩,⟨Z1342,(R Z5171 u78 78),Z1342,Z1342⟩,⟨Z2202,Z6130,Z2202,Z2202⟩,⟨Z2872,(R Z6885 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z615,Z4220,Z615,Z615⟩,⟨Z1588,(R Z5384 u84 84),Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z6300,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3121 45),(R Z7291 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R Z7687 u64 64),(R u65 Z64 65)⟩,⟨Z998,(R (R Z4792 u72 72) u84 84),Z998,Z998⟩,⟨Z1883,Z5774,Z1883,Z1883⟩,⟨(R u113 Z2553 113),Z6522,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3679,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1221,Z5023,Z1221,Z1221⟩,⟨Z2055,Z6010,Z2055,Z2055⟩,⟨Z2772,Z6762,Z2772,Z2772⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5207 u84 84),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2226 107),Z6178,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2890,(R Z6981 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R (R Z5413 u62 62) u84 84) u126 126),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),(R Z6346 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,(R Z7341 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z7818,(R u65 Z118 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z4866 u62 62) u72 72) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z5809 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R Z6608 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z318,Z3735,Z318,Z318⟩,⟨(R Z1280 u27 27),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2075,Z6048,Z2075,Z2075⟩,⟨(R Z2813 u23 23),Z6794,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4041 u62 62) u72 72) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1434 u27 27),(R (R Z5283 u62 62) u126 126),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2244 43),Z6222,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u60 Z2949 60),Z7131,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z813,(R (R Z4582 u62 62) u126 126),Z813,Z813⟩,⟨Z1769,(R Z5487 u22 22),Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z6390,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7383 u16 16),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7478 u64 64),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),(R (R Z4704 u62 62) u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),Z5633,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3601,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1137,(R Z4908 u78 78),Z1137,Z1137⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R (R Z2679 u84 84) u124 124),Z6662,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3816,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1319 30),(R Z5121 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6098 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z6858 u95 95),Z2850,Z2850⟩⟩,⟨⟨Z597,(R Z4124 u78 78),Z597,Z597⟩,⟨(R Z1518 u95 95),(R Z5364 u84 84),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2308 45),(R Z6276 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7233,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,Z7650,(R u1 Z36 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4760 u72 72) u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1866,Z5737,Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z6480,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3639,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),(R Z4960 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2041,Z5982,Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z6702,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z470,Z3854,Z470,Z470⟩,⟨Z1349,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1349,Z1349⟩,⟨Z2206,Z6142,Z2206,Z2206⟩,⟨Z2877,(R Z6918 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4248 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R Z7297 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7742 u95 95),(R u65 Z68 65)⟩,⟨Z1002,(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),Z1002,Z1002⟩,⟨Z1887,(R (R Z5781 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6540 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3684,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5040 u62 62) u126 126),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2059,Z6018,Z2059,Z2059⟩,⟨(R Z2781 u126 126),(R (R Z6771 u16 16) u95 95),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨(R (R u91 Z1411 91) u95 95),Z5241,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2230 107),Z6188,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2898 49),(R Z7021 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4461 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5437 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6356,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3248,(R Z7357 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R Z7842 u64 64),(R u65 Z130 65)⟩,⟨(R Z1068 u23 23),(R Z4870 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6618 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3759,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,(R (R Z5079 u78 78) u84 84),Z1286,Z1286⟩,⟨Z2080,Z6056,Z2080,Z2080⟩,⟨Z2818,Z6808,Z2818,Z2818⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4048 u72 72),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1451,(R (R Z5301 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6236 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z2982,Z7160,Z2982,Z2982⟩⟩,⟨⟨(R Z826 u78 78),Z4592,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1774,(R Z5495 u22 22),Z1774,Z1774⟩,⟨Z2479,Z6402,Z2479,Z2479⟩,⟨Z3318,(R (R Z7391 u16 16) u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,Z7526,(R u65 Z22 65)⟩,⟨Z928,(R (R Z4715 u62 62) u126 126),Z928,Z928⟩,⟨Z1840,(R (R Z5641 u62 62) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2510 113),(R Z6448 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3608,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1144,(R Z4915 u78 78),Z1144,Z1144⟩,⟨Z1994,(R (R Z5871 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z6674,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1324 30),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2155,(R Z6108 u16 16),Z2155,Z2155⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩,⟨⟨Z605,(R Z4166 u78 78),Z605,Z605⟩,⟨(R u30 Z1531 30),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2312 45),(R Z6286 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7251,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R Z7663 u95 95),(R u1 Z40 1)⟩,⟨Z990,(R (R Z4769 u22 22) u72 72),Z990,Z990⟩,⟨Z1873,(R (R Z5752 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R Z6490 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3654,Z244,Z244⟩,⟨(R u87 Z1197 87),Z4985,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2047,Z5992,Z2047,Z2047⟩,⟨(R Z2755 u62 62),(R Z6715 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,⟨(R Z1356 u94 94),(R Z5197 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2214 43),Z6156,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2881,(R Z6926 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1636 30),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2329,Z6326,Z2329,Z2329⟩,⟨(R Z3153 u126 126),(R (R Z7312 u16 16) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7759,Z87⟩,⟨Z1006,(R (R Z4809 u22 22) u72 72),Z1006,Z1006⟩,⟨(R u45 Z1892 45),Z5791,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3707,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u87 Z1236 87),Z5046,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,(R Z6026 u64 64),Z2063,Z2063⟩,⟨Z2792,(R Z6777 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z509,(R (R Z3980 u72 72) u78 78),Z509,Z509⟩,⟨(R u60 Z1426 60),Z5259,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2235 107),(R Z6204 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),(R Z7052 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨Z1731,(R Z5460 u22 22),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6372 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3262 u95 95),(R (R Z7372 u16 16) u95 95),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨Z157,Z3547,Z157,Z157⟩,⟨Z1077,(R Z4879 u72 72),Z1077,Z1077⟩,⟨Z1956,(R (R Z5830 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u60 Z2633 60),(R (R Z6626 u64 64) u95 95),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z356,Z3763,Z356,Z356⟩,⟨(R u91 Z1293 91),(R (R Z5083 u78 78) u84 84),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2087,Z6062,Z2087,Z2087⟩,⟨(R u87 Z2822 87),Z6823,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4080,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u30 Z1468 30),(R (R Z5312 u62 62) u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6248 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7176 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R (R (R Z5504 u22 22) u62 62) u126 126),Z1779,Z1779⟩,⟨Z2483,Z6412,Z2483,Z2483⟩,⟨Z3324,Z7401,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,Z7576,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R Z4745 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,(R (R Z5652 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z6456,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1175 87),Z4931,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,Z5962,Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1335,Z1335⟩,⟨Z2178,Z6116,Z2178,Z2178⟩,⟨Z2867,(R Z6873 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z610,(R (R (R Z4184 u62 62) u78 78) u126 126),Z610,Z610⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R Z5378 u84 84),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u109 Z2316 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7280,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R Z7677 u64 64),(R u1 Z44 1)⟩,⟨Z994,(R Z4783 u72 72),Z994,Z994⟩,⟨Z1878,(R (R Z5766 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3671,Z262,Z262⟩,⟨Z1201,Z5011,Z1201,Z1201⟩,⟨Z2051,Z6005,Z2051,Z2051⟩,⟨(R (R Z2760 u22 22) u62 62),Z6742,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨(R u91 Z1389 91),(R Z5202 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2222 43),(R Z6166 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,Z6934,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z663 109),(R Z4320 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1670,(R Z5407 u84 84),Z1670,Z1670⟩,⟨(R u45 Z2334 45),Z6334,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),(R Z7333 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R Z7797 u95 95),(R u1 Z92 1)⟩,⟨Z1012,(R Z4849 u72 72),Z1012,Z1012⟩,⟨(R u45 Z1905 45),Z5798,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2587 49),(R Z6566 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z3715,Z305,Z305⟩,⟨(R Z1275 u27 27),(R (R Z5057 u78 78) u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2067,(R Z6037 u16 16),Z2067,Z2067⟩,⟨Z2804,Z6783,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z516 43),(R Z4010 u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1430,Z5271,Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6214,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R Z7063 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z4548 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1754,(R (R (R Z5479 u22 22) u62 62) u126 126),Z1754,Z1754⟩,⟨(R Z2456 u64 64),Z6382,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3300,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z161,Z3555,Z161,Z161⟩,⟨Z1122,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1122,Z1122⟩,⟨Z1963,Z5839,Z1963,Z1963⟩,⟨(R u60 Z2648 60),Z6638,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z363,Z3769,Z363,Z363⟩,⟨(R u30 Z1308 30),(R (R Z5091 u22 22) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2097 u72 72),Z6074,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2831 87),Z6829,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z579,Z4104,Z579,Z579⟩,⟨(R u30 Z1475 30),(R Z5341 u84 84),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2273 107),(R Z6256 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R Z7185 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4644 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5602,Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z6424,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7430,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35784 ok35784)
