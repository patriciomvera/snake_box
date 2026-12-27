import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 113261777895476) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532535098123534344) (lf 14966620196) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132507057873069) (lf 1044928582776586282) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (node (lf 127554691580068) (lf 1080958479173025822) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135043605) (lf 1044951123972915250) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 130852890460196) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431687) (lf 1144021518340046878) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171285) (lf 9372026958916594040896) (lf 7852171285) (lf 7852171285)) (node (lf 6510321749) (lf 720654014831771656) (lf 6510321749) (lf 6510321749)) (node (lf 141304224768237) (lf 140753058463800) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10268893331) (lf 11543969816) (lf 10268893331) (lf 10268893331)) (node (lf 8523341879) (lf 122605076414478) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1098955282677432332) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 112163071557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 14966636582) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 129753110380600) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 900827137522073616) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 954857690277511208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 974931) (lf 130856849883192) (lf 974931) (lf 974931)) (node (lf 16980549813) (lf 9002866883166711824422) (lf 16980549813) (lf 16980549813))) (node (node (lf 26939175837705) (lf 954870336271843392) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 116007603994632) (lf 65424767508519) (lf 65424767508519)) (node (lf 778271) (lf 738665108900970504) (lf 778271) (lf 778271)) (node (lf 141304358985967) (lf 17181769832) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 84628054252196339615170568) (lf 927836091439497240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592305) (lf 950350790772703252) (lf 4362592305) (lf 4362592305)) (node (lf 16040911047) (lf 107761669537806) (lf 16040911047) (lf 16040911047)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 123158993305676) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 14966669354) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485263) (lf 16375873652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 130854635782286) (lf 8265069178910537269288) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023575) (lf 140751649882174) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 127550328602672) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 98965710602256) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 140751649439752) (lf 35737953558581) (lf 35737953558581)) (node (lf 827427) (lf 1071931485487235080) (lf 827427) (lf 827427)) (lf 17249067233)) (node (node (lf 86871821664394) (lf 116558836432926) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412161093) (lf 1062972117538930708) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 9002749779680795328532) (lf 16175145189) (lf 16175145189)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 139654083887216) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 1826864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792527921200) (lf 1071946878650023972) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 918828891447050372) (lf 16107724912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100067639189650) (lf 1008922876307046484) (lf 100067639189650) (lf 100067639189650)) (node (lf 1827037) (lf 1062977069569114216) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1098976173398360114) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 8855193839290336739344) (lf 117110136283283) (lf 117110136283283)) (node (lf 352283) (lf 14966423564) (lf 352283) (lf 352283)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 139649252048936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1728672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 801730904363253796) (lf 16846266603) (lf 16846266603)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 138550545711156) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 1098994318561935396) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 1310768) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001325701) (lf 3441023) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 7084369466302363254814) (lf 1400875) (lf 1400875)) (node (lf 134705007206597) (lf 1071979318806954034) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781798452) (lf 855775192826642470) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671480971) (lf 1008913530189774888) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 116010422886450) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369941) (lf 81372987424776) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 127556100358206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671546515) (lf 109961363914776) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 9530138638) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074085041038983332) (lf 87970460073998) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682362613892) (lf 131954281152576) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634004080183119200394) (lf 1062972118746890278) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929871) (lf 882809991307231294) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2885804043) (lf 1144021517400522768) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 7084360464600666636328) (lf 11476983951) (lf 11476983951)) (node (lf 974919) (lf 17181696056) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 1153019372550635562) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225005488064790536) (lf 1135017070347386952) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105015642841255) (lf 950367282642059272) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826975) (lf 1153011673687425032) (lf 1826975) (lf 1826975)) (node (lf 140204578889919) (lf 17181868148) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84122774184073) (lf 1135001674298916888) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744801) (lf 122605479002132) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266164902) (lf 738678309751390228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 116562057658446) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 1099000916034355242) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 1099008062188847212) (lf 17114718439) (lf 17114718439))) (node (node (lf 1207006482449645572) (lf 1409091) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 62125695639569) (lf 9371900844932887904296) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385241) (lf 1062972120760156228) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 17180327984) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1004384090159480844) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 9127264264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358772929)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 140751649538068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 7010564470111323176980) (lf 15638241449) (lf 15638241449)) (lf 3424553))) (node (node (node (lf 22541129293829) (lf 3178869) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 130856849883184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419347177) (lf 8781451909986754379812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789811215) (lf 17047249022) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053122240658) (lf 9371810780636921724982) (lf 133053122240658) (lf 133053122240658)) (node (lf 1810587) (lf 1099005867393450088) (lf 1810587) (lf 1810587)) (node (lf 16980599027) (lf 17181327410) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136283269) (lf 819749699845537808) (lf 117110136283269) (lf 117110136283269)) (node (lf 1024065) (lf 1098994316951322636) (lf 1024065) (lf 1024065)) (node (lf 7852630117) (lf 78074720927756) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 106113677910169) (lf 13423181896) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 130856850292846) (lf 5302198343) (lf 5302198343)) (node (lf 16040943819) (lf 1098968479770247204) (lf 16040943819) (lf 16040943819)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 10773348927599102173218) (lf 112162400469046) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1044945627757707400) (lf 950357389050527782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057627309) (lf 97867272749106) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110512261177481) (lf 878285499884830736) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 990909030104334484) (lf 122608700391480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549875) (lf 140748628820006) (lf 16980549875) (lf 16980549875))) (node (node (lf 113810124955783) (lf 878307492533633076) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152566751380) (lf 116009215262728) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980386013) (lf 801728703729385480) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 8707908142365311565886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 1062965520066510862) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927719) (lf 7010510423617259749390) (lf 7449927719) (lf 7449927719)) (lf 3457297))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 113263120072776) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928551661581) (lf 1099000915765919782) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 1098982773421408318) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11476770955) (lf 107213927677976) (lf 11476770955) (lf 11476770955)) (node (lf 16040419471) (lf 7084369471799921393704) (lf 16040419471) (lf 16040419471)) (node (lf 1728711) (lf 14966833214) (lf 1728711) (lf 1728711)) (node (lf 9298262528114529304756) (lf 1153025969620500522) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88520417976457) (lf 1080987068958376032) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642742935) (lf 14966390792) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818524) (lf 91268592222216) (lf 193520556818524) (lf 193520556818524)) (lf 9445881521099197104318)) (node (node (lf 87971199107220) (lf 92369580261406) (lf 87971199107220) (lf 87971199107220)) (node (lf 140750441922720) (lf 950363984912433172) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282160193960349040680) (lf 882793497827508244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522847))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 123159530176596) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 14160429104) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 7010510435711887654948) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155862660448272) (lf 1080962878159061044) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 761931) (lf 15570985064) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 15570108464) (lf 17248985321) (lf 17248985321))) (node (node (lf 46730922074131) (lf 131951059927056) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953443865) (lf 122604942131212) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 104462731952136) (lf 1876163) (lf 1876163)) (lf 141304224686305)) (node (node (lf 88521357615247) (lf 105564391079976) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342661) (lf 122606956314666) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638012073) (lf 1098959680723943444) (lf 15638012073) (lf 15638012073)) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 8855193846986918133790) (lf 57728185999369) (lf 57728185999369)) (node (lf 696403) (lf 17181696048) (lf 696403) (lf 696403)) (node (lf 140753663541480) (lf 11006312484) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961593097067841052682) (lf 878301993499017246) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3557187605) (lf 7822320312737077985344) (lf 3557187605) (lf 3557187605)) (node (lf 1728715) (lf 1099008065611399276) (lf 1728715) (lf 1728715)) (node (lf 1144052860663513322) (lf 1098982770468175928) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 954862087049461892) (lf 1144008873016803344) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 122606285078542) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 10738565132) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 123708011454623) (lf 15033794656) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 122606552743972) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 11141382182) (lf 1941613) (lf 1941613)) (lf 3244349)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 131953610063926) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 1004407181648838694) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 1098976176351641650) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454313395251101828) (lf 810727101253836816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 9298023791147809767454) (lf 130303739125901) (lf 130303739125901)) (node (lf 729159) (lf 127558314950712) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 1044926379994841126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 954870335600754742) (lf 1187857) (lf 1187857)) (node (lf 34638441930803) (lf 950350789967396872) (lf 34638441930803) (lf 34638441930803)) (node (lf 1135030266232471756) (lf 10738532360) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14093884496544902398014) (lf 130855037943876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48932092846101) (lf 774706007527112728) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325151) (lf 140751649488910) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 97866064740366) (lf 16577798375) (lf 16577798375)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 138551887888456) (lf 15503532199) (lf 15503532199)) (node (lf 130305886871749) (lf 122606955462698) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 140750643003460) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 900827138058944536) (lf 13624270987) (lf 13624270987)) (node (lf 16040583311) (lf 8855301938875533361192) (lf 16040583311) (lf 16040583311)) (node (lf 2023647) (lf 1071972722542493758) (lf 2023647) (lf 2023647)) (node (lf 2023667) (lf 11945787440) (lf 2023667) (lf 2023667))) (node (node (lf 87970662170764) (lf 83572547584016) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161174) (lf 1062972116733624328) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564941984) (lf 74770549178376) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002353)) (node (node (lf 1269787) (lf 105563719991326) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 14161182740) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 6567779561946705330196) (lf 132506789404873) (lf 132506789404873)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 131956428636256) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 116011630624816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722695729) (lf 90163711967268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 14228676692) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617462112403) (lf 1080969475228827712) (lf 100617462112403) (lf 100617462112403)) (node (lf 1007691) (lf 15973736558) (lf 1007691) (lf 1007691)) (node (lf 17181884648) (lf 2097200) (lf 17181884648) (lf 17181884648))) (node (node (lf 10182981059645083369476) (lf 6715371526736136437776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 1004407179904008204) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 17248952513)) (node (node (lf 105014166282383) (lf 116559507521576) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 14966587448) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 17181081620) (lf 7315742763) (lf 7315742763)) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 918828892587393054) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728659) (lf 1004407182454145074) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 140748494667812) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 954870333990141982) (lf 9731956875) (lf 9731956875)) (node (lf 7852204085) (lf 8265096213702441074752) (lf 7852204085) (lf 7852204085)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131)) (node (lf 8389566557) (lf 140750642249784) (lf 8389566557) (lf 8389566557))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 1004396184921784334) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241477) (lf 855760899175481356) (lf 15638241477) (lf 15638241477)) (lf 3227913)) (node (node (lf 123708011454609) (lf 100067638165556) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 950363985986175012) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144652) (lf 801734202898137130) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 8265006124671624741008) (lf 116560312827956) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12101532535098123517960) (lf 1044951123033391140) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104127639757) (lf 97867272699952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 1135001674701570078) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632900) (lf 1044957721042681906) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 134151425392676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671497359) (lf 878301994170105896) (lf 10671497359) (lf 10671497359)) (node (lf 64324987297813) (lf 9372081002112122585152) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 7010402333927667777544) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 140753863868472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671562903) (lf 98966247473176) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 950363984509779982) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 113262583201856) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 1044951123167608870) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 130852622024760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303820) (lf 1080958479844114472) (lf 129753983303820) (lf 129753983303820)) (node (lf 679959) (lf 134154579509304) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 127554489745446) (lf 16443547861) (lf 16443547861))) (node (node (lf 1224988445433233416) (lf 1008913531800387648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34638307680295) (lf 122604673761288) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843423) (lf 738665109437841416) (lf 1843423) (lf 1843423)) (node (lf 141304358985919) (lf 130857722298476) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10330573028832560988168) (lf 954857689203769368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356228145) (lf 1004393986301149204) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 15503515783) (lf 131955086458956) (lf 15503515783) (lf 15503515783)) (node (lf 130305886822541) (lf 1044957720505810986) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 2097312) (lf 17114718443) (lf 17114718443))) (node (node (lf 1206973497100812292) (lf 13087522846) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130854635749518) (lf 9298086847040151207976) (lf 130854635749518) (lf 130854635749518)) (node (lf 1108007568218308758) (lf 140752455188542) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16577880247) (lf 129749620293680) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 100065222246416) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 140752454746120) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 140746615554056) (lf 876647) (lf 876647)) (lf 17249067201)) (node (node (lf 1302559) (lf 123155906297886) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1071972719723921428) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 1153011674492731412) (lf 132506789388489) (lf 132506789388489)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 139654889193596) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 127558314950704) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 140748494602276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053122248883) (lf 1135039059036438640) (lf 133053122248883) (lf 133053122248883)) (node (lf 1810643) (lf 1062977070374420584) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 140749434191922) (lf 1040507) (lf 1040507))) (node (node (lf 99516071190661) (lf 9297915697060171284496) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007659) (lf 1044951121422778380) (lf 1007659) (lf 1007659)) (node (lf 7315726437) (lf 1153055654153191432) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 12081004596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1826976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726091) (lf 90170691354660) (lf 15906726091) (lf 15906726091)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 139650057355316) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 140752454975524) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 127554087092272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (node (lf 7181000715) (lf 9297978755151535980574) (lf 7181000715) (lf 7181000715)) (node (lf 121510330671253) (lf 116011227922488) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 11140464678) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 113810124955787) (lf 1144021519011135528) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 1004379691844468744) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369933) (lf 8559955857719852957704) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975724) (lf 129755123646526) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159251) (lf 112160387203096) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 14161133582) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 87970460139534) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049348) (lf 138551351017536) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 1071972720931880998) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 12751994942) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (node (lf 16040419495) (lf 7822230227550390878248) (lf 16040419495) (lf 16040419495)) (node (lf 581655) (lf 950367286265937982) (lf 581655) (lf 581655)) (node (lf 139104664461493) (lf 882798990016839722) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841239) (lf 9127485448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 747672308155727880) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 1153052362329145452) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88520954929289) (lf 1144008873553674264) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953567392) (lf 950357387842568212) (lf 12953567392) (lf 12953567392)) (node (lf 1908841) (lf 87970862727188) (lf 1908841) (lf 1908841)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 123159127523406) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 140752455024682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 140753327358060) (lf 16040911055) (lf 16040911055))) (node (node (lf 1207006482650996740) (lf 1597612) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 62126769446929) (lf 8855446054063609479208) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288969) (lf 1098994320709419076) (lf 6510288969) (lf 6510288969)) (node (lf 17249001717) (lf 12751192112) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 122606285062156) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 1044909887320424456) (lf 1892581) (lf 1892581)) (lf 17249050865)) (node (node (lf 10551960982613777367054) (lf 11544100904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 122606553661476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145161) (lf 9002812830075578630164) (lf 16175145161) (lf 16175145161)) (lf 3162411))) (node (node (node (lf 22541666230281) (lf 3195253) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 7600815249972386922526) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 134154579509296) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 9002812838871671652388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43432789794827) (lf 878294296917508126) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 9298086854736732602422) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 140753059340392) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 882809985133166648) (lf 16980599019) (lf 16980599019))) (node (node (lf 810731505810817156) (lf 864785696119324688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1024053) (lf 1099000914021089292) (lf 1024053) (lf 1024053)) (node (lf 7315693637) (lf 1152999579327774732) (lf 7315693637) (lf 7315693637)) (lf 3285391)) (node (node (lf 123705863954585) (lf 13691617356) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899528711) (lf 17181597856) (lf 4899528711) (lf 4899528711)) (node (lf 16040943787) (lf 140748495519780) (lf 16040943787) (lf 16040943787)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 113261912113206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127556839325832) (lf 116009617260582) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590605) (lf 855781796473192498) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261243017) (lf 13087408144) (lf 110512261243017) (lf 110512261243017)) (node (lf 128654404575370) (lf 7600923336363444011038) (lf 128654404575370) (lf 128654404575370)) (node (lf 1098999269653364884) (lf 1728568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 855775192826708006) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892706439) (lf 1144021519816441908) (lf 13892706439) (lf 13892706439)) (node (lf 1098977826827436180) (lf 122606285029384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 87970057486344) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609204256988) (lf 9003056047545201262654) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6715326495144419672198) (lf 131951596797976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 1062972117136277518) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 855761998687109134) (lf 7986798631) (lf 7986798631)) (lf 3522833))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 116561655005256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601153092) (lf 140751649685542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203907735787) (lf 140750240350270) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 9371765736944066543656) (lf 12819161231) (lf 12819161231)) (node (lf 2023635) (lf 1044951124778221630) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 107763548586026) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 1144037463741677664) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802505322663) (lf 1044951121154342920) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818520) (lf 8560036922513145774088) (lf 193520556818520) (lf 193520556818520)) (lf 9445881518900173848766)) (node (node (lf 84122707067016) (lf 11544018974) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922720) (lf 1004407180440879124) (lf 140750441922720) (lf 140750441922720)) (node (lf 108807456308923179341512744) (lf 10738630676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 131955623329876) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 14965735472) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 91270471270436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155863667154960) (lf 1135006073687605300) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1007709) (lf 15839420524) (lf 1007709) (lf 1007709)) (node (lf 140753999134952) (lf 15838576688) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 46730922074117) (lf 138548129792016) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511056563710617616424) (lf 950357387305697292) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351)) (lf 141304224686273)) (node (node (lf 105014166282395) (lf 109962437656616) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 14966587440) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 140747420925972) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 9297915704756752678942) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1745107) (lf 116010422566962) (lf 1745107) (lf 1745107)) (node (lf 140753663525096) (lf 1044925280483213348) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9961593097067841052678) (lf 878307491057238046) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7852171315) (lf 8265060184905422045248) (lf 7852171315) (lf 7852171315)) (node (lf 2056403) (lf 1099008066416705644) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 13153894456) (lf 2072701) (lf 2072701))) (node (node (lf 954862087250813060) (lf 7084360451406527102992) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592311) (lf 950349690858405902) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 1044923083876270092) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 106113677861009) (lf 16107536496) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503843527) (lf 950357388916310052) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930661) (lf 1044926383753330726) (lf 68727060930661) (lf 68727060930661)) (lf 3277117)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 138550679928886) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996939) (lf 950367284655325222) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368016167116) (lf 104464342564920) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7379454317793297612932) (lf 878300893047848976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 9371810767442782191646) (lf 130303739076749) (lf 130303739076749)) (node (lf 974937) (lf 129756532932664) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 140748628885542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9346855575561) (lf 1008913531129298998) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1004393985495842824) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 1044923083607834632) (lf 794719) (lf 794719)) (node (lf 14093884496544365527102) (lf 17181474884) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330428896601853558792) (lf 9297870665461944008728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1144019871287656606) (lf 140752454795278) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638257863) (lf 855761998687174670) (lf 15638257863) (lf 15638257863)) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 139651399532616) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713566560397) (lf 1004407181917274154) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 15570567272) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 11476885643) (lf 11476885643)) (node (lf 104465014505614) (lf 9298023796645367906344) (lf 104465014505614) (lf 104465014505614)) (node (lf 1826967) (lf 1071979319612260414) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 104457765847088) (lf 2089207) (lf 2089207))) (node (node (lf 87970662170760) (lf 86871082516496) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107986125593821334) (lf 1071972718918615048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668512) (lf 855758700152225800) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002337)) (node (node (lf 253979) (lf 109961766567966) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 1044951121959649300) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 738671706507608084) (lf 132506789404841) (lf 132506789404841)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322848423038629232654) (lf 122608700391472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 855774093315014692) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774698310208405636) (lf 15033172003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 954875282731991116) (lf 133602945179827) (lf 133602945179827)) (node (lf 614427) (lf 16376291444) (lf 614427) (lf 614427)) (node (lf 17181868264) (lf 1062977062656868400) (lf 17181868264) (lf 17181868264))) (node (node (lf 10182981059645284720644) (lf 7084306408210998558736) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 516139) (lf 950367282910494732) (lf 516139) (lf 516139)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (lf 17248821441)) (node (node (lf 105014032031887) (lf 123156577386536) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 116011228725310) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960491) (lf 747687708834709540) (lf 7449960491) (lf 7449960491)) (lf 3244337))) (node (node (node (lf 110510650499207) (lf 3375485) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 927836091842150430) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 950367285460631602) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9002866882067200196644) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864341) (lf 8855392024062220468288) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056347) (lf 7010393326728413020168) (lf 2056347) (lf 2056347)) (node (lf 8389501021) (lf 15570108472) (lf 8389501021) (lf 8389501021))) (node (node (lf 2080563219) (lf 9298239956233342550032) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956087) (lf 122605076348942) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241445) (lf 9395634188) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 864779649745617040) (lf 105565196386356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259970569) (lf 1004407181514620964) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 93469226237994) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 123157382692916) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595147973) (lf 1044957720103157796) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 10737877040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 127554691580040) (lf 1144008873956327454) (lf 127554691580040) (lf 127554691580040)) (node (lf 102762089264516544363790356) (lf 1062965522482430002) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 17181212708) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 878307491728326696) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517816152213) (lf 9298113888429124780108) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 78074452492296) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 107764890763326) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 1004407180038225934) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631073957) (lf 116561118134336) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15772278987) (lf 1044957720237375526) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007367613317292) (lf 134151156957240) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 129753983254668) (lf 1135001675372658728) (lf 129753983254668) (lf 129753983254668)) (node (lf 778311) (lf 134155384815672) (lf 778311) (lf 778311)) (node (lf 16443547829) (lf 17181229094) (lf 16443547829) (lf 16443547829))) (node (node (lf 1225005488064806924) (lf 1135014321366990912) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93696104730989123407855638) (lf 950363984107126792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 90169080578056) (lf 1827023) (lf 1827023)) (node (lf 141304358953151) (lf 17181802604) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10330573028832560971784) (lf 1008900884732313624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543153) (lf 1004396185324437524) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 134149948997646) (lf 16577781927) (lf 16577781927)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 138552156323916) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306960629901) (lf 1062972119015325738) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 1062977066146562152) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797105876965343236) (lf 13087604776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 9371873823335123632168) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 14161576004) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 130849266139184) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1004380791624548364) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 97865662087176) (lf 942183) (lf 942183)) (lf 141304358904033)) (node (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 1098994317488193556) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789388457) (lf 9932505108) (lf 132506789388457) (lf 132506789388457)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 6641584558137745408030) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 129756532932656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419363565) (lf 801730897383931940) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 17046683683) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849682) (lf 7822284277342989189172) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1810635) (lf 1071984268823871592) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 9002866889763781591090) (lf 1007731) (lf 1007731))) (node (node (lf 117108257235077) (lf 9371702673355143708688) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532353863706) (lf 1044957718492545036) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 7852597349) (lf 720654015100207116) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 12215222326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 129757338665068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726059) (lf 11007164452) (lf 15906726059) (lf 15906726059)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 105565330604086) (lf 417827) (lf 417827)) (node (lf 127556839325892) (lf 1004396186532397094) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091597) (lf 130852622024752) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 92919001391241) (lf 3506559) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130965958639626) (lf 9371765731446508404766) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 134704470204565) (lf 122608297689144) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 1044926379994775590) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 107215270019136) (lf 13892706443) (lf 13892706443)) (node (lf 99517749035156) (lf 950340894362599432) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101305045) (lf 765699906710355976) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606975708) (lf 130854635290686) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671546503) (lf 113259898847256) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 14966439950) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 10738581518) (lf 7449944167) (lf 7449944167)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1071979318001647654) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1044939577892864062) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 878288798956634136) (lf 9597722763) (lf 9597722763)) (node (lf 12819193999) (lf 8855247895680004816936) (lf 12819193999) (lf 12819193999)) (node (lf 974871) (lf 1004410481794383934) (lf 974871) (lf 974871)) (node (lf 139104664330421) (lf 1062942977796014122) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88520417992845) (lf 1144026468625399884) (lf 88520417992845) (lf 88520417992845)) (node (lf 100617327796375) (lf 14161084424) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348696) (lf 747672308692598792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106334)) (node (node (lf 88520954912905) (lf 7084360455804573614104) (lf 88520954912905) (lf 88520954912905)) (node (lf 17181450430) (lf 116008409301012) (lf 17181450430) (lf 17181450430)) (node (lf 62129453998121) (lf 87970862792724) (lf 62129453998121) (lf 62129453998121)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 138552290541646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097464460) (lf 116010422517808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718415) (lf 747687701318516772) (lf 17114718415) (lf 17114718415))) (node (node (lf 95117487743115) (lf 13087703092) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474381381648) (lf 9371954888128416448552) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510288921) (lf 1099000917779185732) (lf 6510288921) (lf 6510288921)) (node (lf 16577896681) (lf 140750239547440) (lf 16577896681) (lf 16577896681))) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 1004393985764278284) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 140746615619592) (lf 1925349) (lf 1925349)) (lf 17249050849)) (node (node (lf 86441664369572064459407374) (lf 98967321215016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 116009618112550) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145129) (lf 1153019371074240532) (lf 16175145129) (lf 16175145129)) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 7822176178857304195102) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 134155384815664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990184) (lf 1153019372147982372) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961376916589078724614) (lf 107213927727134) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3825639475) (lf 9298239977124063477814) (lf 3825639475) (lf 3825639475)) (node (lf 2056415) (lf 1071986467847127148) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 1044939574134423608) (lf 17114816755) (lf 17114816755))) (node (node (lf 954846693886673028) (lf 918828891647868944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389140533) (lf 140752454778892) (lf 8389140533) (lf 8389140533)) (node (lf 7315693605) (lf 87970325856268) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 106113677910161) (lf 13825835086) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 950350791846445092) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 91270202916902) (lf 16846250155) (lf 16846250155)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 116560447045686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127556839309448) (lf 122606687027238) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590573) (lf 11946688562) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6198790635083801870468) (lf 878288798419763216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 8265006123018195828766) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 1826872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 882796790993584166) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892837519) (lf 878307492667850806) (lf 13892837519) (lf 13892837519)) (node (lf 134152566636692) (lf 950349690455752712) (lf 134152566636692) (lf 134152566636692)) (node (lf 16980353237) (lf 855771899257929736) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 1153051259730493502) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 1071972719321268238) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 9529851918) (lf 6912794663) (lf 6912794663)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 12282306727) (lf 123158724870216) (lf 12282306727) (lf 12282306727)) (node (lf 12249052438445024641036) (lf 140752454991910) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194347) (lf 13154648132) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403045515) (lf 878301993096364056) (lf 10403045515) (lf 10403045515)) (node (lf 16040583335) (lf 7527136365566029725736) (lf 16040583335) (lf 16040583335)) (node (lf 1728663) (lf 1044957721847988286) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 127554758180906) (lf 8523800691) (lf 8523800691))) (node (node (lf 720655664502898824) (lf 1144046259834699888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855784546461073558) (lf 1044957718224109576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589668572) (lf 1153012773199069192) (lf 140752589668572) (lf 140752589668572)) (lf 9408965512754617893054)) (node (node (lf 87971199107208) (lf 98966650126366) (lf 87971199107208) (lf 87971199107208)) (node (lf 17181450400) (lf 950367283447365652) (lf 17181450400) (lf 17181450400)) (node (lf 13282128667113555558440) (lf 1044923084413141012) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556295) (lf 116011227922480) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946225) (lf 8560036937906308562980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112709673787525) (lf 13691805772) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1080963977670688822) (lf 1466419) (lf 1466419)) (node (lf 761883) (lf 15839518828) (lf 761883) (lf 761883)) (node (lf 17181884660) (lf 15972810800) (lf 17181884660) (lf 17181884660))) (node (node (lf 46732801155093) (lf 139647641436176) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710617616408) (lf 116007872430092) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990887) (lf 1153029265873731592) (lf 1990887) (lf 1990887)) (lf 141304224555201)) (node (node (lf 88521357582479) (lf 112161460944936) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 122607493185586) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 1153025968144105492) (lf 1925227) (lf 1925227)) (lf 3326251))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 9371702681051725103134) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 122607492333618) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 1071946878650089508) (lf 1990771) (lf 1990771))) (node (node (lf 9961593097067773902854) (lf 900827138461597726) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825639461) (lf 9298077853035035983936) (lf 3825639461) (lf 3825639461)) (node (lf 1728667) (lf 140753461993582) (lf 1728667) (lf 1728667)) (node (lf 8389615733) (lf 1044942872669356088) (lf 8389615733) (lf 8389615733))) (node (node (lf 1237015) (lf 7527082309176361648144) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 950350790370050062) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 123705863905425) (lf 16912842876) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165191) (lf 116009483042852) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930637) (lf 140748629737510) (lf 68727060930637) (lf 68727060930637)) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 139650191573046) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302214667) (lf 1004410480183771174) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007368016167084) (lf 1310776) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793767399558) (lf 878301992559493136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119165653132) (lf 9372080983420424912926) (lf 95119165653132) (lf 95119165653132)) (node (lf 729111) (lf 129757338239032) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 104464745218086) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175854093) (lf 1135014320695902262) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638441930791) (lf 122604673695752) (lf 34638441930791) (lf 34638441930791)) (node (lf 778319) (lf 140748226887688) (lf 778319) (lf 778319)) (node (lf 14093884494345342271550) (lf 129757942218856) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330573011789929414664) (lf 9297915701458217795608) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 116009215361044) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9529917454) (lf 15638257831) (lf 15638257831)) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 113263388508236) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 1004410480452206634) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114734831) (lf 15839002732) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624500363) (lf 954870333587488792) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782310) (lf 9371810772940340330536) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023623) (lf 1098994320306765886) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 107756703383600) (lf 2023655) (lf 2023655))) (node (node (lf 87970662154376) (lf 92368640737296) (lf 87970662154376) (lf 87970662154376)) (node (lf 1107989974220062870) (lf 1098994316682887176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 9127198728) (lf 843877) (lf 843877)) (lf 141304359002305)) (node (node (lf 10671579283) (lf 112160789856286) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 1044957719029415956) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 7010501419716539875348) (lf 15638257865) (lf 15638257865)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 679984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171696) (lf 11006246948) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 918813498284261508) (lf 15033172035) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602810945683) (lf 1144026467081896012) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007643) (lf 2097363) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 140753461166128) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 7527028265980833103888) (lf 99516071190675) (lf 99516071190675)) (node (lf 516123) (lf 1004410478438940684) (lf 516123) (lf 516123)) (node (lf 1990851) (lf 134149546344456) (lf 1990851) (lf 1990851)) (lf 141303419248833)) (node (node (lf 8191075032088930599054) (lf 131952670539816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 122608298491966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181262891) (lf 765702107344224292) (lf 7181262891) (lf 7181262891)) (lf 3359031))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 954857689606422558) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327403610133) (lf 1004410480989077554) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846348531) (lf 107763145932836) (lf 16846348531) (lf 16846348531))) (node (node (lf 87420906365063) (lf 1080971123556745246) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557072917) (lf 9298113881832055013440) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956932425629850) (lf 76974940848136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 16375513144) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080563207) (lf 86871619387416) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 950357387439915022) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443613413) (lf 140746883989516) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 1008894837821472912) (lf 109963242962996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12101532535098123534404) (lf 950367284521107492) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13429788193594314358860) (lf 855777398426681386) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3522881))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1062965521542905892) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 104464342564912) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 127554691563656) (lf 7084360459103108497438) (lf 127554691563656) (lf 127554691563656)) (node (lf 102762974726248130400632852) (lf 1071972721737187378) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 91263223595046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892722831) (lf 900827139132686376) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573477) (lf 9372026976508780085344) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820749) (lf 1152999579059339272) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 1153029269497610302) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282175639) (lf 105563317338136) (lf 12282175639) (lf 12282175639)) (node (lf 12953575607) (lf 950367283044712462) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 81373390077966) (lf 15369543845) (lf 15369543845)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284316102788) (lf 123158187999296) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13893197963) (lf 1062965521677123622) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 17181179960) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 6715425583125804515368) (lf 12819194023) (lf 12819194023)) (node (lf 778263) (lf 17181597752) (lf 778263) (lf 778263)) (node (lf 16443416757) (lf 11408900138) (lf 16443416757) (lf 16443416757))) (node (node (lf 1225005488064806920) (lf 1144021520621748288) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93696104730988573316399126) (lf 1004407179635572744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2089183) (lf 8560027915313891016712) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 17181818990) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88520954929301) (lf 1080958478770372632) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047669808) (lf 116008409235476) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15503777959) (lf 17181032462) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999046) (lf 139651667968076) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062970472097464516) (lf 1071979318270083114) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452495) (lf 1071984265401319528) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1207006482650996746) (lf 1409059) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 62126769446953) (lf 8855392010868080934952) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385289) (lf 1062965523690389572) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 134148203675696) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 109960827043856) (lf 10403111059) (lf 10403111059)) (node (lf 35737953558553) (lf 950340894631034892) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 855758700152291336) (lf 942187) (lf 942187)) (lf 141304358904001)) (node (node (lf 10551960982613777399830) (lf 138549069316126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1099000914557960212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 801722101290909716) (lf 15638241481) (lf 15638241481)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 6715371534432717832222) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 129757338239024) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419363561) (lf 7010564478907416199204) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 17043571204107) (lf 17046683715) (lf 17043571204107) (lf 17043571204107)) (node (lf 133052988022930) (lf 9371810779537410097204) (lf 133052988022930) (lf 133052988022930)) (node (lf 2056413) (lf 1099005866588143720) (lf 2056413) (lf 2056413)) (node (lf 17114833147) (lf 1153025970157371442) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136316053) (lf 810742500590780432) (lf 117110136316053) (lf 117110136316053)) (node (lf 532533) (lf 1071979316256817164) (lf 532533) (lf 532533)) (node (lf 7047258149) (lf 7010402336126691033100) (lf 7047258149) (lf 7047258149)) (lf 3227907)) (node (node (lf 88521357598865) (lf 12886310976) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 130856044986478) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 1044925284241702948) (lf 16846282987) (lf 16846282987)) (lf 3227961)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 109963377180726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 110514207752328) (lf 122606686961702) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091565) (lf 17181179952) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364932) (lf 116011630624824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101521842143284) (lf 1062940778772693030) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671480967) (lf 878301994975412276) (lf 10671480967) (lf 10671480967)) (node (lf 134152566751396) (lf 1004384089891045384) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305037) (lf 87970057420808) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606910172) (lf 17181425726) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282224791) (lf 116558433779736) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 1044957718626762766) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (lf 3375377))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 112163608428616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 51132458639373) (lf 1098994318696153126) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324303) (lf 1062953976402378814) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403029131) (lf 878294296514854936) (lf 10403029131) (lf 10403029131)) (node (lf 16040583339) (lf 9297969753449839362088) (lf 16040583339) (lf 16040583339)) (node (lf 103367511432038938879508502) (lf 14161526846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134705544077493) (lf 104465013653546) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520417992841) (lf 1144030866671910996) (lf 88520417992841) (lf 88520417992841)) (node (lf 135801968418983) (lf 9127583752) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348696) (lf 7010510420318724866056) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099733975230)) (node (node (lf 720660063086346376) (lf 9372080980121890029592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140750441922720) (lf 122605479067668) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282160193960349040712) (lf 855771900063236116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 139651802185806) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 122607492284464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017742) (lf 747687701855387684) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 13087719478) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369155863667154984) (lf 864790096044884020) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5973286937) (lf 140752455237700) (lf 5973286937) (lf 5973286937)) (node (lf 17249001705) (lf 13153894448) (lf 17249001705) (lf 17249001705))) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 116007872364556) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 7231979435594699227144) (lf 1990885) (lf 1990885)) (lf 17249050817)) (node (node (lf 88521357615255) (lf 100066832859176) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840344261) (lf 122606687879206) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789159081) (lf 9932570644) (lf 132506789159081) (lf 132506789159081)) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 17181597744) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 855774093315080228) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961593089371192508422) (lf 878300893987373086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187621) (lf 9372080996614564446262) (lf 3557187621) (lf 3557187621)) (node (lf 1826971) (lf 1071986468652433516) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 1062953972912341048) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087250813074) (lf 1080958478233501712) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 173731159212084) (lf 950340894765252622) (lf 173731159212084) (lf 173731159212084)) (node (lf 7852564549) (lf 87970325921804) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 123705863954577) (lf 14228488276) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 1004393987374891044) (lf 15503794375) (lf 15503794375)) (node (lf 9224444023324234301610) (lf 91270202982438) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 950363986120392742) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1071954578587369522) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379382255801213173892) (lf 878294295977984016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 8855301933377975222302) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 127557509644344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 11140530214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600770206283894702214) (lf 900827140072210486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 882793497022201864) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 1153055657777070142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31337759285257) (lf 139648178307096) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551833759) (lf 1071979316391034894) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040927463) (lf 140747018207246) (lf 16040927463) (lf 16040927463)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 131954818023496) (lf 11342766215) (lf 11342766215)) (node (lf 12249124504285601153036) (lf 122606955397162) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203907735783) (lf 1062957274937262148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 16040386703) (lf 7822284270745919422504) (lf 16040386703) (lf 16040386703)) (node (lf 1827015) (lf 1062972120357503038) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 17181261866) (lf 8523800631) (lf 8523800631))) (node (node (lf 79724123619464) (lf 1144052856904466556) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161190) (lf 1062965519663857672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709958095008) (lf 93467615510536) (lf 123709958095008) (lf 123709958095008)) (lf 17249067261)) (node (node (lf 87971199090824) (lf 100066161770526) (lf 87971199090824) (lf 87971199090824)) (node (lf 565315) (lf 1004410478975811604) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1098966279941685268) (lf 16175145191) (lf 16175145191)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 139652204838996) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556239) (lf 122608297689136) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913457) (lf 1153012775078117412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 13826023502) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1144014372453990454) (lf 3691421747) (lf 3691421747)) (node (lf 680011) (lf 15973638254) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 16375513136) (lf 16510779624) (lf 16510779624))) (node (node (lf 10182836929063844724740) (lf 6198817656675055681552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511056563710483300376) (lf 122604942196748) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547)) (lf 17248952545)) (node (node (lf 105014166282391) (lf 113260972589096) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907571875973) (lf 14161281080) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939)) (lf 3178801))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 819749700785061918) (lf 92919941079177) (lf 92919941079177)) (node (lf 1990867) (lf 950363986925699122) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 1098968476816965668) (lf 7852679219) (lf 7852679219))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639445) (lf 9371864829330008408128) (lf 3825639445) (lf 3825639445)) (node (lf 2056395) (lf 140753462091886) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 1062957271447273528) (lf 8389566573) (lf 8389566573))) (node (node (lf 2080579607) (lf 8855247882485865283600) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 1004393985898496014) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 7010510422517748121612) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 123708011454617) (lf 17047060606) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 122606552809508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 93469226172458) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)))) (node (node (node (node (lf 873778601320824964) (lf 3375445) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 125906229469349) (lf 109964048269376) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893214411) (lf 14161330214) (lf 13893214411) (lf 13893214411)) (node (lf 8855504637150434525356) (lf 127554087092280) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454317793767399556) (lf 878307490117713936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129753983303844) (lf 864785697729937448) (lf 129753983303844) (lf 129753983303844)) (node (lf 680007) (lf 130856044576824) (lf 680007) (lf 680007)) (node (lf 16980549845) (lf 8707718977986822127654) (lf 16980549845) (lf 16980549845))) (node (node (lf 26939175854089) (lf 1144021519950659638) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772698647) (lf 950357387037261832) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040479) (lf 6125057697579801018376) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 130857453863016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560988180) (lf 9371702677753190219800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592313) (lf 950349691261059092) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 1153025967741452302) (lf 16577847527) (lf 16577847527)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 12282290311) (lf 116561923440716) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629957) (lf 14161362986) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 15973220462) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 1135014318682636312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130853293572238) (lf 9298077839840896450600) (lf 130853293572238) (lf 130853293572238)) (node (lf 1630359) (lf 1099000917376532542) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 458800) (lf 2023607) (lf 2023607))) (node (node (lf 3422724115) (lf 11543904272) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1099000913752653832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1044909887320358920) (lf 876645) (lf 876645)) (lf 17249067249)) (node (node (lf 10671579275) (lf 113260301500446) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 1062965520469164052) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 90169885884436) (lf 15638257833) (lf 15638257833)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 138554572243056) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920488879339913230) (lf 1728560) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662138928) (lf 1044925280483147812) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 918828891648401546) (lf 15033983072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945163411) (lf 1008919577772163150) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608356753915930) (lf 2097375) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 1071954575231483954) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108257235091) (lf 8264898028930557345808) (lf 117108257235091) (lf 117108257235091)) (node (lf 417835) (lf 14161117196) (lf 417835) (lf 417835)) (node (lf 1089999768121016514) (lf 17180983304) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 9482770506746634698944)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 116011631378500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 90170691289124) (lf 16040960235) (lf 16040960235)) (lf 3424567))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919873962120) (lf 1008900885134966814) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045589) (lf 14161428530) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 1135014319085289502) (lf 9731956871) (lf 9731956871)) (node (lf 7852171301) (lf 9371900858127027437632) (lf 7852171301) (lf 7852171301)) (node (lf 1810525) (lf 1152998479547695112) (lf 1810525) (lf 1810525)) (node (lf 141304224768245) (lf 2097208) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 3691241495) (lf 92369177608216) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 116008006647822) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 9395699724) (lf 15906676933) (lf 15906676933)) (lf 3195149)) (node (node (lf 1008911880453079192) (lf 112162266251316) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101460469257547055112) (lf 14161313828) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104396091627) (lf 11409817642) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p35725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f402280411aa6342424086f91aae19a45968d3d1f6a25646ae847d008234240228d5309021be46ab83b7004200443c18d5f0de617f42c08b310ee2094c69886f50b3a174c1fc83c91006256c3b58d4510de0ca43458d510cea0d6c2af85e51a6d1dc602080450ee208844e647719542188428984968df30104022826d0df208844b646f9892a2aaa23ec5fd0b022a7c11482971a6e3e3c23e46f58b3a091c03080630bbb1b3c261447d815633f42fe8a9f052e34dc052820b0b0225646ae87831abe1bcc69e83a51a12009c1ad83611aa211f414687cb0ec61df43ca87d70192030c2158119023a346468285b50c36194433482cf04da355a2daccfd1a12009c7da855b0b6a11ec24083e51aa516d60ec83a902b606540fd447d9aa202ac67e8d09004e02944ac8d5d0f06357c37c86f50de617f42c085f11a7a0e947da8b2f1656150c2a385d50bb617746ad84df0cca1c9c416882f0c361ddc3b8842b106a218444380c90e361dfc3c087650ed2212c436868b1abe34f4597847d1f3a14b41fc88570cb609b42da485796021d6c58347838bfa16040558cfd1a7a0e944ac8d5d1f6a215c4358a9f04520a5c1828d371a12082c052802706de1fbc3f887f30ec61da43b587cb10da1e0c14680c90a8e10ac346847b0902354c4bac3b907c921ae69e83a512b235747da80450082354c684848110d5215e2fe858112b2351442b8a9f044a010418848578bfa0a5c228485380c6130a2fec5fd008a0ee469e83a512b235746ac86f710a625d47da885708560f9423d8d5d0dee15a4435c36f15521fc242bcd3d074a25646ae8d590dee15a47da836f0fe21fcc3b4876b10da215c2fd85470d1117f669e83a512b235746ac86f710a625d42b480ab19fa3ed46a983b7005610c44358d09008208a41828d450cee3e541e383f9155e1dac42b85fd0ca2196479b8d571f7f165c2e94aaf9aa602ac67e8d5912b235742b48d3d074a1bdc42989751f6a21ac684804104520c146a28677155d3e564ac8d5d1ab21bdc2b48fb510061dac557c86f0d112ab64018aa590be21ba435c43100560edc37b856909020dbc1e588010fe1214e0558f871f2902ae69e83a512b2357401e8a9f052a0a6c69b8d590dee25d411480ab08ff3e3c68440ab9a7a0e9401e8a9f053625646ae8d590dee25d42b482951a6e176410580c1165e2cac435847b090211fc6a983b907ca10ac2fd885110a61d8c3b287cb0fb20a341ad836106c602ac0548d5109be341441687770f1e048c16982b91e6d21ae69e83a5007a2a7c14d89591aba356437b8569052a34dc2ec8fb510d6094c6988aa50bee2154554c76910da1a3a552cf3706b60ad46a8486b92b235746ac86f70ad21764105803d1f6a34f4347886910d621b43b187650ed21f2c3ec8855051a0b342fd80a1023210ac06e4aa38bee0b3c7e0885292eb35647da8d3d0af6088c6ab865904da2ab45548975155d2a7e69e83a512b23574113857b0b02355c6ac865904da1bdc5518a9f154a25d63a9867292db1254550495b8cee200c3b5886f0d1525667df896d052a33f414b8d590b0a3ed469e89591f6e08a46a9844b001e10c47c48d4506b235441568d05026e04744ba495999fa34f41838d491a8a0e941ac8d51055a0a9c68281371a620474129831b12b20e1c4ad4fc38efe3f0643c87d892db3efc2c28f87044a089c183800d007a351467e8d531a7a0d641498d510bca0ab46ac844b12d93efe69b858506be35141838f89001e08a27decd5b1f770ae4682485b8ede216a7dcc8770f7d3ede0228587045125b6218896c9f6b3e9c6a282ed1a913ece3b487c2908f15243b788469f63186c7d7c5e10bc613f27d3cfa71a1205141758f891aba0be46a44fad859e3eae3df88770fad09162af801f048a157c00f86c903220cf27d4c2cf0fb61da442685b09f4f0bdc6a44fa58f823e8e43c87cc9f433e5c3be4f9f877201142c383e09f3b11ec2408d531f370ee4022858707c53e6610482309f2b33f47ca8d529f2f21dc3e54f959ab2112c21889ea88a30d7c69b444b88a213942254f93884611327c8c5fb019221643c2c8330f093e3e1828f8d86be35127c5c781100321cc4004f898cf60b9a7c3c0450b0e089a7c2c8551f0721cc3db4f818ada00b410a4f7f85c20b8c007854f04553df62c685b092db33f46828137023a25b2312c50d0a6d1886310854d0c493dee105804f04653de644287a69eef3bfc1cf8f0e9eeb01342c78232817b02f427e40b9816a02e427e480f90ca203a7b9c5230a6d3dc62918f6f88e6130a7abc5231ead3db606e850f04013d562928f549ed710142614f698bd2193a7b3c61303ca3d960df801e9ec70ee4246858307c917a62f485e709f93d8641b8f5f90fe208221ac41908691ca629384c30e5213f27aec1f713713d6e0b381b2894f12b425387189eb314941f68f57883e119a7aac3ed08d53d4e1f6852308cd3d46291850f0a693d3e20f84469e9b34ac69c825b1a7d3d2e0d18f498f4e22143ce4f478a4206ec37181c91e8b1c647a1c7af107e22327a0c5d90bed184e0c481bd03c9180e30186130abd3cfe30286150abd3cf604984109e77146c26285010a5d3ce60bf81c69e6f356c6ac86551a793cd628d84cd0a653cce266852c816702bc05984fc9e6305141724f2f840e084a796c03b01b9) (ReplayFast.packedGroup 6 0x66218fc3191a6e082c3b841999a9234c4434831d1aa20c6c6a2831f062e02ac2a382170b22356c2c985951f6a2cbc5958d191abe1c9c1d48ae70e3a22243b98829095e0b846a48145029234240d98199135921a669885911ab60c6469b8869015634c42c88d5b0a860c6469b820b04920a343e687650f8208bc0278d050572354418c8d37041602ac1248543051a1f2c3b187e51a923ed469e83a306a5256e2f882a2913319142af45479a6216446ad85430156352418c8d37041609247da8d3d0a8e00f410e8cfd12ce029415c828d1aa21f2c1d1831d0e25151e69885911ab6150c18c8d370416151c146886986b602a47dd8d508a8f34f46a483a50a8e02ac1248fb50f961c4e3b187e506a5151e05582850af608ac69885911ab6162c2a18d49063234dc1058fb51a7a0c6c18e8d45060e35741d28547003a0b742af85df1ab21bdc389828d0f961e0e3b187ef06dd1c4e6a88d5b06321c4c69b45478632352429e85431a6216446ad831d1aa234dc10585470ec61f2c3b8c28d0e2702a47dd45479a9202ac142857b045634c418d8d45060e357418b87ef109225ba2a2c5470a8a11446a28783001a34c405582491a7a3524142857b04560c141838d091aba0e944ad87cb0ec61f5c424885110d20b3408c896b0a8e14f42c88d5b1132341408e8cfd01c610ac3898d590bf71bdc2fd4713815609247da85df0e261dc4346496f9a7a0e9405582491f6a0dbc37b82e91ab215643b848998632226469b45479a7a35242288d45001a1e0c05582850af608ac1d283190492256c3e587630fae0b3c3f787950efa0c1468483070a8e34c469b820b04623dec18e8d051aa202b415c85b51e6d25ae006878301560a142bd822b12b61f2c3b187ef0f2a1df469e8d4908a235141d283051a120c1c2a383191a6234dc12485430bb23dec6ac8d05015a16d24adc54701420c646988d37041602ac124828d06b6150c2ed8d511ef63ef22a3c4511a8a1e0c050800d063234dc10580ab04923ed469e87bf0f821d8c3b2877d0f2a1fbc42488690f9a0a3429f85470baa17646ac858104560c141838d49050a34246ae83a50ee216d4389868c8f071e0c3d2cd4508a30c64228478381420c646988d37041602ac12487a50f06356415185d9015a0a3468289598f9e3ecc7bd47838f4a02ac10b80a100320c646988d370416092414d8cfd12b21e0c118495981560c6469b820b049234f43df87c10ec61d943eb87cd051a0d6c2ed8d511ab60ae46a48d05074a25b23d2c0a1063234c469b820b0156092469e85430b220a346ad87cb0ec635243eb83a5059a1e946ac829b19fa04746828899857221ae1ad8d508f4b02ac12483191a6e082c0508543051a34c43e687650f82085c00c85f1054602b4682804f045e1e0e18b82e08ed7256c68c47618ec2002218ccd3d1a920e9418c8d510ed60c646a8886b1132352405582491a7a1e0c18d8d45060e35743d28293055e17542f28d591e6e15a437b8aa28f4b352410480ab049234f405880b719fa341408e82cd1f5615023c1c3191aa2226469e8783016202dc67e81371a0a04744b5838712d11e0e10483191aa2352405582491a7a0abc1568d050a821efc3b187d7059e1e0c79b43199a9202ac12489590ec61efc18c87771a610c664b88319113202ac3d280ab04f2355c4bb8d3c8f4b08d456a4319815609e46ab897106e221ac44c8d491a7a0c646a283071aba0aa44b787a51ab2196437b8ad915c62a7e3a783ac92df33f405582791aae226469e8d05026e04744b789778556195c6ad497192b21d8c3df88991a9202ac1248d3d12ee02c405b8cfd026e341408e896b0eee34c413c8235055619c44b48747070225c24bbc9590ec61efc4bb8899052525de6a480ab049217942f58d5b0cda09e46988209063a164411849598fae256405582491a7a02c405b8cfd1a0a25b608e82cc92b31e0c3eb80ab10d6087444c82491a7a0b3c1668f3702320ac406d8d05023a33f23c1c8990f0521ae44c896d0af608ac01e896705620ab46a889591e6e1794435496799fa3ed469e8d05026e04744b34959815625b413c8d311a92092469e83a312b125b644c8d4901563ed469e8d57050a0a9c1558d511ab60e8c32b8acf15a21d64338495b8752357a44ccd3d1a920e9414b80ab0492226415882a9055a3cdc6988d5112b30b3c7d58776913334f46a483a5052a33f40558217052e09247da8d05026e047444c82cd0fae1d8c3df85411a6209e41558f370cda25da2a0c777009e35442a0823290df1efc43b87d7059921ae006829290af160430e47f190e61fc2191c209046208cc191804f1aa20ab468245418b2215023d2c0b10f071794149477784120c74118822f0b22013c6ad82b11a091dd62c686570b611dc6379861d1abe194433286691ab63df46ab476b854e34c2389c47b0902354c385c3b907cb110c1f243cb876e15bc24083ca8df310fc21c84fc8bfb068c3ba87a48a830abc6ad447f89ee1132055c0ab1a9111f638584e70e2502ae4ac8d5d1a7a0e940558cfd0bfa11f429f85410aca15bc6ab8d53008a3e1c7db82971a6e029414687cb0ec61df43ca87ef08fe16d667e80a50b0235747da8d3d029e009c1b780c301920d6c3798119023a10ac6a88d5f1a3234142da86690c3511f62fe89591aba3ed469e8b2d1abe)) (q (ReplayFast.packedGroup 6 0xf342474f3782fe25aa6aece1b074a381a6acc473091d20f641f883c85c305141704d579e92067a6a9c17712d534c629383990c7a1cca04fc18d07e2130a04ec09d0016027a67ec52707321cba598c5110e1921762e0885c965f190c324855e96571a54352855e960f18f43964b018e7e1aec29386910d3a1b9c3968ae38c6618dc2af4ad986860c92486c51f12192b564428834921b14bc41a88850f4e220c4864ad1837e03dc0ee479f899211c43cf47e38ffe1f8a567c83d107e1fea557c5cb0db12aae36f8f3b12e62aa641a8aa3910a220a550c5cb0ce526b628b860d0e1d25de28f86b706f61c624b9c51f0d6e0e1438c49718b9619c23d1c5230f4525be1f6841290fb21fc43e496b8a420dd40dd81c690432084405c87f1015259e23884c5090e3d8479d479f890e067c410887f0f3d24360e384ad0e3121ae0f481830361217635d85270b6e157c37786330e5920160c381b08f9703a409347bf88e61a8c2f4855e8f6f1a4434e855e8f5f20fc3d747a38a221d3429c4777910a1fda312c5230c4918c635d861f8d4e1b52109c0310425164e28983cd092115062d385a509851146363872e8517169c14543e58522157a191c83f0f4508c61188d5101c60d646a24231846202ac2288d248463038c6a280ab1a4a081c1918d31054e0ad41598d371ab634143e687cf10e61edc118432381c635140558d2505de0c8c69b80ab1a4a0f9429e87b31a0a21dc15c86308647038c6a282af1ab6164419187bf10ee1ecc0718d4501563494118c2ef07c9038e0558d25040e352469e825f01c61ecc43b87bf100a34c41188d510b2634dc15685411a09164e1188d51100a34c47d380e30f6621dc6a480ab1a4a34f412f861f0a7a3ef2118c8051a62038c3d988770f961efc6a480ab1a4a34f412f8207063a1ddc118822f1a6e150c2c9480590ba354407187b310ee1f2c0558d25040e0a9c15a82b3100a34da42ecd491a7a0e8c7d380ab1a4a097c103835b1a6e0aa41558d0510d633f44388d591e6e15b4167885d042121ae6a480ab1a4a34f412f886a90e317940588299052521ae08e80e310d30b3442ecfc10f691dfe18e85910efd038e6a480ab1a4a34f412f82f507c9037e06f800d01c51fc63f887b6909b06541ab432f8cfe0cbc3b1c763048d20166ad8d050f9b176c3e143e58156349410383e48a7b013c10387cd046614f42a182110ee61f0a3e6c2070f7e1f0443b88790f661f34108853f0f850f961088713041e15b46ae83e51ab1016e02d84c28fe7217c3f947ef828a0c247c447c381520a323d2c50d09251e5635f87838ba21b5a3bfc207049a08c23b9cf970f651dc641988048edf3ee43d9443d887a111427e476b888213f23b4c5990abd1d961f8801e87930edc24083c88ec7005417443e58afa02ac6928021006200b40148d531a1233f41dc848d07c91c4e103857105fe0842318cd5b0c3f16442ed86308c3b028c08e80c28b6b194430d44519a7a097c6a443218aee174a18ccf6b0ba50a2e031824681eb010c7b140ab863234dc4358d3d015603d46a483a50516085c13c8d57063234dc124832119fa0a6c6ac85d90cb2158c55186f71aba11446a283290a8b19ec17143219a7a02ac07a8d49074a09e46ab83191a6e092405285450f961d8c3eb82cf0cae0c822a2c0f5063234dc1058545051915963b788708a8b176c190c2b51ab50a2e05580f504f2355c145858d1ab60c842a28d50851702ac07a82791aae35241248d3d074a0a2c3d283071aba15941908d510a8a356c32b8fa88a8f21cc4264545856a03d2190c31906b634da145c3191a6e3e3469e8d49074a0c6469b886b1f6a0c820ccc049003d03d618c8d371f1a02ac1248d491a6203d46a8831d1f6a34f41d183191a6e082c0cc82310e261efa07acd491a7a0e941458199063234c469b80ab04923ed419083071aba03d46ac85d90dee1e0c31843218a8e2b3a07acb3101560a142bd83210b2e177c331828b0c3a151430f851701ea1d3c386454589ee1ba4395855f0c9e0eec15c846681eb0a2c05582850642198c2bd85df0c3e187428b8fb50632165c0cc8d311a6e0924567890d0abe0ae416d86811a0a1c34054804f1ef61c9c3e1839b0c9e1da40e184530f1603d2190c28b033202ac1428d490a8a0c646988d3704923ed469e8d5b0bb60c8431887630efa1e543eb87ef059e0b3408c876b1e6e2b3c10e8305060e342406d85b48c63082c3df87cb0466164e002828c8a8f0e1c7bf4321874a34f2145c1991a920c646988d37041602ac1248d3d0516356c2ed8547046208cc7bd8321000a012414687cb0f9a1d8c3b287d710ba0e9468283191a6e356c2ed80ab042e0dc42a282491f6a34f416681191abe34640ec83a9022e2a1c2298f470c61151e18c8d371ab6176c10580ab049234f43df87c10ec61d943eb87cd051a029467e829b1e6e0c7e1d282ce851702ac10b81991a920c646988d37041609247da8d3d05160c5c11887c10eca1f3415c8d0501520a342ec8d59053633f409b83a5023a0e1c4b9428b863234dc2a3859305160c7a2c9c0ab042e0c6469b820b0a8e0b840a28d091a92092469e828d0bb2356414d8cfd004e0e942c982cd1f86030a2cac8790efd164e69e811d1f75151e0558199063234c469b82490f9a1d943e08f7b1f7506666a48d3d074a) (q (ReplayFast.packedGroup 6 0x694408485f8b6e3f3a3dfc6930f7d217639f9068909f147484148458a523d9a421c73f10b920fe280896690670e0c7a342138ae6084a04fc529013d1f0e10487c2906309747ba482f840e3e02299c1eb1eb9072629081c8845f0824117428d8a3614ca119c2090465082e105828c878f0edc1e34211840e084210ac2070429116e28e845a890f11c4243448388e2120a298c51b0a611c6628f8718839b14840e641c58a4207120e5c52103951c6e28f871a8e2f147c38b471f8a3e1c7a230c51d08c1117e28e845e88b3147422c445d8a3a1172107c207041d137e41f84de8ecf20fc3b3400990e600223cbc8730f2d1de643987788fcf21cc3f3482d90f220b23dac8790f69205643288148f2321943c844af90ea12ba3e4c8750f9120a643f8828902721fc409482b910a20aa3f5c8850fd51fd63fa884e900f1fd4403478d90661e323bdc8330ef51fa642f87e88f33217c3cc476190ee1d823c4c8770f1115264228548905b210c2a444df9062137a415c82d09bd20a641784de895f20a42574767905612ba004c7670011403637181bb201914b628d852ca13705fc0e3c521038d4266266852e9e93144c7a450978306077a38ec51f0e39123e28a848e9fcb148c7f2432f8b4a0cba1e5c02f07951f3610587cc87bb0ee41ee43e387720f8a341c4770d05053623c814c8a73148c29c449788e6125a248c47309211256239849488530ef421443df87720f7a84ac0af1e590f861dc83e088cf1494233453b8a4614ea1fbc3bb07ed11a6292846888cb1494232446b8a4a11aa236c52508d91cd629387348e5b149c39647318a4e1cc2692c0ab1a4935160718d44a127061c0da41e38a52078a0eec52903b9077e29481de83c314a40f0472f8a4e1cba399c5270e65408637390209fe30e2c7f84f8d8d823e32309c5290c25424601c8094a11f172c36b508d8dde1bb431b885d16561b6a845c18f0726079629481e4a1130b6c2af508787de130a842c5f51e49420e0e284db08b5420620c8432a0ff05e483ec4cd1e67146c0d18fa91e6517f626685fd1e7541ee20f844c8bfb17f4420448f88e61aa424750798a4a0fb426150778d0a1b5a83ac5ad08012b462948ad0a0e710242615071890231aa29bc5230a6d41be29187570a75202e1f4843507fe202c409506d8af6174a835c187036541a636a86d90d2a2172833c82107f9419607b80fd003d14be28d852ea0c7107c2878446a0c314840bb81c69fd71a7c7f5505f8eee0e9a82ec6eb0dd2157a406c875101940ae3a5902b0db518267d4819a8bff18242ff505b899e068a80ac6a1202926b639c86e7135917fe2ff855ea0b31ce43738b06a04f1b9c1cc90269107221428f88830e312c1e2938b06a0af2214441904ca0ab1d2c829c6e70a4e1aec58350518d7e413e35086d4a09b1b8c28f83810d6e1c62486c90d2097127424d8f44a0931afc36c50478d421b6a822c1e7030614a4081813b03ba01dc04181bd1ec93dfe29483ed1efd1146294839708a1410e0d28808a083035400f448588e2121281fc5290a2207ac29c503d87d2100281dc14f203d40e61a282c7074d40de36c859b098540d639b90338d761b52818c3c107f940563a59014902f0c3c40b83108edb0024419876c9f8714847e14fe38d5a3f8a817c5750abd40b60bb819e9f9b11cc7e6502b8cc611f279cc521070a3ce2412c471029e121a40bc041044d1ffe41f88248f271ffc3c941a5910a205a0cdc1a5093a066a814caa310c1409e2939026a03f11cc80f4f4988e63d222c9c4730b25409e39c863d0e61218e4328862a04b130436a50238d7a16dc369448f87a6123a810c5270e6e1aec397449388e614543568492a02b11f480a86d4a03f1a7c7e64e899a763a241278e5aa03b1d2c337501b8aae007a80cc7f7074d3f8e23985151fc5404e0c1852903ce07740da81b101ee404a80bc03706293d3674682711e99405630485ff1f4d404e0ae9000a02311cc7f1500f8dc640361c18f458a3e3d12357d00b06221a6c357855ea01705a40b0801ea01312fc25e8338a00f145438850058ea60eb27f3c41f09f90cde28d85050dbe3f9a19ac33509820cda7a2cf45038d3fc636385270e7a3fc2801c08f036940060418077003d3ffe3a983b48fdb21fc3f64ffd88e20f0424147dd910a1f727fdc6431fed3fe6056801e9fef1b04362855e959f2b3c1d34ff589ba25ca29ac5230a691ff63ff87fc9fe7222c40dc86510353fc6373872e9fdf01b40d14fed8d5a3fae28a870c9fd33e1c18a4f958a420e147ca4fe78e322aa42974fe58eaa144429c4fe382ce124a17dc2fb033914b6265852c9fc301b41184fdf8166007a7eec4a908013f6e35f86d49fb31b7c4b94fcf8b823f3c2af4fd7895606727eac37107553f4e036819c9fa30e341d74fcf8bfe1bac3844f958dbe3e5479c4fcd8a2a124a7e5c1071eb13f26442888312ed3f1e08182049f8b13a427d87108f4b11cc3d24fc39e6605dc42081c70f631ffc3d845378a1e14da7e0c7ab1f7b0c943efc8750fbd3eee0cf8fa990721e8643a87a09f4f1af435c855e9f3b1b8c79b8f959e8625ca413c4af0f3a221441347778eee220a436c87310d92b56293839103be13ec39747a795aa1e9a7c7c6ef0dda157a7c6c4770dda1a0a7bfc10508cd3df6239851309253d8e23984929e93) (ReplayFast.packedGroup 6 0x17cc4c089f10bfb465c79d45f3930227c478186f50a122b8479d8837108220ec7af879310c617f43b88483090e00bc1fc86bf0db2174489e89cb0bea17cc8948f8b078d1dc63428fda8bfb1bd47818ae113ce0ea479d883b10c621043c9883710fa3d7c41a8aa3062e0bac28483f90e861afc83b89f70906121c36f83bf005e1bf42fa85f3078e200c3b888070fd21eec3c3882f2252272c1a987950ba244fc03385fd02ea12b419e871704ee194c739513f88220a1c1839008a2530b2403581270252028c06447618ec21df4064510d81d244fc22e50778d7e1a1483b86d69e073c0c4f850e98ba21b62781cf030dea14245708f3b106a20dc41c883b15463d7c3d0886313ca05e48748483209a0efc4fb910d0d760d2436c85d1139544360d18fe900ce272c2e8910ca1d31a1436d90778dee44f2781cf0313e13fa6035907f13c93c0e4f389e51e7620d455187431dd741344fb4aab81d2071237acae113e23cec41b8f5f13021bd488e89e28deb27c437a89e71d563cec41a8f79155627947758ebd13ee3c061c583ac9dd7279c755874313ee3af60dd912895573aac1a48aab139617444fb89698d761d0c36c46f593e23cec41c87a113ce3aac0bb81a300ce20dc7af85090dea120c1df8ebd0ba242948748411097a1b641d48743050e0c1c19c89689d7b3cec41b8f5f10721e844f38eab02ee068c75e8eeb1ded3be62fa89ea9def0e1c1d64eeb8a12120c1df80671dfa1b4420a4ebd93963cec41c87a113ce3aac0bb81a31d7a3c0c3528eeb1d913bd61bf89e49dd7098412a826f1cf23a6c78082270b3a002c1234ebd9d561d0c4b4c9e5155627da37ac1a300ce067c28486f50ba241da37ac6850dea1afc36a86d7075216f42e389689d5724fc0f689b292d31a140a7848106220c5416d8f87044e3bac00886f70abe3bdc2f2835b1d551bd64e5868512d2067c0a784810dea3fa477c4e9584c23b224b4c17902ee25a40f68a768deb1a140cf81a3029e120418a8f871d7a3244647825504de3a5437a8ef495c346644d184cd15c1466626484c51349465e41b89e31ebe4472323c9e30d0e27d2320c6470c82157a8cac57f07c1042e0df810b03b9464e3d884a3038944e631686df154644e438d80e506e2078a8c8c3f7098543160bf90c4a31f03a4416518d8dc220aa8c5c1bf021207728c4c6b7095e22228a3d1470389461e3a09032a30b02b406d518387da11928c0c83d0a6145fe03e8185036545f620c882aa2f71ae43415179807e0f7a8bbc4c1036145d627c844ca2e71734823517181d207228b7c3e9215d45b62e686d8a2d7140426283c121b545a62e686daa2cf0424087801ea2cb107c86e484f87d2213a8b1c73f0d761b6242ec6bb10b9458631f846aa2bf08dc032515d811a06da8adc7370dce456635d872ca2af060c8aac08d0369454e35b90d6a2a317242af514f8b0e25d28a6c4c10369452e40d883aa293060c0da51478956116a8a2c37f0376426a8a1c6b905c545062f8913ca27f136c0e2513d8b56174433082c9139544ee20783bf090944e655181a50dbe18b438b84a908bd44de32486430f6d44d602b8280a2671a7c36d5131872e077a897c4f70e2144b640d888b0e3944ae3138716a2530e0c83047678a3e05e435b8767111a1c5a893c63f08c9449622c8ff30e2d448e26081dea243063c1c981dea23f20342004fd7880610042408fd6a1d312fc260841121d21b5a88ec50902aa1a1c243511b8d3e356288cc6c7072e1cd267ec6e719f9445e2e885c907c143160dd90c4909f03a44275115802a05aa889c81b0f59444682e84fc904b1a14412510f8dbe1c5a886c411097a1b62885c1890985442601c80330895405e01a9016a20f10842af5105872642da881d0ff2203180c38850ff8d860b6c34150fd89b21c5a7fac4dd0e313ce67bc8aa31fea3ce287dc6c7072a1cba87cc035012d43de00c816a9043100c4108482a19f062c86750e7870a439c4b950f58be21972879c3ed08cd43c6811905d0e1943be0bc8343034543a634290e8a1db108c224482d87d2116a2d8c5b1105a212a83bd0a108260efc25e9077090543ae01c83dea1d30efc24150e38a22438a43bc19110ed439e44687af039543963ab8534a1c71d3429a50e1820e11a286fc1070275437631f84689ec33d842414823955214ba40ac3c1090a10cc40a8822a1b712147af88370a5d419e28383c120ce121286cc189003d435e36f8718a1ab17d432e50d3873240826d8c3c11b6143462d586d6a19f0b640a650cd8b060f82865c6272193107c23250c787d2117a862c6e306fe3d12861c41908b5430626d845aa17f159c79750bd8312053285cc39321711db67cf83148a931db42a440e381c602ac18750bb8d8e1cba85cc235058542de11a833ca16b17d432d50b39ef220d414650b18c761b9c39650af88321162856c30504f20cea855cd591ec605a41f050a9879a4282853c235066942962e88411097a1b5a851c62d08b142862e8841487d7028c1f5909ca13f15e41ee509d80121e02841c6bf0dad41fe1a4907ea0d31a1437e4fcf806a00e42484f8183223dd602c84c287b30f646ac4f6784be387a7aec2671c093d1e0a78494910b15f42bf86d3097a103243fc50d0a6921e634285f10df921de0c5801e90eb1b442058d5890e717d4432c43308b2)))) (q (q (ReplayFast.packedGroup 6 0x34ca920cd4b049e3a6291fc863107548b628a851712e934ae2bf858308f9347e695826304ae09bc68f4d2ba45a09a41288d2aa45b48b4690523d801e037291dc315247305141745237801a00640b65235801600540b652338b02089a758c35f1d6148c63c98840a45f07dc7f2522d84ba3932915c01902e148a601d8170a44f143429c522589a214ba911c5030a5d488605680dca43f0aa4141521d8162037290dc041008a12428d7d1af0a5d4866282852e89b3136422c52178a1a48466ac92111ec5485679f870ea4273d8c6ac81452423010c0b5520f847216a2906c613031a079442284f907ea119a0c6c4bf031a119c213801ea41711ac23484bf241313e40f25207807600fc2485065a3da4192902d05d0e1d41968328f65a3da078c0f0818d1ec9480e7fb8732a40303e407f801ea3ff021403c801e9ff71cbc7fd8730a3fb3b640908d848b6716cc3fa87bca3b307b48ec51fb8dc646fa8fcce0306be37da8fbc4f7088d47d625f8410a3e70fac84d51f18ace3cbc3b78232a3df1adc19b51ed837a06240ef50bd837a42f2192c2f3064947ae28b86190e1d47a60de84fca3cf00cc06e51e5883211728f1c60f0e1d4786316871ca1b3063486c50a388320fa485151df820607828eec50f0a7137261778dc8a2471d2489151db82f205dc4db51d9871a475e08181e2a24714e427484e70722448c1c8872ea3ab0e340f151d3871e1cca1d8c38f0761355e0bf8d57213547463778734a39f3e0c3c051cd8c1e0a928e5c141032508ae020858504554726307829ea38f010c4ba44878a0e121a8e2c59b0b32130a7decfbd08cd470e28084869f7b0ae42324b018aee2c023f8c7f106dd38667de8e18a3831adc8dfc8830a5d3ef61798fbca37705e40cf4e19a37638628decfa90a5d12161e08484a3770bbc6f44fbd85fe37823f1c7e3111d362682686b7070236227d1c6b71b133ef44444d659f461f62680cd651a0204846c451b9a35610328dbc85b0bf13d3e3068f4ea36b1afc6b14883910620d2846c06b033505ce28b860d088d05be0b9800f02dd40ae08a8f58a01f172c20650058d761cbc8468732902b131c40a4fe98d6e403a755c03d01b5358605b801e960315d423e4ae18aea1b6a42bc38d075920861c890208bfb045423644af8bca215a13ac9e704ea17f40fc81f1130227cc4f790e3095d1e7e31f8670895f26cc257893e8c8f1b1c8d344af93ea1424264875d1ea227ac25789e50d7e2abc36a86d913d21a142d5806d07822082257c9f50a1213242388177095e191c4f1815506861e7a257c75d1ea227ac0bb8521119621744fb86b70dbe0e1475e81bb0f521eac3d78829095e223420b841907ce40ac38f47dd89ca14d22fec27513ce17f44f987dd15c226cc1c4900495c31f747f889f7130227bc4f88ae11ac23af23eec9f113de260457089e502f214044658b0113ee1adc8da8eab07023fa43ee89e29fd31d4c35086db0b9a3fa44e551b5a28a35867bc88351ac140ae313846513d92c063a986e716021aec815872ca3670e1c80251b19e7646be79c88348fbb05541a182d7033e0c943ee879ca35700e44ba51a9877a13f22fecae104ea279c4c089f313de27c48d485fd13ee27c479d88351ef21d648d589b3235b0e241d651ab9d7a26022fec9f307161d1c363873311961cbc3768ae313ea27bc42186db0d4a17f28d4c9f513e227bc4c08ae113ca46a44fb86b707020cda8d4c74713ca1aec8d48d31136546a646591450f523d7c88e885d13c5469e31e8732a33f01bc09351998eb23bda842c8410f26049a6b1c759155d3586280852e8be718ec23243eb8f4e3cea13ac27521c609d44f3875b13ea19447a88621210a27aa13ac9f11302279c1f585f3233e2b844f785010a5e20d441c87c9101a1e844f489ef15c219443a786bf2332046403681fd0712063c19e822d046a09044e5809d0b5a0b2413a8d611fae0d3c2e98d630d56278a8cccff12331467e57089810e9e27bc4f489e50a023cec0bc88351072467c40687a100da3fa40ce90ef1396053c4f186a10db60c542d5827d1fae358a8d2c5c90db50fae1f589f09e031d0c78051a3822a27b28cbc74307220eb2819c38f0c9a1cca775cf7922890fae4fa89ef15c2260479d88371ebe44744f188410f2620e43d0880d106a3de42f989e90a02232446388cb13ce3bac35f91a313ee3af475589b300da0e240c79033067a121c241815302a20f041f59196a3471afc3a186f507161b6439787330d4a46862cb8f8e9dd7260479d88371ebe44744f188351546140446589e713ca467c08c8fe903fa272c77587430d761bd41c886d90e5e1a942df8f8ea33f27947bc91451d55467611f801ea3371cbc39986f50db21bbc37691298b2e15dc2af43eb80da16b416491290802049c1f58128a0671a148688fd69e070dfc0dd88351ef2426a2f9c9f113ce17cc7818ae1130227bc79d883523323cec41d8863106e3d7c280919b090e055481986a113c5466e41d88630d0a40ca8cccf7913ee260475e8eaaa32f08d44e5514183760e0c371890ca27f08d4140513d843e0a0283bc23704fd40ce3a786db228211f2781cae113e2260478189ef0a023cec41b8f5f090e05544f186a10de93c0e3429034905f15f43cac5df0abd1dc61c7872e8be717cc4f746f58e8640ca2f9c9f515c2) (ReplayFast.packedGroup 6 0xb443288b61025a2f8a5bcc11905722d8432882cf074232c25b0c5290a4a02b408b80490bbe149c327858b046630825a6c5250a522d34056805d022e046415b82b3059a0e8465d4b4d8a4e14a45a68b97023e0b341af835b073a322465d832907352d3629285270bbe168c327865105a2047c5c64b45988e2b046218831181a0ad415b8c3b16f20e8408f82cc8ac314fc630896502460bac2b0829f053a2d1466c4b398a4a14a459c4b458a4a14a45608b4518862cd45a68b39171d2d36560853d184a0ad41ad8cb4968b08c42b382110f6a1f642928529168a2d3459cc0ad16712d366208b8d0a7a30825a2c5df0a4a149c2d1864f0ca22ef416745618a7e2594175856105322d9c5608b650ace08443d98fb916172c2c1558b4c9617163c119804f05622d122b0c53f18c225941758b0b0f6a1f641758561059e2c2c3d98fb919b22b0e32885250a4e17ac155864f0562162c2cb8b5d0cb22e4c5618c2896bb30945618b8e8ac30e841ce82eb0a4e14a458583a50f6631f46468fb9055a0e6c1578b97062e499229fcc6112ca0bac292852916c214fc2b0829901622e945db8b5d059e30f408b82ad00a60e845934c3d85d625946308b610a7e158414c8ba516ba0b3c61e83a1074a31f261ecc3d0ede2c2a63ecc8d054e305261ec6270a4e14a4116859125123e641618b93062e19541cd839d059d2c2e1038213041e0844389802d0ace15b45854bbd874a32525dbc11916ba0b425d2c29905d614fc5ae82cf05a2047c5c683a1055a32c25aec65519a92d265cd82ad198515864b28b6102460a7c2b087b31f723e5c62085db0f9a0d6c1058b8d1962001453982b318412cfe2ed820a967304ac93f456185d6083c2b082108b67159c32b858d0b660842587c11901b915862b885670ae615840108025005a2ce45878bb7199a0c241af8c7c961f110c1f08b0f01ea33a49218b3e961f2c3c2058bbc8a7f081c3ed87d71f063e5c109820f0422000c012802d0ac214fc2b385710ada2c2c14c820b167330f45d28c49088612348e34b0b9672338a565c20f042215c45b5856716ca15cc5ae8025005a2c2c5658b48a5171ecc7dc82ad054e0abc5bd8c0f18d24a260278a72a50f015c00f528387522f4a935c3a918e14996027822ea48f3e641178591009e31a41588b7a97830e0c5334b3996722f046798cc91597123492f4ac3809e08ca560c5970a4a149c2ef86630c9d29ce2c88232933f176c937499d8c0e157a4b2c1231801257e027858f0465048e091829516c124262c8865524d5048e0918b6086af1fa41ab484d836607fa091cbe3042e0a6c620884d0246257c484895692bf14a42918a6f0a4a2b04098895f01d22dec056927e82470a6c4268c6718822f8c10b852509da14a4270812312ae0c1c484871118da04c437b8a7312c603a4561495786be313a484cb1d18ce13b425d84e1060a0c1c5d4871118da314c0d986f712ad048e4268c4117c6085c4848965133e048a4b2c5250a5229ac092878f0f22069441d8531051a13449324957832e2672484cb7b015a04b410b822125060372426cbe3109a2424923821712ca255c9418acb12ba4a162819140a507035c49e52658932116a4b2c527159625924abc5291596255a923c909109a2f8c10b852312be2b2e0968b8c92132134620829b17c6085c29284ed09d6148c294811919de06ec09183830dc607243d8888f133e2424560871b0c4e18b42f78acb248e1d64100524789722b3636c86d50b6e2caa4cfc1bb070607247bc8835250620ca091c1bb0a4e048c559899f106a3de41ad81c895930c140d9499f8a4e148c5668f3b15920a34266899f158b1a9c92341238a4e148c56681bb09760dfc8a287ad1ef21e4441a812300ce3cec5648ac5099a3d6c4cf4ac58a4e148c566852524ca2b12941c49b05194a06350871099df14a410b89b0909b31045f182170a5221340988cef1362149407489d69ef7148c294820099df0a6c29185291ef60802426cc4101520a6c5f19281073a213408c8cee909b2f8c6209281073a02a414d82eb0a4614a47bd811f16462ce42ec820b0f9e1f9c42681fc9ef70e740548cefa4de0b342a185d90bb61f6c7d9835b1ef633bc65b5281842e148c29481ff097606cc18289d1074a31d61af8c74a4ff014c08b527d852a2d42538ca710ea629ca5e3cbc70dee2f0293dc6f713bd33be67782b5185149e6054926fa4de0b3293bc029041d30166028c9918a6098c5fb4c05980a318c1338bf0980b097c1368c04a4eb098c1348d38a4e706a48e54f858ada49c47c285f8a4e300a4797526f9aca082a936c04f0b1e49ae1688fab046549a6052820a9b8f49a46e382fd1cc949a617882ef1b75477e1c691dea4cf1d3c827526581d242cc0e451df83da477a931c1f307550b9633d82e4a44300cc0959220a4c3177c30d511b8a2a446a888c5172221497e205857900720f8a923c1671efa491c24a525d8aea15f4369525b828602d400f52598996486292bc4cb0519495624c84ab0a5e1e9c0e35253831e0e240f681e2a4a318b49278717093612a4297914b08b1493e445888d103620f422c84990a5d493631690a30d6e44b2925c4cb237d49262e486d6a48f1afc0c392458dae06cc921c0390af2102c1f040e1852a00f40705241a48239cc72a82591a4d4906920824d04ca)) (q (ReplayFast.packedGroup 6 0x3e406680be969b13bc2758b4c970b149c5164b4d82622d325b8c4eb09c2035c2244b359802325412f8c60963703a45b84a9b86fe2a6a581cbf1186e2dec63480290ae21f343b9821495ff2bf46298bf1049a303a57ecafd17de097c60a4afd84a6092c5fb4af798322c9c54cc59d152f015c1234a95975e094c5d14a75979e094c5ec4a71897212ec19e4a6f994a094c6184a6b94de29ac59a4a6f84de09ac64c4a6d94da303c58e824f17e129b6536824b04aa2c5a536cb1b04c22fba535c26d04de2c8a4b6c5230a5207fa484c03501311dbe61486f7186115866b282d285330c1c36b4025853200940608561053a085c29385290ede30ec4f0838313611dbe14c835b19610a6601280c10532158414e8217070e149c29489e114d626c22b0c299073a0094175828f0ac21dbc10b896d055a0a9c157890917e22dec6078a9718d125b64b68c568edf15841478299004a0bac3b78a6d17e2315c945927694db0e74175896d121329b4484496d8a4a14a45fd92770f6a1f644b682cd170a0464090811700a62c9a536c39d055a0a9c15783a914d924261d58bcb055a0a9c157927716e22f3c54a8be88edf1584147829105320e74012822104460a5c3b782ad054e0abc53783a917a62dc45f28bcf17d20474027890894df31c4536ccf7173630d49448fab12d91dbe27684e1075a32dc3b78a6d060e1c4493d8cbe94db149c4f084b909760ce4535c9cf14cf1adc862476f991a149429385230a5229bc5358a7511d61dbc533904d111a20f479d8a6d121631e418d8c19055632ec31685310a0a29c2485c4e1060a0c1c7b1476f897212ec3b74561851e0a4401280c10ac2242c54c82a492170dc42b082910972149c25d8529121629d4475838115ee299a485c3710ac20a4425c852709760dfc1c1890b15662bde19c833d05b609042af857d0aea1b5a54cc22104460dc425c8527097614a454c8a7511d60e043b78a6695330dc425c852709760dfc1c1890b15661dbe19c82d905b609122b0c371051e0a6410b83ab0ede1584600476f8a4a14a4154827f025e49fa2b0c2eb004a49dc3da87d905320eac1d6821701820a94147839d0ac20aac3b78a9912da3182578c5230a522af608c81fc95332dec5c78b971527195c167476f84f62a4c29185290ede07f2549c27b097606cc0ae81630a7e1b44187476f818204da2b0c28115820b0a14cc29912ce0a6455e802501820bac14e8a93054e0abc1568b5d15320e945f885610ede49da54ccbf71702305454bd277152b1dbc9444a9385322a3e62b83a51919259e1d0839f18a50a664e88967157a009406082eb0a4614a414e828f05323dec54781fe8a7f08d411b853f24712a3e25d808d036609fc0a28163046a08dc174853f8aba007a14cc5250a522f2c5e992770f6a1f64166811902420a6493f853e92cf2e4c4e88b93157a009406082a5053a17944b3852312460c3c59585bf14e708e41404967804a030455e82a51726149c5398a8f1606186457b850312cd2a3e5c9852714e62af42828967861a0c3c0a786850d4e259c57f4a73804a030455e8a731ef60a942f8811917260bac2938523151e1bcc36f850515261d7c334830f050e1a1435380910dfa220441e852f1e76132c5784a9398e2302c548c86924ed2a3e547914117262af4280830f0d421a9c57e4a8f804a030455e8a731ef60a942f88b930a4a12dc29385230a522a6c54a8a93177a2a648e68619152e2a443168503083214c441a8837107606944098863214610cc32d8a8f077e16ac0488410977b1b7c2828531106e21f437e8685061d2dde04890a894e72f5425c84bb06b22f741af8b7714e62f425dbc50522812e4e55e802501820bac293852316ce3dec08c8b9316ee0a945db8c7917f6315c93b8cc30f721ed455287d905a219445bc875f197e1bcc2b886770d112ede1bb85270a520dcc1ba8a8c974b473c0614b93957a009406084b909760ce419d82a705392e3665483a518e12de629385230e061d7a5bbc5270a520e6a5b3cbd3074a2f625b2c523097614a40ff820100ee06ca5b0c0170abd2d7663483a519412d1636f890c957b085c4e88217097212ec2948abd168a26c45ae830506712d1610b8b4519de2d76291852713b627848a085050a0614044ef89d513b21ab47be4b4d825e400414780be968b14a401280c1042e2af425c84bb060a0cec1538241054626c425c84ed060a0c2c34182170a4e278429189db228223142828f3f13bd2c2e2809140957b085c2938529136227847ce89ce94e70a9c19d4a6994d20e0c55e49658972149c25d852907360acc19d4831809a29ca2b0c5270a520e6c1538317248e303a29fc5230a5204641008b128533148c2948119023a08045b84123863a3e62024c0a9041500964b2812305d6318429f8561004a083c3d987b51f721f644188049054a2d9c5608b0b16c90126091896518c214fc2b082eb004a083c3d98fb90f6a1f64418829901620122561c4ed0a4e148c2708b44809313b4293852309c2012416682d1073a19445618cf7168b4a043af40498a4a14a408c811f168a045c15882a9055a01246168cbb045e0c746504b45972e2b0c16783a5170120c6103829f053a2d145a68cd915822d845ae811f171e20c45bb4b5d8bbe2b04292852705a21944327858b16ba20c46104b6196f2) (q (ReplayFast.packedGroup 6 0x26be1ce8f7b026e29ac4d74a6f84f62a62535cf7b0046149c291852907360ca457f890b139526be1ce8f7b026e148c294830d035a07fa4cdc967151d255e4e58287121702340ff4875890227ba436c291051e090c5b082468edf0aec2d1864e8d13148c294813103f913be147801e848b28541c08a568153168c1234025804e1872011c4ef12ae009412484b909762c5c11080230dae1b64183830b029a09146298c63189e096c1388c0f163a02a41ac8c56848b12ec277814d09721b641248bcf14d6015c0548bbd0672091c121828f17a209b41ad8c428153015c27784eb09760e1c1d482a70566091c0d88243174602fa011c0230ede00941248957048a0e1c2ce824700ae0a9c58b84b914de0ea436a8307153a2f42011c76f004a09244ab8245070e16741238057002e0acc15a82a7162e088c58e8c3718d22dec05487cd0f9e1f4c43687850d120a6c5a8811b0046030a3f2c30b0da91a2617584ed09d6319c2f78b2b0abe31b433a86f70ad21a223b7c76f12ae09149418c710edf00944ab8a75048b2c5c4ab84b924ce009425d83ad0da2091419e87e510ea1dbc5458c8d04a6306243acc5718da266c63347e5852e2b0415e424592ae0eb43688b17044612e493384ed004a09242ce87e5048a091c00a801700ba21d418286830abe0a441608ac112162a2c1ad8af69217315c646826b164d21d60128957075a1d6458b84b924ce149429384bb03660c4417485590c9e0b0414b887512160d2464e8ca5191a266e37b8a8a9217149c294890b1336299c4d7490b8a4e2a541c0899690eb21d44858a9495d7106436f92509217149c29489b70706287243ac5250a4e2a2c5768aeb15de18b465d42458fca00941248957075a1d6458b82230b3a174c36883ab044213b425b84b90a4612ec294823f067243fc16c890b060a06cc122887505462b040fe82c101f2007c1dc840e90eb12dc20783b912ea034400f47e5804a09244ab83ad0eb22c5c111859d0ba61b441d582210972499c276839d05d613ac25d84e100ae21d42058247062e0ce487f82d9060a09145a18095032a2dac22382a301ba006c050855f0baa1f925b5c52509d614a4270829b15821124160861b022e175405087e58fca0d5461c835b19191f963f28f97041631025a1c5d3081604c40978b7105462c8e93082c0962f255c0128249097212ec2708c0515fe2c4c2ce8057048e0e1c19c83ad07560b643688315035a00d404d887502d92c4e5898b1717e2099458e4b1784d6097c58b4b1398a62fdc1308b22953b09ac5a14a7594ea0ea46548253186929be5ec8a7504d6015c589476f94de1dbc37b825319392a2e293852915162bbc1bf8a9c95170e0c1c08a8a95ef312437b8c44952b32fc37b8cb6848b13b42708291051e0a5414b82450e22238c5e384e109d60ee42278a9519e62dac666843111a92a561dc86f71992120446c49578a52149c5c28a9518ae0e6c0128957180a2bfc194830f0da231c254acb85004a2a544ab8b8e952b149c294839b15ee2ef24abc95716ce2e145d48a9517b92ea64ab8a7500492a5611184ed09721384120823f054e0acc15a8ba90daa43fc5d783b91ab22a525d7c4ed09d6149c291855f0bde180479f875e9753088427784ed09d60c2c35390cf152a2cac00f85ef053602fa5c7cb85004a301457f8af7171e0a9c194830f0da2302c12f8bd0971f323412f8bfa95fb00a4051896d974a08524abc95712d92a5629385230a52249c49188f3161624824abca9515fa0e940128b8517aa2bdc54a8957035a2e345a68afd16ca2e3c62b83290da20c425c7c02509d612e425d84e115fe0cec183890b24be0afc14a8297089e0e945d4927d18b631b46338481086228fa5b2c12f1ef52bf60128b8517aa2bdc2778957035a433c25c84bb191a314c5d78afd15fe0cec183890b14de497c648848116ca23645c74b4d9582199c5614afd86520a9c5e84957952a00945c28bd515ee12e425d81b315fa2d3419c82a712ae0e945e84b4d860a0ca45fd8c8d04ca2c9a57ec4b909762bfc182833a952b00945c28bd515ee12dc25d8529152a23cc57e81b31ef605745c7823f01fe019257ec52911e613bc0d690cf16992bde12485270a520e6c57b8c56952b00945c28bd50492149c2948be5152a0e6c57bcc8d04a609ac57b4a95804a12e425d8afd05b22a54646833d04be09ac11f8bfb164e242c1838305171e497c4908cbf176612046564afd897212ec19d823f15fa06cc0ae88d1171d2bf625d84b9067608fc27785270a4613840d690cf171e249c4919141077214042488920952b009425d832905b22bf44858307060a29bc0d98a9524be2fa4648825318392f960128b8517aa149c25d852918ae0e6c5f2832905b22bfc4858307060a31b40d98ba924be316c5f4c48112422d325f2c5290a4e315c1cd84b909762f9419d4bd58a4e14a45ea8c5718a6318c1cd825b181e2f96153832912af255c61b4bd58a4e14a45de839b179e0a9c1948bd104da320c1af8c4297a331d461c4bcf979e305412b8c98979f094c1368c24977b32341368cb4969b2d347bd4a7594ea2f4a121c5570486007a5d1c03300ae025412380cd20352e5e02b8053057d2e164b38b8497270a3c8ce4b858a5226e41c18b84971f13bc2758523097614a40ff8201169a06cc0b1801f051e) (ReplayFast.packedGroup 6 0x2f4e07f823f17a52fa60c0814c8487090c1234be5830a01925eac3f122bd2f4e1f88064951b0dd45464bd18826103c5e7c57912e92f2e75b835f1dd12f1e238850710512ef646c801e9767233c00f4baf837646325d4c18722a92e8e1ca86c7030e42da5cdc315061a19ec17448f191e2007a5c7c10721e52e363169124970b0ddc1b98a1c9703063c1c981e2890b141c2424a8d86e60ddc54645b384c616ca5bdc25724d92de60bf90e696e3131c83348858aea22125b6c26724e92dae3a5917296af149c5ab47e98b061fa25b3c05524e5038605880e096cb1d6c7ed4b61831e44c2109c4c92239081e103821295c7131428090da8e6307c4891422b861608aa26cc62d09b21c6a362c6c50d823e3c571873096bb0fa422c4b5980b2101c1fb486588322192439c4190a1621ca568c1e7030606d4568900096af11d41dd8b518d76130a5a6c6e324a12d2e6ae839f074238125a4c38f20412d0e3a78b398d4211f259ac75907692c9e35b924a963b221c43e86fc962f14346ac4b03877a0eec083846695ef3bec76882531d452bc637884fc95df3c7476886551e3d2bb668f924095bf0ee41dd841095af0e0c38c81c7895a071a565c06b20f92aa61dc83bb0b9e3cf2548c52708ea0eec53dc6c714f52a161c1917082e70ee41de817295070ee41dd808f081d2a061dc83bb201d29fe0dd83ea94fb11d41dd86bf14f7061c2614a7782aa23621f5c3eb038d29c60c7833c9357085c14349a98d4240d24d0c9a105da0bbc73a49a19cd20bd476f492d925a24ac1e0892e9337085c187499981f6109c233484f8e7e4562419c50d09211fa624683e28fb716fc8a846898b2e179c2af45c9955241321abc1fd07550d4e0118529136629ac1ab83ab0b92008c59a89cb06a627a4317c0930ba20a1a1a9c3530a4a008c4f680e90a4627c429389f724ae20d47bc81a5109e12b4419435794d626a4011852906ae26ca2e4caf106a50d5e1a9835700462cd417585250a4e27dc4f680e906e2302c5b68b49173649dc62582b90f6633dc7cb862f24d10d4e011852713ee205c1ab8b3505d6266c3ed8b5117e2314c93b87b90fd21724344838506a517262e4926b14d51f6e1ab85c9166a29ac4d083a9102e0bac16687db1f06266460549a193360d5c40b8b3505d61a241c282cd0fb63e0c3f3899906a62fda4cdc529004626ca4ccd27715951a2640b82eb18ae2fec5488b588b930d5c59a881705d62d2c5e58a9117a50d5e0118b35139629ac25d85c913320d5c344899b036206d40b38b39127e14944f689ab0a4e14a458d8a85150629f426289a093571494291852914fe2c6c56f435794d617241ab89a987522f8a1abc4ed004629ac4cc8195166a205c17584e1076a302c654870f03e6081c06f8443199e084c1ab87b8934f134c26e8fc293430dc419b86b7070e29da4ccc5c906e229ac01185250a4e148c2948689076a1d643a7899913422a1453f8a7b15022a0c36f84cd0a0a18b42978aa90e35268601185c906e229ac34483b50eb21d3c4d049a58f62223c38d49a18a4a149c29189f113e627d44fb8a7113d9266629285270a4614a44cc89a5135626844d389a914e3141436f925109b62432344c5c914d60ea466f45c980462cd44e58a6b102e0eac1d68a710d120a1c13f823715ae07cc13a803b09c21b442e485d11ab20f841dc80cf20152b5e0118b35139629ac1d58a710d1209fc01d8235050e16741d685250a4e036c8c280b10582199c32785590da248e41874a7194d60eb41d58023166a272c18a8a7102621b441434ac395ae0e0c53b4a71862a0c3433d8a6b0756008c59a89cb0a4612ec29481fd036600cc06d801905d208d45384689835a1a22560c75907592a762be831495331b4418a470b807e15fc3854a9580f241da547c6390c6a157a545c235067529ae011881713cd266e25d915492cf17bc2af484d80ae025240bc39d16ce3dec5b38b8d12ce14a4293839d13360e6c4268235102e04b409882bf169a0a124b3c5290a4e0e744cd839b097612e4426823506760b6440b8023096e02c4156829316ce156c535813100ca09fc01e801e909b008c4e58b67073a205c0118967109a2c4c0988f7a92cf301401e82270b0a2a2a4b2c03d246521362bd803d044d205e40b8b668ee71dcc93b481792ce205c1ce8a9516ca21345478a99060a259254ccb6500462c4c4e582b304fd2a565c083a516f529d6014896c8acb15943de4817902e2e32535c39d1ef526be0dd906092af149c29185cd0ebd242e2bd8a6a902f2d9c4cd80e5073a008c25c8527097614a44d789570b02242c3348a6b16f221341828817215a0e6a485c5811ef6008c291852914ea00dc485822694eb12e4426830b0dad213629184bb0a5221324abc0e516ce266c4d78a95073a3dec01185230a5229d44ab8bf70052314c1ce82eb0cd22de46528571042a1eec3c2861c94eb03944cd89af152a0e747bd80e5073a008c2918529074a29d454c8957980a255a54cc2eb169a19a45bc8c6d054e2c0a53acbf1073a008c1758aff181e272c93b82810f662d347dc928916b926be1ce8a75135d2a565ab83a516a129d67bd802314ea2a542bd813714d709f45354a958972149c25d852915160c1c19d839a94eb2b0c7bd802314ea0ad43364a8b89721b5a53ac57b04f204dc535c037044d))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc0ee4461a21a20d4964881c8393072c0e484ab095a136c26e84611fe61c7a6e8c83524f536ee6e882ff1b75404e80981bd15a14b8635d873f22d94b7e0f98ba8a5bb06ec1ba81c8a5b71b9c39b864d22b149fe7ac927f056e0ae419e52d98e8640ce35d9032a0fb3e3c83e52d78b8e16f47c7504b83761b8c825828ca5ab1d2c557527b8396072424e927aa21b06947bc910ca33f0b148cf481d8a620a34268881c98cf141429846a3a18220d463343d98d460f625eac08117a948960f78f72a38713148e14483898a120a242c4c709093f5e2678fd690bf1d2c42f453f828a14fa0c6c1890319401639f90048f7f1efc7a447478d761d1a565c34f15952a161c181bb01d22a1492a9224a58b132c07492c4a5a71a7c7a452d1860e4b3e33d86b0a59b0b242d6812708020394895c3e7095244ac2364ad783762a8c7bc86e315ad4b2e1be862d038d43d609280c121e94a960bf92a498cf03a4961828d09aa134424c81c92226319a40ec49d10394b2626a8530903b03a440e845ca58f3ce495b52c587d24892961c531218220d2960c5bd07de103295fc155107d3eee7dd828c8e3b18f442741c79ef22a8c38d871d09ba071a95ec71b0c4e4a6295dc2a318e20a7295cc6bd0db14ade41a8530a56b16f436c52b38afa1ac2958c2f90df90bee17d81a2a55f35a40908d94a55b193494c52ab868a0e9a954c71d09521362852c06721494a8e03592a2a54f20f43d7909909aa41828d7c4cd02ee0e1435b91af134e13547a252a58d6e3d128c0d181111941fe038907ea5470d240d152a18b821b6a860c1a51ef203a40e581c90956430294fc1770395170e26692188b73170c2dc529d81ca47922dcc5b90abd4a6e21180bea35311d48d45299820e4a3a94bc6190e214a56225844d091a44ba241c50109054a4e23c847705d14a4616289caa51f107c2344fe78a4a3f9a1edc3db09214a3637b8f2498830434620489985760b041208898a21b03a488650f5883e49fc226862721e9443688684ab08bd4a2e164928380de34fa940c35b1d4d49fe20f9182a4fb01b409352258f5a3de440d8835244a116a8a3c5030a5e20d47bc81a5228d49ee26a852ea28f106407491468be7107c2f952758dce33ba5f2c23f17c944ee7af913a9fbf12d40c28fdea25b18b489690ae864f0b54193527386be3802936c5ab0cb549ae0c0815d035d49963168a22a4a3186406b8c74a48f024480d52418afe25d291fc04102e1478e8f18e26a47715b410847e980861fa291cc367140d48ce3fd883d24ad478e1d28e0ea3a3061c1cd51cf87d2495c8e6c835034a42ba8dcc51701ae186483d404782ca011a8d3c36713f9467691f865ea327088414e518f84aa20c25e9c2c713b5064603d819117a54636505815514ad401e3569006a2c3041c8b0480f901e20ea8c2c3e907fd45ce02e8246a2e315fc2be8d58a2a300ec0b6481d903a1ec40e2514f89ce2c1a89fc37f1f85017e1e6844880b7017c02d4fc38a0a3f0a89ac053003d44c65338a1aa247295451c83c11489447600f8bef01f204ca873c4e51ea5436e03b8bef027143162a8801ea1771a6c34150ad8ace0852854ca53058e2762851c1bb1509426e2b98214999f02cc2144ccba40e03721eac43319961bf2023c3d51f9e481c90d80468e5b333c31d84e509ce119425e872ca0fb2cbc6774549846a1b1c1ca833c81d703ac2a45067879a1d9403d840ea037035c09e500f8c9a33ba6f5ce0f1a3a09846f54fc18bea2962606c3e918193e766be8d430236365a7b0c6c9210d3036074841918193cf623b86c309853c7e2bf83dc9e3b024c0d94ee38d561a642af4edf9f661e0273ac235050539a60a78314981b30340e54cd58d8e0e5466a4d658832463a6aec819103a464c4144d5787da103a68fc223053d1d961dd876499ef1d448f14cf38f1e049a4b7c3ed237225ba678c7f9074d33be36383950e6933a63638395234d336611a827e99ab1d148d34ccf8e8a14d2607c521083203a460781c5093e333641487a899970efc3428b1699930efc219423b842e08ea661c419178d32fe11a8bf6997705dc6ab909b05e23f0265bc071034532d601e8c4699630bf473b4cad8a82091a578c55d0ab60ef45784ca5999610c46784335867a0cd436182e6994301148a74c9d80da347264cc0410451325610b8314992348ec1874c8d828a0b9a644c6c90d863cfa61bcc3701020a1a11dc079047609fa641c0ff046e0afa63ec2170539311639e8c4498f30bc47714c75842e0a92638c581045131b62f2861a98d319e43784c6781d2116a631c0530129316e3a4838b2175315e1c382e898a70cd419e818b05cd313e11a82ba9897153c2ac861a975f14845d74c4987e2104a080c1010275311e2c28228988b1b9c3874c438c7e4382620c113003d30f627c8466986f30dc14346c58d8a469a61dc221054930e6300855e986f44d404b47478e8e0e3c8d34c35870e0eaa5c9c2c317260b02618c217227d191e1c587470c8d26661f68998985b015c04c4c2987823d842974c258afa308693091d10c353076281909898330b1c1658962982b05dc8064c0f883203a40e28c0da226116a605c2c713952b4e1b3836915a5301670d835b1bf530062dd85c51f1d2fee6328ce10cae33b25fbc21704fd2fc61dd847509852fbe06680d3003d) (ReplayFast.packedGroup 6 0x12529e4ce1d05ea37929e3c16726f133a639f8ce8a78b1d5c8b653c38d4e1e92954caa3034a18b495453c186d227d29dfc7411c954ef61be81c888bf060c08181dc839318b422f80e903913cae31685f51e554eee0f7906ea773063c35f9104a35714d42e58aaf0a1a1b6c25e91aa9fa7133c7e953b78a2214d28d5c40d0826160c8d5519190a646427a7c5171e9d376e6f982671bb54b161c383b29ba303a496290c11ba14ed635e85b70db132ee35e86b919754ece9d98ebf1d2e092c73853b3a76639741298e52a767093412f8e8a997719cc4178670903b0d0c65d47098a2a11cc88d869f203e1b6c36a83b90af2010c25c86bd0d7220742af905d0e114ec60f683b2a75f02b479653ad83e63ffa9d5c1f3127d4ea61e089eaa34315dc8d0515583e645529d3c017003a064c5f853a587160cf29d1ce9904c63a1a8d0c6bb0e664684397519b8d76466a82dc07120b5202e1e0880aa743010c1ef4f4b9e963af265dc3850d6e32ea951c4cd21e305e49514d2ba2361a7c28a8d2b21e146a600d801d038246a29cfc1f50a7532ee0dd8cba8e133ebc38443c9805e0f229cec31705d138de2408e36a73712f4369539987f2025a955c2c525554e5e8b38844a72b3e1c24a4f198d7e42da0e3c37d038d1eb66ad83fb1e31117e3d8888f0f5a206c074862d08bd4e4e3ee9182a723221c3d486e3094e25aa9c7c37d038e40629c6c4ad0936068a5b0cb6109f644629c5c10317014e2686c84c286431afc82483210da94e1e0468132a70b1b8c38d531ba6363cea421c6bb0e7e210c3695233a4660e9a672c6550cb233929c1c6f718d54e0637490fea40f07e429c5065820641949038fcf02654a360f683aa9e534a34794537f8d4e1bd20f0c4fb03c14df6313920aa6f71d6c7a853798d4e3df29bbc01301b94dd62878448a6e707c499745398eb614e29b8d00b1ec54dbe28a84fca6db07d43d1536b9e7e2ce29b4c14f03654d9e76c83a51dfd4d9635e86b91e7d4d8e04481b2a6c31a9c808526386e2498a9afd1c50ba5466e1c7919aa26f44dc8ad530387823b3a678c7a119e1419e0dd8fc2842720dc7af821280bf035427c84e90b26017c0238143103a033c833900a81ab13e427483d101aa1122759ce6f1d26092c75d4c998b0a32626d1c5910bb64c0a682cda31a0a0fec6d04d379d660fec69b535d8aea186a9adc513079a111a9acc399022a1cd427b84fb08da12fc0f252cf8d7e412436a8577259d4d5e04981b4a6ab06040ae81b0a6a70a744f35351a2ce0ab48f6534f96ae249a304c6090a5d4d3605780dca69711dc17353498866194c1fe5347830607729a2cd6d0236343a53dc52714f54d0e0c28f74999f333c27e496d8ada25b27efc1811fbd4d0626791ba975307d45d4533f8d7e130a929c10524a536ee0df81dc996336ec1808cb09ccb0bfc732533d85e639da99dc6d90aee1bd286ac62d0dbe43544309339834a2a8c85784a90e2d4cde35f8338a66b133419b5333830e0ce2998c805212600d40b84f318d723cc2997c75b07694cb61c38a9ea6570e1c0f483aaa4b7496c0f153298eb607dc29d53278e9e0ed2992c60f26471d2c59c5321842e1f6c140484390861bb4427531f872a408298ec2b90ce14c6e97288349feb126c7fa53198996219e3308867262f20f414653158e1a1b6c36a859920b9412e825931395ae20d2988c4b508f213c40f28447089a00fc8b3530f81a2036400f4fc7831e25660ef8fc703c91f0e4ac87c28e671aec399496788ea11dc27884f312cd2ab62b78aac809317640244aad89020f24556868e97bb2f745ed84c29bfb0d641af8dfca61b1674984530b8c22112a984c28b048e018426153078026003404c4e6b852e242a6e5ce6b05fa0bfc1778dca9cd74c1c17883011cd54c1e6dc82f31b810c0e181856f042a12043dc879902b14c16006828f044d1f1e3e387d5260708cc002820aa603063c26e92ff89f607928ddc3472375072e0bf81ca9fdf133c7f747658eca007c03f840ea49b0e1492652fd8eba14ea876c1bd03b90b866d682e11c2139b608a82051701011e0478513079a164c023840f02be1d9406790ec82af04fc0ab424f849e09847484dc3a5fa370c1788e6ca5fb0bf41778dcca5f7109423652f98286070297bc62d25c948c62808503147d3d760f9808f036d049691881249bbf3d746ef4ad583d2060c3a186bb15a9496e0da81b100a600d492d50c5a18a08a297ac03725e715ec11452f188f211cc0b852ef9db2195c79051d5830607a48ea51d98306476264cc30b19314bb697682ad05394bb60208c71055a0a8a975d00b0f494ba624e84ab08014b9e03780aa9dc307dc13a412384a6048a73bce771cd60bd47704e7785da0bbc73b4a7f82fe29fa5f1cbe117c613f2972c1a51546117a971c38b0d8e466e3a1919aa5431af435c855f0f6e4a82964c63b0dce213a93dced91dfe097c74240c3804e030a938c26324e1489602b827701353d9e72c8e7304ae393a6efcddf1bc609b46f34f5d9eba098c7b34f5d9eba382a8c8c5412321443637385110e761c3287eca8f0cd543d67ac80e5059643d27f9c5030a6111664308867034a20f4298828d09a2126422c481d828605aa24fc47308ee1ac222ac49f08aa20a226ec6c70e69117e22f845d095243f226dc105244a07bc27284e908ce)) (q (ReplayFast.packedGroup 6 0x154450c81870d7e201419c900305ce0c242e986d692334b7c4608a1891fb0fac46881f3075622cc1f588d103e623f459a838f126923f61b888fd0a7222d454189190996234a48cc6b723f523f629c83eb11a222cc0f98b35126123ae3ac92c491831d648b684c122a922d647588de916722cc41a88b512323cec47e48b5918214e445a8932923322cc95b48c1916620d429c88d707d623440f988df1e7623f429688c11232061c80188d292332a0c48b48fd8a0a5052460d04d1e7618b4296924f0832236446a804711a522d61f588b511a122ce46b83eb11a2230445948eb8a0a2462460caa324c6375245ac1f3076122ce1f588d103e623a41d8c74307611d160f983b48e6307cc993453987d623449948011003a006c00b8833177a1d141f588d111661d1446183eb11a21d6c7f285391156004400e83b90036005c39893f1176623a41c088b527762a04449809711a60f04036838d1a9d22d647488e30856235c2ad85570aa2193c30d8f2b11c11c7e31683810d6e1c7a29cc74507d6234446a850f0a7222ce0f888c2912307bc29b474587d6235c3a288b311a21e8c28883b922361bcc0e1852303f246a436e86e71122505420c81bb0a3a141c5e388830f523af44544891883206ec28e88bd112223045e387a9214522ce45988ab123a148c47e875b038622d447548fd803600740e181c1037611d447e8af109fe220c449491d8eb607e429d48eb8a461aec62d93a69167249428e81bb083222dc45987a91d7a418449383710d761d0439788b589ce14d2459c6e1178e20cc490488382ee303a3a2d0e311aa070c2918475003a006c28788ea87d71d141f583691952220c45f88b50e9a41441b388b2910732a41b483eb0a46220c4618375073a235c00d801714fa2474288874d26da46a408b889d0dce367a654c36907d6220c46188e302fe148c0dd851123523fa437388e891d70704475853487d70fac46f488387d61d1444188ab11be07ac83788e091fb1b8c370893691071d1444188aa91d71d0457848838ca20fac46b855b0aae501c327888311bd22b60f39156910707ac3d1940711060da449b488383d618b471183a51c190fae46b888307d60da41dc88ad11fe446c47c8f3b106a2a8c47588fd16ae24044d4836711dd2d5e1bb8dd491d7004400e801b002e1d2c82a89010dc60ddc38c904d0d6623c48b68a7d20a223ac654834b11dd22b61f58369125e22b45ab817512d63de441a9408925f0dd482548ad83760dd429583b9126e446c4978a7d102e0d9c48943eb86d21d1444188ad03760dd41dc88bf2236412c45e88c107d640840bf83951169220e3a28883280e0da486988be91070da42948745110624dc45f8a7d123a4134446883d281314c448cc5012829220e3a283b92236220c46088bd0dc60ddc262850123824fc445a48838a52060c5f886b314fa0ee488d9409123e2464371837711063ceaa04c3b92236004400e801b002e2ef479d883515464134474540783062d5aa00c6bb280e50023a2d40b0e8a235a8c4c7571ea13c1e0bc918920993756371862d0e3524be499892f23e6247a6cfc0e90736367a3a2c7451aa61ec4447837511d21b8c60a871b0d6618b4470836906ce233447186a10e961b523a2c011003a006c00b83691186238ca0a88e906ee3754446940f0f464fc40f78bb311260d1c3a29019119a50244704dd58022065400e83b9223605b4371801b002e1c6c826862d176623841c9874b1e0e375453b8481119a1a8478b540ba816230c1b3836928265034a0ac3b90022007400d8017177a446c471540d9aa63de441a940ca8271aec29381950e824e9c4719051119950461cb9020a81f20f4a06cf3b11bd34c635d8d30a8170da4a054d318e7e34c2a05d0d311c5502699288caa80f40840eb87a290670ee4008801d10662c5ca02c6a702d5500e35f8bf0a7971a9c9e554018a462fc29ffc389031e4cda97ac27d25e94ff63a18391075d4fee00e855d05d20044350831102da4fe60f483b4a7ef0e349d853f583da4e2a9f9c1ed264d4fc635f8529031e2fc29f7c4f309da130a9f6c4e109c647129f5c4cb20790496092852e9873182c61c478d8afa157a000c7850f1a031400080ec90e70fa41e08872a7d3024409d52d18b0a4b429f3c5d924d14f963138468a7c7172479a53df82ce164a9ecc0c1054533e608e8cf88a7b092c29e51859a1a0d7c688504387d20f0420c91852086116a8e1c16703611a1e34391c29a5734ac1dc911aa1af486424d90d6a3bf0dc48f74847899a47ba104c2090b22211a8eac25f1d2141964fb93d327c6279c4f8906507024f62832c8cb02060e348ef93d923aa3d9427486b7209a26043719065111a13344f7883d244614044f5924b27bd4f8e9f1837b27b14f8e9e989f513e24e2c4f2904d111222343d0883d27c6260426687451e7646ec4f189ef029e124a9f1c8cb06ce404c4f153e18c5a4ce298dc62d26354f7e06a89e8a7bb0e043a253db8b9a19ca3a2c6b70e8a41329ecd38b13c94f5e0ee84f91efd4f560f787a299e305e467853d3a1c627d2678c06d099e0d1c67881a2a0330b2c1bd92a920314f463a69050a2cb04548b25381849a3b0234cc69927014f3e1b389e2a79b1afc9e24ad98d7e45b23f1c4f9088d1d163f182d68e5b1d1439642d782f20b5c56c53cb82ce) (q (ReplayFast.packedGroup 6 0x11923bbc3a70eee1c6a481d33d120532c665882f705ea0be46e04e2787f24652709c50f0a224982418c5db10623e941054df58ebe1b4438847698d861da2556c14502d925b60368d548fe31fc410a402f805e2ab2181c02d06051296014896c88ab129422a435384920d4a695c74b1a5537463ab91aa9b3f07cc9c34d918d764cea080c07b0201215e2818856895f0a5c25743c98ade0f226a7c03724491ce639c90b096072c0c17d4965853625921ecc51307b1351628b91029a67145494a4c37801630da578c47515e12056283881499ef144467b4d2d8d7a167436c4d1d9c4e383c1358d2d14de3472696ce0f1c4e094c6fa4d218eb22a82644cf3f191233ce120833c995300fc22184132329316e2b68f2e87b7144c1ed425d84ba316c7a6826d04d634ca62dc25d1a5a3a1c1378e9884bb316c12e825504ae352a12ecc5b1a7209747604c5b84a6096c12c8d3e9853316c6148f6704a6096c72f4c5b98b64e8c12f82671d19316e7278e4d04da3952614c24b04a24e02607c381164d2c6e0c7833495d70b3c7d58f9895bf0fe41fb4ad58c9a4d62565c08d03652af606b8611116219b492f8136955f12f420948bf830622fa457c1f920dd0d4e1a980711141225e457889695530d1c80c4a858f4246ea48ac26d04ce3482488c0670b5640f2483c5030832493c99c8717106a126c29749058a062baa3d3c7a718cd23fe2d6903c91ef0ee4008801d0a263564a0288f38a261242478cb61056e078a0b5c5150772004400e816b0921235e0f3818311ad23b61b98a7e82d705ac6ac48d78732475a45fc1e723ad1ab679d8839101a20dc409850109960fa420c83c12692473a0b5c6ad02d522f61a38fee91770ee443f8f1b0782236245cc1ef23b922be1a988ae9163035c985453983de18921f5c39726010bee1f582fb11a10d4e036806b120d0bee49182fa86130adc0f242fb8a720bec4788353061222e445f88bb1686186445848b98a720bec4788353122223a4266828d106a2b5c45c88e30772446c3a791ad27f522e647f88f711da22de30c8b428a73244447485052282230c488850511d2004400e801b002e22cc9f88bb286a7244446b83530a060c241f58539116e426441a8aa311d2133454288f30232004400b904d122a1afc0c7839306724ee416a8095120a01ac6a245399222235c474850308322d3447083530612046400880170eb214e48b486db012a172c55488af117201bc6af453986120d4c08c82fb12221d6400880170d0a1a9c29c8097117a2aa66af806d11a522f628188bd1172215e2628c288a730bec353853906120d4c1f58aa90aba156c378875908562abc25c88571fa214648d4485790ae2af2554c3b922364c9413a8b3495071a9c7a449319bfa384a488c53911bd0bee1f5853911d20bec45a88df003a1574173914111660dac48888ef27fe243a17dc53911be23a447183091156235c1a9853907d622d446883b9223624c400e855d05ce23342668a850022007400d801714ee4afc46182fb02ea05e45d9838d266d0bee342909910721e8426683b915963f4c17d88c5214a234a498c011003a006c00b8bbc86a70d4c474892311e30fac468435387d623441a98931112623c494688c291e3004400e801b002e0e341c388f086a70d4c54183810d6e13343718539116a46fa541c9310a72229449988fa92630d4c0dd817712623fa429c891b070624d60dd84cd21664182498c3531d7a1ec4447853911ae22d477b83830eb245046ea8930926707b447e435391560c261a98309124b07a447ec38d07550ece3ac93f8861314e445a8309124a24d4184892511fa14e41d988b511ae224c8a287b1111e41349618932926b23ec4598900924b0d4c491c743123f0e3c1d649178d761d0c8e949039cee399417c8e7691fb0dfc1c0890086a70fac46b853906120ecc44f835311e6060c9a78923116a22ce8c0904c86a7248c1bf86a286130ecc29c83eb11ae006c00b8309113e245453e93f111e6045c1008b1a86130ecc29c8309070e0dc446b8011003a006c00b88b312350c2618483b30a72235c008801d0036005c1a9891b113a23f43ac92e115524fe448f891711e20e0c6e848fd91ae14e41d9830906a6246c44e80110ab6007400d8557002e286449288f115aa07a448f864f0c5a38fa1a9c1871e310c261d980110aba007400b83530eb223f49fc8903030e1afc8da8fdb0672026417383090365240e2ab80171206091c44e88d70022007400d8017022e23c449a83830e8e247a49ac0e91b363644860825904a633ca47ec3530eb20ecc29c88d70022007400d801706e20e1c48d889d11fa13040c18aaf11e2374448b48fd87660d4c1c3889d0a72246c1b888d70022005c47e8a81013123f6008801d0036005c0da81e911e2374448b85cb15bd0d4e1d9853911ae11d41dd88fd1262229448d8a7b27e20d4c49988fb06e2072247ec3b311ae004400e801b002e23f41a98a1912062274164892511e22b540f481832292078c48f806701ca18b49728cf2924b1a8c23083830c4e247c48cc7430e650d4e008855d003a15440c38a7d0d7e0ce41738023044e0d4a47ec37111ae004400e801b002e0e1c459c89d0d460e3447843b387d6234445988fd12320ecc4908387143124863ac8744876707cc4908759076524862ae801d0aae) (ReplayFast.packedGroup 6 0x8cc12582eb041e1eec3c2861d16fd08ce0608b730c3a1e047d9823318060dbe12b895e846713cc271879507520a943888c071d0e302210fc2571dbe257a0ccc025043e322c0268c3f08e60e840cc82b113ce2dfc1d5811d275609d20ccc5eb0332325c23b8475052e085c1118c9b0abe19642d18c1304ae2a3c4ee421f809a0abc61f419988ee11d42cb857b0abd00960268c3f05560dbc0268c3f0bd611dc23a80250abe087c111857b0466272a012c04d187e0abc0268c3f0562165c2c5854b06de13d423b847508f212cc25a833d03ca0ba40128217165e10b423b847905d2066418e8ac28333406463b4025896612d419e8233009a30fc4e58221085e272c23a8479004a0a3c0cc442f88ee11e425984b5067a0ba4216cc1106b2305a119c25304da308a012c2330f821654012831d139d00965d8802517050dbe0268c3f08f22e6c25984b506dd0f265df843117690ea623b847522510dbe15582af06790d8e1408c2913950d8685682150ae2339a064c029004e2e7a026cbb90182138c1448361054613c422689eb02b60bac23980c906c60c1c6508cd119b601346624363814a11cc6688cd317fe12942188121198a497c59640c986b6030414483610546056c1b18c930b56032413689cb05020ad465743638b5612cc14c436182b60324052828905d612cc3ca8cd106b632bc14c802701820a745ff90ad19ba1eec332878513e6030c1658be107524d4a0adc35f18fd03262a1835f014a0bac237847302b62c246438bab167e009c3e987d106c20d8c3c287f3019210ac6508c7b18e60c44216842f08620e9434284df06de220437e415b8a860f24052828905d611cc1838773042e08843c38bad193e304c6518027167e1f3c3e98fb30f0a463c0648b210856056c6508c8e8f0f0f242a18773042e11dc23c83a50f0e30ac1ad82531972315c4e847878792150c1d28307014a0a242398b3f0fa63e5c3c287d700e6267c5d08c2f1846009c02687870191267e0528b3f0f9e3ecc23b84790b22094c4cf47738a860c1c1e480a50ee62f0c5d68ba117922cfc1d285910f9e279c7d98b9d02460ea45d8477388ee11e41ad89a3193e1dcc65c49a388e627bc01380a5051211dc23c8b3f0fa60af43c280c9085632842fd8773874a315c4f345fb99461204647454397fe0f24175835f0a8602946438c1117e62cfc12587728a8700a42a187b30bf6083c1258c128a87029423b84791f723e5c59f8c9f1856097c9348543133f4e747cc43c986be0f241d28bad18e60e9464f802707420e94052828905d611cc59f87cf0fa63e0c3c280c30c3a032409082c5085649dc4cf830719422c846518c8f04ee00dc0ad499f97f20acc5b943c986be267c1ad8027014a0f246438c77167e1f4c3c2861d05662df21e4c2eb06b6009c052828908ee11cc23c82e90652322c65c8b3f0f9e1f4c7cb8f830f0a1f5c2fd80c3019201cc5fc8121085632cc1838b25194232f41e48caa933f0d7c23b847917560ba4194835b176120be0ec812f03f51e6e23b8475105d1e1e81e8c1a8ef3095c60145fb8052097c107407384da2a4a026c3c9077e03042bd84f108e6138c3c3844f009a01cc59b843127b2089c56d804109022c32039c0c10546030427183bf09e2113c2398227139601041358bad1e9a326a026c787187e0f2401580a50bf604840268c9b08624f9c7d080c4809b30fc1e48787042e17ec23984b5009a053c24081970366268a026cc3f0af609e410b85fb049215bc342802b076e13cc23b847509c6267c2cb855f0baa01347468c26809b0484052804d24d249bc3e78fb30ef208bc1a380728bf715bc59b84310bb24f9c3ea885b0bf51e1e61f83c90ade0edc0528473096a1e543c3824904f2085c3cd899f029e12040d989a3032e395459d8b110b222cfc13a87cf068e3ecc7cc499f84f2092461f80a52166176c59f87d5133e2c3458c8305041219dc58f499f814a04844cf479b9642327c4188c128f0f1e5461f83c90f0e1e6c5d68305100f0d7c639479b879230fc3ca8787014a201c3cd8121172a0c145e1899f874a267a5cac3c90f2a30fc3c388070f36048405283a5133e42c23cdc79b187d201e135879b961a0c141af8b1e8f0f1a1424084b5029e06cc052847306220d6c4ec898f0f0e2c8464f8121167e3e84061478788e609ac732825306922c641948a1487930bac01b827d214a1e5460f8c5f02b712040158c3f014a056c40383c907f21e1c061877d1f2e2cfc66b478782322e5c04c415b814a1e1c3cd87d50c3a056c59f8be7172a45560ca8c62983f42942b783b7183d44d6182910386be313260fd103006e307c1828bb8983f30fc05280c109ea13c423a8479096612d460f805714de007c19c82b3017d307e59f87d50bb6307c33b8c7e983f082460f51038f2a42ce61f8bc3060a42c61af8c86a14b4f64485505586be3212825c2b512cd40f62158ca0a0330c6c4f2486fa31e09544374ab184a60c6c5584c63825e318a7fec36914bd3fa625884129fcb11cc23c923e9f57161436b4fa5807249027b3c3f901391e562cb87949e9b12042188ada9e570da49e9479588ee11d42ba87949e331a8436b4e9989661b5a746c7111d0f1bdc4fa4e77806611d423c80ad226939965d881971649395658c81971741393e2188cc49c9b131c7fe4dc189e2)))) (q (q (ReplayFast.packedGroup 6 0x144c6ac48758c32112a42cc85904ca09ac72f48599d820984739485583d21dc60c1925b212d0f264d883c9139d1bd63a186bb071e1dc21e4c3c913b606ec42a837f03761bd41b589cd0d4e47cc4ec48559f2a2782427cd630b962aba417c6e70e6e1c3a400c37b23811fd688790290cb51fce0b78aad061d1f4639f8aa08f8712cc2f48fa68f831d648b48cbb0db11e6e1838c46878f15ac01583c68f2f382468c81211ae11e3634886828f0f145c226478185ba1a0a3bfc51320f51de637686ef165e480a3b9c58f0f851ad66588c8d120517e600591148b9f18442d8c0d70899163600690f68b0b161c7cd8f610abd150e1b589b4885f0dac4c1438f871e10bc49189fa871f0dac1c744ef837644fa257c23513990e3e373842f14560e3c373842f1456238c25786ed0e6625a46c8868889bf19342308a4c895f1b9c21787431455129688f883888df15e42bb8d58889f003c04c442f8dce0ea61b3836386d22822168c55f0482314a119c5a107ed085614e89f48333063c08181e4819311e49a5404d85f20bdc41f404b85a2334a012c199004a013461f847708ea12c425982150bca0d8c02582a70b520ea2025c36305d6012c0cc80c90466083c3de87f5004a10bc65c8cb30ace1dd2217c025096613cc39a844f009606640268c3f08f210bc2378317173511be11c824109ea12d41548ab303ca2f02227c363004a12c425985a9085f066410a804d187e179423a847707532a742af436383322a641d4421580960664119802501820a944e5821519a60b442178e4f06c510be4e584730af20d8c21583dd0b9e27ca1b1c47708ea3e142ea87da85a3195466b42158096066406082a51396138c17580c90466083c3da87d9004a013461f84f108ea11cc23c821519da33845fd82d10b662e444f780b7243e014c00f8039089e4ea466342158096066406082a513960bac0648233041e1ed43ec87bd10b600940268c3f08ea11cc23c8ce505a208544f38363050e015c15383ab04ea022400f80b7171508561ce856d13960e941d08c9f042a2dfc23a8479016e487c029801f007202245ef882f19550ea601282eb009606640648233009a30fc10787bb0f0a1ecc7dc8cf50c3a2e6415482ad186633043bf8ca685a30474168423397fe06661d48199004a013461f84b1096608cc0cc8025085e33945fd442f8752085c0cc804b004a10bc2798473096627bc46488c713e64f14427866b13e227dc3a58759098a27d44f383a50742326c64f83370ac6175c2c686b50b6110be1d48217033233ac4f98759192e0e944f343a98332012c012804d187e272c14b83a919c2339421743a9804a012c0cc804d187e272c14b83a9085f277433593250eb20f2e4ef83c986d227421d4c65917f508ce90783a8833303040cc842d04660d86662843119a508ce06084e3033213c4216844f0096275410b89ea8333013461f82970bca012c23b84750fb6272a025c025009a30fc25884b3009608cc129825503320d841d482970b52242c59043618466092c1298bf4833308cc12a824b018213c423984e306c2066458a8c0724be113c5fe8431054a27aa1b0c23304ae09541298025009a30fc060847508f22eb464f8c9b1642325c0138037121610b4647856b042a21641478785003e18740298b7e846708cc06084f108e6138c1b083c900960d8461382331742009c0128c2b0492030417584f109c6306c227856b0862085442a885910021e5c3c283cb185e0c1c30e80cb13d630445ba81210442055c58c915517990d86119804b17420924012804d187e11cc25884b3052e0ea47c385a9183630cc33484af0e0621d4617423380962fb412f8c12842b19542eb84310bf1031623b84750465012e02580c50b3a0854601826d17e9085612f8263192d08364f289f7070a26ca062c4b5009a30fc15484f5054e079401284b309e61cd4060804b062a03144fb89b307062fe412f8c8a818b11dc23a82910f1a0a92025c04d187e08540628249009608341838585260a10bc58f8359054e2c92106c3a908ee11d4106855f260a10bc59e829106c110be23a8479006e4a1a106c4e309e61c4406084f108e6161c111844f13de27d44f58ca509021bdc663413f8dee339a025c3a904d610bc01380c1060e31cc106813f055210b45bf804b191d10be2178ca28097028c025861d076e4272217c4e309e61c4406084f108e610b42278c8f193617ec37b8431160910b6278847309c60f262268ca0875311dc23a85e50b02157a10ac59d042a09ac1378c96842b167410a8b3304da2c821b0c4731f0e27bc2408b28842b152c124804d187e11d423c803700ae13bc11340c585d6013461f80c5004a092410a8b0d04d62eb210ac0c109ea13cc278847508f212cc25a84e3006e015c00f82a9054e0a3c982873503ca2ec47c385810792113c53c838315b9031623b847508e603245cf826304c22eec58682a90b3a497c5b78bb5014604742b982150f761e1406283c9046717948174025809a30fc15880248333092c3bc4025809a30fc012842d04660664064804d187e0bac051811d0c3a1e047c1836105562fb42528c2686c31e541b0879b0b462fb41318c2286c30bac1b083a8885b00940cc80c9009a30fc17582330c3a1e047c1927707530aac5f6423385562dd2012c025033203240268c3f0bd6) (ReplayFast.packedGroup 6 0x295c371932d142a09148e04b338fc22954528898f099a05cc51f850313822ccc8a0883514ae3de45dd47e194a2263c2668173147e2f0c3f08a152446465c41a905714ad1f865e1898f14a213341848a57180e1d643f04c078712063c5288173147e294c2fa9223120a20ec524886324a625349dc811513b2079416484f927ca19725e1ca51131e05cc51f8503138245042778a571e0228525dfc4e509ee1c325ddc8211fe227048a28a14971b313c8538cbf051e0b648ff49ad822a2e023f0c7e1235a270248cc5970db11d4e1c3933682e74dec215817314a10ece3ad8ef682e728fc0b98753144a0da452a89a9076522fe781828c8ea7213c0b94309831e0e2c36387431232114418493a482e705cc5298a570dc626b45dd898f0ea6285435b904d111a2a8c41e88bf144a2e344a688d920260eca5c6cc070a620a3452484d109322e3245fcbbb131e26b446c8ada8ea705cc4d68bbb131e2efc3a98a57144a0ddc0c186e314a60e4c45f894d05961afc9dc89d9178628cc93f8a490c5a11643bb865f069616ac78c8a029787132c92b85ad00de20d441c8aa3101a3f7438c47538ea628925dfc9ad17764cac4c74bbb935a295c371817314a613345dd818f177e253479a88351072210441d8393154620343c9886327722764164806b14f204a407280c103ca13a427c8bc3149218b432e85f108992f0e7ac912b20ea28ca5dfcbbb099a295c371817314a62f0c5128377182e2efc38d4c178c4e18b494c8a4897874fd44d64bbb94ae4f8c50a4ad3911a20f479a49ad94ae270424ecad7106a0a3424e849b20190a8615089c090ab023c80d43239382295c150ca67142905ce1918a2506d22954150817307670d9c50142a1864628941d982a1204e1d4e1b48a5485430ecc1918a2511b214ac15089ad10ba2b4a1d9c323144a285452b86e312ee22343d78f371382223c3fe883d0766263c1b98753129a4aac4ec89ef0b9a1844339874b18ce29523a9c8d920890ece1918a2506d229541d989c10c8e409c52b46478dc62f021d9c323144a0da45e18a5486470ecc19189c107121d4c46c885486470ecc3238323176e29521d9c75317760ecc4e04c0983763e525ddca1503760c8c52a884f1f2a295a427c8d923351d4e1918a550ea6263c3f089c107121d648da93b11466253492b806d107220348b293b91492276404e93eb1a8609b46a647e18fc2191e3238a568fc306ec1c18fc28ea7263c1918a55142a1d4c46c87590fc20e445dd47e1942a133452b824523dd1d4e4c7832314aa13bc4e0432398120c8c3a9898e864746cc2668c091042295c50a82450d6e05e4112894d0c1a2d0c501834305ae1f8419190ef1fde019c4278a32981346cc4e08a1514ce2d2452b4b1589ce13dc22442a18d761cfc15090590402458c9708d1d07911d4e0f487531fa12a4654892e290bf063c2a441738a2e05cc34c86a110bd1f4628b861918890a8630888b101ae1f443398f9b24be2c541504c078f1e20d443092570a6228cc601c4ff21e92ff65c18c2897f7036461d4bf98af63eaa5fac46d05f52fce2af86171a3d2fb606c919297cf32ec36d485f8e96217c36d4bdf8c0e0a441514bcd8d761cd25e4c0cf20812f0e8d789ad14ad2f062668977177f4c5c446430989f60c225ddd00512bd1f062e687c092e725dc1a3905e8ecf0a9414e917118d90c9636f86b702fe0e144b98887111221f43ef86fd25620c9226bd12509ae1d9a1eac62d0dbe142c2fa84192672204443d83d4976b0e0c6ea4bb1899e01c447f4bab83d6060c0d74ba18a1e3f9a5cfc74b173b0d8c4fd4b998b9a0a025bfc03d25e52cee3db847c966748c42974609899a1822112d3ad04492ca605482ba844b089459d91c90c1e0a8c069875308fa3ffc599812d0cde16ec5948c470c6a3b8a594c2250ea6183c9ed4b1985da0bdc6e64225844a1d4c58c875322652c661ce8275076916ee1de8b288927139427480be844f09e45cc42258ea62dfc1da8b01073a09d428a8b2d1196089c1128b190b7617fc387422796023fb4249816920ba16ec1134b998b3a45ca5caca8f05792dfe8d98753073a0ed413a88cb0a2a2cb45c18b7f13952e0e5ca8b8314de2e64764824b1d352e6612691d4972b39e4731826b04a634a45378e5697232e0c73c8e6304d634a25c1cb831a9a097c6a14b8384ca3a525bfcb010b7617fc9024b7587760ef423282fa96332c641124b3b9ffe2cec1ce8d2b04e92dce1dd83bd224e0bea5b7c5071c992cee3a9860f075a0abc3374b338ce6165c3374b2d8a2a1ba434b870c96530eec23382fa951f18fc17d8a8e964b14746614b198b76417258ac137056219ba588c47326dd2c363618b0d003d0cfe16f833e961b0b7c3414b09a76a1edc95086d4960b0054005817095bb459c7b24adb871a215224bc515092d1a3e0a581c08acb15943474ac38d7e0cf2559c00d24552abe25a84b306712a868fe8d5e953b285c4e193b913b52a6608f92ae95272a4c6ed8dee95272a4c70f824d1bcd2a4e128825b1bc529e68428f3491e31b1c0c788f10679258e00c923c92c3218432e495d92c225742fa89629347268c17f82f91bc5268e71282f51bd1267e28b929692d30104646854f045124c64988dfd06b637e21e4c3c913bd1cbe35d872e92bf1aec1c7872e919307cc04181b6918f)) (q (ReplayFast.packedGroup 6 0x2a22873c18f2209342e2d68d0a9f8f3f1c514509d8a12427286fd2870195436e35f884e8edf1dbc1604f7180aa01647b84be982ba2fa2594cb29003d43469008ec0a16714349b04bb583762ed2783c51f1e0d2f265e4844a95d30dac4a04a9b8de21be2544ca8915362ba2544c38315112b768f68adc9cf339e475e4a8987022a22858c62d131942b6533897ca1570db44c1493d858e0b2c49e50a5a7722772851c5530aaa1bc2405c507101542762858a3ea12f0b740a64f87852e3e1a846c38d03f9188e2c0829b0c45037e79f80de8d0741743418f3e8c07062487640df8c06037a570c57d15c14216582917ea0eb04c48f34eab81620a54755506d8dce47aa82fc11f24f1415e32a8fac9eeb01547ba5049806e311a3f1c4e90fc54116273847ea08713a48ba5041830607923b5c43b0ed50ebe1c583aea07b15ec7df4b0199220b8a344c6e916021a22819c99700da28ea817c1ab098540a6009800d01351dfe7cf877f1f35409e34986d4a03314a49c44fffa1b207927fdc2db0675213601b884c819721dc19d40c7818e000c0654fed83b2080a6d1cf971b453eb67d6918e87c30fe41f04fdf8bb246dc3e34fdd8292130a03ac00500e93e2e0158431078e3e2c0654fd18b2e09f48364c7b8c364d7463d4fcf928e0f044a64fc9927a25fc03689d29f8f49945164b85970a28b41c08a0c9f8726449ee8a049f831f746214fb382aa121e26484869f57299c4cb4f8594ba3e144e14fa194ce28627ccc375070628b27c9d32d142d3e165338a169df327cc77c93d2999b06ec6664e5794b63f0452045ed8bda1bc25dac6e3164a221c5da4cf384aa395a364c6c919e5393e0a292288b27393c2c94f7fa42648440c5933696530a3c59482c09ec3035c09c4f59870a4a92059c47301653d3631691e49e8f1d6456c4f438eba14d226bc4cf0d6e18b41f484d692b306240de89589e33057416c90bc873f3afc1cf8eca9e0346541524a93835a2a4a771c4e91f9d1d463a893b69dbf0dec8f04ecda1d64e845d54ec1a1b604ea2fec4170bf92f565ea93969d37033c7c94a258d4a492243ac0d710e904461dd811092d30c144b443c788620f1a3c6c6b90f1906661c981988c77159c938463782e62892319c6370c6618ec17d855e9d2b138c9884e8d89763f7a680c383272133e66809345023e33e2683c50d054a0a7c0588cca816702cc6654b07823a341a360c6c1160d3a1e1cc877887b705a41ed4e799e862ed23b2c6c715a9147673c851c866b0e4c0c1816502be4e5c11f83348b27164c9ad44a39ef21474251896a8b27108c2c983cd02be1d92416c419105904462a8855d02212fd61dd83bd17e91de63bc8ffa9cf3128438c4e7382ea0672709c7410d7649747094dd18d4e059c9e393cb036e45dc6e84e6585f61494a014ddb8d4e376a72fca8f056a44f272ac2c71d99393e0b283da9c9b2cbc6774ddba04a376a712cb2b22d125ce1bd89729bfb04543ee90dc9bf31aec56a4cc583061afc1c98cc50679379e35393709bc701ac1a881a29bb71a9c0b393cb278e06cc92186da9b9b1a9c0b38dcd2795374692186d69b9b4f1c92247bf8a261efa237c6a7215611bc841445f83ce117a6c8c47322e23ec26b2c5bd0dad349639b86e71fd534861df8f469a3f186459c4c1f983e3dca68ec4c7208533d617d92008a3b14748be4825904a0c3a566cfa71599308e35e86b9187117f6072846882232a3c1de85fd05f5042e0c1852902160444611801e99e346246e8460d8c1a4c8a676c6bf266533ae2d08f6899cf1b747e44ce5854e09fa66bc18319a30e4c19c833d05b2331611f93969987058c65e4cc1830a01dc0da4cbd84420c52611cc23268532ee4ce844b089a0f3c8834cb999720ae49c949618c5a4aa44b04cb9a1ce14d2412c825061932ce8688660995704549474ca58b923cea64bc3931f8d08f611e828099271afc0c392cf0671322e1f481a52185267630b899c98ff058c9b14c7b8afe105263bc10524123dfa538c6c7072e29c262bc39918ae47b417d8adc98af0e6456a81150982078a629c399058531161cc82c086370c6c5534b7f853e2dfc1514c3b853e32d4151471d871e1c72619d137230d2cbe32682fb165d30ae7c79158984713d40ee4c1f89d2077260dc527209229f41ca91a11fb523c61cc88f0982f04149474b658d761a9434a8b2f0e6a0b0c11c8f8e949316b432f41118216044400f48d986f633c2191c6110cd9064627c846881ab063c0cc810303220354422417382e623641918adb1381213e34290d08647070c524884f064529260b993291522294424e8a56923b1b0c19c43258bea0c92442c21718ea220e90e829e8f83058c46447559aca444c8514245811e437a0b9c2450eb609140b981f11c8505ce1228173054314443aa853482e727040dd8a550dc205cc51f850b131e05dc122891d129a220c5248b650542294c3968a571d7a1eac3d087c10b963484442896e8f8325344c788d9146601b47f787c113b2027460b8d3c854325341508b658eb60912150c173147e17d44e081bb0dc2142c4c78883149209148198a5705422b5c5b2887b20d1247648e8244982f097c6924c0780164dda5e1c6591c752eee288920696671d6c0fc92c490430d3c84647e18f4243c2122ca51131e13340b98a3f0a061f8452a8b331042) (q (ReplayFast.packedGroup 6 0x27c1d881f103ee0aec20e86b70ec21d741d686e306e21c6444487a1215a43c426481730a1a3d0a3b0c3b11246027c0fb81f1057610743b083490eb63b2453392068ec30ec4491809f03ee07c415d90ad083b265c0358349083a1d746a68cf1013910761a492030eb63b2215dc93b14ce255204fc923076210740fe838d013e285c4a78a5d13220d2415d82c91582296215dca1707023aea04fc3b1083a07f41c68ac1076210740fe838d12461d8450e8a1b1286286490489851e6a01ac2668a79106a210441d80e515461e4c43181290182027c15d86270556256c32e42bb928628644c28a7901ca1334035850524120aec509862d216e3b146a08267109a398215dc28b08d5027e3098505119e0aec161828f0c4e30b485b910f141e16ac359825d185200dc86c809e8ec31d844a98ee713291d8692287610a0a475a3b0c95514c614148de441d876207a4491841d138626dc4e4923f138d107649181252382285a092c1250dc6450426a85051eb2286a092ca630f4e2872034c2c901d2451c55587cb083a04940be817b00d21d821d8cc35076122fe24e89c687634cbc1d847498e92247a1d8c3b1244a0eaa1d8c8bf0762285c50d8a1d0a0a450447e89b6917f386c45f899106922cd44a7921f14b1386e1d888bf166a48f49228349071a381470d8381240549164ca8997247f1414459523d9f560d247029203235e481a7d5cfab12f948ae4ed89df13c22edc4d85225871a0f2245fd32f186a22fc4718a1b23362b6c5318a67138d484e8999049a0921b6c36a92f5229922fe1d883ab071a22fc7c251c194ce2972839d07326bd22fe1c68505242637440b988bf136e450450e48bf898a14141b886e1238222fc4e44543a282150a90fc2c91c093c5e12d8dec9e2b3c5437b8f168f4f1e9c8a2520da41a487628291412409484e282836b1f53282c8a089b4965b0dac4e6416b88e6145434f911b203e2cb40b58fa8a32b1d3c3798173282a11cc28a869f2236407c5968fa98e1a11f490880431e7e13b430c91950282421a773c4cd25463ea41464eb19d623b9a3f0c7e1209948364e489b527ba26da904c94305922862903c93b05922712902c36b1415480e4aa82c914c147f64a082c9140d1f863f08888a3c3298c50d8a0927ba26528eec36b13f2260c50591d7899a208a8dec997099a46f49514e6394b634a61b58a0499e713e427484490536111a127cd291cc6093c6794d35960a06ba694ce631a52092c69a4e639a86093c73151d5948e29842fa8a629f47298c4e38995235e286a1c2c17f070a3e8c7ec51d38a161bf2665cccb0ecd36469a68d90a3930c548e483109e6713340bb8f32a3930c149ca4d2180e234827dfc38b12bd3d261ec86a726f20f6c88f8b8d1e9205847df8b92a36f177c3274cbb879a3d249608693197546760c3875287cb0a94151822307c9113e00a844ea31f1b549b2847ca0a31b8c38c490ba0a21a8482786b919221af4812831103660ba4485801d26d542de8ce852e9ff31a1437b926d0dad30b6164918e972b01bc96647e79872088c1108a8f0abe2e4c1488b95054608fc7fc45fb85222caa1aac02314fa061c36491a905b21afc19e823f003e0a3c050891d216e06540d98c2d06aa0c5414f829d1656177c05682c086ab1afc18b8bf9060e157c84185d524be41cc61f820b0f9e1f9c1aa85fb175921e618a8879053d440628b9100a367058c80b81b69ac7039498d4be78eb2358c2e58be6a093326482481b6a35707cc0c39331100a05143a951a982c608840d9831500662cac148829ca34b20ec298509f8d4a0c5247fc06f11fd335e5fc831497cb14a453e909f1e32060c1c98cd722aa4e5c25e807f17c91db60b386a727964f1c3b651a1854e0a7a8c9cf0f06b63ada5f8c4730d3e446c7b586d6813f14a45f89155272e079427a809ea0e71b3c839488391060a92662c52914fa33128c7c52d0b5a46728c6c10527ad460600e83b9223605c2862c037218945fe26288229dab194c76a517da5da04ca843c6bd210d45d60268dd294f301ac1648a7892bf1d0c4af4f019f3e3c0278ec0d71e3945c616a8364923b0b6c48e516d862a0c4411082d922aa2e4a8b3c27527f9458e3428e68a1db04648764fad84aa3eb282bc25520ad131e2639030831b16ec0c651578b764832823c1eb2291409e3a79046909b09dc4264e958d72409a3c6c6e90f1916161dc8584894706ec251433582ce0cd223ac4751d292e4e5fa8b9281ab0e4c06a4b098e962c223e1c4b90f8540de35e90368003028c0004b0d8aba2c328aac11505f6459a89fc221062a00ec14e4f1d933a0a924c7c4c5099a263a5eac1831e3a05740b1916717a9208e411904ca27b184406b9042a2672ff454b8b90a2531d648b451279cca379a728c115129534be35291a484cb3a4c72882651a5d445684185c725ae44527ebc0710b5a3f5a88fc6a72105445672691138d2a43fa690c4031a420672414c4710a1220a2883c1e911e1441613682531be543de1bf91f2a1eb26ec8a28a0e90cb0f042838864a13f061c0b1808b0365322e64588109f9343b47e48ef980de2622725d09f1e3e19ca1a6c34d13060d044c246218c423be4725480b898e202a67fc14f203e4632583cb0719fd0d361a3834d13f143b60ca806b1f9121961f48864951b04746d34a89951a) (ReplayFast.packedGroup 6 0xc4411190888013054c0a8800884e71d6489485cd042e1a5472f82810cd60acc11c860117ea38920fbd1df158107c65b7916322d504962e893570c5e024c65091f480d33e74583811f024235aa006c27300d20b5c3ad800d029e3bdc1d8400d80d20b5c997812503ee26540f889c704e61d6c1d68371135e1eac3d087a91ebe05dc4a982171fa628e4678937b0ba2291400686db02e61a1424342d7824a09cc0348a5b0716115c16b86bf0e86298c24e90e7138d115e52d8ac526562a4420ec173138e2c2c531438b824a296c139806914360e2c4ca841d076a42341d6441d8e864f8c531438b842e18bc3b68a3902e6140419383b5075a07a41b88a7f138d0c9e3a18a630dc6303a16bc3b5235a07f2139c273024a01a44a98a0926522654997875b03e20eb44e3837102ee26bc3d587a10fbe0b5c77b8a1a85af0d0c16b8fef0d6643a451c4273824a296c1938273024a01a4531849d2772271a193c12514b609cc1c5838f09ba01a4092885f12a6189c26f89c684e7049413986f523c109ce37a812514b6238c531849d15b6271a092c12504e63bda092c125064e09cc43f432780d20c9c0928273076a0eb40fb81f11a5e0c241d89235246e0d5c20e90f9006a33c49bd88851e5a186c2f28c7c883b1a5410b8523135609fc36682a7274e31f414f899d1e590ece7d5898487630c246978217061a2e6c16e8019001e00742af829118fa0a7c4ce80dc86af085c3f9913f006a33921aac521199a26ba193c12504e60ed40f8874906d626d44fc8c09141509ce3ad8124801b1434139800d19950c262df92b885772c6463c8dd284e714342918d071b221d9a116c3bb0772103210ac08118910496034812527720854092838d00d209cc10b83ad075607a415d8a17129e29744c886b7070241340bc888711123d7c3d087df06121b44353828102e608b428484c9064e2092184ca1702f20c541878c91029e19fc7e9878314690aee0928069071a09cc1d581e9042a0eb410b85050576319c41b883910fa20343d08309119e287436f8355130a085c18a830f1922053c33f8783141e01b47e992e90b5630dc87c89aa8613141415d8c6710721e8441b887d106a2a8c10b9245099a05e4370904d11d20c241aac6850da21bf414085f1047217ec14f4309862a0c3c648814f0cfe06743c190328577250c4aa91d7127109ce10a8125124a09cc50b8fc314b909ce10a8125124a14148ee4215a32e04920c8c315028a0c3a092c069024a08d41c386bf067a061c1ab412592463e142828125139222cc4db406980d2277c1398387158209cc1d9806904e60aec18489e113b60e24633883710fa2cb40c786c90dbe1afc19e89dd13b61414462891d19a208544ea89050bea275c37e81150d0a079489f82ab03210aee1d8806904e607f4548922a84e701a44ef83b104e607c403489cf13621d2453389e084e701a44e789db18ce20d45518923209a278210ac99d17f5027e35e92b480d301a41d9809e80d3027c1c38ac1013e0e1c1d8835503fa063c36486bf067a08b411f806911c6254c4ca8a5b14be01ac1648f3514f220e4420883b01ca1f243d0879310c607944228129018209cc504841d044217c410a8661052216ac59586d684e701ac1a7882105fa09ca034c09f070e0ec41aa81fd031e1afc19e80690576115c46f894f14b233441648543022a0aa45258bed21aa29022a1c18f0d7e237c6688a59123a0cf436481e509f210744ce8a4121aa292c234864505562cac89f4457813e0ec41aa81fd031e1d4c15d82d900d21b8c1c386bf067a141422b8c67106e21f42a182a922aa44fc11087ef10f1150e282818f123a1afc36481e527e2334420e85f1133a1bf4342913f202e0a4463d823121da3be220ec6bf031e107466844578d7e063c1c388931272254466884cd243220d422b81e501ca4bdc7284457899a486441c87a1101a20dc43e800d112614141c3891d0d7e0cf411f86c909d213d48938173083a17c44ce86fd12923f5c482894720f2252a20ec221054a0a7c5fd909505222cac18a42bb9a52027c1aa83b103fa063c3a983870d7e0cf411f8ae9083a03941b582bb130510760c786bf03ca184c27484fb037e0b9c7c48b0d1efe05cc79d884110761e4c431836b23fa260c503806b0252030420e85f119651076152803701550d5604f83871582027c1d881e900d20d54731841d117d0d561c381870d7e0cf411f919d0d923bdc1ce82eb00462b1416c8a7d02e646a41aa801f12d21fbc147829d053e420c98780ad0aea2c8a20ec5050a8501a604f838712460ec403481fd132e2b045318a5d099a486441d886310821e4c41b8387031e2554035851b11d229849018a7902521afc07280c1067a0794309823f09d206e427c81bf272e1b841b58a0b1bce08840b9829d054a20a415585f10cba11a422b8a4e80d3027c1c38ac1013e0e1c0c386c912460ec40f489c914ba146c531850512aa23a447288e71dee0e7453086bf233a319c19e8835106e210411f8f790f261b840dd920505d62b148d4891d05b205cc00f84c506aa20a4147806912d21fbc527829f210604342ba8898857729e4503409f92460ec404f81f703e20aec50e8943136e10743ae8cf1276a027450792e7226510764a1898500d62864904875b075a350c1b8809d039232e450942bb9246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c5278b8f147504060808383235e064a077c00b001207e40f980ef14b2264452d89c30dc2248c52e8ebd070639e43d88a4b111e4af2077c0ef0016035c00481f312462f7c09288e3083a3e8c9bc83db070e0682092c00b03e605940928cbf070e04bc2dd815282cb002c092838702ca4de447b83db03433d240b0920082cb04942828051099a486441c87a1101a20dc7af88351546002c0b981a11392271446189b10dc605944dd8071176216b410983b082cb0e1c0058fcb02ca358c1d841a1870e133490c88390f42203441b8f5f106a14148a081a08427100420f8107225506860bb84711ef2133428288e913c229845d781bb082e07140728165147601c45d885ad149e0cac2004165899a002c06b82d7026e019c1c586851656120c1df92c0824b141402884cd024a272441189b6824b14148a08101943a0dfc15040ef801600240fc8e631246002c00480d703e62f7c09288f70a260f647d380ef02020eca092c21302e5040690691e081df0e1c16886931efd01464be9141132d008e1e692c08013002c1da83ab265e01440928165186a002410b8a9501de035c06692f9004605843538c910aba2fba011c217004614641ab91510da21a9423c82811f624682077c21718fa0a3c15382ad055e0a045fa86d120160d5a004c00b075630d40b2812500a20dc41da8743265e0f2415d800902c205a4353831b08e6008c0a780ef11be285c5208e5714ba29644c88a5b13861adc8a9834923b622241c287a105aa0c3c1af8223020204cc0338b6720e6068436b8499097a1af435c8fa7225a0f942ef92fb1495040614d82951d5903be7d185050542064c25286e3108e03bc45581011332402a004c00b001205ca15dc00b186a0594011812500a20ed406b8bdf057611cc0b081690d4e23dc1ec831b1f4e04cc36b8b6720e50aee00580d7075630d40928371076a1d0c99785431f46263c26f42458d4e231a0b2c125061104ae007801d028a032a092c051024a11ec0b3815f02ca002c660831b02562fbca0a836b119904ae00583ab1b3e0aec099412580164cbc09293550f820eb400581250f824d540118cc100a20eac1b883b50e864cbc61a8173001604ac18d824501ae03345f7851925f22bc218dc10719e909160058d9f02660f24033831a8257091404782fb223904960b98051029e002c1d58371076a4cbc8d581251cc61d0c005850102561b8c20d8a1b064e28e2092ccc1048a023c80d9003024a0bec0c08bef22f9106e280836b13f22c9c4fe412b8256298a195c3e708cd04ae262850114161a1c7af8837244614b4523885514750146095805100160eac1b883b50e864cbc20d802326f21a9c24a8311062a3d8c7cf82d5042e13945c7832b0792129450b8a5d1322296c4e18349070912962528fa30326211c150432b88e61afc88f832b1ed512964cb8993132a262c482898c883704ac184c3ab076a1d0c9978e6306e20c241c384cd094a4782184c37112fa265c4ca81bb0a0a2d12095c0511ba204aa077c985164e2622028c00b07560dc41da8743265e05cc18484ed186a00262c484710232297452c88db11ba264452d89c3142e290428f86e323b6132478381bb22a62ed4443888d14963d7c5e387af020e105c20d81cd21e6014451a80ef090a00243c54589931e1074252c4a5054113b6184800b07560dc41da8743265e035c2768c350a8729744c88a5b1386285c8ed81bb22a622343d781cd01ca04e2276c30907560dc41da8743131e107426fc2a107560dc461a84a5a3de064a1d8d141137d0c260db806700160ed43a183ab100a4cbc184915d07921f047ae935502e60dc418d83ad91be434218dc00b0a02131418d86e3075a238486843ad875a12a435b8a0f0b5a129429643ada496234c868431b91d24342184c173076a1d0c997812b1cc6084e20e842f0a023ea410990988257002c1d5915d119206dc0d88181057604ac176c5bb1d810aee95d828f055a0abc5fa90008543265c83389c883fb45144be4193930a419c4db40699b8e0bd417b82ed1b71003635e891880170034150800b001a1a8481388b70e9e0eb41c68371265a2d241d881fd209e242c7f1918f0d6606b40b9801b1e5a064c03480e511d21b8c38c888d107a3cec47d8b791235064e4aa889d14ce2252005c00d0e9e0eb41c6932d169213b4348869f0d3a151426f831b0a4648bc288816f0576282c24386bd013e0c2436c809d0b3a150c5fe8c470016003c0c99037168231bc1358ca68a872a9c5338a6489bf00448c08542863700343a783ad09da0ec41c681fd265a151434e839d0636138427185170e0e137c2c486d909823e9c0d985d505220a8c14f8c3b244209dc1248f211d4a3adc3b98da68b131c1c2c48b3b1a5a4fb42cb81ab1d4a3c946af8ed920ae3c9a2c4c2911795137e34f81a715663cb481b82a305221eda18dc00d0e9e13b4348932d0a8a1a7426f84871a5a0c247748ea51db23bfc129831a89bf00343a784ed0d22137a276c00d0e9e13b41d645438576243c4778a67122513b65df86d5231e12f47de82fa89bf3bfc17682f71dd232346ec44d389e613b48e2905c890f417490a44579f6e486c6238d58879f134c7ac43b1a64e00321c5c6bf0dae16f42af8151123a053c73942d78d4a088c1e786170b8e16220a9c235214e0b6c9904151862a) (ReplayFast.packedGroup 6 0x27c400589e513ee1adc10684cb03f20cdc4d989f5235e1cc44c0427583e64cbc15d41f983e608344fb833720c907ce10682bb03e626040fc89f1001627940f689b3235e27dc1ce82751a4a419c4fa42258576083411289f5064e27c400589e5065607cc0f6898109de26ca195cb3505750c9e457820c85770aec19389f085770aec4fb89e706564f3a19cc6850dee32ca195c9a927810aee10688cb05760cac4d983392026260219cc4cd051a20d43f58aa3270a08340818627209a27940c78393033206e437186bf06720b541b2828905810cae49789e685774f3c4f3420d841a27dc15d89f1070226cc1c289e70016279479c883506550e1610689f7070226cc15d892f13e1083610692d90c9a279c8ad93c0870308341c08df913ed0e0615d89f10702279c005838487030e041c2c9e50b920aec4f8820d1fe6495c4f5902b13d10e0615d89f1041a045449f88cb27721afc0c7839313964a440f286e306ee13d427c907913d2132c92b9233106a20e4420834b06d22a8c406879313c627d45ca901513e50aee79589e70eb60e0443f82ba87033cac4f3937b0eb64f4c37992fd0c410aee77089e6841b083415d83279e56279a15dc20d26e626cc4f6893f01d208349e988cb0eb6466c4fb86df16f23bdc4f2420d93da24fc4f8832713ce002c15d89b308c21a8c313891704190aee19389e7071a0e044fb83ab13ce07a415d438193e20c9c4f3800b13ca4134446883d06550c9e4f8832713ee0cac41a8aa3209a24fc4f889ed065621043fe832713ee0b444d988cb13ca0e044f983772772272c94883a706960da44f1901513e90e064f8832b106a0d5e5518b5686573cec63392571fe627bc4fa89e925a627aa193c9ed127e27c416889b321a64f02184c37313c90b5e1ad8df685a30dd435142bb93ce0e4413a937f12bd06860d08aee8543101c2614273a47228a2109c0cf08461e1a0fed2ef1e4d07de4e6836713a107167688ed51da5068632b8f228327367408e8d7e82d74a64526400ba65a002a0b4c12f0b7647fa005c00b001227d2028c31b0581002e0288009073a002c0b489f302d627dc883916682d70144004800b031e0e240b9839d1e7620d4995827503c644e48d1416980160e24560400b80a200241ce816b04ea05a4005416b801226cc5db8a9113ed05a63a183ae80170024282800a82cb38141378d128017002c4d94051a33201420a8c4cd09962622028c00913e60544028800913c64cac004898107121afc0c7833d0a5211cc261806327e24fd49dc893f139601ac164834f14f2039442281e51dc634e20a8c0511f7e00244d9921d00a3002402893f1031e1a9c35f93b919a205a48e44051801226cc282937f0012002e8a089f6801300248cc800b126601440b28a1711be0544004800b138605fc56089210326264451a84cf0e8e09cc52e89db069205aa028c00b126600243ac8ef7124600240058051044a24847d1419397ce0022028c0090eb23bdc282800900162b041b889210326248c02882a1099a07da0a8c1650342054450241a1801600241128151141214140a8800b1246282c36f81a113f24fd47d441a182a206844c184cd0d6e0e048df415182a207147a38008838b002c004822506d6248c8f081a180160024460815182ca05445028009001605440b2822506d6296a0b5c0711e95054600580090eb2089437a8151034205ac4ef8a0914c6271c4ca8177099a0d3c40e8ebd14361eac8da87a1196e28e20b5c0090eb206840a886f51dee05aa0d0d3f7001505ae906842e82a3002c00482250eb205940f991d911d605420b2c009115e002a004c00902d605940d08b430c2a181446f8fa724cd0686004816b02ca002c3a78745232a1c24502899102aa05bc6e983431f2505ae5dd800a82cb002499681c502d60594004800b034222dc9f989bd12fa26dc28191d6834307140b58009116e45045338503142105ae004800b27e605940e2816b03410716004800b03fa07149f989c883fb00240fe8165038a265c54f8371135e3de441a8c1d116e291a0fec16b001207f41098371130626bc7bc8835183a282c3e889fe8427408450541fd82d6002400587450e7a282a0e2cb49001106864fc89b5235e260a0b5c2eb001205943a7919502d605bc00583b503da1404262852f22ea20d40aa8f7900a23fc40fe898482cb002c398800882a7035c2898cba82a3002c0f983c9209205446968bfc82a3002c0f9921307910026005893300110496435815f15a10406038840081df4f8431688610cb50026077800b001207e40f98101148229644c88a5b1386142c0bb892314ba1b7c1c181bb1cf2403475e8a67149612843d487b1142e0d543f6888f082e1c6c3138107070e0b04236828922e24022080c0ef001600240f989230202271c531928514890406005850500a2133490c8837107220ec43e880d0f42218c1b58fa9020227144e488c3137a1b8441189050bea26dc1d886fd0d7e0e1c0838685171a26c409289bb1fae01c42d6817325d23482092cf550c4e3fe2080c50500a20dac7d484cd243220d40808ad7070e1afc0bb84cd243220ec43188390f42203441b887d106a3de4282800b11d247545238a610dc206ec37e81c50d0a03945c689e1024a05cc7fc862705860b04120823f05220a3c8058150824b146c4148b251fae)) (q (ReplayFast.packedGroup 6 0x3d921dac01120090ece00891368763004432043af802221721d6c01120b90eae0088b2a874700443db43918022402a1c6c0110d5d0e2e0088ff6871300447c74387802221121c2c0111e7d0e06008855e803f004400f43538302130a195c57901b50c9676183251db50c9e0088bc8864b096c74743099d8e0bfc72c42fb85ea0be474142bb87f2174a04fc09f05f20bd473d429f896612e421e429398b241c45d3422d80224ed461c4225855204ca101c011210e1eda0fcc60f001507a614f800a83372a1444441758ff21e843fb8aa31ef241847fa902c8223019c09b40db89ce47da04bc0111ac1006e3f78c8d0d021c4200bc01108fa2b84288931480232c0c00888df00362a048c4875711a622ec46a4011803605d400481e90022227c0cd81111129004600488d102ea07a40cd801b1502036c0888011002e025c7f088f483d307a400481f90a0a006c540817505f60ef41dd892b1152249c0369259106a21047bc879308ce039493e811112023ccc1d1929e83f307a429580db0022005c00d8a81012e05d4004855d0aa21cfc3198bf50e663fb40fc8c9d11a507e61b4889e83d3006c17d81e903f222a496488a683f307a4295801b03f2036c00880171502025c0ba82fb0772080c88d92c90e9624b44b6892a8407036c008801700362a0404b8175001215742a8893712521cfc3198c9d17ea3fb439941f985f60ee41dd8f4f0be624da0f4c01b05f60ee40f48f4f11c507a60f4847b282907a629580db0022005c00d8a81012e05d41dc81e91142229c451894d03f20f043a581551aaa226c1a98b6b112d07a60f488d483e74c9400541e983d2006c0f9811111f107ce0ba852b01b6004400b801b1502025c00483b903e601b41e08d170222080a0f9c01b1502234a0f4c175001223440cdc37d254e269c446871b0c4e2dd20bac0db1155006e06d801b1155007636f89a4803700244498175029e066c53b88cd003a005c008801b177a1324468800b01b608b40f988df040a07a441c87a1044a230c0bb8de3192a2312112c01127e2233c6528c5711d107ce1168009112605d40a7819b003a005c008801b177a23440f980db05260aec0fd93f1119e0894288874d28021c3447486dd12e50aee46a88e10772156c2a887a311c6186c2fa8e371c910a8e36f89728527002406d82fb002200741dd85371eae45540fd422d8012224c0ba88d1029e066c53b88cd0d4208961b488e28337002446883b908f61254a0a86a706da23320bac00901b60bec1dc8011003a155c2a8801702ea025446888e1118a0d44035819b0f4220e40f488331aae05b446985d31a1507a646f88b5213105d606d8011002e05d404b85d1045905d600480db05f60ee4008801d02ea08144198d5702da234c0368d0882eb036c17d83b90022007400d801702ea20cc29b8d5702da2ef446a8db111a505d600488d107720eec46f88b5099a14c441c87a12376233c0ba840f11a505d67e981751cc9036e00481e901b623441b688e281b723440f480db05f6149453e83b90022156c2ae801d0036154400b8bb311c623349e58bbd0a12089429b906f11aa07cc470861b0bea4efc474837b22a61b7c443888b10fa218c37e866100161a1419c85ab229a45dc4b78909042e3242112c01d002e004400d83b927962ef417d852514fa2ecc46f822511da230a0f4c0db0f4607a446f86f305f6149453e8011003a006c00b889317662344461941506f246c447486bb0e7226a4470804d119907a606d87a311be22d437982fb0a4a29f4008801d0036005ca038bb3052623a206dc2fb0a4a29f4008801d0036005c06d940703d607a445a88df176623444748225052745fca0a42258022006c00b82fb0a4a29f400e8bb3280e23a41bd83b923de0db426288cd27962ef206dc0db0013002400540db8402036c11282fb0ab615442dd8b7521c618fc158861b04eb0a8c005422587720ef49ba40db85f61494008801d0036036c06e8009044a09d40e08f6d04023d44871874115e109d6008801d04e90896008801d044a09d68aa85ba844b004400d80db0012037417d853716e6149453e855d0aa208941158b2f16e908ae1cd875f151238ca112c8df0772004400e801b002e446c30c8517105e23a45d98bbd2362230a106d2310a6107e6451894d114a45ac45041f391a2224c16588e083db1a9466b4199829e1822026c4c50a0214bc42087fd059601341d341258d7e3e0204fce6f05fe3bc2005c09f0016279c09283751365049600589e7013e0c24106812503de27c400589e7013e0dc41bb89f70eca040c0cc89ed07d613a40df86270c7a190c4f98293189e1164605865d0be220bc9e04125a7160832005c20d001626cc0f68fd5013d002e04f8ef5041a002c59989f0813f232c15d919b057609d44f8800b13ca07cc10689f7064e27a409289f520ca1d3c4d9809f235e2602092c2bb04ea27c400589e513ee14148a9888d107a049484c8980824b09d44f8850503f227bc19389e913ee0aec00589e503e608944f9820d119604946e880471366278c19289ea83f30c9c4f482bb04ea27c400589e513ee1adc0f9820d0a0213140fc89b3235e26040479003036e12fc0a7809f0e9e27d47ec913b110d027e0f982bb041a023c8a681b7200609d44f8800b21d2027c81289cb045644ca193c2bb04ea) (q (ReplayFast.packedGroup 6 0x11fc790436d8a0a1b7c08180d501ae3b6409b82c70122023c4bf89cf099a2002076c0cf02d2067c0b581030232070c21580d706da2014076436d858e278410b836d141511fe6a7836f1d4905ae23f816914c6067c29c86270c5a05aa29cc0d70206033c23f8169001228ac0cf8119038610ac40280ed058e277c10b83a9145503b66be8edd1b2e031c051877d0f1203c40768453009e193c2d18e9088ff145c067861901ae11fc40e40cf8012033a109ca3b0c5a28c2067c1690a72033c02287ea840729743168a4a819f05a429c80cf0a2e14a430c80d70b62084c82284f1084213bc10187788a7322443af40cf819e1faa0a8c15105190eee35080db0e210c9e27781dc8453285c1a38990838b11dc3ae40cf838a033c07b81bf051e4a6a0e2c1691f3614e43af81c50d3e144c30c80d7045241148038fb68453005410b88ad242107167cd81690a721d7c34f8f7d0a2611cc2c385290c12007c11481bd028a1e34119875c834307140d0865915dd08ce2a98421077505a629481030c221f4442a884701ae17242c381370b9e0c9c0b48079012209f427784790efe3e6c19185130bd208cc3b045cf8206035c09b884703ce1f442c385c90a521cc48148f9b013613bc28980590b9e10843b0c5891edd1cc630880d704ea0a3c08180d70fa20f343ed861104ea172442a86f5855e1972253ca0d145a261c9ee89fa864f004c00c80cf1d360c9c09b8513094d172601e8037026d129e0488f9a894b16a41c0441d851e02fa190c6b90d7a0eb41c2871084e71b5c8419142833f00240cdca2914c20c844a8876d06ee09cc37184a51326133443b819b104614bc50c883510722a8c3d084a70e363ff43138993099a1a848528351033e053c1c9885c8337133440b85010a0a140c5298a5f1486407c0a783d91432066c82643d987b21a9c239818f223e00448e2841c894b12944e2914109fe14049b08a5286431dcc29585c90642281c1a0834b143227741b68a5f0ed21e9a190ca6106ee17243b98a61064228641a3873113250c8653087730b9221dc35f81c3031e439c1c986c913ba0d444c986f517ca0c822e4c77314c2172450c83770ec20e9c16289dd277221de49789c48ec31fdc3fd8aa3107a1d8486b8a5e8b9348e453087730b92264c1bd87318a561cc452f875f23de376c2628a528e6317244c987610d4220d479c86f50e6117261bd86b7266a297c2e48760845b1d3443f400b845a002a2d8c5b10015054e0a9800a90eb33cc00547478e8e002a3a1c7430015173e2e7800a90db220c00547338e66002a398c731001521ae780800a90bf31d4005485da2da002a383c7070015215689e800a8d5f1abc00546838d06002a426d06d0015211e7b0800a86470c8c00542ed85da002a422cc7d001518be317800a8c4318840054843997a002a419ccc3001520a668f800a904f2dfc00548219876002a2f9c5f3001520768f5800a900b2f7c00547efa372002a3f5c87500151f9e64a800a8fbf2fdc00547db957a002a2a8c5510015150e2a1800a8fa322c400544838906002a3e5d2bb00151f26923800a8f874944005423b8476002a3e0ccf700151efe618800a8f6f2e4c00543db87b6002a3d5c99b00151ea6436800a870b0e1400546078c0e002a302c60500150a6e14d800a8433086400542218442002a14ac2950015036606c800a852f0a5c00542918522002a147c28f00150346068800a842f085c00546018c02002a308c61100150a96152800a8c2f185c00546158c2a002a10dc21b0015182e305800a8447088c005429d853a002a066c0cd0015034e069800a8f4f4ee44e24779933e002a30cc61900151dce0048a590ee6297c5149239002f1d3400b477380120da451440178d42005a3b8c51f0d6e05e44138fd2890f121c005451d954614721aac6e306a91db652c876514c225447fe93d5138a0d9c50393d11f41035e06b800a87cb0f94005476994b2298498987608ecb002451446f58eca271437a8ffc8ecf36ec00f46f58e9a29643b088351546413450c83930de91d9638a839d138a07ac3af800b138a07ac52c839d0ec220d4551904d143209cc3508f19198633123b0cf3b1fe6495c5298a4325a628da3aec3bd0eb7162436b47599f72368a3a9c5eb0701134e35f83c90679004600884d2890f004424341538022054a1f2c01107c91d3e0088c408e8f00449874745802244023a1c01117e51cf6008907c8e7300443df473380221f9a398c011231d1c360088bd48e13004488a470780223c7237ac0110ee11b3600890de8d8b004456e46af80222ca2341c0110d05037e00880de8d13004434440cb8022032a343c011203119760088ffe8c9b0044615464580222b322c9c0110b2519060088e86866b004419a410b8022042a319c011272d18be0088c228c4300444ce460f80223342304c0111bcd17fe0088b648bf7004461945f380222e3206ac01101a916ee0088b3a8b730044584458980223e9a2afc0110f85157600886c48ab700443bc455780221da22a8c0111911150e0088c388a3700442ff405f8022017a277c01121b113b6008935089bf004442144a58022404a24ac0111d19120e008932088db004487e445980224baa217c0110b7110760088d448837004460043db80222fba1e4c01110ed0ef600887da8777004488843b98022) (ReplayFast.packedGroup 6 0x8c0a9ca0506d217ec5044023804627fc1ce80cf173a017e39b884c8047017c5018501019e149c0a980c9004620d40d28627136a0dd40dd836924aa282485781dfa5b6280202fc0cf1a4a0d8a011cf3b24ae3fcc50189fd13fe017c011873882a7033c1c780c9136a33bc4fc817f12d63de441a81df140a23b492b8ff3140627f40a989fe83bf033c1c781698e824562067c0c9019e282c24e89b4819f0d8c8718a0481930e7406480cf173e281a064c36302d228140678a07019227e46958a031e7620d4551904d20a6282a0b4c169019e4eec5034169928205a450583a9019e281c06489f903f2077c5028cf10eae27f481f87c11305077e06489f9209a223441e86e317823fcc92b8f3b130627fc4fe85931405033e0678a0503be260c06489f9099a0a3441a8aa3054605a61cc816886871adc76f42a3a09a282a067c3431402136c4a082cb03be03244c189f9019e1d048718a0b05462822067c39d019e3bfa1a1c1df130603244fc834312822aa450583a9071e144439d910d0e1e15f43204343a7aa0ea20efc0c913f2077c505904d111622343c88863107a0d0c50083b31282117450281eb06d21e8c504445d9fe6495c29889ff180627f21d9c18303ce136c8c68a0524ae27f21a1c1df141618b406489f9209a223441e86e3068628141d4890724ae3cec4ff89fd25a6280a1a1c1eb0f460ea20efc39920420ea2064c3b3019105a6810836281930e740ef8899140e226c1c9818f0a52282c1bb845d140a081435f8ced01920cf41a18a0123224aa45ce883517e205a21a1c1df073a226444d894108ba063c35f8393040a33b406493b9139a14a483c811513fa184c0378343046111760ef81eb1306282c37183771132281c44d894105960e4c0c7845d03ca184c27a84af0eee0e9c31687f70ff2280455187a10d7e4ee483c871921da4e32257c39306a212bc58d445d873a282c1bb8899140e077c44d894105960e4c0c7852903a20454500862d1e1a2e742888c550d923da20efc899140e0e4c0c781e301ca045450081df14160ddc6ea862d25ee222c41a881b08ba479426889ff0a6214dc50241df831e0e4c0ef84fb03c62264503889b12820b2c88c82b105af0b5c703489ba7160ecc50586e306ee2264503839303de079c5028983099a040c44d883515462d5c38d937d1401226e92b922311350ece1d9839d0e6e2e7244dc9ff01aa27f244cc34d0751225e1a883a70fee2a8c3fc87a1112e12b4828489780ce0d440d1849b20a12256265903084671534119412b803204aa35ac2eb0d6908f62df823c91271a042f64891825a4eba40bc0312135202e33d83808ee3153c3224683849244ca28dc6150d0511d627a847488db063c30744359e3e32848bc82a482ab0f042368121023e322c21a400b99e213fc3ab9189101605544c5851b132a1dc400588908ee31dc4005c00b215505563ab81551db11dc608c8817013a350a0aac4ff19e2202c0aa8891279a1d5c005877091230b144e989d7102e11b44ec4771873a033c3ab8efe82ab13fc4058cf10eae46245178a3f147a0fa4267847111220b144ea93cd001628444ff81550ee12246517806d023223645088ad9013a27541a88d4c901713fc08c8757073a41bc6fe81fa8a37144428d86910d3a4ed440544ff89fe1d5c43f918919e225344a489471c96221227fc75723124eec9cf853510fe438c7e0836909fd22161e08f1a89ff13fc5228995138e293452a841906fa11c41aa46e986d2254a28dcb3108fa408c374851a9017146c1d6870e8f8301b42678179068e068c3ce8ce70f8111b668e811d1015002e2e68d2f22d21a54005846c9107150c1f24879822609d20bac175074d1f1606c87c490ef09ac42ec3a513a1211e8848c62902f04647e447eb9962240c0b78145242d1f76157866c8ee7309c37b8c2e827f13cc278813f0ee5064e0c98ebe812f014c04b40ed9c12363408f8d18815703b405547c584320a92089c63f02261d5c3d3472d80de08c2227c0ed0461044e3e2811505520ab408381130c7e1cb4004829120de1d5c871897103f621fc3378b990c161914649800915122e740fb844f04cb3a2413282531d650cfe05b809707920cfa3edce291b5e120471847d186d2277a3e2c63f052e1d5c33747a78fba11a23c4c61908951dfe056805d003d1dce6718ce109f91d4e2cb87528edb1a8418a444fa60e113c17590c5121232c47c480688ed31a0437847318e6209b41338e5a8e6339bc1318eba8dab0fe404d4609835a08122e7c5a90a8517261c487348b730fec6a4453984be34fa009c01300c61a1a228cba51e5d0ece1c7845084d321641d982691cb111fe1608329057d0ece137885886db38246b8811d1b190d360fc85b90c6a40721a1c0c91f120b9c36a86d70a9e41ca0b5c3b3206905a679d8a0281db2a64957811b1af5033e1a6898713f60d0c506404794b60da4513400182d605a400480010c4e305c1b48fc6800305ac00480cf117200045138505145a03b450686b7221e223441e852d0b863cec50f8987008e18da076c0cf02d200240cf80011e4e03549dc8a1f13a240f42d68f208003040c0b4819f019e22e421580d701da04dc0008ed901222f4a076c0cf02d2067c0b580ed06da040c21580d7000304640e18f271b4e361476c8137027200047e881e70f8a)))) (q (q (ReplayFast.packedGroup 6 0xbe5108637110a287a013c0091289009601384b302ae01042058209004e0104205847302ae00bc7c3870b1f6e00242598299187e440c0128b550d462d8a020c027005e11cc65084770c4212c42de8412805f009c0048473194213d427984f109c602fc06b802f008208145f14041805e009c239804124be02fc14a8ca108f21d1c06b8009008a161c27a84b5036a08040cd8479096212d48aa8064805f009c239804124be055c05f8295194211e43a380d71f6e002401780450b0e11dc25884b51ea2462429b86d102b6411c2fd938306760854032877304aa2774025893d165e0ae45348cae842b16744b38741056a08fc5448cae82b713d42398479096a05b40fd831102b6066e3bf859d209607920adc47708f212c425984b500ca076419e82e88083009c0ab80bf052a30fc2398ca108f21d1c06b8fb7001201142c384f508ee12cc25a8fe91cee015c03f815b042a08140fd8f5123120794393819b08da0104174842e842b13d427984f109c62f8a104cc990dad056e25884b30b51055e01786f3004e11cc2c384770966085c3588782827f163c7ef402f88e6009c650858709e211dc25a84e3005e04fc92f800902b61ac4368830b0b7a06cc7a886210b62055a0adc02708e6328427986d1103904fe017802708e632842788479027e18643c38747042a1a8465a413f805e009c2c3847708e64b442588413194211e409f870b109a3aac61f820902b6297a104c041085d04fe01780270b0e11dc23986b10616328496884f109c6113414b8c3f027e440a0adca8f064504fe0128b5e8083317c32c8cd2805f12cc36b8473004e328423b8041004e138c23c802f08ee04fc173847324be0e748358045194213c425980090b6211b40fd8be082af08145f5413fa52600ba020c5bd0c4100be0208e99052e30fc2398027194211dc310870b24be1e542ce802e808301046398157017f10b4013404188e6009c65084f30ef2002402083a5145501060208c4d078e3192020c5f1004e31340ab842c804f16e424f802706160c1405f8041027e31646269383148a10c45a78157852a055a09fc3f90b72127c013830b060a085c05f8041041217c411184f508ee138c0ad822704da09ac129813f0ee616741c0833b063e0a444b3433b8dee2cf218fca6f056a2aba113c15b0082127c10b8009004e0c2c2dc84b3044e2ad42fa908f1571089e1fc85b9093e009c1858305042e02fc02083a50411056e1fc85b9093e009c1858305042e02fc02082090012089c14a815b187d089e1d285f115ea089c1b08b5a844f10c45af4209801231446478ca318e61bdc1af8c3f052a2d542188af5157e0b147c540bf89e6127c013830b09c6206c3884041893e009c18284b3096a0824557833b00820a9c61f4041893e009c1829103100e127c013830504120c2c2598041074a0d7c642829b0dae0a2425984b506762abc27a84f108f21e5464382b30bb602fc36683b68413127c0138305044e30fc104829b20a9089e24f8223042e0024013830500820a5c6328c9b190a0e941138ab1184d089e23b84790f51082624f8027060a201c24f802706160c1410b8209044612c418f840d08ee16741138a6f070217541d2835f076f2c7c5be826b20bd0c7e24f9135004d082674c828904ea00243ca831f16aa323c6518c731826327c05283b70ade19dc2ed82090faa2cfa18fd103063e0d7c608431f84a62172017c02f16aa31446098b21193e029412a8830805f0d7c5a98c4d163e30446438121074a21ba013c31f093e00bc1838027189a0f1e14b815786be30fa013c31f093e00bc18382eb0b720fe40048217090230fc2f78c51174e31646268c65169e009c21883c713aa288440183510f32055a240c49f005e0c7c1839102863f00bc18f849f187e0c1c0ad442f86be320218fc49f004a17bc5af402f805e336a149c26d063d00be017842f052613cc23984e305361c4439c8c64885f00bc2f78c3f093e16e427984b109c610bc004829b042e1c4466385690dee1cec2408f4110a23e5c0248b871cee103a240c65118321fe41648aba885f10bc2408bb88ff325744bc82c712f51cee23c84b1109a103a2f7c5b901c110be017849f08e611e4004829b052a085c3fc884d129a10bc39d45a98b52259a217c4f309e211dc258840d085e17bc3338cdc909b01ec1ed47f98962103a39dc73b058a0b2457d473b956e0b2c56347398dee2952017c49f07f21fe401782930e7200945b4402f85d611cc31b8369042e29540fc873b18d62e9c0178c58903711dc2598d6507091ce614980250e711fe627984e30e2211cc3fc8a5506d218da3fcc49f10361ce43fc849e90372da43fcc02505251ce65a3848116b5127e39c849e8f830a3c13a449f801212c4208857b08ee138c3e0849f0da216f424347c19fca077c3e08bc505ee328a3e0c2f906022eb239dd0a90c6d1ce625892f508191a8e136885c8c83077c1b3836b145517ee6328c9b10ee2cda2dcc4f109c6111c14d84488b2711740c8814512060a8a298c277057d136e858899689a30c4c6e582a2895f09c448a445d862a32c415143b38b723bca1cec30519190d8e7778f1104b63a7a0b9c17315c90a8e00481df804627ea0a9c0e52115033e1a8905a81930d1c5674023819e054c0118941019e03244da83750d46077c1d44023819e) (ReplayFast.packedGroup 6 0x139427b870e8ab70fd48b045498126042a200cf031fe50ff620f918302150ed661481f6840b0ed438e820487ef203c9f54205a1a6042c3b2820500121aec6fc87f907321e5437080470c82132c2829219106a20dc0d28f5f10fa0fdc1fe85ab0b5a274436b86850bfe1bf40728653218d0ff600484cb243220e44068df90ff20fa41cc840100ce15244e88217050e1b441fe4549801237e43fc807111fe261c46b894487fb0fa42659219107220341fe83bf1076218c41a81a50d76324418a86ed029e1cd4313865b22de1bdc39d88c70d2d0fde318872f0ab618dc37686a504462c0441242058012063c6fc83990eca1b242a48a7103ee23c411f83f71006040c4a282050592317c53d48039bf20e640c786c914e208fc1fb86c70a4e422c27a84c28ff30024511474184420a9238ec3690e3a00bc8698a5a8e3b042c26583990d7634c48698ad514be293492b8839101a1e843a081f72772286c1b9871d115a040c4ca85b92682085c2ff8e688e3b297c38e89528e832ec447f899511ae254a38ec2cb1d95042e401810b0ff10ed638e8397076903260648f3486af085c3b6423b86ea24d20efc2b1250105465d181f68217042c51d86bb0e6e054467e89ba82a3042c51d802f146a349451987370dce070c79d88351ef243ec87a410b8e82206c08587a31469042e00481df1006042c0ca852b042628c40a8883515462b5c82689bb141e08ec7364151821606540a8421395a62d5a085c10b03bf206c1a68a368217200c0ef89891376469c401852b06ee1b8c328881b0e823f8c9aa86a1146645248d98501098a208c8df8a0f0d66042c10941df9006077c17591a683bf002440d81df13122c2c1ab481b8ff2200a3f7c6d118dd1f0e364891d11051d063a0880306d2208451c474190061f0c4138a370e821fe23e1c009131207fc102823b900628d440d84cd0dc60da451c81f3047628dc3f78a0f104625cc28182c7145e1f0c0fb47ef900607cc51b8a3506ee063c10986990fde28bc7f9883510822a8c3fe9385074e19541c985511ddd08ee3508803068e0d4450781f70d32085c11d823d03220f6c1c282a4904f200c8d38803131220bc4dd8a67104d20be40186e303de251c1658973104f283c9e887f89043200c41081eb1376299c50793d1234d208651a881b1fc628cc28084c51616208c4dd8a0f0c1f1afc307481b8012077c1b388028e831d04401480787322f3200ecebd07060072401c009143d0d5e7f18a32842728c451b8213106a0d5c51d8369282228e2109ca3504261fe61b48a38842728dc79d8a330a5228c4a088a3b04261b8c4838a2f07b2469a3e8d3b903ed0f2e004820483ef0f2c00487f91006201c4f083770fa2273c40d883515ae26c455186e30e321acc0fb860f830e183c35088328ff3200c1e5881b0ff2276c79d836713b23f8c011481b80121fe4401897f0fa2273c40389e106d2277c40d883515ae26c41c98c97031e07dc350891d0aa23f1240dc7f91e6a276a3e8c803100e27843fc89db209a222444687a1107a1f444bf84cd1e7646ec1e5903b13b11f4640187f913b6201c4f0904d111a20f41b38f3b004627647f187d0900f0f2c00489a903ed200e00489d08ff3438c1e547e982f222f23eac7570b750f2e00483ca8f8f00cc01b82a48f2b002451547758d721b2c17483c689a31a0433c84d08cd700242dd874b0c81000e2b387751092212c7cb87b5167e000c85f45bb8f2a1f1c33586390c6a16ec3c147c780121e542e685b7104e0a442dd86408f2b00240fc86408f0700243204773851e0a723a4c2ab03d11d061b381f305451cee0048a20885f10bc18a4739830a214a37ac18102ba06ca2dcc0090b711b365858a548d83215c180916a8d631b6c36c86bd07551aa60c0801e85e31aa46de82f11ccd1aa617e8dc88d470bf417b8e708d2f20fc31b45fb8c3207a22e2c6ed0d81106e2e2841b05e517be15a91568bd70fe43f445d98292050418845d58aee202a2dcc36703bd0f3e25983ce8b631cfc3a58a630e96271c3a59130878f240c020426984d20f1a2d4c6f9248115be8a592568ac3158c2ec826d0b1e1f1c42d836b0bed01262b080488ad70ac415781e288a300a4228400183fe000410245698c3211f2273c5550a9e13561d68778896b0eac16d830e894b444c1c040f39aa23c141fd8f0881e303c400280f2893f1a5c354838089032fa400f44318a6e3282217c8c70fe510b62668fba879f12c423b84a4878f352c5b68d22875f0ebc38e421d843a2e6a1dbd2c709aa0f3a1cec2b10de90d861538612867706ec4dc431f811a479a18cc57906310c2e0a1922885e70e2c39a42ef83064742077c02b0ad610c47c840bd8dbe17d407740bb817602f2173c6f71c610a6614c8e7b05e6399a14cc2ff05de3b9212ac2c705922512113c277152d085634c838480d301a40cdc30d054505a637f86f082b718fc08a846a82af06cc26086d680830c3c151402fa30e056c27381690336056c27381690e821cbc0209187005e0abc410402f8e821aec36c815b0a1e085402081570a1a32843a487410ba200ba10ac04102b6139c0b4874100ca1cba0cdc6950d4a2cba020c15b0082139c709816882b71d0429a402f875200ba0abc511105d02fe2f585df03d1019615781e880973a9c1af8eb880831d0435d914f21c9)) (q (ReplayFast.packedGroup 6 0x2e5c0318061046e07dc29386bb1ede456491482690da23242028c1e90ab2154c1c2805081bf18040f4405183d2180414e803b033e02cc05f80510736037c18d82bf0aa61d7c1ed82370d0607da06fc0b306360a740f78767027502ce0cf81e90bc215642a9829d01be0954189896306660ba40598609007616c40b6909503d64d1a304c1e9061a13469598dcb11310cce14e831312c6067c05f84d106660b02001ce091c7e38ec6ff80031bc915ae36882ec89a309540cf847f805e0e6a059c5230a1a02ca189c60703d109560f4860703d20a7430085590aa6037c0cf85e1017e258c12a875f179a0ba423f855b275e0acc41086d1062614e223fc1e9053a18042ac855301be09543af85e1017e2f341cc8201180e009c0cf82bf048e03b46f28e091c7e37fc1248a6f000638ea12ac29d12c607a4013819f08fe369c76c8e43023e357c304825488ff0a740cf8963066707a49d78255973614e20cfc5590aa6153439e847f017e2e5c0f4829d0ab60afc11a82c106620ca4199856b0a86067c0fb84d104aa1952268c5590aa6153439e81e908fe02fc5cb829d0ab60afc1608235070a150c1998331065215ac36c875f0c42134429c46559d7e3b441338e5c8ad7154c2ac81e90a860e140fb854d0ba610242b584c30a461d7c93d456b8aa615640f48543033e0a7423c83db0a7209543f7830e8ab7181c910447f99b2156c05f829d03d215ac1878191062a11fc2d8c03b0ab2154c056831b0c423cb22b5c53903d1156e17681f70da22e4229cc5590aa60e143c144d1817e07a40fb854d053a21249108131057e0b0419886011ee614ec27190731bbd0ed60b1906a85db0a1c0fb826984d212bc42c85391a4d0b9e2cd859708d50706368819080ab0a9406b81e9016241d402a81130382092e71e8e3f0caa38220e0c05502260a9406b81e9016241d408c82eb1c7a379470486591c76490c1558e351be2205c12587b50fb20b3404dc3a51c39015617382ed054a035c0f480b120ea034c42485cd0b9607cc04d805500b2070433786d10d9e11747b787f2838300542e080b1109202fc3a9856b0ec211dc28c92350ab607042688cce85cf0a9406b81e9016241d406986730cda02fc2b582e685030a041da42e7855618e415783ab09a61cfc43785b105ce38ba2b5c4ef0ad50bb615280d7244207a4058907526aa0bb2079c0f30c611046208810a912b3b3c1fd8ed0823734ec6bc811b1b2515f6152857d0a0121e609c836d004d2136156829c8b1f2f343af41338266163a112c2250552163e67c802684a3163c12891f0901f1aec3af480187924c323cfc1830c051d9e066803309de307a301c6030ecd1d1631284308dd30fec085421d843a007a306cc3f06b632ba209c413021514061528c6d05390206040810a89b3033c08543ed959e3cd21ecc3ed0215009e013836700460da44a9801707b21ba2242d07902150f6601385b9090a2134085879f004e253c1ec894d098a140440789550dc60ddc350860d022614b49258801106a12a44a181a5154613640c786991ca20e4c84586c909f61d12426c79f004e253c1ec894d098a140440789550c1a044c43c89390426208c4a5884d128521e63cf894f07b225342628501101e25544118be5128512163cf80271292253c1ec894d098a140440789550dc60ddc79d8823106a20dc41c894315463d7c40686a10e3212a443c810b1f9e121444a83ff029e16ac033815712720f2c0cb8e1c90f31afc3cf895525aa044c9f0894b17ca21321ecc80f10921e7c4aa894f1fc6145449c84cd07b2252428188231286063c35f911f08de446c2028f6e87b31e7c7f18939101e21244aa8879106a2a8c82683d9128521e679a894e901f1e7c4aa894f1276450456b8b0b0a0620d44a689491506495c085479f8dd2009c4d485b88ecb0ac414e43b387663bea126cd31022709340cf902106e2044c52c819f049a1b9c1cc8395138a28640dd91f314a61cdc7f5424d9ffa1d92089c02f033d043677d824d1d450376407850b0e7500f6089803d0f3e07a201ec03d0f3e21e201ed18921ca139401e90dd021a037244dc1eb1ee5002633682b104e900060048000913300245ce433b80120cea177c00905dd095600482548c13002430444a78012129a023c009008d08ae004822a911700247bd488580123f1a43bc009151121be0048b8490bb00247cc485380122562428c0091be921360048e6c9097002464b4849801229aa41fc00912ad0806004820083ff00240ff41fb801207ea419c00915e520c60048af8905f0024513482780122832412c009130d1d7e004875e903700244dc47e580122a1a1cdc00907351e9e0048ae681bb041c06e479f80121e9c3cf86690a7620942728dfd188607ea3d3c7a7104a206c3cf866309ca119425f81b28f4f20943cf86690b761e7c8c486690cc61e9c29d889109ca119425e81130fca0a7240dc79f0b9a1e7c33486630f4e4624910853b025e139423283f52726026401b881a904b1e7c33485348f3f1d5c3cf482195da0a0c0fb481b82260a72407c6df163a443a374c0090dd22512401c3c91ff51cae1e4891c8abb1cac2ae402588e600947cd472f8e5e37a41808da88e5f0bfc17e8db68e1f002451646ed811e042a329c6790d020c42320c3ab2105096612c826b1d1518c620a810a8bff) (q (ReplayFast.packedGroup 6 0x271c52f817f004e0b2c00c88f1143600bc52d87950e3a006462b8373019226540c1808b036907d60888a4d02fe009c3ca802f05a2296a0bfc79514be00bc52d817f138e07d450d83791dd6068a0fac17f138e0e5400c879506ea38aa0bfc01902fe4e2c50d417f8f2a0dcc00c83991c55044606a802702fe00bc52d80190f2a37e44e3811114360e545a5417f81aa009c0bf81f51436298c06a802714be00643ca8a5b0ebe41344468e0f107a0b1c7f9925703ee29143e4810a83eb298c06a802700321e544d689c70d7e05fc52d875f07522c2c30f8a5482ff006429b86251ee613945c79123086a38d20a9c1f701cf08d410b8255090608f425a40d594be1e541658e090033006450d820514c603544e380e7076e296a073c019143603544e3817f01ce0814531879506f613fc678803d2312042c5268c0d1489035600c8a1b040a298c06a879503d6296c077c367209a0a8c446883d1e763fcc92b8a55148a4f7c08540e983ea009a073c2050032286c53180d50f2a44c41b3904d138e0a8c44681eb107a296c3af8f3b1bb6295200cc0d50032009c0fa8a5b040a298c3ca81e7125e271a00cc6bf01aa093408581870f2a0464445801901ce296c100925710821e4c1c993b9067a07dc8c8919f09ea054a073c24d0216006452686bf01aa0814531879503d6271c1be80e9277a430452f878f278a467c0fb40198d7e03540c3820514c61e5414681eb138e0df407381f70dc62a2c0dd8d0105aa0ea43df87ed06ca289410b82db0b7e0a2400c838081cf0934085828d007a297c06a81eb138e16b4037879505960814531837d0dc606ec56b88090f1e2184974919f0252198432f8f4501ce175c24d80ef08050a36126810b040a298c06a879514b6132c92b883510722104551880d0f260a340fb919f00de03943718377270a1c6431384a907520ffc562928f22450a3608c93b90401093606a824d138e0814531828d004e07d452d82e3158a1b32171c5b90f290a3635f80d50f2a0814531824d138e061c08c820119e2297c9de82cb149a317c83c4261906a2a8c9c2424d8f2a16e45f280d4840b03543ca8205143609344e3871d17ca0ea2126c1c3040a286c36380d5030e1e541ca802f0d92296c100836705462b1448e8a550e7a1a940f68bf90e12053c085916b0e0e2912102c3af005e296c06a879514be08144e381e70732009c0c1871d05960dcc12687fb0d7620f479d8a551b9a16e2126d2ab074e07dc1a0870d054508160178a5b0f2a070c1bc820103463de479b41a38f2a1fdc41a90391e763fcc92b81f714aa29145bb810a82234ab42008a4481ab035450d879506e626540bc8347040a296c0ff83cb06ce133408182a3049a298c35b86e30e32208c44485030f4229140d180d70221093626683470732093442983ed051a0b1c41c81f70f42085c8dd814f17350816017899501aa286c0bc879514c61adc371900d12ee25cc4e3888903de1e8401387e90596042c6788a5e81ab26543ca826114b607fc1e584cd01aa298c371837710960e4c08187830be607dc1028a5f0ebe3952102c4f9037221546218a45149a140c911851d1069035613081ff0796063c1cb820518ee29343638529132a296c266884b0206035427a83eb148a130c313922307ce4732130c02f0f2a298c1bb86e30a3e098452f899505c6271c0fd81bb1aa639e468083670f622934151888f020e1c6c31390e11eaa4a64272841708de29145e38a5485c70ddc0f78393004e0b2c9dc81f706a201ac44b8d4684c31e5466a8a630eae21fc0054255852200ea0cfc2970fb9065e88f8a5482db085c3c1409f85e203d404f41618dae420c79840df96de20c2059c2230c1607a2031c39b054e200a028c03b0b7607a43058644807702fc02882bf0166154c14e819f007604c45378a970492000a01dc0bf0032154c2a6864d00a202cc09d80bf0032311416082bf0aa60a7406680d30a4e00ec0cf872500c607fc11880df003e08dc39c81f718be09845ff40df802a0604565824680c700bc00c405183d200642f080bf053a156c028882105662f32028c29d0166034c18d812d1c8607a40e08538803302cc05f829d0032014464183da80a302cc06f801903d202fc2ac8553053a07dc028838507b61d7c5cb8b9080a301440598019017e0a741ed8b9705d9014606f8019007602cc05f85590aa6153414e81e90ba618841ed80d3172e0fc45e887a50da221fa00cc1e9053a154c2ac83850c0202cc00780190076067c2f180bf00c613a40b0816d073621dc160812d00a2143438580f30a76070417184d082db044c00780150312040c22f82550ebe11a46ec82311e4e3bfc0cb84da80c711e40cf81e90bc2178c031839b0a5247a2031c1e9053a18042a98559070a02cc0cf80bf058204b408188771ee601463af8f0e807702cc0cf81e9017e0a7401d8051003211e40a1816d02c2018c7d788490a7105862ad813105820c9c1cd40638ab207a42a9829d00a211141c2816109c205b400a803b028211e4059819f0bc602fc03190e104aa0e6c43b82bd058245cc09690a101e614ec367919084ab040c0f7860282db154c2ac81e9053a01440a184790bc2149c21e83850bc613f4017806380c614620b0c48b0e15018e0b0853880a3156405f81e90bc2067c14e803b01660c6c15f805107b6) (ReplayFast.packedGroup 6 0x44c154802d03ee09bc1318d111bc200dc54b83b90b4a21dc0f09059001500b60168277052a0892016ce031bc2159c01687b50fb20e8470880730556385a016c2491e5e084401682eb05ea0b820f0c369104e21bc1bf873503c2206a2adc3d9072d154e31690ae8a9b0d5408945398666103a232c61120890ec608580550825033e1d8846480e301c492b85ad107220343d092e9019d1476043807b070d146620f83fa850b076411a80910509141e2028115187913fe06b878889e7439c2028115097a30f2217d017085d13861e58119042e015c14044db8072497c189887f02321b3c7b844d982062e0226bc2e3098513468c481128807132c42b83c10d0a100c2d59082895b3dd4261809906c91296650909f12e9126e33492f50549123e07c80ff0721121e0f781030265120e1ee8393031e034c3e1446f8c7e044a22fc0d7004d115e0748536888b184408944358b060ea2216c30f098510961fc818303ce06d220ac3d90215103e171810a868f0f64235411189de007c187915e80470d1c0bc837306ce068c011842d0192053c088440d826e009c08181fe8817041c09b440983b2101e1ec8412880b045484543ff88262f3c1cb41f1842e07c40ec86d687f70f64233411982324e6204cc1190131025608c8094822f046408b43cb82323d9a100c119040107ee08c83ca827b04640fd4027827a009a09ac135004d04e609c8026827704ec0134087810e009a048c091004d01ee03d802687f31bb401340d781ae009a096c12d004d02160428026820f041c01341038206009a0f7c1ef004d01e603c802681fb03f401340ff81fe009a082c105004d03de07b8026819b033401340d381a6009a098c131004d01de03b802683cf079c01340838106009a07dc0fb004d03e607c8026825f04bc01343b3876618c21f8c4b719d50fbe682863087c71afc3ba43df85d61faa1eec6bf08d90f6e390855c82d319e40b443d78a0642020aac50702a90f4e30c8d32839b138c0e643d18c321e1a04cc3f901310f361fc83dc87530fe41f143a787f20f7a085c40d02150e5e207810a870b0f34085437987a2042a043c08702150d96203810a86af101408543558b96042a048c09102150d0e1e9810a867f0f5c08543338b7a042a193c40902150c6e2e3810a8627102c085407b80f6042a03fc07f0215022e045810a861f0fc408542e387de042a168c5590ee10a860128584851b1b0c19f428987060d5205ec0bd0015065e0cb8d5e849b1bd400f40d58a1a035423741f589ee109425240d5831e1afc83c84e309e23dcc8c18f53056e03520ecc5d1021507461a6800a811b023401341a386d2002a090c691090d046e08d81a3023e04846b341a399f60474681409399421a7c04980450346445c7db41a3994201142c3922d1ec6024c7cf830503461c4419085bd0a35068e7cf80930b0e068a049cca1008a161c9168092815702ac09bc137004d024e34f83210dad023e31a866c80ab00e402a808f0b0e32847cf922d1fc6024c22b409d8d46027417a8dbe811f00e404780f50b06407c4ba409d8d46373a047c055011e3f8c7d2809d09c613cc388409d80aa023c04e81a90629027602a8039011e3f8c1ef809300fe212492182a103ee212435f8cad15260c52047d243011e181430a81d91f49023e02a8039013a023c436409da1d614547e6801b078d0156921803903a207d402a83df013a081614781e8813b21b404e907505490276048824c80ab0744921809d00aa0814098824d9bbe07da102c1d103ea0a9202ac09d00aa42442fc901e813b07d40e8803910da074401c809100f24334435859307b501560fa81d10072081486690eb013a21b40f4885f00f202c422c8054813b00e4875809d10d601540988624840b074401c820512ea1aac1878aad062904360868e7e840b07d4921848f200e1bac0ec41f59f4a490c30a81f483a3490c2c38ca103a207d630281d98d3e1d6a0e8c0390b0e48b465092430d3e1c44375875a839f1c0482241cd89e2009422341cb882a042c44a8d3c82ff073c0bf41a38b7a0eb20cbcf2107f63c6a0bfc1d103a60e1a0bbc4150dd10446163835703ed03be7bc8aa30e361c6431384ad094207342fe882a81ab07640ea8ac280330ebc089400b81aa002c53181771a62271a005c177138e035400c879501de296c8c48cf10eae489c0058ecd224638e2077c7950222286c0778647132903be3ca811101de286a0bbc11102ee44c45314177875e0352088c17f138e035400c8ce914c641bc52d8b0b14aa04444ca818723861e0a088c795003203540bf89c719d2298c8378a5b2282140c5228b0b14aa2b5c41a879d02ee0d9c1518111150613640fb417f80321e541c98b4a8223035400c879523c61d5c52d8f3b0b9a065a06ac01901aa009c0d18a1b02224e2c4e341118346286c06a80270222293452f817f14c618b400c8795259621840e581f7058e4e3c1a88995030e400c524810a839704445268a5f02fe298c3ca801901aa009c0d18a1b23c61d7c5d48e791329068e06a80270222293452f817f14c600643ca837b068622344478aa30f5e1ff481c81f7040a271c0e580e50346296c29b8a45249a07d2102c17f14be298c3ca837b022229341a1888f0ffa40e40fb80d5004e006408186e3115a265426b81f5a7d2042a0bfc79503ea))))) (q (q (q (ReplayFast.packedGroup 6 0x49ac0d78163161e455409942438306462c045807f26aa007a10ad2750c921b1c1ca81870dce1a6410a8e4d067a088c3a440118d42139c3bc8c910dd6088c008875a845f13948974225830a10b2107d01707b900c62dd83550ce619c42ef863907561b4c9cd80310b11081e2d08ade82cb0b8c209409b80b6045a039c72f028a3862027c597057500ce1fc9092806315fc08540279c86000e00a80031c1100867b9875e8007000c0138021006217ec0198e3f00e61c9c02740738a6e1d7a019c0271bca059471a8021040e1ecc7cb80331bfd00c604d820f004e37940b28e350042081c3d98f971bfe00c471f80338eb21f341ad8df11b1a0acc7154031804e008414e8de5044a000c0f48165017e08bc587803300e600c49ae422f804e008414e8de51bfe02b46c6835b0a7a38ac15a8df08063009c6f281651c6a15cc01886f30e061fc417f8e40841f009c6f281651c6a21a41034003804e008400a81e9041e390c3328002841f009c01081e90cd2390a0b2c02700420594105c1e908860a720b2c1650042009c14e81d1007e445a0b2c021004e379471d8567002a38240f4829d0e1615fc221803f07c205942d982111c8638fc3dc866524c22a94721847b004e379471d85670de6181438183b11c820b8c34686750701013e010804f1bfd05de1878f75082505960138de505fe0bf472080f51b6502962b2871280e738ec68c81771c69009e0108dff004e029414d807310f1029670481d1042e00846ff8e3d014a09dc13e8df11c762f0c70e8561054502960108dff004e03b4039c2b9009f0d6c71540279c12074410b8e3f004e0a6c12581a1054609f413c8e1d1f6a37c41d28fac804f38240e880211bfe35c401380a504fa2cfc71d8e1d1f2e0e943eb8072804300840918879004e0744158804e824700846f28d71002a382443c884d0eca0aa471581651c7e37c43d985911f72048c70e416580520894107404f852e09f40d040219c1200544388e3d052a37940b2802118b61ed43ec804f0562092c10541659c1221c414a81d1002a013c12a82b105520ab42768e3f049606846f88e2b0b22044c0b28aeb08360c5c43b404f809e0a549e4422585ea3872027cd8d002a382407681d1052a21c46f28e3d24761ecc3da8fb90fb208946f8804f251208bc71f8e1d063a0abc715422584f6387471d8bc30525009e3cb8026841700540b282ce83c319cc08941d1802a07da0b2c1e9002a379471e83a106ce0da42b68e2b24761ef442d85f70bae0abc71f40159c12005470e82531be102c60588b0e81873dd436a4015849200b400a80c302e629bc0b2832904de37fa0b2c93102ca30fc1ad8bda82e74bd42ce803714de0a5473582a7051e1cac1f24165a5ea21242ce8a6f0af60b6c16c8329065a1ccc15d8327267d030e06180ed05520acc602826b1a1a0d6c68a40c3818603b4016859d04920aa40b2917281870054016859d14de4bd40b282951cd60a9c1f28e0705b6030a0b2cdf723f20d6c1948e06807700cc0c383c9012a033200ace09005a167400a81e90aea0594076803b070229bc0b9826f0baa0b6c4d182a282e737ec12f8ddc82cb00b400a81e90aea09242ce82b322e624c401d832d0baa0e044d1891d054500561548879049200b4154859d002a2a5c0764015802a0aa407682ab054e21c4154803302ca1eda00ac113059200520b2c02d0cde1b442c94015854e034c36282ab016200b41548113058e05942a785770af200543db83c905560a9c99b86b5032205143c187e5092e49d40b987a707061f6a00ac02d01a605942a782a7049216741458a97048e005403082e91bd600b436780c317b9059614882ab054e092401682a90b3a0e0423b858902ca2a5c589930882cb16743db82df096a1e343c140ed81da04ea061c3591c2902a60e8811280930d34089402d8492377c12180491c1638141388d0f006e00b402b81e112ca31c46b682971bee02940b280a91c1a176c10587d30f0a030c6d583050449059601b90830f3647e2024c2490092377c0b2826d04d6346c01b8c7112ca35cc14b8e01048600b41698db5060a09ba169c0a501860d6c3be8e2d1f2e0ad459f8e4682cb09246ef804912ca090c70f8d6f02ca00dc0168057052e31c417082d30cae388c2d180a90bbe1902169c2d705a50b866fd80a504921f642ca80c304de25a46d642d796960acc09c42438486441470f82571bdd090e7058f171c0900b66ef824900ae00dc04a802d1c1201241648113006e1804121879b19320ebc49882ef0361090e2c0875a805b09246ef82970092382c153803700ae381c016818703020aa4357402d836225a401641e18092382c702825b1bda068415a82ab05ad01260f082e104da095c32c8def0486068415b82b50556362c5a580491bf5090e6ef824905c209b40b2803704ae37bc02b8bd717b2078432c8563012a02641af854b0aaa162c2d185411c46061c0c082430f5202846fd8b3f0f9e151c2d7435f84920b841368ddf02ca095c6f78057006e0254123818703620bae64c908285c3387c1298df303420ad41558e2d06b638020f0ce2104da39120d0c1a103c109be1af8e14844b38548fc826f230a09ac112426f94de49cc136822586be37ea0f0c66d022500b61ac8e03005a08d40fb826d1c2100b61ac8e0306e224c41558e170cae) (ReplayFast.packedGroup 6 0x6840c084ad03620c2c2af404b802205a418983550b0e012c308844d20861084211826f17d20c1c3ad404b808a0d54008816900fe0fe42c38217109200940258183095a06c42c4817f0c0e108482284fc809700440b4831307f202d4100804b22ee1b5a025c01102d20fe410b835503ee044c164830708be108c2268297009502d62c3804508ca00441aa85871092009429b83650626226c81781ad0d7a02d432986210702179c0d040b5909202d4188867f0c420e0421084fd089a034434740b58d9614d2008c355042e004405a80b902d214dc1778413097a08240d940b9808a059422b8025175641ac424802f036621bc1cd86f5030a125408d80b9003d05968c48849004a059c21881bf0a6902d610b801103ee462422b83550b0e212401280b505360a5429b853511364b9c0b281b7037f069c8e286cf063106de8c4811308ae07dc164906b1d4e0d6c76581b58e460e6a0b2c4fb02ca104c0d0838907b20fc205ac011016a41ac27b86dd0a6e0f4400580ab06d20394299882716f202ee017870e816b13dc00891890b0e085c42480251932059c21881a7208a0f44303802f0eb616248518318802302d40b482170022326433c86f5036e06cc0c28747208a0bbc1998620802302d427d8169070a02ec00884c1030a060c0c381810e8e06d42b4800b008e0da431b882710360cec87b41b58b0e073c3af86d706660e22008c385077e04cc424802509ce08cc150801082674da409940b586aa011410b80b501ae125437a81b30e8e32642168779077102d60b4838506aa011410b8025077e02d40c281b3029e32643bc81338016011c1b48ae30c6d02d642486f5003e108c27e80b5037e04cc09b41698b0e011423240bb86aa161c0228849004a18440b481b50752106c37a8747003e02ec13a41b582d2074c02286111092009419186670436104c13a84bf061e035c3b581b5061705fc100416983a601142c383af07b60ea41918611208a0a5439086670bce0c2c0b2816909ce1d0a0e9c61103a619bc339868906150f6e0b381b70366060c100430b89f6011430883550b0e212401285e707b61da463486f117d2404433e83a9044a1d1c82241d3808a18441aa8849004a19bc10d827501ae12543b581b50402074c564830a84370a5410d4355888210fc28785130a2e125c26b800b0b0e01141d484e904ea0d5492f81a10c4e0ac428c804706d21fe4230881b051e0e721aac2750b0e01141d4835489af161c02283a907f209d41aac0ab05620c8e1aa8322892f10fc22087c1042e125c2c380450a260ea41fc8517001610fc424802508be1bd40f3801f030a089418781b30826326435d86cf0d7e21bc1cd8f14892f161c02285130752145c28782171092009422f8497035a32640ae801f0772203c1124497808a144c287843f09d2117c10081830366497c24b839d0341125e21f844104e9117e9aa845e88cb4f1c1d4442d909200942168225061e1b3c209445f8b0e011400f8185036a09bc8e183a8889f16247ba444783f60052216d2e703ed107602986d4883706147ad43d383fe009a1dcc00b1e520a6c55043af81ae11921d1c07b00ae16b457b43838c6234dc75a434d9db219a4769834d0da2002c37b8ed686bf19f42f643599d720d64765432d8cca19a431785ce86173ac41ad83591d510b96227813684370ac405541718f06017e1a690e300be18641728171203e086c34e830b065a0c5c06b8091054a000422f432d862e186427f87c507510c560fd800286170b940b8821b0d3a407c871805f0a2e1864842830b09e213ac27b84f9083e108421185ff10a216241af85170c32086400f818107450c2e80f85170c320f4422380d90e8e0ea40c085490365086e15184e70ef21bac1de8273043505c617282a30a2e18640b884e70ef2006c375821b8eba086c4814171865a0364978831505ca017c28b86190d3e1bfc36586d102de0c2c0b88fe70706111c27583a389860fc40d04383887617ac27e8549096e104a196c3150c320f4c3c483d1156605bc582804309e213ac210822f003e0e8c36585eb0302135a172c2a321c6017c28b861903ee0b9418a838307a61e240e7907b15662c147db804310a2007c2fd814506590e0e17282a30a2e18641c187790036036c7db890287070b9406c92f1062a07dc151805f0a2e1a7c37f86d1196a393c18585fb1fce0cb218ac619103a11f4375904501b61a7c34e83a3245217ac0b7858903020c52172c2a30c32407c1c1881d08fa1bac82280db0d3a32d41d180d101b216246e182e507520c521c1c2a307061e247db809c870718641af8cb51f6e036c3bc435f854618642fd8cb10da2068419ec2ab05010cb619689a1055630a2196c36711090c7656f84c2862f07ec0134171828205c218ac2e327dd0b960a483c905c904ce1008132860b1bcc3c1426f811609ba177c4bf0356104a174ccad051601fc20942e1842e09543f3869507560ef453942df802e002a16cc757022500c63ab803085af034c3a042d184460b441c042d3a1c6002a01ec03d02250b3e3d1800a852700d408c4279870a2c5a088c4ef0c260e1c040811084e31d34414426f80fe007a135c54b0a9e220a12fc7470ee5094e1478291003e0eac1c082dd0621092e23c84f109ea107400f424382c608845c8856b062906be0c1918b0486)) (q (ReplayFast.packedGroup 6 0xe4039829d055a01a41f081110a9202b609e836c80d30094039829d051e0a940fe82550502186421c8513007211cc03492f9015a0e6c2ab80cb0256224c00f84fd00fa21242fc40ad88e6149c1c58f750df20e441c740698a2600e42398f63015a0e6c293838b1eea007c0348149238a202a056c557019608f4405407383fa009412a80410416110c21d82ad034211a41c280d101ae0094105803908e601cc1cd855701961a3c056874700fa04f409140ad8256433c0b8407381ae149c1c58f750e8e04640c091c50639010601c81fd07c2488404880b1057d000e0fe802504aa010404f8073054e07a410583e1015a0c4c02a861b0ce207dc2a48091027a000a056c025013e01cc02081f70566009404f82a704aa08d411c823703fa009410583e1068e074c239829d015a02bc06680ed0a46143443f81b5199d03b610080ec815b07f41c0820b07c20d1c0e9829d03d2007c21480ad195212fc25e84b7024a0e041cd8389028213a40a58f632176127c3c1414187120534588880b09be186a092c145091a3e341cd40ad8416445a04fc03f007201ee14e82a905c901ce020823303fa009412a81f7047208dc1c0847704a60494039828f10e2007c08d81410286027c3b584410a4612e425b807b17b9027e00f814512ea027c1c882a280e707f41c0820b058202b43bf8b0f025a24c440582dd00e60a8a092c02504aa08e41c08477046e0a9414e828f02364be429f812510920e342d4412585461e0c30c809e8237117440582f1033504460488136808308cc0fe802504aa07dc11a8239046e0e0402082b3054e074c14e820b007e0f841a38111019a049433c811a824b0acc153829d007e07f410583e1068e074c11c838108ee14a40ea81f4823708e41c08681078d044601f802504aa0e0423b8529003e10a40de81110236122c1c884fd075a1e0a08dd0bd1ec60b7491687828223123434d8124808307f4012825504720e0408480410cf6044401f80390235044611b8025003e0a6485e85eb022101060848025008209c401c853f08b909c60128041021208dc1388111053200fc08dc29d0552046c09b42998d8a05fc14c410982120a3c16042998cba040c1548b0f05390446012820b06f20a3c154811084e307f4012845d008614fc1f0826d851e082a129c0250d0219e4020c299008108ce0fe802504aa0dc40fb8235047221bc104c38b0b9107f62bf8579034107d601f8b0f015e333a0b0c167091a0a8c0b0890283ab1224245845c83a707a4385829c83a3009415241cf90ba206a0dfc2a503d200fc05841b784aa19ac3ab85cd0d610616353843482eb0aac41041698e1e1cec1ea87f882af0c5c2064125837a06242a2814c81f707fc00140d583fa044a05ac4c309fa1ca41af408f820e02aa03dc52909d6080406b844c804b00943c1805f0125011613682571d2d00960008ca10d4e01ec9b090b31ba2059c2c3804507c2009410083f903661bd40ab81850666007c12980cd01f2124a012c001194201ec0b386a70622376c8598587008a0f840498217109200940c1804b097a162435c86bb0d9e0cbc3af832d011d01ee00080450126085c0fb800b00f602d4412882f099a00441ee80d50d661aec43783370e1d035610b800100f6328435381f700220094022858707c2111c42486d700960c4c27780cd081902d60008093034501ee0008093042e002c0fb8587008a0f84650802f2786053c43f8757022601ec31281ef016a035439d898b148e26f4163837d02e90356000807b0126002c1b480011942161c02283e10c4a07bc43f8757022600bc049800b0e1e206c36f83d50ff20354413833b1eb103561ec884901a902d60178849016a04941ea8369104a1fe41a483d9104e035635f911f1ede0ccc1e481f501f6119a03dc0011942085c43f8757022600bc049800b03ee01ec05a80d507aa049639d83511315035665081f70d4e0114424802501aa2094035834901c6209c092809481ab32841a88345131a261406a813d0e8902d63878351132d01ee1648ebe802307fc00a40018002004405a816900f609c4017800b06d24624412881b0e1e06dc07e41698002438c0b441b7803a0f6486541b186660e020d4c74f0a3105a60058011000202d429b813d042e07dc1c28045005e0da441286370e1e13243f083dd104d02d600091890b0e011400882171092009405a82bb0b36165c2cc8271005e432406181f700164b9c8c4807b02cb0da407ec8251036221400e870e816b161c02283a90d4e00048c481130022085c0fb85ad016a0b241e59282816b02d40008217008a004406b81f72312044c05583a30da902d600091890226085c2c38045075207dc3d28011083a123c2d6928a80f707bc3a24001802202d40b281ff020600440b280010d7601ea07bc369104901ee02280250022085c424807b018602d406b813680f7085c05a8165002207fc00086bb01ee011406b8849026e01ec0b48189031e075c35740f7808a212401280fd01ee075400f80b9009505a602280250986030c1b24165842e074205ccc99060e42f205ac21703a200440fd404b8dae0d5c2614011842e21240228587004a0d54008816907f201fc02581ad02ba06a422f8747095a108c22686070b11012e0228355002205a403f831307f202d42c3821710920094025829b0e8e) (q (ReplayFast.packedGroup 6 0x19bc089414b8c16044a0a4c5c10225051e3348112828719443af41418a4e2d42092c8450f050476387923f104d04363fc870f0e3e209a07ec03505c21e0a06bc21702e1026e2c4809a818b471415d40b98ff220bc1fb9258816b05b415240b1802207da056c611015d013e0568003016a21d406b812b162a02c430c800b0c2e20142c486110be2013c3c186e106d2091431b85090172011c2629219106e21f483486d68173002c2878457005e2e8405c8f72816b02b400180b10c32002c30880d706d202d42878457005e11247b9841f017307bc07e40b581ae0a740018b150162184430c804f00d2163c1538280815b035c02780ad067a0a72056c0b10c32002c06b8617100a16243088113004a0a5c43a8b15025602e43c18369044202b42878457005e2e841f888250e1e1fe43438e79103502b605886190f06035c30b8805009e02b432483ab0eb502b606b80b10c2e20142c486190c22013c3af86d880b70fe41cb405780f61f7c3c1404f816a035c02d804f00ae1034042804f016a035c02d8057081a09ec03c80b1053a16fc0628607077a0a3c30885750c32043409c81ff0a5213bc0bf839d195602b2086c765025e040c1568209051a08aa02bc08d00f609fa027c0d700b60a7414780b10aea181c2c486110c3207dc086804f00ae04dc03d80ff049e007c0e0878280af0fe403b82bb003e166c2ce8aff08f20d4a027c10d03ee035c02d829d051e02d405886110aea1034008810309de013c08e805706c2007a027c103055e013c28e411d80b602d40fb8011020602c43088619023904360fb805b016a02c430880d70aea1864086840d0022021c08182bb009e167408ecc5305861d7c1c98b82821b020c121878280b702c430c811d01ae02c414b80b5004a21d405c812500b502e607c929a80b7035c2ba86070b120a5c3e58849004a04ac02d8b1510ea007c08681f7060e02e45f480108257138c2788448821b035c3e5884900b60432092c0d7016215d43038589016a186410c827d03b216fc1de80ab0816103423b80ff01f2007c56f8181098620fc66f40b581ae02c430385750a46143c05a802508922c542788423083e162402d8f510da2049410c81d90b7e0ef400f8adf1fba45ea092c6d10aea181c2c482970a461864086811d84421e0a086c7cb003e1e0431085d9238902d606b80b10c0e15d414e828f016a3d442c484570da203b622e83df006a0a8c06a8f7108b103563f9845c816b035c14e80b10c22186422b8607001615d42438137081601cc3b28003162a0bcc0b240b181ae02be0e8844a815b16242df831d03b1016e7ba805b026d027e7ba8118812f317c5c5811d16bd0206029884703d6045a020c5ad021900ee1008026800700940018013007600e404f8aec8077004c0d080af012e00ec2918527109201a4335875e8077009400980031852004c0d080af012e07f40018249004a09542c4804100761554120808103a6082c30d866b0d4e1b5a040c249015a015c656802504aa162404b828f10e21ea43438181028e030c0088031005e2a6c040403b83fa000c12480af004a09542c4804100ae0e041238477098600ec13683c8808312fc25885a7008102be0098003004a09a2056c02508f211cc3d481d2812f186402a40618ce2044a020c4c3095a0d945ac83e1020e4a3a01dc1fd07c2009412a838108ee004c0018249097612fc26080612612104c198803b03160a7404b87b6802702b40fe802504aa004c2398477075206c2009c041004a000c0fe80ad015e004c058824f0da229b412a858904160a3c05a844701ae055a05ac0b507520894354804a816b144c9b08170816307f40018041015a02bc009802504aa1624105828f04920c4c92f847301620e0457f80c31eea1aa48e240b18a2611cc2aa8693057619ac42490110185004e01282550b12082c14782490b3a0a9c154838108ee004c02b831324be007c36a815f0d263df2009c2e501ae111c07686c5002605fc82040af815a07f4001802504aa490c4ba83e108e60ccc057858907021a4c22e83330492009412a8b1300964c3440084b5030e1632057c003004a4eca056c003004a00e4021809f049e1b4422e404180060094020809f27650106012825503fa000c1248589005e148c05683e10752082c8c485371ea211cc14782bb0da2471440084ef07921e9402081a700b6472a056d0e3004a09540fe800304921624017852306ae0ccc018838108ee130c0568c4b12ea14040f486250d260a3c3d286871002224402040ad86ae009412a81fd000609242c4852306660e0423b84c304160a3c40093b280830b0c15f828f07920e6a001c1fd004a09540018041057a0b0c0fb80ad04fe00e492f80970b2616fc1c086d11d2902b600180ac8103015428040698ce20352020c069000600940fb827f03fa009412a8039010211cc057804107c20a741b2828f0b121a1a057c473007214a40fe802504aa082c655828f09de02b48e28b590ec102b60128280810300e429481fd004a09540e9925f075225d414781a1079e0d94040843f08721864277801f037a02d2034c00303fa009403481d3055a07dc057803924be0ea44ba81a10a92024422180ac815f009441080af007e0ea40ec40af804a0a94039829c80d3000c01281f700d209fa039c871055a0b92034c1fd004a) (ReplayFast.packedGroup 6 0x1c3c41386b7224901960108001009e0194172809f01fa0f2a032c021053a004c154828080af14dc0f5806500260004027878300ae088427040658042017c22586070002185c2c4853703d604ac2948013009e18c40bb8037024a025202ec02100ba017c009802100d23b646c2919305720c6202ec01300d200843b280211b0a0c6476c4045840e40bc04f402180260084221802506560172010c045005e019404080d703ee0194010801310e2183405f8e7510de03ca05fc8710c2e035c0fb805d00ca02fc022850f1ee6008429180d9009e113c068864b01da12fc25e83d908c6027c1c38c4f035a21dc08d40ed80ca011402e80131eae0adc14040d1808a134443886170042148c02e80d1009e055c12985890e8e1684885809a81af017403280bf008a134429180d90026013c12482c90396020430b8c5f089e0264085853907b2044a040c05d00260caa032c0450a1e13447b980210a4601740688013009e0a5414d81cd10ea418c2f481d504a605c42d1821703ee020412e4021808a1344287852300ba03640098001009e0ad406b81f7059203b40328025039a21d40e5906301ee1c9c01081d504e205c42cf8539205e138207bcf51008903b6009829b1851035e02e82b50026035c1404045809e004c076844503c20c54000805d01ee034406c803b09de062c15c8065004a21d40ee8117035a23cc02290bd25a209cc111875a808b013c00980ed088a078418a80d10076017407b82b900ca009408b8067056a0304000874700fa09bc0fb8323008a08aa08bc013009e072c118811f07dd03de027803b0a52004c076844503c20c5406c86c508ea03dc3f181bd02fe00941f18739050103de0768445009e00ec00981e1062a03dc02e80d101b210ac820839d056e134c4378ecb1e123abc7858e9d0ac6095c09f40f783360172076c05d0002002c00980ed02861aec32186490dae0eac18240ed9db203b40098f210cb23c94438919281db000406d800b009e03b4165882f07320e4c08e40ed800203b40a18ed881db01743938ed880bb017400981a1219212f41f9860700021e0c1d586d680bb004c0d08445000201a417d860710e2185c027805d028600ec18a818307320bcc1c482bd0c1a150202ec01303421114000806905f6110c303829b10e2185c06880d9009e03dc15e82c10b121dfc02e811708f206248f681eb037a10f42a086870c422b7c33c80ed0c6103de0c0801300d2068407b87230c0e185c2c48013000231a436b418180260684222829b009e06040fb82c90ca906060c0801303420a6c43880d1009e0a0c15f805303b6045a0c0c01303420a6c06c8235046e097c0de847e81ef000400981a1088a01a417d804f087a0a7c258847718be0b240fb920f0c4101ae287806b009d02e6009810a80d704f47b94057800202e40054013802603dc0fb805700d503de02782c5030203dc417801300d600ec0c18001001616ac16487830366059c0a78637063a131437b886681ef0604035850f11360cec7b985330026000400582c5009e08c402b81f700de1e0c37a802f0e1e073c7ca81c9104e1fe41da81a880af00043c182170dea015c83b874680d701ac13c804e80d7004c02780f703ee0604412806b1a920d3c15186d101c5060600081a281ef004c000800b03b202e619280f680270c4c107827d058a09540008013054602e417d808900fa097c23c8181032205748e285d50619097e12f801e8627013c05c8315041e09f400982a30da2136c21740b9841e019c16285ab009e3b6416580b90a9209e67a8831681733d44000800b0dc2036c02380b909e614146fc882710de2c9c387420f858a013c0fb82c91db20004005836903ee013c189844707961b4413c802f0a1e3dcc09e8001001618dc412870f09920dac3f082a3041e209a189c6d1058a000417d81f7065a0c4c19383310d9e0cba198c47902560344137432fa05e0052196c2c500020bec02781f70592317c3678f750f06405c04c43259fc2013a18cca8d009d0bee291852702850ac615882e4858b16ac17d816d0a9a07dc18c822b809e01bc000800b09a20b1411580b885f713440278201002a05b40fb40db8076013a02fc025052e112a009c0131dfe39c417f86d11df9004e17a82fb0da23a12000c6190a2e017c00981a1064a1c4406d800106571d2414043258d42017a009c05f0026165c35086190a2e1c4419584d48027186402f851700260eea191c00b02520c943c886fb234a011a18ec697105d031632880c4822719448db40ad815a044a0dbc1b702250c661a681128577194415d430b8906044a018c03102250c1e3ea811285e319442c7426b84d6044a010c65100410b4624d811285670b4408942ad8ea2044a028c05102250a86328857c80130024089419f833e044a059c0b302250a662dd8112851b19ac089427b8b8a044a0adc15b022509c632883f084db220c08942698c5e044a0fcc1f90225094e328876e848b1944839423d8ca2221211cc645022508ce54781128457459408942198ca23092104c543022507ce0f9811283fb4c7408941f58ca230820f4c651189507563288f6883a7180408941d18e96044a0e0c73f022506d633381128363199408941a78cc6044a0cdc63d0225062e31a811282db173408941658c72044a0afc5b70225055e328864e829b)))) (q (q (ReplayFast.packedGroup 6 0x1fe401e83d902b600ea00cc04700120064018803a80330004022873b008e012400c888d107a013c7f9882e809f000400482ad03d6002c0d783048033012400c80450e1e013c0f5889b09d241348908826809f011400c8051106a015c313804e80af0004387873b0dc64ce2028c001008a20bc7f9873a809f011400c870f009e4134413404f906e0e4c0848001034a011439d882f0a061064024804700321c3c28f80090dc6013c07290c3093212a422a835d23f5013e1c9908b0c2606e4137882b04622e2408f8c5c808f000400480450e76013c417803b24ae20d40d28aa300ae1fe420c8b5d008e014202bc019008a1c3c2378115209a482c1c9882680a30004022873b009e20bc92b88351546002401d804900321c3c01c805701ca18dc8268827066a422c2748490809f0004004804900320114387873b007a1fe4028804f00ae18dc31287550a65015e0aa930280a30004022803d0ff21cec004887f1db2055431b4049808a0024412831700a201b41188049079501460048031062d013e0008009000600940d881be80930c1c10b81b6808f189c001404586d202a2020c4cb0272030492b8839101a20dc4098835034a140c20c803922de10dc07286270be204ec48881a08013002401340398ade20b201bc0011c4d008642b863680130104023803903de011401b8021051a002413d82550aaa05b425a81f710de0e6c1324047851a00242aa8559056500e601b80390011011601b8041051a002423b884902da1ae434a8fdb26190106004803705b200e201bc02105da0084012803703c20a5c14d8383026e0d6c0fe80f2806f0b640128021006e18c402081a10c4e086c1c1835b03a2002c02383690a0a132c29782610e1d010600485590a9e07e43c185890d2a1b5a01bc1c1004a00840cb8630801300841468037001208cc059822302e900260048021006e068400081f903a604dc31182ec801300040108037051a03940838103025a002413681f902ca002c00186e10c620da439d881b06761fe42858521083235744164037851a00dc096815f04d900de010804502be052401b82d9041208cc0a64037851a057c136812d019a057c136816d029208241198381029a0a4436886cf12ce0afc1608041006e08fc1c98311003e05740ff403982da0a3401081f7007203e407f810303fe090c12640398042011401c80cd026d011606982e48073008435c828d0d2a156423b804505b643fc18580cb09f600e2022c001026e00640f9800b10de01047878f2900e6188c0284041800205b40fb8849036a4c3415f80e1276500e611f848103fd00de194876280430a340988021006e01040d88038808304c40978019004200dc02081a1008a090415f829705010116098812f0032008401b80410342074c32040418d7e051c0da82d102be0a9413a87c702e60a3c1ee826d00c60b0a01bc037029201040a681d304720a62020c1a7007309d43e38038806f0a6403086db031605941d54021826204bc0108299008209d44228269006e069c36c40418262008414c826b052208e2010c0210296074c0d881470be201243c180010092002c370800305b21d6c34283ab0d4e14e484e86fd110220f43ff83690a5a037c4194021826204bc010801900920a943e3800b008206d4168815f0a9a1b3c13e8a6f10920f941618477009e0e6a020c131003209d44378291054a01240d0819f02ca0aac3c183ab042e07dc1b186f71e26096c7504021826200640978041054a09d43e3828f10de011401081b505a2057c2a686cf14de21241f282c308ee018c027c1e70185008613a82a50342067c1558020808b05b413b819f004101060d8814705b20124033800b008202343c18369008e0b844128505033101060988019025e07dc01b8297050221bc1538040806f000c134829d057e2e5c01b8c71044e0a2c12588490a7240bc06140418e623bb201cc2ab055e0a3c26940219d26366c75d8eed03262dea009c87105610006009802100b2143c035853700020bbc01c802500be21d422584490c62103c2118037035a1524310826f212e1f2a01cc01300b201ac29b800105de148c02b8021009e00e42a4808b00fe07dc1648041015e201414e825f0be2185c2c482ab054e11e402e83fd0a820192020c013050100e60008021002618c4001876505c900060108013009e000401c872d03ee01ec1414039800201640358537035a117404e82a3008200e40c24041800201640358537035a117404e82a3061a19ec0d585230042112c095862105c2150402081f68003016429b850f0a460004010804f004a017c43a844b162a04ac22488051fce185c2118589013602ac01b8069008a14c404c406b800201ac02c406980b2148c227405d8042000c58a87348083015c009804080b3036c000c00100060094009833d0415015e01080ac8003017400080210896111402b8143162a0e6417886491bf21aec0958529009e0c540c184c300d22b7c087805905c901a6010804f00ae017422584450002050c18a8183162a0e6417886bb025614a4009863102ee152404581f705923b2c0ef838680cb000400580130f060da432087f90e1e21bc4b040578042000400586e10a1e112420f84170a6e07ac2258607088a185c09585290026162402b802f00ca02e420783e70f060da432087f9047a) (ReplayFast.packedGroup 6 0xa401e802300be060c0f38063009a002c030805d106a2a8c826804700e21e7c04180d3026901c603b89a91a690186011807300bd00a602280230052017a02ec0f51e760182014c1e709b1008e011804700c603d4026800b008a50440144023808a01c403180f50206045c011805d007a101427c83fa80e3018c07a807103ee018c07a8045277200a2031c063009a0b3a031c045009a005c0f74045808a03d402682d2808b018c11d804480c7018c026800b008a017c01e807300c22c2c0a5804680e701340058fe30b71018e0268063001601144768d2500c1018e0228a67008d01361b48050806b37e4387402b8c4e0d1a014c0230079004e017882e800f1b841b4805100ca474a002c0130056159c0028263000e00a4438829700a63612009c02b006a0bd40094035806a00ac17f8012806b00ac2b3800504c6001c01488711b0100a60518450802721c400380050056098c2b38afd04221ecc3da8fb90fb20dbc0098029055e0aac6bb402987420b32009c56715fa01fc6c14007800a00ac131856700fe00d4031863b00521eec3bd8007009a004c6ad4007800a01fc00380130f59001e002802b00fe018c31d87b90f32159c1318451000e00a42bf8037024a010c23d80131bae0bf40ac406390e2004c6c14035800a00ac43882970bca018c01a80790122021403982630ace17c46b48da71b4218ec22880530f721eec0508007014e36945528785003e0c0c17f80c71b0e20540a2868b0cee366201ac0050056098c0fb402b8bca00d4031800500fe21c414b8e811aea39f41558e5300ea00ac6c74075852e00d4039c12f024500d6002807f052e004c740402b8056087c30e4005852e39744388d7b0b5600140e58013000500160148035000a028c1288d9505523a2a01ac29710e200d4029856708a2099c76440358ace0a5c01a80a315fa11441338308806b17940318ecf0ace36544388297016e3b5c17f8a75000e00d2029c703023500d602983031b8a00d400f8145109a0d62031c0550afe018a026c07508a100b62dc802d06d20b7a018d39b05c61a74090402d80e63afc01881f7005a099c12d80570b56009c0fd834b05460134100406f8d661afc35d9051143901360c18529013212cc25e86bf05d2042c0128e52805b009c0fd803103ee0d2c15183450402060c294802d00e6013403381ad00de37340f680f910821e4c093812901ca030404b902f00fa026636b86a1034501f6062832680df12f435f86bb143a00f47f9884110761e4c4318127009e0394313806908d6284a026c02703f600c40fb834b05460d141008183005a06cc37a816302ce03e441a81f7046201bc08e84bd07b20c3c319846d07320dc450e80b3142500c601381fb0402060c2948073006201f40d9804d0396009c0fd820103060d9c15182170a5200c401684cb00e616ac07f85f1040a0262044d11b142901f6016802703f608040c185290062495c420879300e6019c03e81ad0112049c072817f20820dc4919809b05460bdc6e2409b842e1db40d14099842e31fc09f82a4805b026c04c80c9005a07da064c073040203241c9839e819302640fb8073142e0d1475f409b804e01cc04c80ed063608040fd81830a5203240d680f3096211cc04d839681e707ec0398099040214a40c180ed019206b419981f7046203cc3678ebf073e089412c8393048d03ce7bb8eff07260d1450b40c9819206ca076c20103f6060c29481f70e5a06b4064ced918be1b3c36880ed17f2117204cc0f500e6092404c81d9062e00ec6308c5f0306070c75f8a9d06820a8c1708167029e013404a8a508133009c1248073040207ec0e18a9d1d7e0d0415182e1042e06b417640958b560f045b88f1b07ce1772026c043004a02640b0812a806307642a481b3082618c425e84b1012a012a00bc00b002e00c4039804d008e0dec064805f11660d9c0798fe305450136692837300c201344d482a2802f03d41b3800b002e0a8a018c00b0062438c07a4031807a002c018805f263e04320a5c367042a0a8a086c047125e01140868061066a407a086c92f008a0ddc026860f054500260868008818b03140044113822600220a4d3190011000600081690011051e15d800882870004252413f80022c3a05ec0bd001104ee2a9800880e301c4004402380460022095c001074d049600083cc823f00041d8411d80020ffa049c0010125015600080548237002400082a081bb000406e411784260022087c001063d0426000907481ff219c00440fd84060022026c04d001103e6000820c81ef0ce400440f580022902079c001246103b6122800881c308f400440dfa7c2002206dcf4d001103665d8800881af493400440d1a16a0022065c00900020862061c7f5001102fe439800881731ab400440b3a5520022057d039001102b69658008815744b400440a9801200040fa409f800207a4004409d969a002204dc001238d02660009116812b000407a408b8c560022040c629001101fe32b800880f70b24004407385960022035c2c7001101a6316800880cb17d40044063800216d40044061800228fa02fc001131501760008a3c80b3196c00440578b5a0022028c0010e75013e32f80088093050c00440478002291a022c001137900f60008a108063065400590e3062d00660a787e68013011400480470032)) (q (ReplayFast.packedGroup 6 0x312008c013000200c40fb806b004200bc06980cd0016070c29290e3002200ec01a8ed918be1b443678ebf0696005415181310dea038c00f873904b100ee29283d907f2016c08f811d0af20ccc23985150d3e0eb41908495009500c600982d30062008401cc091081100c60009367004e0004010802f019a070c07d810f01a604b40188039042e16e201cc2ed04fe1b44009800b045e1d2423440318026005c087800b0a4a0a6c30a8605006e1c04381870505da09fc6ac849508ba0b9c0a781c50b120ef404a851b0e722ef416e8e4e805f00840e1802f0056041c1528139026e07fc0d6808d08ba07dc029927a805f004c0178093001500be01380130016438c01081c303fe00bc1ec805a805f070c0ff8021006200d40fb808d005d00d6000806b00ae3b42018c1c303fe00842bd8031025e0234019c2e7028d00c6010808e805f00040e583a5076500ae00982d2805312c46e04021805a0002009c3690001001e7f980168003005c01480070042000438783950026206c5b0818f1bf2078c01a8627253a1fe2009c029038620bc00380010e1e008400687f9201e0e3c07381f7000e0052006c0170076003401c80e50081003614280330161001e000870f0026005c006800700420004387852b03fe07ec01583eb0c4e473c01e402b802e039408280390ff1003600b8007005603a44178021001a3fcc41c880d030e1e0c56286370782100c03381328057005c01080010e1e00ac032931f001500ae000870f004200ac0038029105e052402b8150805701ec0a8400780021c3c01780170056002c032802100021c3c4178ff3106a20dc41d81a5102621f44318007040207fc1fc818700621fe41eb83bf072a1b2402283e7215e189c26e838f0dde0e2418d8640808b1b1c2938f3d27de104418d8e4c8063061c363852707b23dbc018403d9bf21fe2015c0010e1e1cdc0154031830e0fe429383d90ab629ec79e811d067e13c4067402b80021c3c37390fb00430004387802f007a0084018802b008a027c000870f0d760e643c180cb0152088c6484045802e0004387800b00ca1fe420c882f0a06011441285c3106e20e4409880d086e030402380d9016a07da023c8371076218c43e800780021c3c35d8047000e1b5a023c01700021c3c2d58333063603441c48627100d01160c18cd3028100f6010800121a61c3a01ac017105e000438781a5106a3cec9118637099a34944128dd10f0500c600b83e7097a12fc417802100021c3c7f98835034a00ac3fc841908b642bc072862707324bfc39a402b8042000401a4029800202ea010c0010e1e00bc010400d80021c3c0069034804715242094021905e206c413800f8802005a000c0170e2a1b8c011882f0a06000440d81cf06762432000c017004620bc00487f9001e0f642928503004200044128715030600a4413886f0d6e47ec26286370a2a1a7c88d8f6f06860c82014c001104a060c011882f00121fe400783d90a4a101427a933e801f005c011882f00121fe4281802100022094296883510762a8c431904d104e061c014881b072604549be800e8053005c011882f0a0614b441a80090ff21b8c38a851f10ba06ec0774023a1c6008601380170e2a008400088250092002c032850b0dc607ac074853306763d6456b882710c221ec35f86fd01ee1e0c03d81528043005c005850b00ca000441286e30042008c0f5853306763d6456b882710f641a47ed40238a76008641780170016142c7f988b3106e209c43e8fdb000f1a140034019802e2dbc86d84c68013005c28184190139000600b8027032a000441781ff099a488c41a801900121b8c06f85070ff1002600b8027000206540fd81ff105e1334911883515460694010802303ee140c38a88270d6e41fc371871700560022011c017105e140c124801d0c4e42e445988268043005c072810501b61fe200ec715270a1f444374019802e000441784cd244620ec4318839101a20d455181a5032a009c0ff81fb0e2a12fc1f3813b0ff204141ec801d03ee0084007804927720062010c017000220bc2669223107220341f38835034a04ec3fc83d9003a07dc0ca802703fe07ec08285030c4e208c85c8826803b015c080400f905e1c54006938506e207947e2886f0be21f4402b8058801b005c342869f0041000600b8715001e03843fc8001097a0f9c857881910fa003400b851107ce42bc40c8f5f0e9a08b431b801d0be211f459c86851f660a8a00ec01707ce42bc0d2886100b221942d58030801b005c00580bd00ca142c36f884f0df9000600b800f0ff2106438a80e1001a1d3400580bd00ca142c36f80010b56037c31b8811017e10cc1df810a801b1c5400780e1002e3c9c871800b00ca00340898f248033209c1f384bd032a1c542538f070c3e11c431b400f8032009c0ca8715003a04f408a920b08d611a41a3839307ea109c03684a704620f2c1498119001e087200ec019004e07bc083881b08d2105c00b90e30016142c60a84a105110066313802721c6002c00c81ef003a206a00cc0170016142c0328027032a04f408a801907b20fec2838417104e1adc82680c3110e16ac4098cc90829006600b8027032a04f400586df00ca133c036823107964ee441381790d6e1c5c06e88890d0a1e84877819d00320a8a00bc051009a005c0228103008a) (q (ReplayFast.packedGroup 5 0x4c4c8800d12fa002486989968027003c006897d004207bc009400f801a008400780e90025003e007802103ce009a007c0290016001400a8019138626a4007401980421092007c9c9001226fa006c00b00560084002800d001e292c0118a1702d6297407e803d1012207c430801907f20a1483581f7003e013c02285ab05d612ba00cc3e90032006c52840239496002c011816b14b9008e1bf804d007a1adc3fb8023006d003e00388410ffa20d40d28055005a00e40078043149e28740248035004700fc1f381f703b2008a007c02d005e003c50e402f876e01a4509402d8016015c31380032236127402b8021000e20d47bc802d11ca239c5278a570116020402383f920d6053c5718031005e0144019803b0dca05ec0be80ea80af001c41a81a51ef2010c5278035095600ca02ac00b000e20d40d28737001e306c005915b0c4e40841b8802d142600d40dd9254801b001401581c3132207fc4c68007106a3de400691451309004e00982ce802f07c400b400187da0002005c0130015014e114800080a300042518016809b035c00b404b8eee0002024d1cf002d011e05c8016808b4e3c0004043838e0002020d1bb000100fe0578000807b02b4000403ba5ba000201cc375000100de0558016806b42bc00b403392d60002018c3c5002d00be1e18016805b140c00b402586a2000200fc06b000100461b38000800b0004016801f002200d40fb8005042e00562dc8000800b007c008803503ee009c01781e70026002c14380550262021488d829d054a035400287031e410046009801f020e002c00881f7002a00cc2ba857b0e924eca008c001002e004c2d58027005e007c08380110a4a114c12480310da21b3c0128c5f1dae3afc1cf82f903ae0a8c26187e7042e0f9c0a78e5d16e215c405240258002079c1d280130492002c77e8d9d01e21e2c7c187131ce2009410b911b054605bc1808dce80634d9c000402f8026009c00f800b002200bc87181fe805f03a4014c9c30036270400b800110ae1a148b5814f078200a415188430fce050c0fb806b1d9d00a636080168037004c00585151fc60a8c88d869f203e00944818043006e006a00fc027020e0fec2138029005e042420480130016041c1fd80290bfe007c017829b084e0424069834703ee17bc127402f800204440fb806b1db100a6009801f020e0fec27883d9001600a409b8087031a1214367811e8053007c08383fb084e13c41ec80d30212101c3678686803f004c00590e30002007c035803903ed007e009810707b2002c76c80fb07f2016c09b803f00750056234846b0052149401980150aee08ba00ac4bf0aea) (ReplayFast.packedGroup 3 0x16438c00a8009001a002c0018011142e05e4029800f14ba00040fb86a10f560b546c44003802a0024006800b000a001c41c87a1106e3d7c41a8aa3099a00040fb8011001e1a843f3814f0082009c0ff801d10de189c0378003002e0222002c0090016001c41c87a1099a00040fb8011001e2874020814f05c233fa000c011001e21bc00080050dc62972008c00b0026063c010801105461a641c983dd0aa20b5a002c009004a007c0078a5d0096001407e4013801a0f4a000c009003e0094000400f8016003435d873719fa0f4a006c1950013002c0078005131a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35725 : (runProg 6 (evenMask 217) (s35725,get4 s35725 0) p35725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h40 h64 h78 h81 h87 h88 h92 h93 h104 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z827 u78 78),(R (R Z5120 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1862 u40 40),(R (R Z6328 u40 40) u104 104),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2764,(R Z7327 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z177,Z3878,Z177,Z177⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5218 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2175,Z6514,Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R (R Z7476 u40 40) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z333,Z4252,Z333,Z333⟩,⟨(R u30 Z1326 30),Z5785,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2330 45),(R Z6732 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3186,(R (R Z7762 u64 64) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1585 29),(R Z6132 u92 92),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2555 113),(R Z6999 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z926,(R (R Z5149 u14 14) u78 78),Z926,Z926⟩,⟨(R u109 Z1924 109),(R (R Z6380 u40 40) u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2784,(R (R Z7358 u16 16) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z194,Z4016,Z194,Z194⟩,⟨(R Z1144 u88 88),(R Z5321 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2217 43),(R Z6560 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2985 124),Z7544,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z365,Z4568,Z365,Z365⟩,⟨Z1369,(R Z5990 u92 92),Z1369,Z1369⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6781 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3239,(R (R (R Z7836 u40 40) u64 64) u104 104),Z3239,Z3239⟩⟩,⟨⟨Z589,(R Z4959 u22 22),Z589,Z589⟩,⟨(R u30 Z1627 30),Z6178,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2613 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z980 87),(R (R Z5167 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1987,(R (R Z6428 u40 40) u104 104),Z1987,Z1987⟩,⟨Z2827,(R (R (R Z7386 u16 16) u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨(R (R u87 Z1198 87) u88 88),Z5398,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2240 107),(R Z6626 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R (R Z7647 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4755 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z6026 u64 64),Z1414,Z1414⟩,⟨(R u49 Z2494 49),(R Z6826 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5067 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1742,Z6220,Z1742,Z1742⟩,⟨(R u124 Z2665 124),Z7200,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R Z5189 u14 14) u78 78),Z1001,Z1001⟩,⟨Z2022,(R (R (R Z6472 u40 40) u88 88) u104 104),Z2022,Z2022⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7431 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4176 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5494 u22 22),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7695 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,Z4795,Z495,Z495⟩,⟨(R u30 (R u29 Z1474 29) 30),(R (R Z6080 u40 40) u104 104),(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,Z3317⟩,⟨⟨Z774,(R (R Z5087 u14 14) u78 78),Z774,Z774⟩,⟨Z1780,(R (R (R Z6270 u16 16) u40 40) u104 104),Z1780,Z1780⟩,⟨(R u113 Z2712 113),(R Z7296 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5125 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,Z6342,Z1873,Z1873⟩,⟨Z2771,(R (R (R (R Z7337 u16 16) u40 40) u88 88) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z181,Z3883,Z181,Z181⟩,⟨Z1042,Z5248,Z1042,Z1042⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R Z2968 u60 60),(R Z7504 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z4296,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1343,Z5911,Z1343,Z1343⟩,⟨(R u45 Z2335 45),(R (R Z6758 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,(R (R Z7803 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4912 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R (R Z6145 u40 40) u104 104),Z1604,Z1604⟩,⟨Z2574,(R (R Z7056 u16 16) u88 88),Z2574,Z2574⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u81 81),(R (R Z5153 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1939,Z6388,Z1939,Z1939⟩,⟨Z2790,(R Z7370 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z5342,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2222 43),(R (R Z6568 u64 64) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,(R Z7587 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4616,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1397,Z6002,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3250,(R (R (R Z7842 u40 40) u64 64) u104 104),Z3250,Z3250⟩⟩,⟨⟨Z593,(R Z4964 u22 22),Z593,Z593⟩,⟨Z1661,(R Z6188 u88 88),Z1661,Z1661⟩,⟨Z2626,(R Z7173 u16 16),Z2626,Z2626⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z989,(R (R Z5172 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1991 u104 104),Z6444,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u87 Z2831 87),(R Z7393 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4131 u14 14) u22 22) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1220,Z5407,Z1220,Z1220⟩,⟨(R u43 Z2246 43),Z6640,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4760 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,Z6036,Z1421,Z1421⟩,⟨(R u49 Z2505 49),(R (R (R Z6842 u40 40) u92 92) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3300⟩,⟨⟨(R Z748 u16 16),(R (R Z5072 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R Z6230 u64 64),Z1755,Z1755⟩,⟨(R u124 Z2669 124),Z7240,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3510⟩⟩,⟨⟨⟨Z153,Z3842,Z153,Z153⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨(R Z2046 u104 104),(R Z6484 u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2877,Z7441,Z2877,Z2877⟩⟩,⟨⟨Z309,(R (R Z4188 u14 14) u78 78),Z309,Z309⟩,⟨(R (R Z1306 u81 81) u93 93),Z5671,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 Z2317 109),Z6684,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7722 u40 40) u64 64) u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z505,(R Z4801 u22 22),Z505,Z505⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6094,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u49 Z2527 49),(R (R Z6895 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3322⟩,⟨⟨Z809,(R (R (R Z5093 u14 14) u22 22) u78 78),Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z6284 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2719 113),(R Z7305 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z905 u22 22),(R (R Z5130 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1887 u108 108),Z6358,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2776,(R (R Z7343 u16 16) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z186,Z3976,Z186,Z186⟩,⟨(R u87 Z1072 87),Z5269,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2203 u108 108),(R Z6544 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2973 124),(R (R Z7511 u64 64) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z344,Z4432,Z344,Z344⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5966 u16 16),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2358 109),(R Z6768 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3209 u94 94),Z7808,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4916 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z6154,Z1608,Z1608⟩,⟨(R u49 Z2588 49),Z7087,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z958 u23 23),(R (R Z5158 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1962,Z6396,Z1962,Z1962⟩,⟨(R Z2813 u23 23),(R Z7375 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1190 87),Z5353,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2232 107),(R (R Z6608 u40 40) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2997,(R Z7611 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z390,Z4696,Z390,Z390⟩,⟨Z1403,(R (R Z6008 u40 40) u104 104),Z1403,Z1403⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6800 u40 40) u104 104),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3261⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5057 u14 14) u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6202,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R Z2650 u60 60),(R Z7181 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,(R (R Z5178 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1995 u104 104),(R (R Z6454 u88 88) u92 92),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2840,Z7403,Z2840,Z2840⟩⟩,⟨⟨Z283,(R (R Z4152 u14 14) u78 78),Z283,Z283⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5439 u22 22),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u45 Z2299 45),(R (R Z6654 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),(R (R (R Z7673 u40 40) u88 88) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z463,(R (R Z4764 u14 14) u78 78),Z463,Z463⟩,⟨Z1430,(R Z6056 u88 88),Z1430,Z1430⟩,⟨(R u113 Z2509 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3304⟩,⟨⟨Z752,(R (R Z5078 u14 14) u78 78),Z752,Z752⟩,⟨Z1770,(R Z6244 u16 16),Z1770,Z1770⟩,⟨(R u124 Z2674 124),(R Z7255 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3522⟩⟩,⟨⟨⟨Z161,Z3849,Z161,Z161⟩,⟨Z1009,Z5204,Z1009,Z1009⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6492 u64 64) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7447 u40 40) u92 92) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z324 u23 23),Z4208,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u30 Z1313 30),Z5755,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2322 109),Z6694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u93 93),(R Z7746 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4812 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,(R Z6108 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2531 49),(R (R (R Z6926 u16 16) u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3331⟩,⟨⟨Z813,(R (R (R Z5097 u14 14) u22 22) u78 78),Z813,Z813⟩,⟨(R u107 Z1819 107),(R Z6304 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2734,(R (R (R Z7314 u16 16) u40 40) u104 104),Z2734,Z2734⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R (R Z5134 u14 14) u78 78),Z921,Z921⟩,⟨(R u45 Z1892 45),Z6372,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2780,(R Z7351 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z190,Z3997,Z190,Z190⟩,⟨Z1131,Z5275,Z1131,Z1131⟩,⟨(R u43 Z2212 43),(R Z6552 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,(R Z7526 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨Z1361,Z5974,Z1361,Z1361⟩,⟨(R Z2381 u78 78),(R (R (R Z6773 u16 16) u40 40) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3234 u64 64),(R (R Z7820 u40 40) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z581,(R Z4922 u22 22),Z581,Z581⟩,⟨(R u87 Z1618 87),(R Z6166 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2603 113),(R (R Z7122 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),(R (R Z5163 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1975,(R Z6412 u92 92),Z1975,Z1975⟩,⟨(R u87 Z2820 87),(R (R Z7382 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1194 87),Z5378,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2236 107),Z6618,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7637 u40 40) u88 88) u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4733 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1409 u92 92),Z6016,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2484 u108 108),(R (R Z6819 u88 88) u92 92),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3292⟩,⟨⟨Z618,(R (R Z5063 u14 14) u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6210 u40 40) u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,Z7191,Z2660,Z2660⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R (R Z5183 u14 14) u78 78),Z997,Z997⟩,⟨(R Z2017 u40 40),(R Z6466 u88 88),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2853,(R (R Z7424 u88 88) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z292,(R (R Z4168 u14 14) u78 78),Z292,Z292⟩,⟨Z1283,(R Z5469 u22 22),Z1283,Z1283⟩,⟨(R u45 Z2309 45),(R (R Z6664 u40 40) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R (R Z7677 u40 40) u64 64) u88 88) u104 104),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z484 u14 14),Z4787,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6072,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u113 Z2515 113),(R (R Z6870 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u124 Z3308 124)⟩,⟨⟨Z758,(R (R Z5082 u14 14) u78 78),Z758,Z758⟩,⟨Z1774,(R (R Z6256 u16 16) u92 92),Z1774,Z1774⟩,⟨(R u49 Z2688 49),(R (R (R Z7282 u40 40) u64 64) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3546⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,⟨Z1019,(R Z5214 u22 22),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6504,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7452 u64 64) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4232,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1320 30),Z5774,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u30 Z3177 30),(R (R Z7753 u64 64) u92 92),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u43 Z522 43),Z4866,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,Z6120,Z1578,Z1578⟩,⟨(R u113 Z2551 113),(R Z6974 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3353⟩,⟨⟨Z823,(R (R Z5115 u14 14) u78 78),Z823,Z823⟩,⟨Z1837,Z6318,Z1837,Z1837⟩,⟨(R Z2757 u22 22),(R Z7321 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z828,(R (R Z5121 u14 14) u78 78),Z828,Z828⟩,⟨(R Z1863 u40 40),Z6330,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2768,(R (R Z7332 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z178,Z3880,Z178,Z178⟩,⟨(R Z1038 u88 88),(R Z5220 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2176,Z6516,Z2176,Z2176⟩,⟨Z2942,(R (R Z7477 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z334 87),Z4268,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1327,Z5788,Z1327,Z1327⟩,⟨(R u45 Z2331 45),Z6740,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R (R Z7768 u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4908 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1588 29),Z6138,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2556 113),(R (R Z7024 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5150 u14 14) u78 78),Z927,Z927⟩,⟨(R u109 Z1925 109),Z6382,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2785,(R (R Z7359 u16 16) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5323 u22 22),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u43 Z2218 43),(R Z6562 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),(R (R Z7552 u40 40) u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4572,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1371,(R Z5992 u92 92),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6783 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3241,(R (R Z7837 u40 40) u104 104),Z3241,Z3241⟩⟩,⟨⟨(R Z590 u16 16),(R Z4960 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1630,Z6180,Z1630,Z1630⟩,⟨(R u113 Z2614 113),(R (R Z7158 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z981 87),(R (R Z5168 u14 14) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1988,Z6432,Z1988,Z1988⟩,⟨(R u87 Z2828 87),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u104 104),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4124 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5401,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6628 u64 64),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u107 Z3041 107),(R (R Z7648 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4756 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1416,(R Z6028 u64 64),Z1416,Z1416⟩,⟨(R u49 Z2495 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3297 124)⟩,⟨⟨Z724,(R (R Z5068 u14 14) u78 78),Z724,Z724⟩,⟨Z1748,Z6222,Z1748,Z1748⟩,⟨Z2666,(R Z7201 u64 64),Z2666,Z2666⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R (R Z5192 u14 14) u78 78),Z1002,Z1002⟩,⟨Z2041,(R Z6476 u88 88),Z2041,Z2041⟩,⟨Z2867,(R (R Z7433 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4184 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z5504 u22 22),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7696 u64 64) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z499,Z4797,Z499,Z499⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6082,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u49 Z2523 49),(R Z6883 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3318⟩,⟨⟨Z775,(R (R (R Z5089 u14 14) u22 22) u78 78),Z775,Z775⟩,⟨Z1781,(R (R (R Z6272 u16 16) u40 40) u104 104),Z1781,Z1781⟩,⟨(R u113 Z2713 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5126 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R Z6348 u64 64),Z1879,Z1879⟩,⟨Z2773,(R (R Z7338 u16 16) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z182,Z3884,Z182,Z182⟩,⟨(R u29 Z1062 29),Z5256,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z2199,(R Z6538 u92 92),Z2199,Z2199⟩,⟨(R Z2970 u60 60),(R (R (R Z7506 u40 40) u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z341,Z4312,Z341,Z341⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R u45 Z2337 45),Z6759,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3206 u94 94),(R (R Z7804 u40 40) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4913 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R (R Z6146 u40 40) u104 104),Z1605,Z1605⟩,⟨Z2575,(R (R Z7058 u16 16) u92 92),Z2575,Z2575⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u81 81),(R (R Z5155 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1943,Z6390,Z1943,Z1943⟩,⟨Z2793,(R (R (R Z7371 u16 16) u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4052 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1187 87),Z5346,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2223 43),Z6602,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2990,(R Z7590 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z380,Z4620,Z380,Z380⟩,⟨Z1398,(R (R Z6005 u40 40) u104 104),Z1398,Z1398⟩,⟨Z2435,(R Z6794 u88 88),Z2435,Z2435⟩,⟨Z3252,(R Z7850 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z596,(R Z4965 u22 22),Z596,Z596⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6190,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨Z2628,(R (R Z7176 u16 16) u88 88),Z2628,Z2628⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,(R (R Z5173 u14 14) u78 78),Z990,Z990⟩,⟨(R Z1992 u104 104),(R Z6448 u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u87 Z2832 87),(R (R Z7394 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1221,Z5408,Z1221,Z1221⟩,⟨(R u43 Z2247 43),Z6646,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3079 124),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4761 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,(R Z6040 u16 16),Z1424,Z1424⟩,⟨(R u113 Z2506 113),(R Z6843 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3301 124)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z6236 u16 16),Z1756,Z1756⟩,⟨(R u124 Z2671 124),Z7246,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3517⟩⟩,⟨⟨⟨Z158,Z3843,Z158,Z158⟩,⟨Z1006,Z5201,Z1006,Z1006⟩,⟨(R Z2047 u104 104),(R Z6486 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2888 u88 88),Z7442,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z315,Z4192,Z315,Z315⟩,⟨Z1307,Z5691,Z1307,Z1307⟩,⟨(R u109 Z2319 109),(R Z6686 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),(R Z7741 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4803 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6096,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u49 Z2528 49),(R Z6900 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3324⟩,⟨⟨Z810,(R (R (R Z5094 u14 14) u22 22) u78 78),Z810,Z810⟩,⟨(R u43 Z1793 43),(R (R Z6290 u16 16) u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2720 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u22 22),(R (R Z5131 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z6362 u92 92),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2777,(R Z7345 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z187,(R (R Z3980 u14 14) u78 78),Z187,Z187⟩,⟨(R (R Z1093 u81 81) u93 93),Z5270,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R Z2204 u108 108),(R (R (R Z6546 u40 40) u92 92) u104 104),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2975 124),(R Z7523 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u87 Z345 87),Z4468,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1358 u94 94),(R Z5968 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3210 u94 94),Z7810,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z559,(R (R Z4917 u14 14) u78 78),Z559,Z559⟩,⟨(R u87 Z1615 87),Z6156,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2590 49),(R Z7110 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u23 23),(R (R Z5159 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1964 u40 40),(R Z6398 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2815,(R (R Z7376 u16 16) u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1191 87),Z5362,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2233 107),Z6610,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R (R Z7612 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z400 u88 88),Z4708,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,Z6010,Z1404,Z1404⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6801,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3262⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z5058 u14 14) u22 22) u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1676 u88 88) u92 92),Z6204,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2651,(R (R (R Z7182 u16 16) u40 40) u104 104),Z2651,Z2651⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,(R (R Z5179 u14 14) u78 78),Z994,Z994⟩,⟨Z1996,(R (R Z6456 u88 88) u92 92),Z1996,Z1996⟩,⟨Z2841,(R (R Z7405 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z285,(R (R Z4156 u14 14) u78 78),Z285,Z285⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5441 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u45 Z2300 45),(R (R Z6658 u40 40) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7674 u40 40) u88 88) u104 104),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z474,(R (R Z4766 u14 14) u78 78),Z474,Z474⟩,⟨(R Z1435 u60 60),Z6058,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u113 Z2511 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3305⟩,⟨⟨Z753,(R (R Z5079 u14 14) u78 78),Z753,Z753⟩,⟨Z1771,(R (R Z6248 u16 16) u88 88),Z1771,Z1771⟩,⟨Z2677,(R (R Z7256 u64 64) u92 92),Z2677,Z2677⟩,Z3524⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z1010,Z5206,Z1010,Z1010⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6494 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7448 u92 92),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z325 u23 23),Z4216,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u30 Z1314 30),Z5763,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R (R (R Z7748 u40 40) u92 92) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z511 u78 78),Z4828,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1573 29),Z6110,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2532 49),(R Z6927 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3333⟩,⟨⟨Z820,(R (R (R Z5098 u14 14) u22 22) u78 78),Z820,Z820⟩,⟨(R u107 Z1827 107),Z6306,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2745,(R Z7315 u16 16),Z2745,Z2745⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5136 u14 14) u78 78),Z922,Z922⟩,⟨(R u45 Z1899 45),Z6374,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2781,(R (R Z7354 u16 16) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z191,Z4000,Z191,Z191⟩,⟨Z1140,Z5276,Z1140,Z1140⟩,⟨(R u43 Z2213 43),(R Z6554 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,(R (R Z7530 u64 64) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z354,Z4496,Z354,Z354⟩,⟨Z1362,Z5976,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7822 u40 40) u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4935,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1621 u93 93),(R Z6168 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2604 113),(R Z7129 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z5164 u14 14) u78 78),Z970,Z970⟩,⟨Z1976,Z6420,Z1976,Z1976⟩,⟨Z2821,(R (R (R Z7383 u16 16) u40 40) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5380,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2237 107),Z6620,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7644 u88 88) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4751 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1410 u92 92),Z6018,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6821 u88 88),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3293⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5064 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6214,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2661,(R Z7192 u92 92),Z2661,Z2661⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,(R (R Z5185 u14 14) u78 78),Z998,Z998⟩,⟨(R Z2018 u40 40),(R Z6468 u88 88),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7426 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4169 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(R Z5482 u22 22),Z1284,Z1284⟩,⟨(R u45 Z2310 45),(R (R Z6666 u40 40) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7678 u88 88),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z485 u14 14),Z4789,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6074,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u113 Z2516 113),(R (R Z6871 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u124 Z3309 124)⟩,⟨⟨Z764,(R (R Z5083 u14 14) u78 78),Z764,Z764⟩,⟨Z1775,(R Z6262 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2694 49),(R Z7293 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3547⟩⟩,⟨⟨⟨Z174,Z3873,Z174,Z174⟩,⟨Z1025,(R Z5215 u22 22),Z1025,Z1025⟩,⟨Z2155,Z6506,Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7466,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨Z1323,Z5775,Z1323,Z1323⟩,⟨(R u109 Z2327 109),Z6723,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u30 Z3178 30),(R (R (R Z7754 u40 40) u92 92) u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u43 Z525 43),Z4899,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1579,(R Z6124 u88 88),Z1579,Z1579⟩,⟨(R u113 Z2552 113),(R (R (R Z6976 u40 40) u88 88) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R Z824 u78 78),(R (R Z5117 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1853,Z6320,Z1853,Z1853⟩,⟨(R Z2759 u22 22),(R (R Z7322 u16 16) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R (R Z5122 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1866,Z6332,Z1866,Z1866⟩,⟨Z2769,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5221 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,⟨Z2946,(R (R (R Z7478 u40 40) u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4276,Z335,Z335⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R (R Z6742 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R (R Z7797 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4909 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,Z6140,Z1591,Z1591⟩,⟨(R u113 Z2557 113),(R (R (R Z7026 u40 40) u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u81 81),(R (R Z5151 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u109 Z1930 109),Z6384,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2786,(R (R Z7360 u16 16) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5325 u22 22),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u43 Z2219 43),(R Z6564 u92 92),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u124 Z2987 124),(R (R (R Z7556 u40 40) u64 64) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4584,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1383,Z5998,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6787 u40 40) u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3244,(R (R (R Z7839 u40 40) u64 64) u104 104),Z3244,Z3244⟩⟩,⟨⟨(R Z591 u16 16),(R Z4961 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1636 30),Z6184,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2616 113),(R (R Z7161 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5170 u14 14) u78 78),Z982,Z982⟩,⟨Z1989,Z6436,Z1989,Z1989⟩,⟨(R u87 Z2829 87),(R Z7388 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4128 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1218,Z5402,Z1218,Z1218⟩,⟨(R u43 Z2243 43),(R (R Z6630 u40 40) u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R (R Z7649 u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4758 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,Z6032,Z1418,Z1418⟩,⟨(R u49 Z2496 49),(R (R Z6833 u40 40) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3298⟩,⟨⟨(R Z746 u16 16),(R (R Z5069 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,Z6226,Z1749,Z1749⟩,⟨Z2667,(R (R (R Z7232 u40 40) u88 88) u104 104),Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1003,Z5195,Z1003,Z1003⟩,⟨(R Z2043 u104 104),(R Z6478 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2868,(R Z7434 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z300,(R (R Z4185 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1304 u81 81),Z5611,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7710,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z500,Z4798,Z500,Z500⟩,⟨(R u29 Z1492 29),Z6084,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u49 Z2524 49),(R Z6885 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨Z776,(R (R (R Z5090 u14 14) u22 22) u78 78),Z776,Z776⟩,⟨Z1782,(R Z6280 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2714 113),(R (R (R Z7301 u16 16) u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5128 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6352,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2774,(R (R Z7340 u16 16) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z184,Z3885,Z184,Z184⟩,⟨(R (R Z1065 u22 22) u23 23),Z5257,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2201,(R Z6540 u92 92),Z2201,Z2201⟩,⟨Z2971,(R Z7507 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u87 Z342 87),(R Z4332 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5962,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),(R Z6766 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u94 94),(R (R Z7805 u40 40) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4914 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R (R Z6148 u40 40) u104 104),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2576 49),(R (R (R Z7062 u16 16) u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R (R Z5156 u14 14) u78 78),Z936,Z936⟩,⟨Z1950,Z6392,Z1950,Z1950⟩,⟨Z2795,(R Z7372 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),Z5348,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2224 43),Z6604,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2991,(R Z7593 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z381,Z4648,Z381,Z381⟩,⟨Z1400,(R (R Z6006 u40 40) u104 104),Z1400,Z1400⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6796 u92 92),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3258⟩,⟨⟨Z602,Z4981,Z602,Z602⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z6194 u92 92),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨Z2647,(R (R Z7178 u16 16) u92 92),Z2647,Z2647⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R (R Z5176 u14 14) u78 78),Z991,Z991⟩,⟨(R Z1993 u104 104),(R Z6450 u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u87 Z2833 87),(R Z7399 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z276,(R (R Z4140 u14 14) u78 78),Z276,Z276⟩,⟨(R (R Z1222 u22 22) u23 23),Z5411,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 Z2249 43),Z6648,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3080 124),(R (R Z7666 u64 64) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z455,(R (R Z4762 u14 14) u78 78),Z455,Z455⟩,⟨Z1425,Z6048,Z1425,Z1425⟩,⟨(R u113 Z2507 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3302 124)⟩,⟨⟨Z750,(R (R Z5075 u14 14) u78 78),Z750,Z750⟩,⟨Z1768,(R Z6238 u16 16),Z1768,Z1768⟩,⟨(R u124 Z2672 124),(R Z7247 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3519⟩⟩,⟨⟨⟨Z159,Z3845,Z159,Z159⟩,⟨Z1007,Z5202,Z1007,Z1007⟩,⟨Z2048,(R Z6488 u88 88),Z2048,Z2048⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7443 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4196 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1308 30),Z5703,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z7743 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4805 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1532 30),(R Z6100 u64 64),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u49 Z2529 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3325⟩,⟨⟨Z811,(R (R (R Z5095 u14 14) u22 22) u78 78),Z811,Z811⟩,⟨(R u107 Z1815 107),Z6294,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u22 22),(R (R Z5132 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1889 u104 104) u108 108),(R Z6364 u92 92),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2778,(R (R (R Z7347 u16 16) u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z188,Z3984,Z188,Z188⟩,⟨Z1127,Z5272,Z1127,Z1127⟩,⟨(R Z2205 u108 108),(R (R (R Z6548 u40 40) u92 92) u104 104),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 Z2976 124),(R Z7524 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4476,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5970,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2361 109),(R Z6771 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R Z7814 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z565,(R (R Z4919 u14 14) u78 78),Z565,Z565⟩,⟨(R u87 Z1616 87),Z6158,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2591 49),(R (R (R Z7112 u40 40) u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z967 87),(R (R Z5160 u14 14) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1965 u40 40),(R Z6400 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u87 Z2817 87),(R (R (R Z7377 u16 16) u40 40) u104 104),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1192 87),Z5374,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2234 107),Z6612,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R (R Z7618 u40 40) u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z401 u104 104),Z4720,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1407 u92 92),Z6012,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6805 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3263⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5060 u14 14) u78 78),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z6206,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R Z2652 u60 60),(R Z7183 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R (R Z5181 u14 14) u78 78),Z995,Z995⟩,⟨Z2008,(R Z6462 u88 88),Z2008,Z2008⟩,⟨Z2844,Z7406,Z2844,Z2844⟩⟩,⟨⟨Z286,(R (R Z4160 u14 14) u78 78),Z286,Z286⟩,⟨Z1254,(R Z5450 u22 22),Z1254,Z1254⟩,⟨(R u45 Z2301 45),(R (R Z6660 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R (R Z7675 u40 40) u88 88) u104 104),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z475,(R (R Z4767 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1436 u60 60),(R Z6062 u92 92),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u113 Z2512 113),(R Z6868 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3306⟩,⟨⟨Z755,(R (R Z5080 u14 14) u78 78),Z755,Z755⟩,⟨Z1772,(R Z6252 u16 16),Z1772,Z1772⟩,⟨Z2681,(R Z7271 u64 64),Z2681,Z2681⟩,Z3525⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1014,Z5207,Z1014,Z1014⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6496 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R Z7450 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z326 u23 23),Z4220,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u30 Z1318 30),Z5766,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 Z2324 109),(R Z6706 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u30 Z3165 30),(R Z7749 u92 92),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z512,Z4830,Z512,Z512⟩,⟨(R u29 Z1575 29),Z6114,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2549 113),(R (R Z6940 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨Z821,(R (R (R Z5100 u14 14) u22 22) u78 78),Z821,Z821⟩,⟨(R u107 Z1828 107),(R Z6310 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2748,(R (R Z7319 u16 16) u64 64),Z2748,Z2748⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R (R Z5137 u14 14) u78 78),Z923,Z923⟩,⟨(R u45 Z1905 45),Z6376,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2782,(R (R (R (R Z7356 u16 16) u40 40) u92 92) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z192,Z4004,Z192,Z192⟩,⟨(R (R Z1142 u88 88) u94 94),Z5312,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2214 43),(R Z6556 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),(R (R Z7540 u40 40) u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z356,Z4508,Z356,Z356⟩,⟨Z1365,(R Z5984 u88 88),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6778 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7833 u40 40) u104 104),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4950,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R Z6170 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2605 113),(R (R (R Z7131 u40 40) u92 92) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z5165 u14 14) u78 78),Z971,Z971⟩,⟨Z1979,Z6424,Z1979,Z1979⟩,⟨(R u87 Z2822 87),(R (R (R Z7384 u16 16) u40 40) u104 104),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5381,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2238 107),Z6622,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7645 u88 88) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4752 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1411 u92 92),Z6022,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2490 49),(R (R (R Z6823 u40 40) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3294⟩,⟨⟨(R u109 Z657 109),(R (R Z5065 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6216,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2662 124),Z7194,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R (R Z5186 u14 14) u78 78),Z999,Z999⟩,⟨(R Z2020 u40 40),(R (R (R Z6469 u40 40) u88 88) u104 104),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7428 u40 40) u88 88) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4171 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1290,(R Z5487 u22 22),Z1290,Z1290⟩,⟨(R u45 Z2311 45),(R (R (R Z6670 u40 40) u64 64) u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R (R Z7686 u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z488,Z4791,Z488,Z488⟩,⟨(R u30 (R u29 Z1469 29) 30),Z6076,(R u30 (R u29 Z1469 29) 30),(R u30 (R u29 Z1469 29) 30)⟩,⟨(R u113 Z2518 113),(R (R Z6872 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3310⟩,⟨⟨Z772,(R (R Z5084 u14 14) u78 78),Z772,Z772⟩,⟨Z1778,(R Z6264 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2700 49),(R Z7294 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3572⟩⟩,⟨⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z1031,(R Z5216 u22 22),Z1031,Z1031⟩,⟨Z2171,Z6508,Z2171,Z2171⟩,⟨(R u113 Z2930 113),(R (R Z7468 u40 40) u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z331,Z4240,Z331,Z331⟩,⟨(R u30 Z1324 30),Z5777,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 Z2328 109),(R (R Z6725 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7757 u40 40) u92 92) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4904 u14 14) u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,Z6126,Z1582,Z1582⟩,⟨(R u113 Z2553 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩,⟨⟨(R Z825 u78 78),(R (R Z5118 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1858 u40 40),Z6322,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2760 u22 22),(R Z7324 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5123 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,Z6334,Z1867,Z1867⟩,⟨Z2770,(R (R Z7335 u16 16) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z180,Z3882,Z180,Z180⟩,⟨(R (R Z1041 u88 88) u92 92),Z5237,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2178,Z6522,Z2178,Z2178⟩,⟨Z2965,(R (R Z7502 u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u87 Z336 87),Z4280,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1342,Z5865,Z1342,Z1342⟩,⟨(R u45 Z2334 45),(R Z6747 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,(R Z7802 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4911 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1603 87),Z6142,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2558 113),(R (R Z7047 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u81 81),(R (R Z5152 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1931 109),Z6386,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z201 1),Z4044,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),Z5340,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2221 43),(R (R Z6566 u64 64) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2988 124),(R (R (R Z7572 u40 40) u88 88) u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4588,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1386,Z6000,Z1386,Z1386⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6788,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3246,(R (R (R Z7841 u40 40) u64 64) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z592,(R Z4962 u22 22),Z592,Z592⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6186 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R (R (R Z7162 u40 40) u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R Z986 u81 81),(R (R Z5171 u14 14) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1990 u104 104),Z6440,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2830,(R Z7389 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z4129 u14 14) u22 22) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1219,Z5404,Z1219,Z1219⟩,⟨(R u43 Z2244 43),Z6638,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R (R Z7650 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4759 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1419,Z6034,Z1419,Z1419⟩,⟨(R u49 Z2499 49),(R Z6840 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3299⟩,⟨⟨(R Z747 u16 16),(R (R Z5071 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z6228,Z1754,Z1754⟩,⟨(R u124 Z2668 124),(R Z7238 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1004,Z5196,Z1004,Z1004⟩,⟨(R Z2044 u104 104),(R Z6480 u88 88),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2871,Z7436,Z2871,Z2871⟩⟩,⟨⟨Z302,(R (R Z4187 u14 14) u78 78),Z302,Z302⟩,⟨(R (R Z1305 u81 81) u93 93),Z5616,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u109 Z2316 109),Z6682,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3134 109),(R Z7711 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z501,(R Z4800 u22 22),Z501,Z501⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6092,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u49 Z2526 49),Z6893,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3321⟩,⟨⟨Z808,(R (R (R Z5092 u14 14) u22 22) u78 78),Z808,Z808⟩,⟨Z1784,(R Z6282 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2718 113),(R Z7302 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u22 22),(R (R Z5129 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z6356 u88 88),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2775,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z185,Z3886,Z185,Z185⟩,⟨(R u87 Z1071 87),Z5268,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2202 u108 108),(R Z6542 u92 92),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2972 u60 60),(R Z7508 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4424,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5964,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u94 94),(R (R (R Z7807 u40 40) u64 64) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4915 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),Z6152,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2579 49),(R (R Z7076 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),(R (R Z5157 u14 14) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,⟨Z2801,(R Z7373 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1189 87),Z5350,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R (R Z6606 u40 40) u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2992,(R (R Z7606 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z384,Z4692,Z384,Z384⟩,⟨Z1401,(R (R Z6007 u40 40) u104 104),Z1401,Z1401⟩,⟨(R (R Z2458 u16 16) u64 64),Z6798,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3260⟩,⟨⟨(R Z613 u108 108),Z5056,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z6196 u92 92),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R Z2649 u60 60),(R Z7180 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R (R Z5177 u14 14) u78 78),Z992,Z992⟩,⟨Z1994,(R Z6452 u88 88),Z1994,Z1994⟩,⟨Z2834,(R Z7401 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z277,(R (R Z4144 u14 14) u78 78),Z277,Z277⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5433 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2251 43),(R Z6652 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3083 124),(R (R (R Z7667 u40 40) u88 88) u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z459,(R (R Z4763 u14 14) u78 78),Z459,Z459⟩,⟨Z1427,(R Z6054 u88 88),Z1427,Z1427⟩,⟨(R u113 Z2508 113),Z6856,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3303 124)⟩,⟨⟨Z751,(R (R Z5076 u14 14) u78 78),Z751,Z751⟩,⟨Z1769,(R Z6240 u16 16),Z1769,Z1769⟩,⟨Z2673,(R (R (R Z7251 u40 40) u92 92) u104 104),Z2673,Z2673⟩,Z3521⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨Z1008,Z5203,Z1008,Z1008⟩,⟨Z2102,(R (R Z6490 u64 64) u88 88),Z2102,Z2102⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7445 u92 92),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u23 23),Z4204,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1312 30),Z5707,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2321 109),Z6692,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),(R Z7744 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4809 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z6102,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u49 Z2530 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩,⟨⟨Z812,(R (R (R Z5096 u14 14) u22 22) u78 78),Z812,Z812⟩,⟨(R u107 Z1818 107),Z6296,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2731,(R (R Z7310 u16 16) u92 92),Z2731,Z2731⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R (R Z5133 u14 14) u78 78),Z920,Z920⟩,⟨Z1890,Z6370,Z1890,Z1890⟩,⟨Z2779,(R Z7350 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z189,Z3988,Z189,Z189⟩,⟨Z1128,Z5273,Z1128,Z1128⟩,⟨Z2206,(R Z6550 u92 92),Z2206,Z2206⟩,⟨Z2978,(R (R (R Z7525 u40 40) u92 92) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z348,Z4480,Z348,Z348⟩,⟨Z1360,Z5972,Z1360,Z1360⟩,⟨(R u109 Z2363 109),(R Z6772 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),(R Z7817 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z579,(R (R Z4920 u14 14) u78 78),Z579,Z579⟩,⟨Z1617,Z6160,Z1617,Z1617⟩,⟨(R u113 Z2602 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z968 87),(R (R Z5161 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1967 u40 40),(R Z6404 u88 88),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2818,(R Z7379 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),Z5376,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2235 107),Z6616,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7622 u40 40) u64 64) u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4732,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1408 u92 92),Z6014,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6812 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u124 Z3291 124)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5061 u14 14) u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6208,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2659 124),(R Z7186 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,(R (R Z5182 u14 14) u78 78),Z996,Z996⟩,⟨Z2012,(R Z6464 u88 88),Z2012,Z2012⟩,⟨Z2847,(R Z7410 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z289,(R (R Z4164 u14 14) u78 78),Z289,Z289⟩,⟨(R u29 Z1255 29),(R Z5453 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2306 45),(R (R Z6662 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7676 u40 40) u88 88) u104 104),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4768,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1439 u60 60),(R Z6064 u92 92),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2513 113),(R (R Z6869 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u124 Z3307 124)⟩,⟨⟨Z756,(R (R Z5081 u14 14) u78 78),Z756,Z756⟩,⟨Z1773,(R (R Z6254 u16 16) u92 92),Z1773,Z1773⟩,⟨(R u49 Z2682 49),(R (R Z7280 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3545⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z1018,(R Z5210 u22 22),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6502,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7451 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z328,Z4224,Z328,Z328⟩,⟨(R u30 Z1319 30),Z5767,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 Z2325 109),(R Z6708 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u30 Z3176 30),(R Z7750 u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u43 Z519 43),Z4834,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1576 29),Z6116,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2550 113),Z6951,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3341⟩,⟨⟨Z822,(R (R (R Z5101 u14 14) u22 22) u78 78),Z822,Z822⟩,⟨Z1833,(R Z6312 u92 92),Z1833,Z1833⟩,⟨(R Z2756 u22 22),(R (R Z7320 u16 16) u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3707,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z924,(R (R Z5148 u14 14) u78 78),Z924,Z924⟩,⟨(R u109 Z1918 109),(R (R Z6378 u40 40) u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2783,(R (R Z7357 u16 16) u92 92),Z2783,Z2783⟩⟩,⟨⟨Z193,Z4012,Z193,Z193⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5317 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6558 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2984 124),Z7542,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z359,Z4512,Z359,Z359⟩,⟨Z1368,Z5986,Z1368,Z1368⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6779,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R (R Z7834 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z588 u16 16),Z4951,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1626 30),Z6174,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2612 113),(R Z7151 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z979 87),(R (R Z5166 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1986,(R (R Z6426 u40 40) u104 104),Z1986,Z1986⟩,⟨(R u87 Z2823 87),(R (R (R Z7385 u16 16) u40 40) u104 104),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z244,Z4116,Z244,Z244⟩,⟨(R (R u87 Z1197 87) u88 88),Z5395,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2239 107),Z6624,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R (R (R Z7646 u40 40) u88 88) u92 92) u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R u49 Z2491 49),(R Z6824 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u109 Z659 109),(R (R Z5066 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z6218,Z1731,Z1731⟩,⟨(R u124 Z2663 124),(R (R Z7196 u40 40) u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,(R (R Z5188 u14 14) u78 78),Z1000,Z1000⟩,⟨(R Z2021 u40 40),(R (R (R Z6470 u40 40) u88 88) u104 104),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7429 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4172 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1296,(R Z5489 u22 22),Z1296,Z1296⟩,⟨(R u45 Z2312 45),(R (R (R Z6672 u40 40) u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),(R Z7694 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z489,Z4794,Z489,Z489⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z6078 u40 40) u104 104),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (R Z6873 u40 40) u64 64) u104 104),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3314⟩,⟨⟨Z773,(R (R Z5086 u14 14) u78 78),Z773,Z773⟩,⟨Z1779,(R Z6266 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2708 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3575⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5217 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2174,(R (R Z6510 u40 40) u104 104),Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R (R Z7474 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4248,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1325 30),Z5778,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2329,(R Z6730 u64 64),Z2329,Z2329⟩,⟨Z3185,(R (R (R (R Z7758 u40 40) u64 64) u92 92) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4905 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1584 29),(R Z6130 u92 92),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z6995 u40 40) u92 92) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩,⟨⟨(R Z826 u78 78),(R (R Z5119 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1859 u40 40),(R (R Z6326 u40 40) u104 104),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2762,(R (R (R Z7326 u16 16) u40 40) u104 104),Z2762,Z2762⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35725 ok35725)
