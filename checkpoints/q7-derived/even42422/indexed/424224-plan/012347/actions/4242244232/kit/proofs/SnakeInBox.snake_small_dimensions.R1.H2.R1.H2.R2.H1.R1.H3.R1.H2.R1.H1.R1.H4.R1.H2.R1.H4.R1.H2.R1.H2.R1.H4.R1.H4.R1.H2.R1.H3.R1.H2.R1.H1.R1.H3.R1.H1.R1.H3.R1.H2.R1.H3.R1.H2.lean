import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28220 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 26212341784) (lf 3589) (lf 3589)) (node (lf 15966585309320) (lf 8456777481874462) (lf 15966585309320) (lf 15966585309320)) (node (lf 29180138121) (lf 7329775102217224) (lf 29180138121) (lf 29180138121)) (node (lf 121573) (lf 8386822127777830) (lf 121573) (lf 121573))) (node (node (lf 13764332424324) (lf 13218609922102) (lf 13764332424324) (lf 13764332424324)) (node (lf 50684585) (lf 17066889341998) (lf 50684585) (lf 50684585)) (node (lf 108227) (lf 16791479838770) (lf 108227) (lf 108227)) (node (lf 62071) (lf 7331431348993084) (lf 62071) (lf 62071))) (node (node (lf 40185491) (lf 14588952197144) (lf 40185491) (lf 40185491)) (node (lf 7664849433) (lf 8739493169369146) (lf 7664849433) (lf 7664849433)) (node (lf 12182188888462362) (lf 8596276678510612) (lf 12182188888462362) (lf 12182188888462362)) (lf 206089)) (node (node (lf 42286232) (lf 14591099686940) (lf 42286232) (lf 42286232)) (node (lf 25954184863) (lf 29972569102) (lf 25954184863) (lf 25954184863)) (node (lf 27577895) (lf 16243071440956) (lf 27577895) (lf 27577895)) (lf 222127))) (node (node (node (lf 99987) (lf 26222821404) (lf 99987) (lf 99987)) (node (lf 62215845) (lf 8458014432464926) (lf 62215845) (lf 62215845)) (node (lf 11688643994620996) (lf 12937530994696) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 15195757161) (lf 7330605104653360) (lf 15195757161) (lf 15195757161))) (node (node (lf 7118946179815563) (lf 14182433463354) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16020019) (lf 28476217390) (lf 16020019) (lf 16020019)) (node (lf 45639) (lf 16798727596136) (lf 45639) (lf 45639)) (node (lf 33484559065) (lf 8389849811308612) (lf 33484559065) (lf 33484559065))) (node (node (lf 20574972553) (lf 8737289582694424) (lf 20574972553) (lf 20574972553)) (node (lf 5660817894048293930) (lf 8739493974675520) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 25475669) (lf 16787446984724) (lf 25475669) (lf 25475669)) (lf 218397)) (node (node (lf 15690632610948) (lf 14592978742300) (lf 15690632610948) (lf 15690632610948)) (node (lf 17068593) (lf 58540088) (lf 17068593) (lf 17068593)) (node (lf 6489131342348980264) (lf 11704337454116) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 212309))) (node (node (node (lf 43330181) (lf 13770109259806) (lf 43330181) (lf 43330181)) (node (lf 16243075664012) (lf 6556822717099048) (lf 16243075664012) (lf 16243075664012)) (node (lf 32132404879) (lf 8599298724896776) (lf 32132404879) (lf 32132404879)) (node (lf 29676113) (lf 8317829114798128) (lf 29676113) (lf 29676113))) (node (node (lf 21258767) (lf 17068242825280) (lf 21258767) (lf 21258767)) (node (lf 16009749) (lf 8738530559816758) (lf 16009749) (lf 16009749)) (node (lf 108183) (lf 6626775655276558) (lf 108183) (lf 108183)) (lf 64346845)) (node (node (lf 15482395) (lf 8738526533284888) (lf 15482395) (lf 15482395)) (node (lf 96829) (lf 26868750408) (lf 96829) (lf 96829)) (node (lf 117443) (lf 16789606033444) (lf 117443) (lf 117443)) (lf 202023)) (node (node (lf 5513169417) (lf 14595394670620) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 15349991373874) (lf 104131) (lf 104131)) (node (lf 33483510441) (lf 13078728568868) (lf 33483510441) (lf 33483510441)) (lf 200035))) (node (node (node (lf 70153) (lf 16518890971176) (lf 70153) (lf 70153)) (node (lf 14910510607) (lf 7472853348814888) (lf 14910510607) (lf 14910510607)) (node (lf 15187876425) (lf 23932770354) (lf 15187876425) (lf 15187876425)) (node (lf 124531) (lf 8597929972496434) (lf 124531) (lf 124531))) (node (node (lf 7614997) (lf 28496937044) (lf 7614997) (lf 7614997)) (node (lf 25683650199) (lf 14592981903414) (lf 25683650199) (lf 25683650199)) (node (lf 31765065) (lf 7331837491841038) (lf 31765065) (lf 31765065)) (lf 57921)) (node (node (lf 19662099985422) (lf 16513104920600) (lf 19662099985422) (lf 19662099985422)) (node (lf 17071671) (lf 8742245438120020) (lf 17071671) (lf 17071671)) (node (lf 28625477) (lf 16791216646192) (lf 28625477) (lf 28625477)) (lf 213303)) (node (node (lf 14105727497) (lf 17074673999900) (lf 14105727497) (lf 14105727497)) (node (lf 60658375) (lf 6624438387743752) (lf 60658375) (lf 60658375)) (node (lf 62248619) (lf 8601226628356132) (lf 62248619) (lf 62248619)) (lf 215971)))) (node (node (node (node (lf 71301) (lf 16518886776856) (lf 71301) (lf 71301)) (node (lf 10492234943714850) (lf 12803054269470) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8177095005538440) (lf 6696731277808648) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29152847) (lf 8597241703982122) (lf 29152847) (lf 29152847))) (node (node (lf 13766483841668) (lf 14182432414774) (lf 13766483841668) (lf 13766483841668)) (node (lf 32262677160) (lf 24989692974) (lf 32262677160) (lf 32262677160)) (node (lf 15725791765) (lf 31175266360) (lf 15725791765) (lf 15725791765)) (node (lf 65400563) (lf 8598068753628220) (lf 65400563) (lf 65400563))) (node (node (lf 41758355) (lf 5921852599843864) (lf 41758355) (lf 41758355)) (node (lf 31752761) (lf 17067426224186) (lf 31752761) (lf 31752761)) (node (lf 128733) (lf 6626776460582932) (lf 128733) (lf 128733)) (lf 216337)) (node (node (lf 18979) (lf 24441805852) (lf 18979) (lf 18979)) (node (lf 25819968670) (lf 28361959444) (lf 25819968670) (lf 25819968670)) (node (lf 64869095) (lf 14319999819844) (lf 64869095) (lf 64869095)) (lf 209223))) (node (node (node (lf 9703941) (lf 27700010012) (lf 9703941) (lf 9703941)) (node (lf 46484109) (lf 17063668127774) (lf 46484109) (lf 46484109)) (node (lf 10892383759) (lf 16785836371976) (lf 10892383759) (lf 10892383759)) (node (lf 29679209) (lf 13080339181616) (lf 29679209) (lf 29679209))) (node (node (lf 12336655) (lf 17067437518906) (lf 12336655) (lf 12336655)) (node (lf 16016933) (lf 16520352668718) (lf 16016933) (lf 16016933)) (node (lf 61011) (lf 12116139991054) (lf 61011) (lf 61011)) (node (lf 17144231350488) (lf 8390126299830352) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 29167530633) (lf 20426284056) (lf 29167530633) (lf 29167530633)) (node (lf 25685227187) (lf 16518473619520) (lf 25685227187) (lf 25685227187)) (node (lf 24422941) (lf 8317825356701716) (lf 24422941) (lf 24422941)) (lf 215327)) (node (node (lf 5299825134215644166) (lf 13219120837660) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954181793) (lf 29973573668) (lf 25954181793) (lf 25954181793)) (node (lf 33483510503) (lf 12116654317604) (lf 33483510503) (lf 33483510503)) (lf 221525))) (node (node (node (lf 3936775) (lf 14594742986782) (lf 3936775) (lf 3936775)) (node (lf 14911036971) (lf 8456778824051752) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632206) (lf 19095646222) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409246441) (lf 8389847126954032) (lf 32409246441) (lf 32409246441))) (node (node (lf 36528218126) (lf 26894712904) (lf 36528218126) (lf 36528218126)) (node (lf 10844766130430996) (lf 13218592358454) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 126663) (lf 8597237945885710) (lf 126663) (lf 126663)) (lf 33618516156)) (node (node (lf 49100435) (lf 13214565826584) (lf 49100435) (lf 49100435)) (node (lf 17070621) (lf 17069305282632) (lf 17070621) (lf 17070621)) (node (lf 118435) (lf 12941583743014) (lf 118435) (lf 118435)) (lf 203051)) (node (node (lf 14105727527) (lf 28476217372) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 32804497464) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8742248285587624) (lf 16377276035108) (lf 8742248285587624) (lf 8742248285587624)) (lf 202089))) (node (node (node (lf 19141125) (lf 26221245486) (lf 19141125) (lf 19141125)) (node (lf 14914706959) (lf 16515252394024) (lf 14914706959) (lf 14914706959)) (node (lf 29663821) (lf 27959302224) (lf 29663821) (lf 29663821)) (node (lf 64874163) (lf 13494268229688) (lf 64874163) (lf 64874163))) (node (node (lf 28628560531) (lf 32255041632) (lf 28628560531) (lf 28628560531)) (node (lf 13081309170838) (lf 17066889363510) (lf 13081309170838) (lf 13081309170838)) (node (lf 65385173) (lf 12116141563924) (lf 65385173) (lf 65385173)) (lf 31769153)) (node (node (lf 21650812559) (lf 13215362726940) (lf 21650812559) (lf 21650812559)) (node (lf 8471211567) (lf 14525078206472) (lf 8471211567) (lf 8471211567)) (node (lf 62247653) (lf 14317583900722) (lf 62247653) (lf 62247653)) (lf 205113)) (node (node (lf 31317118629) (lf 7048440515153950) (lf 31317118629) (lf 31317118629)) (node (lf 8106588688450694) (lf 21510516744) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65918635) (lf 8174891259944998) (lf 65918635) (lf 65918635)) (lf 213919)))) (node (node (node (node (lf 71303) (lf 22591328284) (lf 71303) (lf 71303)) (node (lf 61699755) (lf 13215365890078) (lf 61699755) (lf 61699755)) (node (lf 104011) (lf 6626774849970184) (lf 104011) (lf 104011)) (node (lf 32409243343) (lf 6697972791801898) (lf 32409243343) (lf 32409243343))) (node (node (lf 40704651) (lf 16517144830006) (lf 40704651) (lf 40704651)) (node (lf 30176819) (lf 25789759534) (lf 30176819) (lf 30176819)) (node (lf 6128983214008076308) (lf 13494287108156) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 64868023) (lf 8177093236006972) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 7469964983286808) (lf 48049799) (lf 48049799)) (node (lf 8739115545) (lf 16517668323386) (lf 8739115545) (lf 8739115545)) (node (lf 114331) (lf 6626913899537428) (lf 114331) (lf 114331)) (lf 214297)) (node (node (lf 84643) (lf 19946524) (lf 84643) (lf 84643)) (node (lf 8740698681) (lf 29969379348) (lf 8740698681) (lf 8740698681)) (node (lf 62770887) (lf 16386952846444) (lf 62770887) (lf 62770887)) (lf 212301))) (node (node (node (lf 18106885) (lf 51167260) (lf 18106885) (lf 18106885)) (node (lf 49629837) (lf 16513910226974) (lf 49629837) (lf 49629837)) (node (lf 11759150178274318) (lf 8175711867140104) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 29679153) (lf 16791205081136) (lf 29679153) (lf 29679153))) (node (node (lf 21243958406) (lf 26222827584) (lf 21243958406) (lf 21243958406)) (node (lf 30696997) (lf 32241664046) (lf 30696997) (lf 30696997)) (node (lf 12041175985327126) (lf 16376747580430) (lf 12041175985327126) (lf 12041175985327126)) (lf 63035)) (node (node (lf 14863981684872) (lf 7471614250740760) (lf 14863981684872) (lf 14863981684872)) (node (lf 25145726619) (lf 8739906291539008) (lf 25145726619) (lf 25145726619)) (node (lf 114335) (lf 11429486808100) (lf 114335) (lf 114335)) (lf 198949)) (node (node (lf 12529537205382) (lf 13769684058140) (lf 12529537205382) (lf 12529537205382)) (node (lf 25953925280) (lf 29974097958) (lf 25953925280) (lf 25953925280)) (node (lf 33481412265) (lf 8597103459721252) (lf 33481412265) (lf 33481412265)) (lf 218459))) (node (node (node (lf 37556871) (lf 17068644167710) (lf 37556871) (lf 37556871)) (node (lf 8468585999) (lf 8457053701960744) (lf 8468585999) (lf 8468585999)) (node (lf 13040393805) (lf 21513705492) (lf 13040393805) (lf 13040393805)) (node (lf 32408720081) (lf 14317562916914) (lf 32408720081) (lf 32408720081))) (node (node (lf 13380115) (lf 28496930892) (lf 13380115) (lf 13380115)) (node (lf 8470687271) (lf 13768348176438) (lf 8470687271) (lf 8470687271)) (node (lf 111193) (lf 16374323245070) (lf 111193) (lf 111193)) (lf 32811104444)) (node (node (lf 19528687039508) (lf 13764321644568) (lf 19528687039508) (lf 19528687039508)) (node (lf 99005) (lf 17070915889228) (lf 99005) (lf 99005)) (node (lf 124611) (lf 12942120613930) (lf 124611) (lf 124611)) (lf 198961)) (node (node (lf 7663276581) (lf 14596199980060) (lf 7663276581) (lf 7663276581)) (node (lf 15696547384002) (lf 16247776401468) (lf 15696547384002) (lf 15696547384002)) (node (lf 8742248285049000) (lf 7331290688813092) (lf 8742248285049000) (lf 8742248285049000)) (lf 200045))) (node (node (node (lf 9808654857) (lf 51157038) (lf 9808654857) (lf 9808654857)) (node (lf 8737021481) (lf 16515252404264) (lf 8737021481) (lf 8737021481)) (node (lf 32401366729) (lf 16789600790564) (lf 32401366729) (lf 32401366729)) (node (lf 65399539) (lf 16380497262648) (lf 65399539) (lf 65399539))) (node (node (lf 28494080658) (lf 33317503043) (lf 28494080658) (lf 28494080658)) (node (lf 16930540702870) (lf 7261199774810170) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385113) (lf 13078214245396) (lf 65385113) (lf 65385113)) (lf 199939)) (node (node (lf 25677344399) (lf 21231582236) (lf 25677344399) (lf 25677344399)) (node (lf 16545327) (lf 15972884860936) (lf 16545327) (lf 16545327)) (node (lf 64346853) (lf 26348652600) (lf 64346853) (lf 64346853)) (lf 219451)) (node (node (lf 31319216805) (lf 13215362735134) (lf 31319216805) (lf 31319216805)) (node (lf 14114132489) (lf 6274106492733448) (lf 14114132489) (lf 14114132489)) (node (lf 25028950545508) (lf 13078997004326) (lf 25028950545508) (lf 25028950545508)) (lf 217471)))) (node (node (node (node (lf 75403) (lf 24470383644) (lf 75403) (lf 75403)) (node (lf 46487181) (lf 8457464676646942) (lf 46487181) (lf 46487181)) (node (lf 14649955909) (lf 8385993467518984) (lf 14649955909) (lf 14649955909)) (node (lf 32275027150) (lf 8316453919946794) (lf 32275027150) (lf 32275027150))) (node (node (lf 44899979) (lf 13219146793018) (lf 44899979) (lf 44899979)) (node (lf 16655125669538) (lf 16518473613358) (lf 16655125669538) (lf 16655125669538)) (node (lf 7755433910044820) (lf 16380505152572) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31779385) (lf 8389848737566780) (lf 31779385) (lf 31779385))) (node (node (lf 9857674860046344) (lf 6766964731039768) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16525326907) (lf 7261750335934528) (lf 16525326907) (lf 16525326907)) (node (lf 128715) (lf 8597238751192084) (lf 128715) (lf 128715)) (lf 211229)) (node (node (lf 84517) (lf 32241638428) (lf 84517) (lf 84517)) (node (lf 17071665) (lf 16795911120916) (lf 17071665) (lf 17071665)) (node (lf 8671741968485542) (lf 6626091413294116) (lf 8671741968485542) (lf 8671741968485542)) (lf 213327))) (node (node (node (lf 51712645) (lf 12528863702046) (lf 51712645) (lf 51712645)) (node (lf 16243075667108) (lf 12804386479144) (lf 16243075667108) (lf 16243075667108)) (node (lf 32132931271) (lf 8386955540200456) (lf 32132931271) (lf 32132931271)) (node (lf 15195230769) (lf 8175717235849264) (lf 15195230769) (lf 15195230769))) (node (node (lf 27690344070) (lf 25812582464) (lf 27690344070) (lf 27690344070)) (node (lf 30702137) (lf 12806270252086) (lf 30702137) (lf 30702137)) (node (lf 126681) (lf 6626088460504078) (lf 126681) (lf 126681)) (lf 65922747)) (node (node (lf 8141339) (lf 6768201681630232) (lf 8141339) (lf 8141339)) (node (lf 8809175004832922) (lf 16518473629760) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 6381115388755739682) (lf 12941315307556) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207141)) (node (node (lf 15829951136902) (lf 25795002396) (lf 15829951136902) (lf 15829951136902)) (node (lf 36419) (lf 29976719408) (lf 36419) (lf 36419)) (node (lf 32407669417) (lf 7330603494040612) (lf 32407669417) (lf 32407669417)) (lf 215393))) (node (node (node (lf 43851399) (lf 13770111881256) (lf 43851399) (lf 43851399)) (node (lf 6319525391) (lf 7472303592996904) (lf 6319525391) (lf 6319525391)) (node (lf 15187877449) (lf 15962819579924) (lf 15187877449) (lf 15187877449)) (node (lf 16593399697584) (lf 6697973865543730) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 47001235) (lf 14596229081166) (lf 47001235) (lf 47001235)) (node (lf 5588619561984091158) (lf 16517131442230) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 8175712672446478) (lf 23374361) (lf 23374361)) (lf 62065)) (node (node (lf 19528695167508) (lf 17062862821400) (lf 19528695167508) (lf 19528695167508)) (node (lf 8740697631) (lf 14596203128910) (lf 8740697631) (lf 8740697631)) (node (lf 28627557) (lf 12942925920304) (lf 28627557) (lf 28627557)) (lf 214325)) (node (node (lf 14107824677) (lf 16521157978140) (lf 14107824677) (lf 14107824677)) (node (lf 15696546595972) (lf 21511606280) (lf 15696546595972) (lf 15696546595972)) (node (lf 29152811) (lf 8597928093448228) (lf 29152811) (lf 29152811)) (lf 209263))) (node (node (node (lf 27022135943) (lf 51167278) (lf 27022135943) (lf 27022135943)) (node (lf 17064489) (lf 24447577134) (lf 17064489) (lf 17064489)) (node (lf 32267148488) (lf 14316504916010) (lf 32267148488) (lf 32267148488)) (node (lf 33484557013) (lf 16793084132408) (lf 33484557013) (lf 33484557013))) (node (node (lf 77335) (lf 11565283686424) (lf 77335) (lf 77335)) (node (lf 14970393) (lf 8738943413551162) (lf 14970393) (lf 14970393)) (node (lf 47643) (lf 6274108103346196) (lf 47643) (lf 47643)) (lf 208131)) (node (node (lf 7824008820894862) (lf 12529507520540) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 16543263) (lf 58540172) (lf 16543263) (lf 16543263)) (node (lf 64342693) (lf 32791128120) (lf 64342693) (lf 64342693)) (lf 215361)) (node (node (lf 15966585310372) (lf 6556821374921758) (lf 15966585310372) (lf 15966585310372)) (node (lf 31327621829) (lf 8174062599686152) (lf 31327621829) (lf 31327621829)) (node (lf 63298283) (lf 6909078489036838) (lf 63298283) (lf 63298283)) (lf 21917359128))))) (node (node (node (node (node (lf 5639) (lf 14182424550424) (lf 5639) (lf 5639)) (node (lf 87595) (lf 8738252460682270) (lf 87595) (lf 87595)) (node (lf 31327621769) (lf 8174200038640648) (lf 31327621769) (lf 31327621769)) (node (lf 122479) (lf 8177090283216934) (lf 122479) (lf 122479))) (node (node (lf 13766479907972) (lf 13426115510326) (lf 13766479907972) (lf 13766479907972)) (node (lf 63267497) (lf 13219120837678) (lf 63267497) (lf 63267497)) (node (lf 124627) (lf 25269663800) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 8175856285416508) (lf 31780407) (lf 31780407))) (node (node (lf 41759383) (lf 20426274840) (lf 41759383) (lf 41759383)) (node (lf 16255315481) (lf 14593515624506) (lf 16255315481) (lf 16255315481)) (node (lf 114397) (lf 6626089265810452) (lf 114397) (lf 114397)) (lf 211217)) (node (node (lf 25812090008) (lf 22573764636) (lf 25812090008) (lf 25812090008)) (node (lf 25684700831) (lf 15349981936654) (lf 25684700831) (lf 25684700831)) (node (lf 29150759) (lf 16380510395452) (lf 29150759) (lf 29150759)) (lf 198981))) (node (node (node (lf 6836920372497540) (lf 26894700572) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 49632909) (lf 14589757528094) (lf 49632909) (lf 49632909)) (node (lf 11688645606021706) (lf 13074970472456) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 29679213) (lf 8386136275182640) (lf 29679213) (lf 29679213))) (node (node (lf 37033092) (lf 14594750326842) (lf 37033092) (lf 37033092)) (node (lf 14968357) (lf 25204782) (lf 14968357) (lf 14968357)) (node (lf 61017) (lf 11015017736206) (lf 61017) (lf 61017)) (node (lf 17144231350488) (lf 8390124689217604) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21649239689) (lf 12527360039960) (lf 21649239689) (lf 21649239689)) (node (lf 5660817894048293914) (lf 14182002497600) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25475661) (lf 6697969839011860) (lf 25475661) (lf 25475661)) (lf 220445)) (node (node (lf 85543) (lf 24452819996) (lf 85543) (lf 85543)) (node (lf 11263474171670576) (lf 29980442686) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 6489412817325690920) (lf 6626366291203108) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 214357))) (node (node (node (lf 51718789) (lf 26213914654) (lf 51718789) (lf 51718789)) (node (lf 6589011495) (lf 6767928951204904) (lf 6589011495) (lf 6589011495)) (node (lf 32132402831) (lf 21512132622) (lf 32132402831) (lf 32132402831)) (node (lf 29676081) (lf 8388197859500080) (lf 29676081) (lf 29676081))) (node (node (lf 21258761) (lf 17068653080640) (lf 21258761) (lf 21258761)) (node (lf 30702117) (lf 7050093003833398) (lf 30702117) (lf 30702117)) (node (lf 114375) (lf 12251140482062) (lf 114375) (lf 114375)) (lf 64346813)) (node (node (lf 41760403) (lf 7050088977301528) (lf 41760403) (lf 41760403)) (node (lf 17070651) (lf 16519547361352) (lf 17070651) (lf 17070651)) (node (lf 120551) (lf 11704633152550) (lf 120551) (lf 120551)) (lf 208167)) (node (node (lf 14103629349) (lf 26868748316) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 28369254456) (lf 100933) (lf 100933)) (node (lf 32407655081) (lf 14315683868708) (lf 32407655081) (lf 32407655081)) (lf 207203))) (node (node (node (lf 6558215) (lf 24470383662) (lf 6558215) (lf 6558215)) (node (lf 8468057615) (lf 13766469128232) (lf 8468057615) (lf 8468057615)) (node (lf 21273161) (lf 42014776) (lf 21273161) (lf 21273161)) (node (lf 30729779) (lf 8386961177345074) (lf 30729779) (lf 30729779))) (node (node (lf 11416121877) (lf 28505325652) (lf 11416121877) (lf 11416121877)) (node (lf 33201942195) (lf 8458842287417398) (lf 33201942195) (lf 33201942195)) (node (lf 23368217) (lf 8388193296097294) (lf 23368217) (lf 23368217)) (lf 49729)) (node (node (lf 19662099983374) (lf 17062862831640) (lf 19662099983374) (lf 19662099983374)) (node (lf 8740691487) (lf 17074673999968) (lf 8740691487) (lf 8740691487)) (node (lf 28625445) (lf 23932727346) (lf 28625445) (lf 28625445)) (lf 214327)) (node (node (lf 14107824649) (lf 11566090571806) (lf 14107824649) (lf 14107824649)) (node (lf 52792967) (lf 11015016163336) (lf 52792967) (lf 52792967)) (node (lf 65920747) (lf 6626366559638566) (lf 65920747) (lf 65920747)) (lf 221561)))) (node (node (node (node (lf 75397) (lf 17068642594840) (lf 75397) (lf 75397)) (node (lf 10492233332311050) (lf 8457052359783454) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177644761352328) (lf 7330049980126216) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29138479) (lf 12942094397482) (lf 29138479) (lf 29138479))) (node (node (lf 71179) (lf 24470405174) (lf 71179) (lf 71179)) (node (lf 91699) (lf 16517668303918) (lf 91699) (lf 91699)) (node (lf 6128983214411523140) (lf 31712139320) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400551) (lf 7331843665856572) (lf 65400551) (lf 65400551))) (node (node (lf 48049811) (lf 6414433812757528) (lf 48049811) (lf 48049811)) (node (lf 14963225) (lf 14593518774330) (lf 14963225) (lf 14963225)) (node (lf 113307) (lf 6697145205284884) (lf 113307) (lf 113307)) (lf 220433)) (node (node (lf 20003) (lf 24979725340) (lf 20003) (lf 20003)) (node (lf 25819966622) (lf 15346493835284) (lf 25819966622) (lf 25819966622)) (node (lf 61198023) (lf 16248977021032) (lf 61198023) (lf 61198023)) (lf 213321))) (node (node (node (lf 18092549) (lf 28496930844) (lf 18092549) (lf 18092549)) (node (lf 62218917) (lf 14589760677918) (lf 62218917) (lf 62218917)) (node (lf 11759150178276422) (lf 6697968228399112) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 15195755089) (lf 14317294481456) (lf 15195755089) (lf 15195755089))) (node (node (lf 20725263) (lf 17068651507770) (lf 20725263) (lf 20725263)) (node (lf 16016917) (lf 28479367214) (lf 16016917) (lf 16016917)) (node (lf 42519) (lf 12940773718030) (lf 42519) (lf 42519)) (node (lf 33484820696) (lf 8390129521055848) (lf 33484820696) (lf 33484820696))) (node (node (lf 11015690987656) (lf 16513104895000) (lf 11015690987656) (lf 11015690987656)) (node (lf 25416263339) (lf 17068231530560) (lf 25416263339) (lf 25416263339)) (node (lf 24418845) (lf 8388194101403668) (lf 24418845) (lf 24418845)) (lf 217375)) (node (node (lf 5299825683971458054) (lf 14593515615260) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25953657505) (lf 14525085546532) (lf 25953657505) (lf 25953657505)) (node (lf 32407670473) (lf 6626778608066596) (lf 32407670473) (lf 32407670473)) (lf 221527))) (node (node (node (lf 10228231) (lf 21918957598) (lf 10228231) (lf 10228231)) (node (lf 8468586023) (lf 8738253802859560) (lf 8468586023) (lf 8468586023)) (node (lf 8389164117101710) (lf 12938357274638) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409244369) (lf 8390122004863024) (lf 32409244369) (lf 32409244369))) (node (node (lf 18702447680520) (lf 16519569137736) (lf 18702447680520) (lf 18702447680520)) (node (lf 10844766130423828) (lf 8457467897872438) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 102039) (lf 12938336301070) (lf 102039) (lf 102039)) (lf 33618507964)) (node (node (lf 49100427) (lf 8457463871340568) (lf 49100427) (lf 49100427)) (node (lf 50690747) (lf 14596199980108) (lf 50690747) (lf 50690747)) (node (lf 124651) (lf 15965240741926) (lf 124651) (lf 124651)) (lf 208171)) (node (node (lf 7661178377) (lf 25204764) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 14526165583932) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8460291869348008) (lf 16789594468388) (lf 8460291869348008) (lf 8460291869348008)) (lf 207209))) (node (node (node (lf 10760713) (lf 25812566062) (lf 10760713) (lf 10760713)) (node (lf 5444222897855681574) (lf 14591102855208) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 25469513) (lf 12254115292196) (lf 25469513) (lf 25469513)) (node (lf 8813030826419378) (lf 14318905096248) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28628560517) (lf 32263430240) (lf 28628560517) (lf 28628560517)) (node (lf 16930540709030) (lf 8742241411588150) (lf 16930540709030) (lf 16930540709030)) (node (lf 56994457) (lf 12253580518420) (lf 56994457) (lf 56994457)) (lf 29672001)) (node (node (lf 25677872791) (lf 13765120637980) (lf 25677872791) (lf 25677872791)) (node (lf 8471211551) (lf 15349711927304) (lf 8471211551) (lf 8471211551)) (node (lf 64344805) (lf 16791485081650) (lf 64344805) (lf 64344805)) (lf 210235)) (node (node (lf 23800925833) (lf 11566103679006) (lf 23800925833) (lf 23800925833)) (node (lf 102985) (lf 12940772145160) (lf 102985) (lf 102985)) (node (lf 61707947) (lf 12254361707558) (lf 61707947) (lf 61707947)) (lf 210303)))) (node (node (node (node (lf 75399) (lf 26216517660) (lf 75399) (lf 75399)) (node (lf 16105366963338) (lf 7261196016713758) (lf 16105366963338) (lf 16105366963338)) (node (lf 20748875) (lf 6697143594672136) (lf 20748875) (lf 20748875)) (node (lf 16524813913294) (lf 6909079025907754) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 44898955) (lf 16517131437622) (lf 44898955) (lf 44898955)) (node (lf 25146779283) (lf 14182002491438) (lf 25146779283) (lf 25146779283)) (node (lf 32941386389) (lf 14318920835132) (lf 32941386389) (lf 32941386389)) (node (lf 17075645566134) (lf 8317830725410876) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 78361) (lf 10878103600152) (lf 78361) (lf 78361)) (node (lf 16257413657) (lf 17067426234426) (lf 16257413657) (lf 16257413657)) (node (lf 108235) (lf 6697282644239380) (lf 108235) (lf 108235)) (lf 217369)) (node (node (lf 85667) (lf 27669322780) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 14525081352212) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 5992772710976548) (lf 62770855) (lf 62770855)) (lf 215373))) (node (node (node (lf 37032581) (lf 32263430172) (lf 37032581) (lf 37032581)) (node (lf 62225061) (lf 17063668138014) (lf 62225061) (lf 62225061)) (node (lf 28105873095) (lf 8316449356544008) (lf 28105873095) (lf 28105873095)) (node (lf 15195742769) (lf 6697973597108272) (lf 15195742769) (lf 15195742769))) (node (node (lf 14177456166022) (lf 14182435036224) (lf 14177456166022) (lf 14177456166022)) (node (lf 30696981) (lf 33317503022) (lf 30696981) (lf 30696981)) (node (lf 111315) (lf 6274107298039822) (lf 111315) (lf 111315)) (lf 128755)) (node (node (lf 14864921996424) (lf 12527371054104) (lf 14864921996424) (lf 14864921996424)) (node (lf 33737762475) (lf 14594324080704) (lf 33737762475) (lf 33737762475)) (node (lf 24202299093072) (lf 12116681580580) (lf 24202299093072) (lf 24202299093072)) (lf 199973)) (node (node (lf 15829951401634) (lf 25789759516) (lf 15829951401634) (lf 15829951401634)) (node (lf 25953919136) (lf 14525086070822) (lf 25953919136) (lf 25953919136)) (node (lf 31333388969) (lf 12254093272100) (lf 31333388969) (lf 31333388969)) (lf 207763))) (node (node (node (lf 43848327) (lf 13424769657896) (lf 43848327) (lf 43848327)) (node (lf 14914708015) (lf 7050091124785192) (lf 14914708015) (lf 14914708015)) (node (lf 15187877453) (lf 11289895127060) (lf 15187877453) (lf 15187877453)) (node (lf 32408720049) (lf 16241715605554) (lf 32408720049) (lf 32408720049))) (node (node (lf 39660179) (lf 28505319500) (lf 39660179) (lf 39660179)) (node (lf 8470160935) (lf 8458017653690422) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 6697969033705486) (lf 25473621) (lf 25473621)) (lf 63087)) (node (node (lf 9998691925767188) (lf 14588952221720) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 97855) (lf 32241664076) (lf 97855) (lf 97855)) (node (lf 100003) (lf 16378094476330) (lf 100003) (lf 100003)) (lf 201009)) (node (node (lf 6587435529) (lf 27674057756) (lf 6587435529) (lf 6587435529)) (node (lf 14595424355460) (lf 16383604743228) (lf 14595424355460) (lf 14595424355460)) (node (lf 120427) (lf 8175715625236516) (lf 120427) (lf 120427)) (lf 203117))) (node (node (node (lf 4758337233296296964) (lf 27700010030) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12869161) (lf 17065010315304) (lf 12869161) (lf 12869161)) (node (lf 32267148488) (lf 12941578500134) (lf 32267148488) (lf 32267148488)) (node (lf 64349909) (lf 16792815695928) (lf 64349909) (lf 64349909))) (node (node (lf 14588969297028) (lf 33337176160) (lf 14588969297028) (lf 14588969297028)) (node (lf 8668436843023510) (lf 7472306008916026) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 17071611154584) (lf 15964432289812) (lf 17071611154584) (lf 17071611154584)) (lf 201987)) (node (node (lf 7821947101064334) (lf 16513910193180) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 16545311) (lf 28358809620) (lf 16545311) (lf 16545311)) (node (lf 62245573) (lf 27959271480) (lf 62245573) (lf 62245573)) (lf 209815)) (node (node (lf 31317117577) (lf 13765120646174) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877872708) (lf 11288262494216) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12814822679300172) (lf 15965226037286) (lf 12814822679300172) (lf 12814822679300172)) (lf 221567)))) (node (node (node (node (lf 83595) (lf 26220194844) (lf 83595) (lf 83595)) (node (lf 62218923) (lf 8738939655454750) (lf 62218923) (lf 62218923)) (node (lf 14651005509) (lf 12250335175688) (lf 14651005509) (lf 14651005509)) (node (lf 32275025102) (lf 8386822664648746) (lf 32275025102) (lf 32275025102))) (node (node (lf 53288587) (lf 13426116558906) (lf 53288587) (lf 53288587)) (node (lf 16654588003474) (lf 17068231524398) (lf 16654588003474) (lf 16654588003474)) (node (lf 8600134121530516) (lf 14319994576964) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31773241) (lf 8600954971672636) (lf 31773241) (lf 31773241))) (node (node (lf 9857679021583380) (lf 7470652178059288) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8202774043) (lf 7472856570040384) (lf 8202774043) (lf 8202774043)) (node (lf 128667) (lf 12939141607444) (lf 128667) (lf 128667)) (lf 212253)) (node (node (lf 10280713976038404) (lf 33317477404) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740172337) (lf 29973626916) (lf 8740172337) (lf 8740172337)) (node (lf 119401) (lf 7329778860313636) (lf 119401) (lf 119401)) (lf 216399))) (node (node (node (lf 39131781) (lf 13424767036446) (lf 39131781) (lf 39131781)) (node (lf 16241463478412) (lf 13216704912424) (lf 16241463478412) (lf 16241463478412)) (node (lf 28105870991) (lf 7331836686534664) (lf 28105870991) (lf 28105870991)) (node (lf 29678161) (lf 8316454725253168) (lf 29678161) (lf 29678161))) (node (node (lf 14177456166022) (lf 26222837824) (lf 14177456166022) (lf 14177456166022)) (node (lf 14961173) (lf 7471893155181622) (lf 14961173) (lf 14961173)) (node (lf 111255) (lf 6696457205206030) (lf 111255) (lf 111255)) (lf 65918651)) (node (node (lf 7616019) (lf 12802243720216) (lf 7616019) (lf 7616019)) (node (lf 8809175004828826) (lf 17068231540800) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 118501) (lf 13078754262052) (lf 118501) (lf 118501)) (lf 208165)) (node (node (lf 86569) (lf 16518473613340) (lf 86569) (lf 86569)) (node (lf 38467) (lf 14525088692272) (lf 38467) (lf 38467)) (node (lf 33481411241) (lf 8386134664569892) (lf 33481411241) (lf 33481411241)) (lf 217441))) (node (node (node (lf 52240007) (lf 22591356968) (lf 52240007) (lf 52240007)) (node (lf 14910510631) (lf 13216713310248) (lf 14910510631) (lf 14910510631)) (node (lf 21274185) (lf 16237697488916) (lf 21274185) (lf 21274185)) (node (lf 16593399685296) (lf 7331292567861298) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 47003283) (lf 27700019278) (lf 47003283) (lf 47003283)) (node (lf 5588619149531696150) (lf 7473267544726582) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 25473609) (lf 8316450161850382) (lf 25473609) (lf 25473609)) (lf 62049)) (node (node (lf 81439) (lf 14588955371544) (lf 81439) (lf 81439)) (node (lf 17071675) (lf 17070110589006) (lf 17071675) (lf 17071675)) (node (lf 27576901) (lf 15966582919216) (lf 27576901) (lf 27576901)) (lf 219445)) (node (node (lf 14103628297) (lf 17070915889180) (lf 14103628297) (lf 14103628297)) (node (lf 20746823) (lf 12113454063624) (lf 20746823) (lf 20746823)) (node (lf 62773995) (lf 8386959298296868) (lf 62773995) (lf 62773995)) (lf 218023))) (node (node (node (lf 22722974341) (lf 32263430190) (lf 22722974341) (lf 22722974341)) (node (lf 29647401) (lf 14592978742318) (lf 29647401) (lf 29647401)) (node (lf 63021768) (lf 12942920677424) (lf 63021768) (lf 63021768)) (node (lf 64342741) (lf 16795500060728) (lf 64342741) (lf 64342741))) (node (node (lf 8139287) (lf 20413167640) (lf 8139287) (lf 8139287)) (node (lf 31748663) (lf 7261749530628154) (lf 31748663) (lf 31748663)) (node (lf 63051) (lf 11289873106964) (lf 63051) (lf 63051)) (lf 209815)) (node (node (lf 7824008685366414) (lf 12804386476060) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16539167) (lf 28366673970) (lf 16539167) (lf 16539167)) (node (lf 60132005) (lf 13494292351036) (lf 60132005) (lf 60132005)) (lf 217409)) (node (node (lf 8174891678910600) (lf 6767927609027614) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28104297097) (lf 6203875186985992) (lf 28104297097) (lf 28104297097)) (node (lf 121579) (lf 7331290957248550) (lf 121579) (lf 121579)) (lf 13425302336536))))) (node (node (node (node (node (lf 4650039322884967428) (lf 14594741413912) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7931188747) (lf 6768202486936606) (lf 7931188747) (lf 7931188747)) (node (lf 8177645701663940) (lf 6204150064894984) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29679183) (lf 6626779413372970) (lf 29679183) (lf 29679183))) (node (node (lf 7048439726935172) (lf 13770115551286) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 63275697) (lf 24984450094) (lf 63275697) (lf 63275697)) (node (lf 108179) (lf 26343409720) (lf 108179) (lf 108179)) (node (lf 61031) (lf 8316593774820412) (lf 61031) (lf 61031))) (node (node (lf 40185479) (lf 16513104885784) (lf 40185479) (lf 40185479)) (node (lf 17068585) (lf 24989702202) (lf 17068585) (lf 17068585)) (node (lf 113363) (lf 6274932737073172) (lf 113363) (lf 113363)) (lf 213265)) (node (node (lf 50414238) (lf 16515252375580) (lf 50414238) (lf 50414238)) (node (lf 25819968694) (lf 15352397864974) (lf 25819968694) (lf 25819968694)) (node (lf 27037223) (lf 16792827258940) (lf 27037223) (lf 27037223)) (lf 206149))) (node (node (node (lf 68101) (lf 42768412) (lf 68101) (lf 68101)) (node (lf 62215821) (lf 21231605790) (lf 62215821) (lf 62215821)) (node (lf 11688645606021700) (lf 14311925772296) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15195757137) (lf 8597242509288496) (lf 15195757137) (lf 15195757137))) (node (node (lf 73231) (lf 25007276090) (lf 73231) (lf 73231)) (node (lf 14968341) (lf 32241653806) (lf 14968341) (lf 14968341)) (node (lf 45591) (lf 6624851509913614) (lf 45591) (lf 45591)) (node (lf 33484826856) (lf 8319482677219408) (lf 33484826856) (lf 33484826856))) (node (node (lf 21649238665) (lf 12802238995480) (lf 21649238665) (lf 21649238665)) (node (lf 5660817894048289818) (lf 14594320930880) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25475613) (lf 8175713477752852) (lf 25475613) (lf 25475613)) (lf 210207)) (node (node (lf 7394316839) (lf 16517131430940) (lf 7394316839) (lf 7394316839)) (node (lf 25954187953) (lf 32807665780) (lf 25954187953) (lf 25954187953)) (node (lf 6489413298765205544) (lf 8596691142857764) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 217429))) (node (node (node (lf 51726981) (lf 14182426123294) (lf 51726981) (lf 51726981)) (node (lf 8468586027) (lf 7471616398224424) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252632262) (lf 11426528775182) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15194169905) (lf 8599304093605936) (lf 15194169905) (lf 15194169905))) (node (node (lf 36519812104) (lf 26894702664) (lf 36519812104) (lf 36519812104)) (node (lf 30702101) (lf 13218587115574) (lf 30702101) (lf 30702101)) (node (lf 126687) (lf 6626913094231054) (lf 126687) (lf 126687)) (lf 64338621)) (node (node (lf 41760395) (lf 13214560583704) (lf 41760395) (lf 41760395)) (node (lf 8740173341) (lf 14595397822536) (lf 8740173341) (lf 8740173341)) (node (lf 124647) (lf 12116950016038) (lf 124647) (lf 124647)) (lf 197931)) (node (node (lf 7663276583) (lf 16519547359260) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 29980392504) (lf 11428729413) (lf 11428729413)) (node (lf 33481396905) (lf 15964957601828) (lf 33481396905) (lf 33481396905)) (lf 199017))) (node (node (node (lf 19141127) (lf 26220194862) (lf 19141127) (lf 19141127)) (node (lf 14914706983) (lf 8458015774642216) (lf 14914706983) (lf 14914706983)) (node (lf 15192072781) (lf 25274947644) (lf 15192072781) (lf 15192072781)) (node (lf 64875251) (lf 8601228507404338) (lf 64875251) (lf 64875251))) (node (node (lf 22295061) (lf 16521179750484) (lf 22295061) (lf 22295061)) (node (lf 25683644055) (lf 8740317266225206) (lf 25683644055) (lf 25683644055)) (node (lf 31765017) (lf 11291507836948) (lf 31765017) (lf 31765017)) (lf 31777377)) (node (node (lf 21650814607) (lf 8742237385056280) (lf 21650814607) (lf 21650814607)) (node (lf 17071663) (lf 15346490689544) (lf 17071663) (lf 17071663)) (node (lf 30722629) (lf 12943194355762) (lf 30722629) (lf 30722629)) (lf 217399)) (node (node (lf 23800925861) (lf 6555859302240286) (lf 23800925861) (lf 23800925861)) (node (lf 60661447) (lf 10188750858248) (lf 60661447) (lf 60661447)) (node (lf 62772939) (lf 12116922753062) (lf 62772939) (lf 62772939)) (lf 199555)))) (node (node (node (node (lf 83589) (lf 21918923804) (lf 83589) (lf 83589)) (node (lf 5372024291182003210) (lf 8738527338591262) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701663880) (lf 8385581150655496) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6597218146260130862) (lf 15965762908202) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 11279883) (lf 26220216374) (lf 11279883) (lf 11279883)) (node (lf 15494707) (lf 17067426214958) (lf 15494707) (lf 15494707)) (node (lf 6128138514200037396) (lf 32785885240) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400503) (lf 8317006091683900) (lf 65400503) (lf 65400503))) (node (node (lf 41758343) (lf 6766277536267288) (lf 41758343) (lf 41758343)) (node (lf 31748649) (lf 8458842824288314) (lf 31748649) (lf 31748649)) (node (lf 114379) (lf 8385995078131732) (lf 114379) (lf 114379)) (lf 211225)) (node (node (lf 22051) (lf 25786604572) (lf 22051) (lf 22051)) (node (lf 25684438174) (lf 14523470733332) (lf 25684438174) (lf 25684438174)) (node (lf 61197991) (lf 16386415975528) (lf 61197991) (lf 61197991)) (lf 214345))) (node (node (node (lf 9710085) (lf 28505319452) (lf 9710085) (lf 9710085)) (node (lf 49635981) (lf 8458839066191902) (lf 49635981) (lf 49635981)) (node (lf 11757088458443790) (lf 6909074462504968) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 15195755057) (lf 15966568214576) (lf 15195755057) (lf 15195755057))) (node (node (lf 20733455) (lf 13769707917376) (lf 20733455) (lf 20733455)) (node (lf 30702131) (lf 16521157978158) (lf 30702131) (lf 30702131)) (node (lf 36375) (lf 13078212672526) (lf 36375) (lf 36375)) (lf 33484296408)) (node (node (lf 7610840062175368) (lf 17062862806040) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25416263323) (lf 7473268886903872) (lf 25416263323) (lf 25416263323)) (node (lf 113365) (lf 8389843368857620) (lf 113365) (lf 113365)) (lf 218399)) (node (node (lf 31052354215) (lf 24989692956) (lf 31052354215) (lf 31052354215)) (node (lf 13288409751712) (lf 15349987703844) (lf 13288409751712) (lf 13288409751712)) (node (lf 32407670441) (lf 8174890991509540) (lf 32407670441) (lf 32407670441)) (lf 210267))) (node (node (node (lf 10231303) (lf 26213924894) (lf 10231303) (lf 10231303)) (node (lf 6589009423) (lf 6768203829113896) (lf 6589009423) (lf 6589009423)) (node (lf 107089) (lf 14312746819598) (lf 107089) (lf 107089)) (node (lf 32409244337) (lf 12943168139314) (lf 32409244337) (lf 32409244337))) (node (node (lf 36528218120) (lf 17069324955720) (lf 36528218120) (lf 36528218120)) (node (lf 93751) (lf 8738942876680246) (lf 93751) (lf 93751)) (node (lf 126615) (lf 13075775778830) (lf 126615) (lf 126615)) (lf 33616410812)) (node (node (lf 12803069781130) (lf 8738938850148376) (lf 12803069781130) (lf 12803069781130)) (node (lf 50690747) (lf 28479367244) (lf 50690747) (lf 50690747)) (node (lf 120515) (lf 16377557605414) (lf 120515) (lf 120515)) (lf 210223)) (node (node (lf 14107824679) (lf 32241653788) (lf 14107824679) (lf 14107824679)) (node (lf 30791799493) (lf 15971287879740) (lf 30791799493) (lf 30791799493)) (node (lf 8741766846058664) (lf 6697971986495524) (lf 8741766846058664) (lf 8741766846058664)) (lf 209257))) (node (node (node (lf 19149321) (lf 26222821422) (lf 19149321) (lf 19149321)) (node (lf 5444222897855679502) (lf 8458840408369192) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 29663817) (lf 22048436260) (lf 29663817) (lf 29663817)) (node (lf 125557) (lf 15968178829368) (lf 125557) (lf 125557))) (node (node (lf 20440228996) (lf 33317503011) (lf 20440228996) (lf 20440228996)) (node (lf 16930540709014) (lf 7050093540704314) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385161) (lf 21513662484) (lf 65385161) (lf 65385161)) (lf 26404414603328)) (node (node (lf 25677872783) (lf 14177439071260) (lf 25677872783) (lf 25677872783)) (node (lf 16545335) (lf 14527762571272) (lf 16545335) (lf 16545335)) (node (lf 61196997) (lf 25274906680) (lf 61196997) (lf 61196997)) (lf 212283)) (node (node (lf 31319216807) (lf 8737290388000798) (lf 31319216807) (lf 31319216807)) (node (lf 10890807817) (lf 5851894024521736) (lf 10890807817) (lf 10890807817)) (node (lf 8812479994762410) (lf 6697285060158502) (lf 8812479994762410) (lf 8812479994762410)) (lf 211867)))) (node (node (node (node (lf 83591) (lf 42753052) (lf 83591) (lf 83591)) (node (lf 46487205) (lf 7472302250819614) (lf 46487205) (lf 46487205)) (node (lf 5948486421909898250) (lf 7330462296989704) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32275027174) (lf 7331291494119466) (lf 32275027174) (lf 32275027174))) (node (node (lf 53287563) (lf 16518894641206) (lf 53287563) (lf 53287563)) (node (lf 32664022707) (lf 14594320924718) (lf 32664022707) (lf 32664022707)) (node (lf 32939281045) (lf 15968188289084) (lf 32939281045) (lf 32939281045)) (node (lf 127609) (lf 8388199470112828) (lf 127609) (lf 127609))) (node (node (lf 7656974857) (lf 8455127409114136) (lf 7656974857) (lf 7656974857)) (node (lf 5624718865320136728) (lf 8742241948459066) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 128723) (lf 7330601346556948) (lf 128723) (lf 128723)) (lf 218393)) (node (node (lf 87715) (lf 28476202012) (lf 87715) (lf 87715)) (node (lf 8740696625) (lf 15349715073044) (lf 8740696625) (lf 8740696625)) (node (lf 64868007) (lf 6203878945082404) (lf 64868007) (lf 64868007)) (lf 216397))) (node (node (node (lf 39129733) (lf 33337176092) (lf 39129733) (lf 39129733)) (node (lf 62212749) (lf 8742238190362654) (lf 62212749) (lf 62212749)) (node (lf 32132931275) (lf 8386818101245960) (lf 32132931275) (lf 32132931275)) (node (lf 29678185) (lf 6909079831214128) (lf 29678185) (lf 29678185))) (node (node (lf 27686409350) (lf 14594341644352) (lf 27686409350) (lf 27686409350)) (node (lf 16020005) (lf 17074673999918) (lf 16020005) (lf 16020005)) (node (lf 114393) (lf 6625951021549582) (lf 114393) (lf 114393)) (lf 128747)) (node (node (lf 14864921995400) (lf 8456776676568088) (lf 14864921995400) (lf 14864921995400)) (node (lf 6697975103968410) (lf 8458843629594688) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 52837) (lf 12254120535076) (lf 52837) (lf 52837)) (lf 202021)) (node (node (lf 15828072088710) (lf 14182002491420) (lf 15828072088710) (lf 15828072088710)) (node (lf 25953394848) (lf 15352405205034) (lf 25953394848) (lf 25953394848)) (node (lf 33483510501) (lf 6626916047021092) (lf 33483510501) (lf 33483510501)) (lf 211297))) (node (node (node (lf 52236935) (lf 13216730873896) (lf 52236935) (lf 52236935)) (node (lf 14911036943) (lf 13216708067368) (lf 14911036943) (lf 14911036943)) (node (lf 21274189) (lf 13076601535508) (lf 21274189) (lf 21274189)) (node (lf 32407659185) (lf 16379155083314) (lf 32407659185) (lf 32407659185))) (node (node (lf 40708755) (lf 51167308) (lf 40708755) (lf 40708755)) (node (lf 5586648824694721558) (lf 14592978753590) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 23374409) (lf 6909075267811342) (lf 23374409) (lf 23374409)) (lf 56895)) (node (node (lf 19528695167514) (lf 20426299416) (lf 19528695167514) (lf 19528695167514)) (node (lf 8740697655) (lf 33317503052) (lf 8740697655) (lf 8740697655)) (node (lf 8530729332999330) (lf 12255731147824) (lf 8530729332999330) (lf 8530729332999330)) (lf 203057)) (node (node (lf 14105727525) (lf 17070110579740) (lf 14105727525) (lf 14105727525)) (node (lf 15694935983236) (lf 16795921606716) (lf 15694935983236) (lf 15694935983236)) (node (lf 29153899) (lf 8316453114640420) (lf 29153899) (lf 29153899)) (lf 209261))) (node (node (node (lf 22722974343) (lf 28505319470) (lf 22722974343) (lf 22722974343)) (node (lf 17064495) (lf 8742239532539944) (lf 17064495) (lf 17064495)) (node (lf 54893768) (lf 16377552362534) (lf 54893768) (lf 54893768)) (node (lf 65399525) (lf 15968447265848) (lf 65399525) (lf 65399525))) (node (node (lf 28493292676) (lf 17074693664880) (lf 28493292676) (lf 28493292676)) (node (lf 17068599) (lf 13219129229370) (lf 17068599) (lf 17068599)) (node (lf 47691) (lf 16239310198804) (lf 47691) (lf 47691)) (lf 203659)) (node (node (lf 7824008820896918) (lf 17063668104220) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8470158879) (lf 42014803) (lf 8470158879) (lf 8470158879)) (node (lf 62245541) (lf 31180509240) (lf 62245541) (lf 62245541)) (lf 211265)) (node (node (lf 31319216777) (lf 21231590430) (lf 31319216777) (lf 31319216777)) (node (lf 31327621831) (lf 6625950216243208) (lf 31327621831) (lf 31327621831)) (node (lf 25028950545484) (lf 16789862903846) (lf 25028950545484) (lf 25028950545484)) (lf 203137)))) (node (node (node (node (lf 99979) (lf 26221245468) (lf 99979) (lf 99979)) (node (lf 49632933) (lf 7472852006637598) (lf 49632933) (lf 49632933)) (node (lf 5984586550283113540) (lf 7330599735944200) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32139496654) (lf 12255703884848) (lf 32139496654) (lf 32139496654))) (node (node (lf 44906123) (lf 13768902611002) (lf 44906123) (lf 44906123)) (node (lf 16655124874386) (lf 14595394670638) (lf 16655124874386) (lf 16655124874386)) (node (lf 8600133718083732) (lf 16245750552656) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777679273082794040) (lf 8390123615475772) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 9857679021583368) (lf 11565298372632) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16524801587) (lf 13769690353728) (lf 16524801587) (lf 16524801587)) (node (lf 8811378329097370) (lf 13076581085204) (lf 8811378329097370) (lf 8811378329097370)) (lf 215325)) (node (node (lf 44386949) (lf 12806265531420) (lf 44386949) (lf 44386949)) (node (lf 17070649) (lf 29977296946) (lf 17070649) (lf 17070649)) (node (lf 16270021161) (lf 8174203796737060) (lf 16270021161) (lf 16270021161)) (lf 221519))) (node (node (node (lf 43326085) (lf 13216058474526) (lf 43326085) (lf 43326085)) (node (lf 16243075667084) (lf 22573767720) (lf 16243075667084) (lf 16243075667084)) (node (lf 32132931215) (lf 8177086256685064) (lf 32132931215) (lf 32132931215)) (node (lf 29678129) (lf 8386823469955120) (lf 29678129) (lf 29678129))) (node (node (lf 12852745) (lf 16518487007296) (lf 12852745) (lf 12852745)) (node (lf 30700069) (lf 12806275494966) (lf 30700069) (lf 30700069)) (node (lf 108231) (lf 8385307078052878) (lf 108231) (lf 108231)) (lf 65923821)) (node (node (lf 7616011) (lf 7471889128649752) (lf 7616011) (lf 7616011)) (node (lf 8809037429298330) (lf 8742242753765440) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 120549) (lf 14315704852516) (lf 120549) (lf 120549)) (lf 197927)) (node (node (lf 6587436581) (lf 17068231524380) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 15972895346736) (lf 101059) (lf 101059)) (node (lf 31332864681) (lf 8597240898675748) (lf 31332864681) (lf 31332864681)) (lf 220075))) (node (node (node (lf 43855495) (lf 26216546344) (lf 43855495) (lf 43855495)) (node (lf 8468059663) (lf 8457466018824232) (lf 8468059663) (lf 8468059663)) (node (lf 25469519) (lf 16787453306900) (lf 25469519) (lf 25469519)) (node (lf 16593398636720) (lf 8175717504284722) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 7400970914441363) (lf 16520374444110) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984085014) (lf 14180665039926) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31769177) (lf 8386818906552334) (lf 31769177) (lf 31769177)) (lf 62017)) (node (node (lf 19657937923086) (lf 8458838260885528) (lf 19657937923086) (lf 19657937923086)) (node (lf 8740695599) (lf 16521157984340) (lf 8740695599) (lf 8740695599)) (node (lf 27576869) (lf 16241460828208) (lf 27576869) (lf 27576869)) (lf 220469)) (node (node (lf 7663276553) (lf 32241664028) (lf 7663276553) (lf 7663276553)) (node (lf 5876288089845695494) (lf 12938087790600) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 65919723) (lf 8177090014781476) (lf 65919723) (lf 65919723)) (lf 203659))) (node (node (node (lf 27022144137) (lf 33337176110) (lf 27022144137) (lf 27022144137)) (node (lf 29655601) (lf 24452820014) (lf 29655601) (lf 29655601)) (node (lf 43603) (lf 23927484466) (lf 43603) (lf 43603)) (node (lf 17075377129684) (lf 16799258171448) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 14430743) (lf 13214557419544) (lf 14430743) (lf 14430743)) (node (lf 8739122729) (lf 7472855764734010) (lf 8739122729) (lf 8739122729)) (node (lf 38427) (lf 6625951826855956) (lf 38427) (lf 38427)) (lf 222127)) (node (node (lf 25946308249) (lf 13216704909340) (lf 25946308249) (lf 25946308249)) (node (lf 25954186935) (lf 28374538320) (lf 25954186935) (lf 25954186935)) (node (lf 118375) (lf 14318926078012) (lf 118375) (lf 118375)) (lf 219457)) (node (node (lf 15965644998792) (lf 7471615056047134) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325522569) (lf 11425701448712) (lf 31325522569) (lf 31325522569)) (node (lf 63298277) (lf 8175715893671974) (lf 63298277) (lf 63298277)) (lf 13216056901656))))) (node (node (node (node (node (lf 69253) (lf 26212352024) (lf 69253) (lf 69253)) (node (lf 14376787499) (lf 7471889933956126) (lf 14376787499) (lf 14376787499)) (node (lf 7614145052117128) (lf 6626362533106696) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29679151) (lf 12254898578474) (lf 29679151) (lf 29679151))) (node (node (lf 13766483841670) (lf 26220206134) (lf 13766483841670) (lf 13766483841670)) (node (lf 32397157033) (lf 14593515615278) (lf 32397157033) (lf 32397157033)) (node (lf 109141) (lf 27954028600) (lf 109141) (lf 109141)) (node (lf 60983) (lf 8386962519522364) (lf 60983) (lf 60983))) (node (node (lf 48050839) (lf 17062862796824) (lf 48050839) (lf 48050839)) (node (lf 17068569) (lf 16517668313146) (lf 17068569) (lf 17068569)) (node (lf 113355) (lf 12114506833940) (lf 113355) (lf 113355)) (lf 215313)) (node (node (lf 50414232) (lf 17065010286620) (lf 50414232) (lf 50414232)) (node (lf 13219823971486) (lf 21513676308) (lf 13219823971486) (lf 13219823971486)) (node (lf 62771943) (lf 15968461967422) (lf 62771943) (lf 62771943)) (lf 209221))) (node (node (node (lf 5509637) (lf 51157020) (lf 5509637) (lf 5509637)) (node (lf 49636005) (lf 16513910216734) (lf 49636005) (lf 49636005)) (node (lf 106063) (lf 15961199505416) (lf 106063) (lf 106063)) (node (lf 15195757105) (lf 12942899703856) (lf 15195757105) (lf 15195757105))) (node (node (lf 12328455) (lf 26221264954) (lf 12328455) (lf 12328455)) (node (lf 30700083) (lf 33317492782) (lf 30700083) (lf 30700083)) (node (lf 42567) (lf 11428945218574) (lf 42567) (lf 42567)) (node (lf 33484826840) (lf 8389851421921360) (lf 33484826840) (lf 33484826840))) (node (node (lf 29165431433) (lf 14588952206360) (lf 29165431433) (lf 29165431433)) (node (lf 5660817893911712794) (lf 25795008576) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 24422989) (lf 8597925945964564) (lf 24422989) (lf 24422989)) (lf 213279)) (node (node (lf 5298136284355380230) (lf 17066889341980) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954187937) (lf 15348108648484) (lf 25954187937) (lf 25954187937)) (node (lf 6489413298764681256) (lf 6274934884556836) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 218453))) (node (node (node (lf 6907426824589445) (lf 14590448019486) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6589011471) (lf 12529518537768) (lf 6589011471) (lf 6589011471)) (node (lf 7825252091006094) (lf 11701406684174) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29663793) (lf 8319478382252080) (lf 29663793) (lf 29663793))) (node (node (lf 36528200712) (lf 14183106911304) (lf 36528200712) (lf 36528200712)) (node (lf 30689813) (lf 7472305472045110) (lf 30689813) (lf 30689813)) (node (lf 114327) (lf 8386131711779854) (lf 114327) (lf 114327)) (lf 33618516188)) (node (node (lf 49102491) (lf 7472301445513240) (lf 49102491) (lf 49102491)) (node (lf 16021021) (lf 16519547371592) (lf 16021021) (lf 16021021)) (node (lf 118467) (lf 22322114598) (lf 118467) (lf 118467)) (lf 199979)) (node (node (lf 6587436553) (lf 17069305270300) (lf 6587436553) (lf 6587436553)) (node (lf 11428727301) (lf 31197024312) (lf 11428727301) (lf 11428727301)) (node (lf 8742248285587656) (lf 16239836557348) (lf 8742248285587656) (lf 8742248285587656)) (lf 201065))) (node (node (node (lf 6558213) (lf 25007256622) (lf 6558213) (lf 6558213)) (node (lf 14910508559) (lf 22573783080) (lf 14910508559) (lf 14910508559)) (node (lf 25469517) (lf 25543383102) (lf 25469517) (lf 25469517)) (node (lf 64349875) (lf 13081949796408) (lf 64349875) (lf 64349875))) (node (node (lf 22297109) (lf 17070935568468) (lf 22297109) (lf 22297109)) (node (lf 33201942183) (lf 16517131452470) (lf 33201942183) (lf 33201942183)) (node (lf 56994505) (lf 11428946791444) (lf 56994505) (lf 56994505)) (lf 31777345)) (node (node (lf 25677872795) (lf 11566088993820) (lf 25677872795) (lf 25677872795)) (node (lf 17071647) (lf 29966233608) (lf 17071647) (lf 17071647)) (node (lf 26511909) (lf 13080633310258) (lf 26511909) (lf 26511909)) (lf 219447)) (node (node (lf 22726658697) (lf 6766965536346142) (lf 22726658697) (lf 22726658697)) (node (lf 60657287) (lf 7328538151626760) (lf 60657287) (lf 60657287)) (node (lf 62772907) (lf 6626778876502054) (lf 62772907) (lf 62772907)) (lf 201607)))) (node (node (node (node (lf 99973) (lf 26213891100) (lf 99973) (lf 99973)) (node (lf 49108619) (lf 7050089782607902) (lf 49108619) (lf 49108619)) (node (lf 8177645701662856) (lf 12112896221192) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32409245391) (lf 16790399774762) (lf 32409245391) (lf 32409245391))) (node (node (lf 37558923) (lf 16517131430947) (lf 37558923) (lf 37558923)) (node (lf 15492627) (lf 13769684058158) (lf 15492627) (lf 15492627)) (node (lf 6128983214411523092) (lf 13081970244668) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 8387374836385852) (lf 64874167) (lf 64874167))) (node (node (lf 48053911) (lf 7047752515075096) (lf 48053911) (lf 48053911)) (node (lf 31748633) (lf 8740317803096122) (lf 31748633) (lf 31748633)) (node (lf 128735) (lf 12251945788436) (lf 128735) (lf 128735)) (lf 213273)) (node (node (lf 26147) (lf 26862443548) (lf 26147) (lf 26147)) (node (lf 98881) (lf 28358766612) (lf 98881) (lf 98881)) (node (lf 64872167) (lf 16798732839016) (lf 64872167) (lf 64872167)) (lf 209227))) (node (node (node (lf 18098693) (lf 42778652) (lf 18098693) (lf 18098693)) (node (lf 62218893) (lf 8740314044999710) (lf 62218893) (lf 62218893)) (node (lf 11759150178276366) (lf 7331286930716680) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 29679185) (lf 16378886647856) (lf 29679185) (lf 29679185))) (node (node (lf 10615537167) (lf 13770118172736) (lf 10615537167) (lf 10615537167)) (node (lf 13388309) (lf 17070915889198) (lf 13388309) (lf 13388309)) (node (lf 60951) (lf 14315163262990) (lf 60951) (lf 60951)) (lf 128635)) (node (node (lf 14864921996436) (lf 6767926803721240) (lf 14864921996436) (lf 14864921996436)) (node (lf 25684698795) (lf 14182007217216) (lf 25684698795) (lf 25684698795)) (node (lf 114383) (lf 8390118246766612) (lf 114383) (lf 114383)) (lf 220447)) (node (node (lf 31052353159) (lf 17067426214940) (lf 31052353159) (lf 31052353159)) (node (lf 25953925296) (lf 15972892200996) (lf 25953925296) (lf 25953925296)) (node (lf 33481412297) (lf 8385997225615396) (lf 33481412297) (lf 33481412297)) (lf 212315))) (node (node (node (lf 18632199) (lf 16518888349726) (lf 18632199) (lf 18632199)) (node (lf 14911036967) (lf 12804396446760) (lf 14911036967) (lf 14911036967)) (node (lf 10892384841) (lf 16374331137038) (lf 10892384841) (lf 10892384841)) (node (lf 32409232049) (lf 13080607617074) (lf 32409232049) (lf 32409232049))) (node (node (lf 75283) (lf 27700010060) (lf 75283) (lf 75283)) (node (lf 7664854567) (lf 7472855227863094) (lf 7664854567) (lf 7664854567)) (node (lf 8670640303869078) (lf 15962004811790) (lf 8670640303869078) (lf 8670640303869078)) (lf 17212680288444)) (node (node (lf 19524392072212) (lf 7472851201331224) (lf 19524392072212) (lf 19524392072212)) (node (lf 96955) (lf 16521157978188) (lf 96955) (lf 96955)) (node (lf 120483) (lf 22858985514) (lf 120483) (lf 120483)) (lf 216367)) (node (node (lf 14103629321) (lf 33317492764) (lf 14103629321) (lf 14103629321)) (node (lf 28641168005) (lf 16246165788732) (lf 28641168005) (lf 28641168005)) (node (lf 8742248285573288) (lf 6909078220601380) (lf 8742248285573288) (lf 8742248285573288)) (lf 199021))) (node (node (node (lf 19157513) (lf 26894700590) (lf 19157513) (lf 19157513)) (node (lf 90673) (lf 8740315387177000) (lf 90673) (lf 90673)) (node (lf 29672017) (lf 12941310064676) (lf 29672017) (lf 29672017)) (node (lf 31779413) (lf 16243057784888) (lf 31779413) (lf 31779413))) (node (node (lf 14588969297028) (lf 33328787552) (lf 14588969297028) (lf 14588969297028)) (node (lf 16929599868054) (lf 13219123986490) (lf 16929599868054) (lf 16929599868054)) (node (lf 56988313) (lf 12940775290900) (lf 56988313) (lf 56988313)) (lf 199555)) (node (node (lf 25677346447) (lf 14589757504540) (lf 25677346447) (lf 25677346447)) (node (lf 8471207455) (lf 15352396292104) (lf 8471207455) (lf 8471207455)) (node (lf 61196965) (lf 25543343160) (lf 61196965) (lf 61196965)) (lf 215355)) (node (node (lf 31317118601) (lf 12803044301854) (lf 31317118601) (lf 31317118601)) (node (lf 14112033289) (lf 6203737748031496) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 12941557526566) (lf 121453) (lf 121453)) (lf 213375)))) (node (node (node (node (lf 99975) (lf 51141660) (lf 99975) (lf 99975)) (node (lf 49636011) (lf 13215371132958) (lf 49636011) (lf 49636011)) (node (lf 61710027) (lf 8174887233413128) (lf 61710027) (lf 61710027)) (node (lf 16524813913294) (lf 8175716430542890) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40705675) (lf 17068650459190) (lf 40705675) (lf 40705675)) (node (lf 12806297306258) (lf 25795002414) (lf 12806297306258) (lf 12806297306258)) (node (lf 8600134121530564) (lf 16243066198076) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31779433) (lf 8319479992864828) (lf 31779433) (lf 31779433))) (node (node (lf 9855475836790792) (lf 6415121007530008) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 95803) (lf 13769685110848) (lf 95803) (lf 95803)) (node (lf 108187) (lf 8175026282980372) (lf 108187) (lf 108187)) (lf 220441)) (node (node (lf 91811) (lf 25189404) (lf 91811) (lf 91811)) (node (lf 17071673) (lf 16246155302932) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 11429459545124) (lf 60657319) (lf 60657319)) (lf 210255))) (node (node (node (lf 43324037) (lf 26213899294) (lf 43324037) (lf 43324037)) (node (lf 12942928595084) (lf 12529507523624) (lf 12942928595084) (lf 12942928595084)) (node (lf 28105873039) (lf 7331424369671176) (lf 28105873039) (lf 28105873039)) (node (lf 15195230801) (lf 7331292299425840) (lf 15195230801) (lf 15195230801))) (node (node (lf 27690344074) (lf 14594751899712) (lf 27690344074) (lf 27690344074)) (node (lf 16019989) (lf 6768205708162102) (lf 16019989) (lf 16019989)) (node (lf 111303) (lf 11426506755086) (lf 111303) (lf 111303)) (lf 128699)) (node (node (lf 79387) (lf 8738251655375896) (lf 79387) (lf 79387)) (node (lf 8809175004832938) (lf 8740318608402496) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 54887) (lf 22053679140) (lf 54887) (lf 54887)) (lf 204069)) (node (node (lf 8104935117636742) (lf 14594320924700) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 35395) (lf 28366106672) (lf 35395) (lf 35395)) (node (lf 32407669449) (lf 6697284791723044) (lf 32407669449) (lf 32407669449)) (lf 213345))) (node (node (node (lf 39657095) (lf 13426111840296) (lf 39657095) (lf 39657095)) (node (lf 8468059687) (lf 7261197358891048) (lf 8468059687) (lf 8468059687)) (node (lf 13040393801) (lf 14313552125972) (lf 13040393801) (lf 13040393801)) (node (lf 16593399697616) (lf 16791473516594) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 47000211) (lf 33337176140) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091174) (lf 24452831286) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 31765077) (lf 7331287736023054) (lf 31765077) (lf 31765077)) (lf 26267245665342)) (node (node (lf 9998691925767188) (lf 16513104910360) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740697647) (lf 17074673999948) (lf 8740697647) (lf 8740697647)) (node (lf 117349) (lf 23664291888) (lf 117349) (lf 117349)) (lf 211253)) (node (node (lf 7661177353) (lf 28479367196) (lf 7661177353) (lf 7661177353)) (node (lf 8036632260609156) (lf 16385220598864) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28628523) (lf 8386821859342372) (lf 28628523) (lf 28628523)) (lf 205711))) (node (node (node (lf 27017941639) (lf 42778670) (lf 27017941639) (lf 27017941639)) (node (lf 29647407) (lf 13218583964718) (lf 29647407) (lf 29647407)) (node (lf 63021774) (lf 12942115371050) (lf 63021774) (lf 63021774)) (node (lf 65399509) (lf 16380765699128) (lf 65399509) (lf 65399509))) (node (node (lf 28494080644) (lf 10878086297624) (lf 28494080644) (lf 28494080644)) (node (lf 14970409) (lf 8457468434743354) (lf 14970409) (lf 14970409)) (node (lf 63069) (lf 16789066016788) (lf 63069) (lf 63069)) (lf 206083)) (node (node (lf 7824008820896910) (lf 22560657436) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 16543279) (lf 55394444) (lf 16543279) (lf 16543279)) (node (lf 64342725) (lf 31717382200) (lf 64342725) (lf 64342725)) (lf 213313)) (node (node (lf 12117354301576) (lf 16513910201374) (lf 12117354301576) (lf 12117354301576)) (node (lf 31325523593) (lf 7329637663262728) (lf 31325523593) (lf 31325523593)) (node (lf 25028950542412) (lf 6697972254930982) (lf 25028950542412) (lf 25028950542412)) (lf 26212317208)))) (node (node (node (node (lf 83603) (lf 25812566044) (lf 83603) (lf 83603)) (node (lf 44911245) (lf 13765126950942) (lf 44911245) (lf 44911245)) (node (lf 11687544482993220) (lf 8597237140579336) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 123505) (lf 6626917657633840) (lf 123505) (lf 123505))) (node (node (lf 53302923) (lf 26221254714) (lf 53302923) (lf 53302923)) (node (lf 8527424342803602) (lf 26868748334) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45651) (lf 16383189507152) (lf 45651) (lf 45651)) (node (lf 33485089513) (lf 8601229849581628) (lf 33485089513) (lf 33485089513))) (node (node (lf 9857679021582344) (lf 8455814603886616) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5658706694147429402) (lf 8458018995867712) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113245) (lf 14313536385044) (lf 113245) (lf 113245)) (lf 217373)) (node (node (lf 60117669) (lf 13218583964700) (lf 60117669) (lf 60117669)) (node (lf 17070641) (lf 55394360) (lf 17070641) (lf 17070641)) (node (lf 6489413298765219880) (lf 6274522567693348) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 211285))) (node (node (node (lf 51714693) (lf 13426109218846) (lf 51714693) (lf 51714693)) (node (lf 16243074091148) (lf 16515252378664) (lf 16243074091148) (lf 16243074091148)) (node (lf 27836386959) (lf 8317823746088968) (lf 27836386959) (lf 27836386959)) (node (lf 15195218481) (lf 8177091625394224) (lf 15195218481) (lf 15195218481))) (node (node (lf 21241353) (lf 16518897262656) (lf 21241353) (lf 21241353)) (node (lf 30700053) (lf 8457055581008950) (lf 30700053) (lf 30700053)) (node (lf 126675) (lf 6626363338413070) (lf 126675) (lf 126675)) (lf 65923773)) (node (node (lf 15481371) (lf 12802248963096) (lf 15481371) (lf 15481371)) (node (lf 8809174868251802) (lf 14595394672712) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124645) (lf 15964972306468) (lf 124645) (lf 124645)) (lf 200999)) (node (node (lf 7661178405) (lf 14183076237340) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 16383601597488) (lf 102083) (lf 102083)) (node (lf 33483510473) (lf 12941289091108) (lf 33483510473) (lf 33483510473)) (lf 221537))) (node (node (node (lf 52252295) (lf 16515265781800) (lf 52252295) (lf 52252295)) (node (lf 14914706987) (lf 8738940997632040) (lf 14914706987) (lf 14914706987)) (node (lf 13040392777) (lf 23664334896) (lf 13040392777) (lf 13040392777)) (node (lf 16593130201264) (lf 8386823738390578) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 76309) (lf 17070130262094) (lf 76309) (lf 76309)) (node (lf 25683650215) (lf 8458429970553910) (lf 25683650215) (lf 25683650215)) (node (lf 25473561) (lf 8386956345506830) (lf 25473561) (lf 25473561)) (lf 57953)) (node (node (lf 19662099985430) (lf 8740313239693336) (lf 19662099985430) (lf 19662099985430)) (node (lf 8740695583) (lf 17070915895380) (lf 8740695583) (lf 8740695583)) (node (lf 30726757) (lf 16378899782704) (lf 30726757) (lf 30726757)) (lf 210231)) (node (node (lf 14107828777) (lf 33317503004) (lf 14107828777) (lf 14107828777)) (node (lf 54366919) (lf 14312477335560) (lf 54366919) (lf 54366919)) (node (lf 62248651) (lf 8599302482993188) (lf 62248651) (lf 62248651)) (lf 213369))) (node (node (node (lf 11565309168772) (lf 13425310200886) (lf 11565309168772) (lf 11565309168772)) (node (lf 10703754299202600) (lf 16517131430958) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 109267) (lf 15966846111794) (lf 109267) (lf 109267)) (node (lf 126583) (lf 6909218880781372) (lf 126583) (lf 126583))) (node (node (lf 14433815) (lf 13764315330584) (lf 14433815) (lf 14433815)) (node (lf 8739122713) (lf 13768885047354) (lf 8739122713) (lf 8739122713)) (node (lf 63003) (lf 6696320571557908) (lf 63003) (lf 63003)) (lf 198921)) (node (node (lf 25812090008) (lf 13766462820380) (lf 25812090008) (lf 25812090008)) (node (lf 25954186911) (lf 32804509812) (lf 25954186911) (lf 25954186911)) (node (lf 29151847) (lf 15968193531964) (lf 29151847) (lf 29151847)) (lf 220481)) (node (node (lf 15966585310344) (lf 12528176360478) (lf 15966585310344) (lf 15966585310344)) (node (lf 31329723081) (lf 6626087655197704) (lf 31329723081) (lf 31329723081)) (node (lf 123629) (lf 8316453383075878) (lf 123629) (lf 123629)) (lf 13426107645976))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24d5edb23f892d7b5c27e1a282a57b4c2a67b3d8763875ecb09c81f661282bd044dd9608d410f043800e0445ec723398157b0c1ce7935ebf0719e4f23e9e4d7aec51a396826a3de8ee17adc9e20975eb317c85b17abcfda3da5eab298870208782e97a9c9e27865e8326c88fa7a04efb3de8ef97a8cd1a7a7c9da2df8d553f5cfda3f55e9b2df8cbd7a5cfc238e82a17a4c23a15b82317a3c7060879d853d0c7be2064f173d08fd23c55e3b2789e397a2c1ce0a94f473f08f457a1cfd23f75e83247823679ecf423f48e1d79dcf423f48e4d793c91e3d18fc238e82a578ec2fa081825d786c20e0975e0f3388cea2aa5dcb3de8e59620dda60a958773f48e3561bc27275b984b0a9983b3928fda38c582b2748d4d605c9be29957ef0a282e90cdc0620cd57cf2cb8b2a2674a9f2f38c2914eca962a781b614e4fcb2a78a86029836938acf7a38a4e8b1049dca60e4e6b2b48b9137dcad62e4466339a8fba3e98be1104c41279e465737d8e65104d84a19897ee1048656605448b2c69e19104de4e7a0986e79d982a122862e79d982a19897ee61283a20c4857615e97ce6209e3a61d83363988fca3a28412783587719898765fb5e831949e4d78fc32e78f5e7f276899d794c9e209858772b38d5a61d46571959e5179ed84a19897ee15d857a5f38bba6205e77793845a5ef4bbb0cb8bb9788c32e788842579ccbb611f5e6f2ec84c2046841579acb1a0f68e79799c1ae14bc32e14b5e632c38c29797c11a12c8415796c32e14e5e572768b8a3545e5315a985d793d85e19897ee15a9849792c00e0584f0b3d98f09791c6663985e333109e31790c32e2a18a960dc802614f5e3f00880320dc8a8a14f5e3b19897ee012806201698765f3892a06b81e978ccbaa2f85e2f273899d789c08624a81e9772c6625fb85466124d5b0219dc9352cd4a25c8d59787ceaa3e4cfba3e442970a582920115e1b02c83713a4ce9237a9871785c4a613f5dff0a48671378cde200242e30b8816138bcc5a2cf4dfb2f48a39368cdfa38b4d933648a123685def02f899d61fcb0e2e556db2c38b911ecc77a1ec4fab2f884fe37d8fa139ec0b20da4df73f38ea5377c02607a4bbb06b9df1198de1a60e86627854ba32a58c291cacdf63ea466319881ae3774663198872a18b832278b46673f28e79198c3220c6831e605983a2e8984a0cf843a617856e15c97ce62081ae77c8cce1078422197866619896d92e8c31a6059e322ee98811cac72a0c88ba22ba834211980826178ddf78997cd2e8c72a0c89dee1ca9e326208bba605987e2af9dfe60a832229f8ade61e8c725ef8462617855a162983a5f39d927588f9e2e88dde3a29e1d2bdc3220228af60d04bbb10e8bb978cc3222bc9def77b83413a0cf9e2f94deb37a8e811cac72a60e9e1b612854278556df1df80b62218b221f44bbb5b7985d104cbae104472b6129e3a78697ce0c8872a7588cce62085721a7985d1cac72a11a97bd1cdcbba2ef8a391cade326059dfe2e89e1e3a28dde3a89e3a0dd982a61f8736617865261b872a78f473761f837677f982a1cd9e3f31e84fd2e8d8162e8982978ede1a5f381ae0c89df2620984a15c9e152e8cba212285be61b5e3378697ce06b832210e985e78c9e2f77c9e2d78cc43a617833e1978666198841e1089e323339e2d78dc4fe39e8fca3a85e3361796da78bd8825b7c57261256db0c89d6206b80825b696de78b878228e892607a5e2f2aa80460d78aaa0118d2208885e178ac7ce0115e2715b9849788c0321078539786de1a6125e1f10497be2eb846a61f5e1b15b9e1761784625ef5e1339f8e8f3f38e8d783cd8661f5e0b1de808a2bd87a9781c77a0228af61ec5e033f28e8977fc4525ef5dfb277881977dca5a24d5df3333853977bc07a5ef5deb3e99de73ee8e69778c1ae333865614e58730c6809a12c835160cce06609cfda39241732b98d8d05bc16e0088171606ccce33e58130258b020d4580b602981260984be60c5813124848a61c580b602981a1299811777c13e28e5ddb25a896604b813628e580304c8bc21094ba3600982a12198152e7cba229d8b9d775c3920de97f16c9c3160c4831a6c94c2f2f38c2d774c67a773cd7635c8aa9763dd8e0bd881f0a28045204c81e25b8811772c77a24a8aee1ec5dc72f28bc628e5dc320b8a3a2f1889576fc9de0985dbb277826576dcf6e2d3cfd23d04b4b2d38a6a2d25db3294891a0a89daf3d18fc238e5dab29282a22999da738d8fd23db5da3209883d767cd6e3675d9b5fd981e0e6982d30dcbce1094c3330d8a8630c5d973928fda386466f278826509ac27e1a38645095c26a25d825519ac66e28d8669764cbae2f85d8f08482860bd4b8f2b58b8d75bc27275b5d8b2fd8c022aa5d870a382e9760c5ea1aa9d7f14685b175ec99225c9d7703e881575cc51a1a1859175bc6be75a526f49b860e17c959949bd29a17a926d75ac1fe0af5d67048812a28e5d6306b8535757c3120cd5d5b01d8145) (ReplayFast.packedGroup 6 0x834c9de7a7a0cf2668265832cf363dd60c7081826524bc92e24760c324b9fbd82fcf6e29960bb256885982dc6d60a09d6982cc9fa0ae60af1ef88ed82ac0a60fc60a735b8d99828c0c2062609f1b99fe5826c07e1ea6097238a051824cb82352608f2e28b761ea608b0288101821c02607660833cd8e5581fc1ca7a0607b7f78a3981dddb22056073052818d81bca5661d8f120a889fa20f606b79e822d819caaa818c82e3078889817cf2a3e3605b0a382f5815c03207660531ef888d813df7e812dfde365604707e85f208e4fbb01c87a5088c2223ee604307d82720ae603f3da98260ae48573f8885520ec78a7ef883a80ecf223d24f17293878a3c59fbd80dc21201160070b9828e1c25f972bb87a97c5c8262165ec308481b97afcb260dc58132f78d9118ec63a3b94def29581c67c9878a6044a7337b8a71797cada1ea5e332098855775c3d21775dc3292981576cc9923555d8f02187a975cccee352581379e9fbd3f6c9da2e288162648d513f4c7be2024fcf01a807224c40ab02a899d3f0cae22b98d4626488093eec2160114fb72d49f153ecca527b04faf2949ebd3e8ca627634f9b23e9db13e1cd0e7e54f832979dc13dec5ea75c4f67162a0050cdcace0cd4f632ac9e313d7c3167974f030e39dd5105c39e604434f0c5834d0d4c3160d4431b0c68415106c31a10647931db87911e5c76e1e5491f23e891d245c8fa245492323e89213aecf023ae4a033de8a01390cf7a3904de73ee8de53c7cfce3c74de33f38de1399cfce3994f2b3f38fa13c8cfb63ca4e133ed8e113accfc23ac4df33f48df13c4cfd23c84ee73f68f113b5cfda3b54e9b3f68e9920acee620a47bb3b987b93d6cee63ec4f573b98f993c3cee63c34e033d98e013b4cfae3b44a733e18a713c7cf8229c4a033d88a013c4cf5a2804df33d78a01258cf56258482b3c788291eecf121ee400b37c8009379cde600260332c083570c5835580bc2060ba479b29687997f5c9e27f557ef29897ed122c3261225e6f0c69e6d39ec32639e58030ca9801606caf26065df30cb9df130dc32a30d43430c883411e8c77a1e847af1de87ad335c90633541bb24281b90dbc3260db43730c983710dac3260da43670c983650d8c3260d8493b23f893924cc8fe24c47a71de87a51eac77a1ea488f297888d1f4c77e1f444270ca8425224ca5e224488b2978889225ca5e225453f0cb853d14dc32e14d45330cb8531758c32e758602b083866d0bcca620bc42e729882e50baca620ba42ef29882ed7d8c7067d85e6b0c99e69809cd4e3529f7e3449f150bdca620bd60231f0899d807c9fa216601b26f823a7be98157b9c1f67b960172768b7e351601301980fd803ca8a2e4479b23f8cf61e6600b29787be267600715f858e6df60037ce8e4d7ffc7ee2675ffb1c1821e1765ff71a986717fcccda3525fef2b78b953c5cf161f95f477d18d397faded208b5fe707d82bd7f8ca520719ed57f7cd6a3598aa93c6cfc23c6491b23e81c67b59dae2464e37038862238d4efb2aa9e0e3448d45396ce5a3be87457f6ded67ed8745391cf023914e3729481c608b9ece7b545fb3f48e367d744e317e84e17a1ce3a7bd822d3b6de863b65ebb09f9eba7e75fd73468d557f4cd621b69f217f3df0a3db8fd238d868e0aa5fcb3f48e360a85fc7139834a6a25fc306483ba0635fbf23e89197eec1c22949ec97edd8763bb5f877e1885e08f8e057ecca560a85df72749df5793ca527935faf2788d4d7eacd562c5899d37bc00a3d98ded7e9cad22aa5fa307d823524dc8fe29689357e7c6f275a5f9b61d8e093d3ca560ac4f2f3de8f4d385cf023854e0f08b9ef6383423f3f68f2d08bc23e252822d7e5c6ee7da5f9327f89ee0a95df723f9df57e3c8ba29288267e18e063848fda3ed8f2e3dd885a2508a657e2c8fa26b81ce3378a522475f8722a8191138c4e21ae87457e0c9762668d4d7dfcd162d48d4524bddb6299479b1e6892d7dec30e7a35f770709e817dccd927db8d4d77dccee77d5f2726c9f25766dbd20f19d997dbcbfa2fc9ef17dac34a16e4e9f3ed8e9d7d9c1c60a95e977b38235388de963885f63298821e0a382f57d7c27e1a381c20a95f5b3398aa9175c1ce2948cde79345d3174899a1755f5707d9e817d4c20e275825d7d3ca1228586717a3ca627a35f4b21e816d7d1cb4e3ef5f430a085b27cfc6463b0cec27cecfd23b65f3723e878a2454ebf3f68ebd7ccc51a727493727589357cbc55269b4eff3c08efd3f8cfe23cdcfb63cd5f2b26488157c9c1c608d5d7f34185f675f5f2314682697c7c57e08c5f1b3468d4d7c5cb6a7c38aa97bbc69a7bb4e4b3928fda38c82a17c4c0da08c5f0f2fc8d6a3635d872989d857c2c9b62358a65761c6fe7614e5f3c08e5d7c1dada6c2857a69c5f0328d8d957bfc5b23b1cfc23b15efb3dc9ef73f08e217bccd163448aa97bbcd6e3655eeb1568fda3af85b17abdeae3925ee726f8282044c1120af5ee31309c797b7c8fe)) (q (ReplayFast.packedGroup 6 0xda63bf02983618eec0a68edcb1a0da63b32c383698ebca1e2819ee95d1cdb64c1463b8e8974518dc63618e63ab26d96358e9ca624fcc6ce1b086b64fc63a329883098e7c36a00b8aa98e6c35e177639737193058e4c6f21b694098e3ca6254186e64f8638b29887118e1c0968dc63832c983690d5c0960d5637f2978a6205b637b2978c318ddc09a133a3714f1d4721b993c58dccb060d4636f2f38b2630e636b04c8c358d9c27229282a18d8cf6a85bc9a685b635f37193d58d6d4b652b88a252a63573d58e858d4cb2639e634f2978a6204c80b205d45af16b978e5dc83aa5d4577b2788d555d3c56e15d9bb116bc5ae5de83b25d345af0e883be5d745ab16b895e16a410b27689e2042634b0149d5d8d1c0be02c888d8d0ddea2f9633f1fd9e0929aca6a29b8be58cee33a68785826d9633b155855267d633717ca1e18ccccce14d632f019a2918cac1b217085358c9c8f622263232748a5a33b9ed98c7cc221f288898c6cc06225614f22aa14d8c5c91e76b9fb104bc1aa04b80458c4c9422568a667ab82bd8c3c42604984816c8c0722b687fa1ea5b1b6c89abe31c9b198c2c34a1bb9be15fce30a6e29b3a0e597f18c2e30a0df83ae601630b61383826f96307446900e4189f7647162c729687b15fdcae62bb8d911f9c8be1f957df5f783aa0e483c25f657df5f783b60e197f55f7e2c65f75e4b792814563fc01605158b363f9d6262c63034c294e253694d223381ce24b62ff01a81098beca5a33e62f7051847d8bcc3860e49b5539acc9239a62ef0b2812e05862eb09280fd8b9d1d646488b246d492f269892d8b8cd3664162df3858f7d8b6c2fa0ba61bf269a1bd8b5c68e3ec62cb337a2c98b4e1a22e441732968cf605c9ed98b3c61e27281c27e88e1e61d829d8b2df8a0738f523ae85958b1c39e6ca62c34d7851a4d362bf6b7854669d62bb07ea23726fa2358adc03207a62b38aca2b66de857e67c62b715e857668c62b372b9a1e1639b65640c57a64045d726b85d57d1ccde7d160f301d81e90accb2683c429f0a789f20ac62af2c48d258aae2aa36d914d8aacdb6446a1e241862a723388de4ab62a32968bfa33d8d8d8a7c85e8a6c9ea29961db2e1a1d98a5c07e8a4c11e051628f04981458a2ccbe21e8cb18a1c082022893116dc3160c785b57f2ce4e2959fc98a0c9ca08d62737b6a2727b7627f7628d9989ec28e0c062777b79eda06ba27302181d989bca12285867589ac9ce20662671269a99207c6ee207485701d807e24c481f30587b6209885636b42ef89282f20bb821a20762630478169897cf5639d47e71e287b629087e5896c6fe0a38671895c9762658815894ca9633e624f15585b1887e24e887855e1559a71893d9d66b2858269a60038008645892c28608482e9891c55a16c614785187917b0c2867b062432928e4988fc49e36b52cb36f92c9604c9a629488ce2999daa3db89fa3c48b4e2119812247623b36d961588dc1c22929e977a59f5d88cc87a23b622f019814584cc826217603736c92c17bacbfe3664f277ba8e193c6c21a80d47e7768a1323c98f1a34b87e57d1c9ae7d1891d7ddca5207e9f7588ac2727f962272ff8d91888ddca3b3621f6778552672621b2478eb73ad8591885cbfe120621336d95117d5ca427d55ee71b99ee5882c9ba882620f2ff8471044c1f6044483b29388263c58c6a20e620b26b89ca4ad47ff1ff87ea26762072c58b122676203290891d87fd2be26f96bd87ee1a27f761f736c95cd868cad68685d7f07e9d7d87cc1fa08d61ef1e29fbd87ac6f21bd94f5879c4222aa4f2f3ae8fc53adcf2e3ad61e307e8ec314686da3439fd23b085b13eac4923ea61df13f8e8e3a961db1ef88e220661d726e9da9874c69a86961cf070a18d357cd5e2d6a1cb36ba1c73018cb1870c2a63908ee186fdeae85b41ef035822d078c1ee00581e186ec8ce76a61b72768b7e20261b32c6837186bcee638c5813336981179dc2be79d891d3c3cf0e00261ab04c8045869c6fa1d761a32b48d91867cb8a23d619b2e18cbd865c2327a4823a1528645864c1ca863c5f208d618b16ca1873af8e19860c0a6804617f01c87b185ec78228e6177143875d85cc15e0ae615f1bda15d85bca42299616b6098f6a7c261671378199858c6ea857c1520b14b7b1b782c12d9cb662de8aa9856cae22ed8aa982cc15682c885d855cb8a355615327e8845853c156063614b05582b9827c28282761473c38e75850dede7b68d8e075a13f2b987a9341cd0617d8d3984ec2727e7613709c82bd1f4c7d226761332939da280e891582ee0ba0ae612f2bb87a1657c156657612b2fe87a9849c1be09861230838265847c7be222611b09c82a5845c0ea0829e51844c8263b9610f01f87a5842c9e283ea107266825d840c07e2bb87ad83fc1560b060fb278a0f72e08d5583cc0b20dc60ef7ab8a65335c52a33560eb1e29935839c96e2658261838cb762aa60df2998f6e2d39f89836c2060c260d72338a65) (ReplayFast.packedGroup 6 0x937ce06065583360c8191367c6c61af94f92feccf62fe8d9d936c6e61b395e9935c07a91b64d373985826e5633b8ce9b7e726855e68d64cf5f3836d349ca8e2a88d264e964cb0fb848a10062832a3877e2a687828a064c7047a4c3028816192fc5e21748d1e7965237037923592ec5021da64b71fd87f278184011e9c7a61e89e0a01c8ada10064b3020834192bc8062e764ab0478161929c1ae79664a33488d1e7624b8f0d8836602e97cd2d9c7f63f387a904fc13e10949eb0c8832a11b484b1008b662e3484321089ea212649f1ff88f5926c82e28e6497713855670e497725c89761774b8f10083ee2c68b8d797c7f2797626f10da26d924c15213b8191923c86e28e648b2ba83411f1c50a1da40f31f180f2205648702880fd8fcc5d2178821679645c72bba3f1170c5c6170899d920c4ee53e647f25a8a3991ec78a7096477305815a84c6473107867591bcaf20d0646b1b986f6544646729787be73e60ab82a8401918c50a1d760ab82a810181cc0c281c645f448912a01160af205a0ae204645b0298105224c89222587be23d645703694c9894ca7a894645305482c1913c00e0048161912c82605582ba82088594e9c77e240899d4dfd3a6228937d4e9c89e22f93a58f6c20206e610725ca1058e7c32e0c985dd8e3de5a17762eb71a9c6e20d9c7573fdd0a73f883674062db028806604161ff23e8a4e37c5077415905a011503740d9032011507341c9076011425b08280ee09661ef293a1ed873c3268e7618329582a9858c1fa87360d303ea0d13c5c9aa3c54fc32b48fc1846e3da8e360c301aa2e924bca4224b574f15f974d78be20a87f482b07fa1611eeca4a84647771dd88291dcc7721ee46432bb8641778c3d68604e6b2c38e690cdc2068b643130c48335761c32e7785d4f2698a428305d3f0819d3d1e6c9ce1e65d3f0be9d8573ec8fe78b5bc30a382e5432c6d61b790c96e3dbc273e85721619b8d73edcde74f857a6ea5bc373e9bc215a9d3d090c2422675d4b7529c7e3139d4d911e2b26908546680628330a88955f7ca3636649e7279899d3c0d7de8a08f026ce83a660164431de877e277881590fe25676e643b035a01990cc50e1da64178c3847175dc9de1de877e2e19d755caca525ca60ff1b9a0fd709dc6a66a848e709518b226a1b646288a222f918d462d19e22b91898c1cdc690562835f7982e6d683826f461b71de877e86d4faf36f8fad86fc9e2240877e346820e2675e770819eb572ac68e09f82a56ddddc27699f5d687c1ca070905961be1be0af572b073827279d4faf2aa8fae72a57231a4986d3ebcaaa6dd8db247980425c8900e5ca914e7968fae446851a17c9a1e73bc77a8c85a1f403801e01091c607981ca6874faf2aa9b76010972a796914e36c91e65c88d1a403877a00780428c891c607989b2418868e09f9cee3eb874e33685da25d8d4d73bc1ca1a3827e6889a36153a4295cacaaa36c91e66dd97221dea3225ca8d1a87486fa14083028e7821e1785cbf89e8a395cad00e47181ca26c8042446853607e85f208d8e1a609911a1a690628c1a13a336909a7bb86fe7d357231de801e24080421df82fa418909a09c9cee453a32247181ea0739722446a13a393987672f57231a689e2346a1d2083a43626797175c5972a15a972173bc2fa426906209c89e21de801e24080421df862e1a39e5a8c891c607a81ce29482a638c982682d911a346820e26785da1d39729731c9da8555cbf7ec91a96ddcaaa6dd9cab370917561bc1ce294986d6edc6527965b931158d916dde42e2aa8db2479801e010a43672a914e7969b761d29bb66e49cc6446851a72f5cc71e0877e1748d1a17689763558c0a79aa2816edcc3e30a5b934539b921b890f16e4dcee6ed85467315b770109e5a007a43630f90f230a8c0e6dda4326e48552738643315185426eb5cbf166802e14090ba0db90f217b834a6f55cab1a6876230f804200b86fa43c8c2a0dc911a14d8c0e90c9b776dd9caa15a9cbd90dc5020d0643330f90f230a8c0e90c85421549b9190cdce21679c0190bc6a21da628322591b53f4d1621e2916d189c6268a047af2388fd1190c92a1eb463f19089fe18f60e32d8a0e190ac9b23eb642701fa4232b987b1907d64e2319639906d176905cdb64616413599a40f36d966d902d5ea901cdb657c64038ff956636c95618ffcdb636f95698feca1e36644170cb832a19e43170c584158fde25e2cf63f301f87b15e3cdc64b1463b1c786395d4cb1a0d956cf37194e5270c2827f947e727087e55b2d6ca5d496ce0ed978d8fbca1e36563eb4d086da4d563e7201987d8f8c80604163a74dc8db64de570305597018e4ca628e9a3928e98a624fd86e655b63df2eb83198f6ca625b886f61b894098f5d3ba8f4cdb64f063cf54b8db654d63cb2c983655d7c0b20d856e31b296e1554ca5e29893ee0559551549c15654956e329886b61b393dd5b2d6ca0f183ae5d756cb5b883b25b263c701a81058f0c0a6))) (q (q (ReplayFast.packedGroup 6 0x79806a03698525f9858661066eb06b9d621be9e5991cc61614094790a5c0460a5a4719b9cc1e84766e32949e899b7c9e285566db0b6816d0d5c0520d59e4675766d71278c199b4cd1a17666cf7a9a02a01a81e99b2c5ee7da66c71be869a0c08761991e6460bc66c307a82619afcc1e23a66bb1a8a4619adc02677c48cb2328a65832e0ca29966b302f83699abcd963528d4e2c49fdd9a6c20a03b9db9181c1fa181823599fcd6e1a78d997a5c1c21839e95396c5ea3969d693f3cfce94e667b2b48d49899c4fe3aa8dea8dd4e933a48f5d801cb1a39e54c353099de6c2857e6b654c353099da15c99ed530c56e1629af148dd23603594c148dd2364a7479320d87da1e45cc399e8db299f5abf1fea699654e0061c5594f6539abe8999961653d94e12a84ce6a2594f654849e6535bb33188c8e31e9d516dec022004810568cdb7a730a6ae161855268c5b7b9ac9b7a6ec85666da5b7b155858a6de66b367c99fa1569a019abdcc268885626935cc316385821579cc19aac02200480fd9a9ce863a5a6a30d480060c6669f8a5a32e2035ecb1b39ec987cc5fe87c669b2b68b997b1ca467b16697028a2619a4c2860b9606b81a96e182ec23e609827282e668f9a2a0ae23d4aef2bba0999a2c9da23d668713c84f654c6683009803205a667b99e8dc237196c599fcdba36d967199ecf8659d425b003802607a825999dd46636c94610a6c1aa0a6667336c91d599bc6a292e666b2908a462929391999cdb636f94e9998c3220c983ed997c132109665b99594ea36f94e5995cdb636c94e1994e2de064664f10083f2985c0a60dc660f983a615992e48a11e6647278812f099825e028806a04b650f0c8a50e0d0664301ba63f2b7834198ec90a23f81e98a8ccce14c5f5b296a2a27d68d8d98dcab22c087e231b8b4198cdf8a0738f52391829d98bc01205a5caf98b9b7a730856a72b662f98b9bb21519ce598bc5421549b95978c6fa97865af0c8a5ae90d662b17b834a1469bd51ecc0722bb8cee1ec44db0d284d9962cd163448aaa783a589989c0220da662301ba435987c09a1268351986db526e283926cb66176999a6e0ef9a7d984d9f61599b95983e60e0ea83a26ba660f6ad83b26ab660b5f387d1981c71e184926d16ecd0e16e66030709ec997fc2060be9db97d5c23e6099f5597eca468445f8720988aa0569f8597dc1aa076629b235a29997cc8ce83b882997be58670182c73da82c597ae57e58e88da59c5a4368d9a4216199f5979ca5a33b9eed978c9e2083a02a7a98d1a7f59f1a2ee83ea8ee85dd8b5c27e8b565df071811195acdbe59a63db36f95958e7d1028c5c20e346a39d8a7c5ea1d147771dd8e95880cb7e7f542c70b182c2252a29d82cc23e609a0b1701ce567018f3625088613f0c9da3f061ef269a201846c2928f65e43269a569335cd1e33556e326aa1ed096c9de0964bd75b8a11904fcbd604f5e3f16f865e78f9e4210962ab187a2a922cca528c5483b22c8839850ca5a850481f343881d37bc9b237b643b185a43983fc6e60a0815622ea0fd976cb5e35160ff83fa31221665d73018dad96fc9b6235815696f65d32748cee7c65db325b9db1973c676178a5cb2c98a9d971c8ba8d8e5868d84f3b0558f3a21765c30f6851196fc7b621665bb2da8d51961c8ba9615bbb17c9bb996dc1ca24b65b33458d5596bc01e2aa65ab8388401530c0da53065a72d78d55968c652178659f14985d97c7cb82100423b7c78239966c90a2418535965c0c23f64f8736f9679180c6023e16593035860208e658f00b803a1df8162223658b2da8d49961c23e6098156807c2c60b0895a807625703ea2552dbc61e17d925d2d5cb6e2d56257277a25609865831b7956d2d5cb562aa617b240a17995fc8d6237963d95ec20e94465772a08aa233e65732418cf98f6c5268f6656f03b9dbd95aca4224560b3055a0b225688612dec2822de629b0368195216ce566098f363daa29a216656722e8a462998f6a609823e82e60d7291a0d58a7c9f229960bb2099f57055a0b9701ce566098f363daa29d2dec1522de5bbb0729f5561ed87a6ee838270165631f2899d957c6ea09c9d69833c972833655b071891d955c01a00f81d9954dede24e89ce782654f187861a48c654b36d94b5951c08207a65431e291a994fc6660d4464302186413d6cf5a3a1653b24c9f967b7479f27781d61e765373398cd594cc38e8e1652f0cb832a19a652b5fd87b1949c08291b5f6b07f86ea7da4f3b3ce8e5e0ae65231bd951d947c8be58d651b0288045945dfb60aa4f9b1e28f9960cd8320b065131c485d9943ca82011650b0a0a0fd941c0b2058650321581451e7c79e3f388568a1808d3acc87226745933ac859193fc4f24bb5f172289f1593ece163d461db03ea1d993dcd228086083055882682064f313c94e193bcfce0984ae72b987a1938de0a93887a9820c2c6820a4ed768c8aa76864ef22a885993adc4e10c9c15939c8c606664e32b98471) (ReplayFast.packedGroup 6 0x3b88e429b85fe70739fe57fac0d67fa5fe72949f457d0cd0e07f86be1a18d621469f417e1cd8632c411309c81117baca462995edf13a8c167e15e871cd8d8d22bc8ae85b5e5754c9dab3719561768cada8265bc32c0839a02684b28d5404f08a804e0395b1f2bf8b423e2866612d8315575c9d67b655cf8419779571cdfe03955bf2c0a35556cd5b26bc8d366c755b334c8d2e6ba55a73339ff5565cfde39386f6857a70a303895e27f8dad3cccf32393a01d55fc9da81d54032768d1a855534b79a8d4949ac0b205a48b71a89ee9218c7b622d8861449c1c67ef46272969df633ba322363808684f40c718980c5447ca529564f0f0709e860a7466b82e8e0685340c756c80c619a926a4d295ce29289be7708f6e2d3a55a5718f0e56f957d3c3c66a49a934a5738a4a26f9dc23db8f1261d8f0e76a829e2f78682829934a19a926a5739dc23db89be29280c62d3a55a29695c53c3c66a49a81c24d2475b01981021c8c02205140c74d2866a49a8cda031940209c86261c880da56995ce2929dc23db98761e582a257181be2738a5a7b747234d295b22958626031940209c866a49a81f65738302770a01a3da8f6e3df982661d8e167f982aa06686a61a08722137875a5654abf61d879729481c60a840c7031862791495cd031d5ce56c934a19a926a03195c685b8f6e61d81c6033c29e1a09811031c62605295ce914866a49a89be243934a449911e7708f6e3df8e1656c818e03380da03181c23c498762929daa81b9fb22af879609d827a3c354933058dad44aca567684fdb29488fa09f9fe2358a1ad189d5ce44a95c63f695ce914a10e55f934a19a926a0718a4a26f8a663dc9ef63db8b4e565830e6f081f22669f2618986225759e565244fdb91495c6843957e4d2866a49a81c6753878629289be2998f727bd8cda1bfa05a07c9f2608c80c203680d656994923f68d32575610f4d2866a49a81c629289be299a6fa3db512b573a45244a957e56c95bf4d2866a49a8a4a26f8a663db987609f9fb206f9df69c5512b44a959656f95cd6c4ca5a28e55bf36da5e6575466b44a866953fd82684d512b37195cd382c7d61e288c6634a10e6c4466b573828b19a959638298764d28a4a9c682aa0a2868e55f51233458d12762428b4d28a4a0a295a653f9f090a2e716914912a382934a292a71a44895c623ea71e55f8d6237c882256f940208182fa97f82e69a69eb601a82860a2a45d56fcd624d28a4a9148a663da8fd660986e683fa13656f895e1efa31a36b671f4d28a4a29994ff3da98269c69d3e50094fe9c2c1529c2512b38289ba26995d6571a452448d34a8c89df656c878606fa06d382d34a2928e4e3db8e0a5008db6575a452299934a25289a684d95c61b9a5e655f4e0b3db82060be82e60a1828a4d28a4a448912a7c28db656995d62779eb6099a69a01a804519ad34a29295969c6814a53f866a3938e0a3db9f0a569a70a500a5fe03080fa52484e691481959c2c6f60b0466b61d8db6575934a292a71a19a95c677da5e606f957e1a382a519ad8769c6814a9c286a69c7866a500671f4d28a4a08182fa74f957e9be81be7ada7159bee6fa4d2671b4d2827209f940274f957d9c2d34a9c2826e09c8336500670b53f814a9c687620be94021bd866b9c282c10a4c66a0a486759c6d34a1a0a6e10a4c2928cc671736d95d59c4cb7a233a0ed9c3c9a63ec670b6098f6a85ba45323395b11b1c6c69145e5708c891e0368cda79595a59c1c9da80267030809eb59bfc6e23058d6236b66fb61d9ca99bdc9da20666f31b886f64f247ef26787ee09966ef0cb832617466a32c18bb212da6a13d7c666780987229b8f5d265c98625b899625ea2060fa87ee2e55b3770b9bfa12c99b161ee6ee6cd839e61e66ef0cc83b661e63570d4a3562cf66af2ffa67d854c8be85b5dab8549da9978c0fa76e44db13984d981ac62207180e281a41230488145934c6be1ac9581732c546732648f2eb8e91865c9067965e7f04d816902ac20a02a54ef54193e21b594ed726c2de9234b932e58b923469e7d6e4c9b207d8272073a60204485725ca4b3b2748a5a9ab49c31a987521d28b3a27095121bf86fa4fa94fa34381fe140947a4cba13a3948ec617b85b26b685521559a6e94999d9270c50251e9c9a53e87024fa9b925598752978925207d8d620a08b3a1a980d62708e4e3948cee7ce9ef655589b28655c9b18b9b925598b3a1d2859a3388532146850251e85ee726868e4cb5b9336c850a5585a430eb83966cc553f6fd837e6e84f676908f669344b3b1d287522ce874a6e4874a72b953e156857291cc5866d95ce71569cad2cecb3a530553f1d2953e6dadce6153857a6da5ce76df8562726553f1d2953e6939cae2cecb3a9ba553f5d38f667394b3b54f95662a28a7e1d48502142947a5588b922ce861a6ba553f3338cd235389da7eb92523528a8a29fa47254f83e21428b9554fccd2333982a5559fae49481ca35389da54f874a69081ae)) (q (ReplayFast.packedGroup 6 0x2a88aa62a38a820a251972a68aa22a98a8e2a091960a2cfae0a251972a880422a3802e0838d1a0daa38d462e0ee84d50b30838d1a9774ec315d9ac5188c77a1884a032809062294918d280ca4a290916522bc28209f901d08cc23222b8dc605d8a024638d62209828287f8e4e9424a0337191a9255cfae4754233371823205d900e3588a6286f911a418827e46a88262959fd217a8ee23b0895628048af3719099188e32242442334678a6208c81f225281fa4508dc64469f8642289da4719192294a542246423308c916608c918e26f8a4a7a542371dea32247242332a88aa62a08a9a2a381764678fae26c82367e189da450868a09fa42a7f881c6294a2223368e3a61d891a1889ef63db8d4a08c90b22e091d622b919542cd0ba42c87da85b5143371906108dc9b22438aa22a98a822a68a8e3eb801e010803a00b914246d906240d85fe462a16e3dc9ef6687823546dc68a09fa42a8888cda17f862282490a5450d06645080c546cc8a27ba519f371909a3719062706918f1dea32247151671de801e010803a00ba32241d514317fa221444c2727b49fa1401cd6e401508b2748d1a4e9417705d916637191b5414c9d624c5007298828e85e417746d817636d91bd25ae2b2911854a1579b9505dd08a05da1fa401911273b91b22a68aa22a38a8225a91421a6a1d296b918d25ad006444919e25a9f1a3369cee46c91b6269a2d6414519f4019112422817686f8301463d0520c081ce5c5a1bd422d0064448d1a73b91b2653905227691b6073918e2359d4e1e2919d05dd0064448aa2010a55a79681764228702087a6d105dd1b605d8dbe46e61fb73b801e8af618f0f9a641401d1b673ba21240191b287ea18e3da98264149ff684e908a74f9141884d1b226981ca07e85f208d9ef63dca18e87ecdbe46291b9873c272890a1397e1cd1a653ca6208793a5439caa22a98a822a68a8e3eb41770ad8a9a2a8803a2a38a8200b90e605d850a30e994e873a4322e09f868245fcb09c9fca84d618f46ca16e46d614b28a8a1e26760cf2818a0a8815f4f39e85e177acbaa2b18be277aa349650e65229957df28597dd540cd6e54059132929b75604e1fa366550b3178c623119c81540df4e36654f38a1a63d34cca5a7c39eda1de8aa934bd4f234b8d3264454f36508d3664653231d7876a494c2da93050c71bf87023fc89c20be90c6494925736f80c5494d25236f9255494e72a36f9331270cff22709252496cdb6558525336c89c32708ff2494a3fe55952538c88cee60a8d4a7a19b2283349c33fc86fe1c089c203195165569ff64cc524b07ea18d491c68e7c881ce7e449c336f89c290b51f74c793221e29329434c1ea003a62d433cf2220f4ff31bf87021f182fa3fc90c749495113fcc7c61d382fa1bf87024338ff2496a14a88d95013fcc74e0be870243192463fc91f6813a739431c74e1c090d24c490c681394f6071981253c50d326f874e07ea33640a8d0e813932a9d0a191433d0d24339316492a212546a02654381c654261b386c9335494d25253e525b36d92599d0c6a63868ebe3ce47c71a887c5813dcee813673f23887b1542d812542673b7fd924d9cdcb8232c604f274a04d9cacdbe8cd951588dc1fa17ca2369ca673317ca72f07099d99cae21254662bf01081e986ccdb64cb550336d9501852cdb64cd555f36d955d494d2528cd932d83dd7ea0e39b31826c3ee86c84017c4cb8232f5ecb0df9c597accd1a83d4f3b07e851a7ac466b22a8669369e2be6b3494f295827220988aa912a14a3ce894e3938da637c49c72719f11706ca5207186ce7b2873a826599f7069c5a121848e6f982b266767270c983220fc5f672949f65982e09a1ce9fb977bddee982672317f9f7593ec1c603696e293e81999c7c27260cc15260c671b09ca429870c68e09fa1c27f442bf09c87ba60e82bd206c9a68b547b32789e9e2df8992352880a1ec88193adccde3ad5da72999da6860671709c8d0e84e81fe1bc8e4e39498763b1a366860855615b85b19bec80623d5beb3438d627f48edb3b68dad6f5dbea6cb85626f5669b08385de1be8bb996fccce7585a972848bd9698da960ec9a610b1c15696fa5860b1615b3458b523554cbb3458d1232e5d7b2669d7a03e8d5a76f4cbb32fa15a32e460307e860197fd81e5fe837a5f95d833af9d8197dc30e6765e8729688fe8c88cee77d8d4a60a877a2b68086955898a3458d1297d8aaa7f79e858aec5f28ae5f2f6b19f2e6b665f32a28d22977de5a17665930479d59956c69a1be8761809ca5a2748cee8094eb77e2868e0738eb5917c60e6766453291a5f18c6c5fe07ea2237f89ece7c9583313b9831855dbe60ea9bc9853da425ff611f0ae8f6a843c94a29960bb6f3998212c9c096f6c34a6f6609b09c89b2977607726fa16181bc1fa964604f8c88cee29697f68135f6b7daa22220a5f3f7cf85a90bbc3665d783622a3800e0bb5bdb14686d26f6601f301a01b238a11d7fddfd209f868e) (ReplayFast.packedGroup 6 0x2698846299466b1dea32222e866a85b88473df8e16063466b459866a469453f1de88ba86d853e05599c21dea32205790ea438878a437453f1de801e00e908618890821e2814664d423323b802e00e816605d8a9a2a38c2608c81563cc423322e8a9a2a88aa62a38a826718fae211909d07cc28a2a8804200e802e07c828e08c86fe35b869a19c816a7d8853508cc28a05d88ba1de801e1df803a3719162291a32245b814641089a62998f6e3df8f12385912a3f4915e276853e2df88160308232063453f05d8a9a2a388ee309917e302993d07cc1e61dea322451913e291817622e81f23fd98163db987607280ce40e41f30798a622a8804286f853e43f81f2371913507cca6286f81f2443485b2768815057c15e30586f697b484730288ba36aa36208d42c705582c5207cb827fc47e7071a1f118cc1f609ca1710a2c28a05d815a43e428b00e802e05a81e645586324289f6244b828a05d88461f9830e1bf881e43e4847479906a0a2901605d88ba7708f6a08f8c0684c91ad207cc161bb99bd1f9d96230590f918cc28a40591e605d88ba05581f641a827280f9dc10a2c1760a290a247988ba055906a09c85c218c894e46b4633252895a2168daa0b045c3292827222e8156701a0b2847428b47981e64559d3e3719185079ca9a2a88aa62a38a8207985c20a28fae47a428b17081e605d828a18c901682798263da91e626f91b246b4633479906a1b98d6222e828218c91ce23ea16e3daa5fa46b4633292877a29689d624c868e06f87ba0af9876252a0bd0a2c28a17081e605d90a22988d6218c820647988ba465912e34989de46687e63fc881e46b47e70cd8a1628d88b518cc5c2079828a405863244b86371c0a6b918cc1e6170a33641a45c336da67236d91aa36d906209f85c24038176007803a2098a5622a814618c90b24718d6223ea1ae1e54633403801e00b810223a919203697bd170cdb646a817600e802e1f99d7617082b60a0816618c89ba95946330a0801e00e814620990ba22a81567d58e067f09891170c7e627785c24679099170c8461f989de007803a0518176209828a0798aa224080421df802e26e8a4646c8f6a3db9876170901e2988d62271826e87f910a41d45c318b827e86096f25ba86363b998c218c853e17098cd211c17622a801e00e8146209828a18b8a9a0be88ae407909a29289ba46c8f6e61d8f1286088461a08bde14289c310984791f9c28a05d803a00b88ea27082fa0598e0a420909a1f9910a4244e0b007803a05188aa0559899270c8ea05d803a00b91ba46d890e23a89c23829081270c1760a288ea007803a051802e081816a22a82f2270815a62651b723a91b605d803a00b91bb0ad816622a995d46dc17623a910a007803a05191c622898d1442c1761de89d6296893206f919e22a9109467c28a0798a620818d26465c702443510b22b901e8759099271deaa27150db00790cb00e814541bcdb642642c7056906d0a2c28a36e81e60b150b3273900b1de801e0108a5a0768931271c20634942c78c191e50a2c1e6906423b056885d08cc15a43641f305d8a9a00e8a8e00b90c60568c1630e816a0dc82c5079c04218b8aa2796828a0078a8207c900e463890e26c81ca079906209fa3361a39e4e4468cda346896a7e08d4a775834107cc17622e828a1dea32207c900a2908fee09f81ce1a390b107cc17622e823228081f26dd904107cc8ba1dea322432804218b8aa279688ba6058f6a3f589be83f801e010803a00b9b76687a5b6407823a07c895e07ea6fe40d90c69b4423b33698163dc9ef626f877a90e89c608e90269659045432c01e010803a00b9b7641d496b25aa2b2153856298450b3620a16d0b1d98e668859e65e428b0b1828a0bea1fa79d50a78c881e90a2c28a05d90a607f86da22b90b241888ba61b916542cd0a682d8e4e7ce9fd1429d01e7fd862141ccfae4194f332a68aa22a98a8e2a08fae427450f72b836e91c9b690dbdcae15c9b690b1c2320a290421dea3227fd916d0a2c9e208c817600e802e0a2910686f9f8641f81660c297010a2c9e208c862e05d8a9a00e8a8e00b836e3cc828a86f8d1a7e1a0fa059842630e850e23c82c622ea2e5143c0fa2e2a4410b1d7ae5c2976a30284c2554428b2a68aa22a98a8e2a0911a0a2817622e86a60078a9a010803a2a3802e2e09d76143910a0b190720bea4329938c3a1198cb13ccc36e18b8176007804200e802e3cc911a22e90a675d910e44290721b982c5429c62e3cc911a08c919d3cccaa201090b10dbc62e2a880423cc910e42c8a8e00b90a60db90c9443c03a00b82fa081816a0bc50cb4468176007804200e802e0599072432815622e999a65da5860e5838a9374f3346591b6429911a1a98176007804200e802e358910e3cc90723fc815a1399f8e40d4f33291882622e82820558f32959893e37c51b7278801e2a3802e0838d1a7a89f1a041836a9a68261465ca9a2a88aa62a38a82255823218b9195467ca9a)))) (q (q (q (ReplayFast.packedGroup 6 0x6e2c56a15b99c96b9df066b9858615c9a6d6b9daf215a9a816b4c8de23394d169eda7a6b985466b45b776dd94c277c801691b5b77020a4a629f83416dbc5f67cc5b6b7339b9a6da857a15d9d122ee9a456dadcce6e6854672c54831a8876151ce24a08782f20a2a5f239e53c79bc93c551bd48251b86da51c54831b886ee5205b63915923d6d6c20a95b4e2329282723884ff73fda1396d4c2fa081a64680b4cd314ca2a23349fad434e6824345b3b6ce9e51033c8ce85b81ce3db98760335b4f0989b3b8368255381dec607da03d0aece0638498263dda10e0ae540794587454fdc6921a1935d4fce4d250186aa50650bb4fc90ba4fd86d21ba94094fde5824fd5b2f6cb9b3a71285466d85b3b15e854e6d35b2f7189b521589c396cadc42715854e7225b1b25f9dc67bc5b178388d496aec6920739ab79b89aa776b96e16a6c0a221e9a8704c81694f9c6ca1b393e5693caba0ed9d5d687d62e3719681373d52e4fa955653e97224cb4dcb372952e5588dce5595a03274899d67ec60e9cb42e32b783e22e540af02b82e1372cdca54c8dd255a4dcb3728dd654d59c7276880d670de2e88289a626c92c566fcf66929850d668d5ca8ae96bd666c51a1b485f672754ff38c894a53f596317b851a658598f630926165ec00e821597707086167fa59631b4834a7cf512f44b9881612c27e6128b79445e316445595f3b88e4286057175c597fd653c35a178593707381c24a35917004a055643c20e77b85e5642c9d26348cf235158eb072936d60bd82e7c658d32b68ad67b658c31b59eb962ec5766db58930058105622c6de44958832929f0961bc2da665584f0268b02126a35560bcad6355581f523851a527580719284921d157175c59bf95efc08298f57af12c84c2700576b3b58ee95d3d8220e79c715c5c3b66cc570b242a1955c0c9e27c656f31d092f9240c32a24189022f09fa5494c39249456eb16f9ebd5a1c8fe78155530f3a3c153bc90623f897e25993a72bc8d5633e526b23f890a95152532c0a61d47acaba0e18b022d051cf127a531472c07290851bf171a68d46ec7de59051b70b6a44d46bc3d68ee519f01da639466c2da7925197241890a6ed4fbb1fd8fb9464c066240890a047a519462c96691f4c1b3d68c19461c57a732516729d8a7a30a515f23588de5a1514700b803a058513f269a45144dc9aa7cd512f7ab8b7944ac8d22379681449c8d29c7487f297897a21f8a3943ed90e44999153d9cf6643e974e67e857a693450f1439b6a72b512720d9909143dce6143511f30a8a9e79c50fb3d9974e15a857268050f71d490f30b6830943ac31228d9d19439cbb212da3867848319382c3d638250e313a84fa55850df4379c9231a9c95437cc463149c8d40bd02e44790f940bd0f205990e643d90e223890de226877a8c890ea1e29d4e073902d447cdb643c50f743990f21de801e00e8db643ea32286d90e205190ea43788ce83a50e743990f5443c11e21e9269442cab22bf8f628178b4143fcc9e88c50bb4fc94ed20eca526e447b71ed88393b0c0623b04607272860542cc13249450a31b69be9421c5ea7d0508326c91251e4cac21e4507726c911d405c82e9b9500f1e0901535ccd72403506f8a08165212e5aa212483b26a883940ec9d685047a792d87a5405e58e059500f347a535401c6129534bfb2968bf93f8cfe22184ff760ea1813fcc3de8f04fd33458b1a5de4f3329291890afc1fe0af4cd735c8cd53c4c7327854ec32b3a1460c44e0b029a381349c8c62368be5309c07e909a26a84f4a372b19d5d196c48e046a3dd06dc65a06d9df1280db8a0e79b2d271c38e0e2a5fd255c9562719d9a0ef83ba60149c725597fa6f283c26f9495725589c60e3839261349c7255981e0e79c59255c38a0e6839660b494f255894e986838a0e69b59255c95685583a20ec9bd1255db2e6ca83be6ce494f0de83867b248af8a992c223492a9211cac68d2466b6c6866a3138c5a6c5466b6ae8c426ad462399594e914fc53e127849a627453f63a84aa62242c71578ec10a2c21e92f41f33a984fd079c1e66a684926a141e712784866a941df29fa00d05dc9e20bea0c5059c1f20598db6418416707781f205d81e6007803a051802e07782b605981762a68a8e0558c3a43c8c1662741e726e8a4a22e8a663da85c236aa585077c1e60b1914e07c82c6188900e0a2801e010853e077906247181c614f91c634a801e2a8803a2a08cfa0518cde62e46230a2862274f82c607c8dba45d46230b181e6453453f29690050b1cdb607c428b41b81f108cc2720b041f307c823242681e6453828a463906214f81ce0b1a1be44681fe1bc9fca46a453f4269062280900e6e4909a1bd90f10b1ca9a2a88aa62a38a822818fae9ab91d508cc1f205d823246a9ede43c423307c81e645391761bf869691881f22a68aa22a98a8e2a0895507cc28a07c823200b803a05981761de877e14f88ea2768b7e20580c20b188ba19a90861888a46) (ReplayFast.packedGroup 6 0x87a8f315a5e55a3ce42a349e8f3a0a8964b1bfa6b90a8c7b229594567af82a149ecf3a1ec927a59288ce7b18f723df9ef6385a0764959f62052a1d21378191592cf3a49e869a1bf8d6e0a386765ae964a570955613b86ee07881c262a8432685564b3ce96ba36c96be1ec927a234869a1bf8d6e0a39f620878d1a07885e2874a5ce0709e6a5558d56303a68a695527b1ec964a26f92a649e92569149695592c7b251596ba49e95c21bc9126555527b9b18f39224c89223b4f3b1ec927a4eb92024d5964a36f93b27b18f6a3af86364d0a3ea3438f39592d27a4eb920226f87b229193564b7929f9c4932949ec7b2670929e49e964a36f961a7b18f727bda07618d9575592d9c24a7927a26f87b25038272785a1b94a7d9c259287b209f9d9a4a7998e4989fd21a3995d663c6364ae529f09f87b229592224ae8d62663924f7a8924e581929d766d9c276687b1670c7b2295964a4ad961667096163589f05670d9c25155ce72838a3236559c34ad87b229585fb17ea09d592dc6273999c25929f4d17ec5fa3935f4f67092b68cd95c1180e06e8618601670c27e67087b27d392be070a1b97d3c27e1ec8a564ad96be36c96ba1a3a2ce65d945653587021a8a1753f8e6fe305815a3f85f078cd9f5e5708e3208787023b5a6d255585161b882697aac7021d75e7f0a79f9a066554317795420098369668c0fa6ce57fb0048425556ced67f4545b5168b7a55656a360e8b795a7ced67c8569b36f8db65b0569736f95594aecdbe4ae567f371958d592d2be36d99a157edea257e960785aa70956ae0fa7d887067d35543278a15a83e94470daa3c2003a6c14e4c89605952a736f9459469cdc690351a3070860e68e4e23371a5691ecd64a38894461ec95aa1c096951ecce2251187b20be92a655093911ecd69a7c18e2251191a6468967e4a99b521c095aa78e81be5a6a66a4e487b2870960559fd69a7c18e22511939255095aa1ec934b087870234685e29b49eaa0a182f21d99df24d255431eca3365814e231ec9606358969a4e48dbe5a79f0663095aa7a8967e44b95411ecd69a7c1969a80387b24e48e2251186fe74f9e8e4a981e256a81c267886ee5504e235a6939279f82725a687b238892a6550a70a6098f6a620967e1a6a55a8348a7e1d84e235a687b20708e2281da55a56a47b31ec964b5fe96491ecc7b21be96975a68dbe9ae969d1ecd69a56a8d0e55086ee4e48dc659287b2511828e1bf83364a981fa35b86a219c851617ca18a81d47b35a6939236d96a284e98263da82b60c0988259f8dbe5a787b222688e20579695803cdc65925e7f36f969d5fecdc65a65473967a6cd383c3865fe497b7a3947121fce0e06640b702d897a28e887e79f600301ba6497fcc06e9225feb01ea63d68cc32e0c89a3164dc1c670158eb64d98ea47e5fc37838d917eedc1612c999548bdfba18385ea48b5fbb52185f248c455f68e9b821579c9d65bc486123996d7e9d006183860a49056cf36e96cd7e1cdc636e95657d5c166297a1797d0e54a52f5f3f2858679638c54e6385f3770d84aa65f5f3335b86797cbc77e1e0888a05951cb9bd91ca2025f1b7bc8d557c1cdb65a85eeb1a6a0a57b6e1624fe51377bda161293ca4e44d528336d92817b4ccb62c38cbd7b2ca5a3598ce636552bf36d92bd517cdb65175ebf1bd95550a8e22a09c8e4e61d81c20a85e2f78ba46a1b893e97aecb5a7f75e7730d8cb1682de766829a0d79de496682da0a15b9e75682da121509a097abca328c79fdd79dc54a70f5e731269bc5793c1e29559e4d15fc57e6a05b1323f9b11798c01a00f81e9793dfde7d6424f278a15a783a58a7eb4243093a63a0905e4b009800e07a5e2f91a9411785c1ce0709279784dcb20a65dd77bc8d4d210c8c21e28841766c8ce644493b296893925cc20e09889721765573033957175dc54e87b5d4f1b99fb9324cbb63249e61744cdbe4f05cef35882821b9a00282752837a19281739e23a58754a336f94a1732c9e23369f1967dc1c267d5cb3004a2b572bc06a0765a8f5c29a8d722c20e9b44b532d49e0d718d3b636d93ad716c1ca70159ff67f9205712d3b2710cdbe4eb59ff36f920967dc61667d58bb67f98ba68959ff151854a67f5c071e288be7535beb5c08cd16f9ca062878d8d6a3c1b628e5a7f36d92e9698da7e6989a8d69fdbe66ba837e69f5be70e1839a69b5bb76b697d60f19afd3ccc1f626f8f314f4c0da4f45ad734f87fd530d7ce8f054835209ad61be874a1408a7f1568a7e6ed94c2005a3316f4cd6e117843236497de19ea33263fc03263f4a7f156a6ea96f8a7e92c9ae56ddc1fe6c2c1ce7f25ad7520874a1409acb1569aca6b98bba6e45acb6dd855b1569b0a6b29bd215a857269aa5266b55b0b151854e150854a6c29a7294999dd156dada6b19f2e155855a676a5266bc5bd36b19aca15b99d5537cdb65375bb7530a46e6e45b9730390a12e8ca8a2e85b936e29ada69c85766775b8b6e29a6e16099d9)) (q (ReplayFast.packedGroup 6 0x36893b6183859608b87460cc80c20e985b5002c00a24381e22ff8d1a26c81c6294871e805a09209e85ba3f6891a20c830e67a45bb57fa06a52745b71379f1e527427b582968238d94cd002c69226c8a5200295ae55e827e3f6891a6ae88261e195a256e82772df89da1eb400b8c6800a582409f0278dc61c79f7a4708692073890e0789459027cdc61c79f7a46886920718ef2002860e0278cda41d8f523918f4d027c9b20718a520a78e3a7bd8f4608b9fbe5b880c21e195a22df89da7caa015002c9b20718a5223ea72207e87e617f8d0e1b08dee4a98e1a3878da2258876e2b2878e3af8fd661d85b216e85b60a99f92331809e2c2827a09d8dae0028a7230487713bcd5ae3bc9545516c69e68d53b71b286b654451a3371945a37086ca468869251c93b651854731a481ce1b28a52438947252296223589caa38c98763b58eee09a8746182854e538a2d650089aa5a3548b34682061a48706178864e1d1860a5389fd60f6869e719547303190e217a869207386ca1938745517d76e2e39bc9468cdc24b091a27069461468cdc24b089b251686ca294890e07886921838ef203191a2588827e3589fe27a58e3261d895e3b58fd63bb980636b51a31c191a13bcc60e1a481c61b28d0e1f981fa3868e1e7bd8ebe3f598763bc85ba7e4a23e8a7545b3709da9065c8de06554534499609511c0220dc543b1b0a29d503c1fe7f253b75c893b63de53fb26797ce9ac53b773280c54e8c20e34694711f9c9b21f94def07e85fe37b538303394514d5c69e889534303396114cac2725aa95665a8a1814afc4b26a84f9b26a8f994aecf2a2f852ab57486aa58952170c192154a9ca527c99e7a42052a36609ee2702529f0199b7a051527b2ad984d498d7de10547d300982021f4523748d9ad9493c472935847948dc7426ac521724381e241651c749f92a24aa827e6ae51c317a9265424c90e078871e0c1905a48581ce17a99d9416c1c691750571a48f793fdcc7671b4fe71ff9ded3dec2729b894fe3ec4eaf26a95a1167c59e6aa494b1468f7a8868eae25289467604f7f6fe8c6a6ff4e5f1e2992126ed72249949b7057a41236e8dc65af48630568861193dfb60a742e70b9864e36e96c1193cdc20b9c15e59a8db259b41f759f95c1063c37a6e8415f07d818e416905605792de08182fa26e9e3a05d806a19393b209381ea00981aa0b9a682307882e806a66e8f1464f0639c41057c18e415905a07d87b24eb8f7e233864e1a689ba0938bf24ca9eea0578a062828a0e4e891c63079342806a45226d938126ec18e718464f1ec818e07d93ae3df88ce291905641693560a089ba4ed824e35a8bf23fd93428fa81fe82d851a8c48e4e3978d62343a0827ce8fe636b864e4e88c06101908f20b8bd93fdc18e26e93b60a093ae3df87b22919ea24ca96064e049bb06393ae1ec8a4626e929d3dfdc4a063c1f60639d3e3fd91c2423909235b869a3df89e2856824e7dc8a7a2fc8d9a5f78a0628291c614284228839dd211ea33201e922300c8145471c9e2856820e1be8d1a85d899e9ac85e13dfcf7e47081f60639d3e51751c33fd8f7e07d87b2295827223391c648891c26098f6a7c28a662528942912a71656da73e56751c309ca13a470522347187b23df8db69c595c9471d1c63fd51c39c294f53fdcf7e07d818e74f92a63df87b23fda7164954ff73df81f6063820e1be91c25a64f7f07d818e74f87b251582723df95c207f8ff684e86f23439fca394855615b9efd3dfcf7e471c18e1bea6b9377c06a37781053dfc1f60639d3e51587b23df96b9470c9e2346a6d28749fd617885262c683da5114f7f5559ebe4494f3b8a38471082c20a099418f3df81f606386df0be87c50a8e1be6d4418f3df87b229582a2063940e5858db6587a71655d95fa543418f3df87b20a88a560639456517868e0aa8e3261d955a3db93fa6209ea250e418f07d8f7e1ec818e1c6a6b9063c2a2295820e3ce818e5579ea27f39539063c8ce29586de9c4818e268894a030a1267f24f3b0a895563ce8b793dfc1f61ec8f7e0be91c2586827e5ae969a78e817606f80c22339fb238f86a2384a1661da51c348881f63df82fa36c8dbe5af91c2471934a6d495c26e590c53dfc7b22958f7e58682a21a382aa38c98265164f7f4888f7e1ec8dbe6229555488cdbe5854f7f4a994553cece4e61d868e8604f330038721385c6f6449418f2de81523958e1206342a309c827e50341f71ec8f3a0a893ae48089be1a69c6236f93b27b18f723df9ef638581f61bf8f3285d934281b930107dc7b20a893ae4809ec63da98264b781f685793293ccc6fe7d8821e346814a178875e1379e6a8a68d5627693810a8cf3a0a892b64ae964a0a892b64af92ba1ec8a564888272493a71649842a33ce87b249e869a0a888ce7b18f723df9ef63858f321bf923685d81c281d948a07bc61607b52371bf9f6285d814a06380d648d9ea25374f331ec82a27b18f727bd88ce26f83025a59eda) (ReplayFast.packedGroup 6 0x2c281f63719626358868a55984ea00295d23ae976a50e400b07d8b0a37196261a2956609e80d2002427b589932a519400b09e820e13a8b0a07d8dc658986b600296be09e8a5a09f868a27596aa2959406182826253980fa3f340d309e820e37184ea2c281f65898d621ad800a5af8a5a09f868a27588fe47891da47991de25881be5aa8a568609ede5018e325ad860a3b589ee539864a191840e10285161478522034a1da5a440d38608e3e3848e323f58a56298820e231819279f809213080c20348dae0998cfe2548d0a1768ee629c82ce2088aae81e486330588613aecb0a07d8dc658995d24aa9f213abc4ea7e14e5b5568e3138dcc1e108908d27bca5e348a561215c8568a1847509ec1f65e38dc607d81c21839f861b28b0a58984ea27b82792c2c1f600289b6296a6ae25849ef29596a9258c1f61c79cc11e3c77e1e09391138dce270584c2665425f33b970107dc1f61e3825e2748a5a33b9df68c89f0e7df877a02184e2346970213ca01684a9e4d138cdc613847e78c8877a80944e377da32233b871e8248b0a2bd84e236786921c39e6673c9b821589c9d1a4ca5a9ab44e38c8877a425a025097c78e07d800a37184e2346871e51586ce1a492b6083970209785ba2eea511097cd1a83e825e149830a9b346931a4874698044e3371871e51595c21a482721af9d6e39698263ba87e625884e253547e7570830607889ed1e3c00a1f9a5d21e34cf32748a5a33b8d1a35498d28c5a3221de9df635c869e7679d8e2d79d891f9c00a07d878e37187e62b28dc203190865884cc733192c11e3c71e388878d27be7324ad47e737094611e3cdc25ae45ff0598a5e42244f32748cf296e41f700285fe371918e13c878e44581f633b8dc25c08e3507dc78e27884f21a4871e58581f609f86b655584ea37096ba7ac87b25358a5618294051e3c71e0c39e864ad81e267e44f31a4918e1e38cee77d81be1f984f243889ed13ce09280990b613c89ed1f9d14a370a026588478f1b0869258590a27f4851a17a8ede7ce8ec63bb85aa50e849e555474729587b117fc00a2b2874617f8dc65708dc21f996b91d1caca371869217f955613a86c2343871e37096ba8a78eea3bb8ef63f5987638487465ac87b286089fe36b8c069ab829e28381be8068eae5a2878e5354eaf6ce99a2030a4e65a247475559ede1ec45ff2b285fe1c7830e7a38dc657045ff2b28dc6555869213a92b617f86c21d18eee61d81c20a744fb13ea4f138de02603149ef17a86aa8a7827a3ba89ee5a7453b14e9dc537bc15a7e34dcf2c8899d331c0c687896212b2ccee2968d6e1a78d95285c88e059462735b86251b1c82286b464f231a4f9002cdc6193800a58986b6358827e07393f629488fa1c79ed638c98763b58fd63b98eee09a8822730956613a8746153a2d625189aa9bf8dae5a4a01e5ad464f3718a160028692193946609ca6e238c98261b1464f0a38a161b28d6e1a4864e1c184ea1a786767198432647464f0028a161a481ce57484ea1939439285cdc60029565257ca167c047af108841e2aa8046348a3991dcc27209f9419096c9de876400b1dc800a46887ae371825a1b38272243871e1a497223dea6e23368e325c098263b58fd655ea13608c8d62257864a36b84c237347af468800a1dc8aca09645bb0c29ea5096c90e33183760968d1a7a79702336825e1458dc6294943e073869218289aa886425f278a15a0838d1a550425b3318dc60dd89e2294890e1c7909a42587ae4ff81ce1a4824e2fc8dee3368e365de899a25f898a16e89aa50f830a097825a949a4ce69845bb34386920738a522478fb23cf8f5227f8fd63bf8dae16e943938dd3fe243871e2df943e26a891e3d48efe138c4e23734def3528b7e512809e50f4cc73318d1a83ea35d331c71e0c28dc61eb93fe17a89bb1c59add246cca232a84811dcd1a200289ba331891a3718771331c71e48549bb468800a26e8acb2b28c1333693552b2c6ce41549bb24381e21c783064168dc6489491b42486ce9828dc626e47af1b086ce4ff400b468800a2b2891a34697027a7a0fa3368dc629493b61a487ae0738c128b5827a26a860a5314c1357f809e582491b468800a2b289e2856871e334870a246836637193b61a487ae2c29cce7149ade7279be2113981e6e08382611824a0739a39246d1a20028aca1c7870a371a0fa8248cba336891a3049ff63aba2d532ecb8275e4c1355e951217a84ea1419c512b2c7e62b28dc61eb8b0a1a786927139bd26414b0b17a860a5234acb371a0fa8248b821f98aca073869256b9d7a02795a12b2c9621f9891a0738692193a29d258e09283e8b8213784ea9c9902e2ff824e32e8cb275ea6bd246c6ca1b08dc653e47e7278a15a0818d1a56a47af13c84ea51e478f23180de06645b72df87ad027daa60a7400b468809e371800a16d87733469e9e47145bb137a1c516dc00a49f9ff6499427b1a29fd9002cdc607186920028cda41da42a3d4827e3bf8eba))) (q (q (ReplayFast.packedGroup 5 0x6df81621d09eaa54c84a66e6919a69c521f2a58aae11c805243a8e663a992aa6f39bfe7008c4e48752ab11c812602c848a0589eaa4a99c7671e8c4677a52a7498926731e8c6274e52634cc84ea4dd4a9730f8a9649892663c4dbce05e9971195d9aa66099ba66983121958f11499cb1a0da800e3ce526311ca0066f39b326ff9c022118e663a9921f3c49bee6a4919b04991992a5c0c20fb8b722e18b5a2ab8a960bfc2fe2f4db5614ac17a65a42ff2f4831239d872a2b38c3e030847248782fe2e98be205e9c750bfc1260caa30e99f8a0e23a8146225800e0078076839a09a2aa9f6214aa1d20bfa21d487d9ba77a99b52f4dc6a05e99a92a5cb722e08b5a11c81268d380b2122a262058886e4878a962f492275f78d926c48cf9487c32a8c38706347875e2aaa306418521712b834f168834d335de0e3354ff32c38ff1476c806476521302983de45751f32c98bce21e8c391fcc7f278251db32591d9478cca29be51df32aa6f9457c0668f84ec320d8ec13d6c8ce4574ef74738f5a3bd51db2c383e67fb40db47c80da4bf514b948941d367d59254b834a52d4c2f21e8c2d1b4d64e599878a58e44fb13e967213d94b51aecd9e1bc95911abc0d645246ab1ae86ae4c586aa4c446bb4d4931a1b4933d1abc6ae1ae9339471e68a80251c34a180de48c51a3468921e0379211468c0d64f4518f4638152549518f509815a4f8514b03694c5055c152055932537ec13e37e51172ac95bd442c06682a50e358f878a594412f04b82f142dc4ee13994e1425d47a13b94e1103c8fe103509303680d6529508f33b81e13deddce3de409f071809d347cd1e14a9ff9422c6a22ff850a92e90874938d91102c8e2102a4650a8c7029bb8a620a85083348994d416db0612d9aa1415c30a7d44d736089c6e1f69c692fec20e35b88fe2758d722fe89ee2aa501770b9d0612b9bf93f6e13e1204ecb733986e6b64e9f3a78ec91d1ca521d14fcf13a947d002cdba0024f7b87986753d3cf3678c46c31b080c53bfcc424424a47291a7113bdcb069b543570e083553bccd6e4984eef1c79fa53bade8e4d24ebb346982d342c39e98d4cff0149a4d2ceca52420479301587912c2c15e4db4aaf01f9e5d29cc8e2405484b99888491fbc9de1fb496333b8b39254c1324c848230e79b1d1a2ca5e7264647126a2650bbc3260bb45230309879147d88662f817a5ec440f759a501102c992347a06509ec1be72a41f7036985d034c1d2846400b) (ReplayFast.packedGroup 3 0x5e99ad14ac482122852a0619d2914ad266120848a14a9dea0619d2514ac1866e8448b14a84891cccb06306a385195cbaa3bd452b0258aae11c84966d59c7a01490ea39886668dda37266084ca719919a6ac44971958c7a195849614a817a66e452b4738e7e399884614a465774e9baa473805279190e9125c4966e79bae2b08baa47392ba39f449711c805243a8e6239986663a991ce1259d0e4669b05125c73212584fd122c48a3c484722f48aae049865671381462a5c07615d9a11195d26605e99961959e3e1519989122ca9611c81264879b566ea9bae6cc8c4e02c848a)) (q (ReplayFast.packedGroup 1 0x122c48a14a9b5671d9c7a4379de92bbc7d61f78aee71a452b499848a32c80c21009309122c482122852a6d59c7671e9c6e3129de92f4c186) (ReplayFast.packedGroup 0 0x7cc74207c4c1b1df939114acac68d08845)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,33309),(19,4758338403678032390),(39,2995972840897049),(42,4439367835569164935),(43,25675243146),(45,8811378326189199),(49,32260022326),(51,13041441309),(52,14662395310739),(54,7048439701452809),(60,8177644760814215),(66,8775843361131652),(67,26887663753),(68,1587452352362983956),(72,40704644),(75,1021823922921594770240150),(79,53310635),(85,27656992783),(87,55673428),(89,105667),(91,54082703),(92,33614573781),(93,17137095488136),(99,1921853866328222618151),(101,9577927540743176),(109,32932980379),(110,12252775786643),(119,17075108172456),(120,55652501),(121,8385585190298159),(123,37591724564),(124,13799978103495720),(125,3753618908530374681),(130,14864921989255),(136,6838365632402564),(139,19248976242696),(140,19662099986958),(141,17143413137492),(142,11759150178276399),(143,211791),(144,4439366590967124612),(147,8777501501899929),(149,21515020424),(150,16589229740697),(151,33476144793),(154,11056284949046301),(157,17143550546628),(158,19536353981981),(162,6697837124992658),(164,4512232880514886826),(165,1182384384255812207971460),(166,12803069782666),(167,38133578260),(168,17137101782681),(172,32125832847),(174,4921350010118616078),(175,1749582217047980564),(177,23932717589),(184,8460291861996197),(185,33349019732),(186,13078217176214),(187,6697560234082463),(188,13078217174158),(189,13078081645710),(191,5384866069820835808431373386141824903577358345),(196,39209685029),(197,20217631100425),(198,20492643227146),(205,13288402138265),(208,30645766788),(211,5298453700423994886),(212,10351220965264902),(213,3595685158734345),(216,24471752326),(217,30917873831),(218,30914203270),(219,16792832002105),(220,30917873286),(258,583790496118499569739580566),(259,8811378330675853),(260,14317711826952),(261,17205151221402),(262,10492234943714826),(265,31455794826),(290,1126103331634320615946249),(293,151143050064783109042081875643913),(310,5444222898795205134),(312,4294053208595132463),(316,17144230562517),(318,16518488309809),(323,32798500004),(327,12116140038280),(328,4186670233060135433),(330,2021455024095250953),(331,25012299410),(332,32529542323),(333,32528492178),(334,4313724856513950899),(335,8385307085922863),(342,25279680672),(343,6697284814273592),(351,8596278273656853),(356,14820600176469012),(359,3212766386956558375),(362,10911423485731878),(363,15972895377449),(365,8777499089408708),(366,8774127392993940),(368,7572182285853),(369,32939018893),(372,25549431974),(373,8326480935450),(382,6330118847001),(383,17139789295254),(384,6054708269593),(385,19257708261908),(392,17074686582824),(393,33476153531),(396,10068165572442649),(397,32397160095),(398,29980394046),(399,11052161512006698),(400,32935873173),(401,2021522502997528079),(403,2995972837751321),(405,2021525599268654601),(406,20493046666767),(408,20149867697252),(409,199463),(410,8390129538383985),(411,17132664728712),(418,2309813579994122501775),(420,63285947),(426,13219151773212),(427,13766469104137),(430,13218592357919),(432,16517131436607),(433,10041512497816602),(436,7472856573184576),(439,32397147801),(456,37031556),(458,208749),(460,1035021001272032513545),(461,8354875116201114),(465,55622173),(470,26883463817),(476,8738527338576411),(477,10527422008038922),(483,62490254),(484,22279761463817),(485,19527747515417),(486,60140233),(487,15146926027397),(488,30657319109),(489,14596632305833),(490,30654171780),(491,300133677547977454550548817028),(492,55617612),(493,3981685824983572),(494,9999035523676692),(497,63275680),(500,1163827537165161588667027),(505,33483500194),(507,2273154701307697771158),(508,31327619749),(511,4439755275993715350),(516,15970888681608),(518,7984500733469),(519,33483477621),(520,1035020967602979360265),(522,38400712223),(526,5849485163033),(528,11688991352199753),(529,20080727443977),(530,1159216176038122522757256),(533,4259153482138866821),(534,8776878598490248),(536,44849467951),(543,2818604506818568),(546,16383207118022),(547,14321487285390),(548,16524673127566),(549,16383071587470),(555,32252142104),(556,2092772303341630484),(557,33617721537),(562,12392677319422029),(576,16317849118379),(581,11970670340647492),(582,8495473412360332),(583,11970670340647444),(584,11970670339852308),(587,7984500744212),(588,15147331848340),(589,32805040788),(590,32805062804),(594,548644595755258078064148),(595,15966584522793),(596,6803526741991049),(597,15966584508457),(599,64059547),(600,8776605330143394),(602,32795871380),(604,6697630292060296),(605,29173310630),(606,13081306546335),(613,8460291593298569),(621,65120340),(622,6767927902108728),(624,4259644135578867850),(625,3176386031696237095),(633,1173419843942752261320854),(634,25279153804),(635,8142461599575702),(640,4185192337487710217),(645,14320815146638),(653,20080727443972),(657,3418941756825119),(659,23380213668425),(666,25028950543948),(668,32408182473),(671,6803734513930400),(677,1737169447210589642789),(679,32275025067),(683,31327619725),(687,28667437921305),(690,65383099),(697,31865278661),(699,1158716957748351267266569),(701,51728549),(706,28476211228),(718,23376048437785),(722,12674635349135400),(723,213845),(724,4494221992884798626),(725,4367979984651125922),(729,4115038294071675529),(731,6767926818668601),(734,38401760799),(739,7825802244214951),(740,581386830296207356271087766),(743,17074703667368),(744,63824111),(750,32932193941),(756,7331287730774537),(757,29980980287),(766,583809247125305813312029849),(772,63272565),(774,31996872334),(777,4277589541349825160),(779,8460704181212815),(780,63037134),(781,32126883466),(804,62773993),(814,4494292637438005913),(817,2216966380984048054301),(820,17136162006681),(821,2301005384989279088290),(828,17139787198105),(831,39219120649),(833,13237654558650423),(834,12673878489058825),(839,32664022687),(841,12814616116634185),(843,32810014841),(844,2254870756701671369378),(850,65399016),(854,64326293),(855,1806263412626905484291134),(860,1921998832548505221168),(868,64084156),(871,6767928959598631),(872,221977),(873,13080634409022),(882,33349009454),(883,4439967002313991318),(887,14595416730249),(888,7081983121665035268),(889,7154040715702963204),(890,203559),(891,3418323278650909),(892,14680279306769434),(893,8742592823282856),(894,4241209726851438234),(896,207625),(897,3418179659903502),(898,32124522121),(899,2995182450250107400),(900,217873),(901,7775647972893),(904,16521178956372),(906,219929),(907,3322579573783420494376),(909,8812686153195195),(912,219933),(913,221981),(914,19734845469716),(918,38267547165),(919,3537446401966641724),(921,201509),(922,17074570515112),(926,30914203279),(928,13659247609432140),(930,27952979976),(931,201515),(932,3736558609911311),(934,211759),(935,159535),(939,65045041),(940,2273262788112292355734),(941,4263158111822877),(942,33480356023),(943,211767),(944,3840672517083173),(945,215863),(946,6625596686757902),(948,204601),(949,211771),(950,21663040724030),(953,14539541818414106),(954,17137101783199),(955,17065018688057),(956,31724762787),(957,2021525393110224393),(958,2300843185038520583330),(959,7642519212072),(960,8174891275718697),(962,207685),(963,4130692411912),(964,3392910795778051081),(965,1876493624525753364),(966,6836922120737924),(967,7083676930625537058),(968,217933),(969,2593897362220654816790),(970,201581),(971,193333),(972,72327),(973,217935),(974,8316454739974788),(976,8177645703238280),(977,215893),(979,14960928038361670),(981,208745),(982,32264733265),(983,26737658318351),(984,48884406889),(985,32798492820),(990,1144938178544641069892762),(991,4259573764133779494),(992,4241138670512977038),(993,8742242753757760),(996,203625),(998,2995972832769044),(1000,1792762621681473227908),(1002,529930807683352669476392),(1003,8530729332982897),(1004,4087445900507674),(1005,2301023681623922672802),(1006,28509047433),(1008,17143019446473),(1010,31585291913),(1011,8455809222861352),(1012,33480855193),(1013,211839),(1014,3609823966124906628),(1016,8119520622127),(1017,1163855207281272557227670),(1020,32139202185),(1021,3753621661748066352),(1025,13216728019513),(1026,29046965912),(1027,54625950),(1029,2143251674633680746543),(1035,99886),(1037,3283766948358286364),(1038,17212674248857),(1044,15146924716692),(1045,7507489997795988),(1046,4294053211011046951),(1051,63014542),(1052,2236387737540332700700),(1053,23380213643801),(1056,15899748553366),(1057,16243075667112),(1058,32397153440),(1059,33484517525),(1060,7050091122668041),(1061,16515248185896),(1064,14779444765),(1065,17137495516292),(1068,13148413566601),(1069,16515248185903),(1070,13219151821887),(1073,25954172462),(1074,51190404),(1075,14959691087254596),(1076,28508236431),(1078,99981),(1080,4330505725887679040),(1081,3908425618297865),(1082,2697482941874086889988),(1084,25819955855),(1085,25682068111),(1086,8317831807539768),(1087,32132915855),(1090,2143431396337335212681),(1091,16452050296461),(1092,850137609374258180628),(1093,1108826099373922340358),(1095,8460704175704204),(1096,17144363713698),(1097,3981133779582493),(1098,26873209416),(1099,3417908545601053),(1101,28942725298713),(1103,3418735597346335),(1104,51151388),(1105,51199119),(1106,7050089782607935),(1111,8212343652946566),(1113,63037157),(1121,8601228505281061),(1122,17209454072986),(1123,14182023462927),(1124,14521590422153),(1125,28370107059),(1126,13148413566605),(1127,55388813),(1128,7048440536120329),(1129,17070934770260),(1131,31319215753),(1132,24202298039885),(1133,25677864581),(1134,2291005908501770043401),(1135,2301041625032391203464),(1136,3609646666627428361),(1137,2301059637918669050518),(1138,2300897227269826777798),(1142,16455282543241),(1143,31327609481),(1144,31870788233),(1146,12674084645129765),(1148,16452051357327),(1149,14595390725148),(1156,16039733435017),(1157,5298453700021341702),(1160,38607492),(1161,2310319110910547432636),(1163,6767928974275112),(1165,12942925922876),(1169,5666519343143087645),(1170,19253279076884),(1171,8636414237430952),(1172,20217631886863),(1173,32260014646),(1174,32244031534),(1176,16518473605660),(1177,8390123616237617),(1178,55397013),(1179,8738942885097529),(1182,1108825956162935475727),(1184,7507073504146456),(1191,26887658121),(1192,2198555455842092605487),(1193,2217905032421604090396),(1199,3392699266219396623),(1202,8742237385048600),(1224,6803526734648457),(1232,4474123382938694685),(1237,64086715),(1247,7261737586039324),(1248,4473138220520193053),(1256,4493057397591195801),(1257,4440178865802946725),(1261,24989696575),(1265,12804412702248),(1273,13765120655935),(1276,4474127651742712383),(1278,4439367835573112470),(1280,33472999081),(1283,2713464648514068),(1297,30917873291),(1300,1717586207854684814877),(1303,2051486117932719693862),(1307,12806294371880),(1312,50684576),(1316,13448829772528687),(1320,8457053698028584),(1328,4006810747158736009),(1339,32944268965),(1340,8213106028531877),(1344,16243347257010),(1346,16245759992431),(1359,1921853942472090087977),(1364,30913940105),(1372,3357088355696798749),(1375,17142341011592),(1381,55864221215),(1385,4512236522647139391),(1388,32810025081),(1391,1108825958292836601350),(1393,6992122648472062980),(1395,17142330241684),(1397,16797136160921),(1409,3419216094707226),(1426,32397162143),(1441,55413413),(1458,15972892217385),(1459,33330070056),(1462,8742249091680424),(1463,32130567823),(1464,23376050819604),(1466,16449637535366),(1468,6766951976423452),(1472,33484271257),(1474,55407795),(1477,2143214871364120891942),(1482,2092772301328890390),(1489,22580318236),(1491,2143215221273492738599),(1492,31320527015),(1495,24471752335),(1502,33484820633),(1515,4294052922707957263),(1519,31316855445),(1523,8142874722520726),(1527,61962395),(1531,13078217174155),(1532,8174203805159465),(1533,60132028),(1534,31455794821),(1536,31858448015),(1538,4294123993434185224),(1540,4259611841992947874),(1541,24202299088921),(1542,17075369240229),(1545,211743),(1546,33484826837),(1548,3981339938012698),(1550,147229),(1554,1659439785963174420),(1555,1108825958293239254543),(1564,10351220562611727),(1565,213789),(1567,8460704588861608),(1568,47270105629),(1572,13766482530950),(1580,4367659739381785620),(1582,6697284814273593),(1584,8391709441565),(1588,16042431721685),(1592,8596275589309988),(1594,14594338750485),(1599,75405),(1600,8597237661983781),(1602,17144227412181),(1603,595841864648240012910748825),(1604,6676542143001),(1605,39922315),(1613,3418735602055705),(1616,3419218116632590),(1620,6768549330758798),(1624,2199871742325576218),(1627,5850371461504555),(1629,3241090911319065),(1630,39922311),(1638,6697279019576879),(1639,2208571672935683616815),(1647,16800082392228),(1649,8775229331048584),(1661,5780413017504281),(1663,32252114968),(1664,4494255868762229910),(1666,12943198595120),(1671,26893916232),(1676,32798492308),(1680,3392558803611570697),(1688,15965241819177),(1694,14317584990288),(1695,17063662074908),(1697,27693751942),(1699,2310264362924567262387),(1701,8390129952855210),(1702,16452051345033),(1709,1533938094539289620),(1711,8741766837915785),(1714,25281777824),(1716,16515248464424),(1717,2301041378054323409558),(1721,32798492832),(1730,2995971356899862),(1732,17209721459866),(1733,4494186877221950114),(1734,1178151740606210692957338),(1736,61180553),(1737,22860613667),(1738,8599304377770032),(1739,16791489300528),(1741,2143215012239865051183),(1742,17136959694984),(1747,14869216962696),(1750,27017947271),(1752,4330504081996009481),(1754,6697974966025276),(1755,6697279020365367),(1757,2995971363192349),(1758,26887657097),(1762,22053726269),(1763,16799277074540),(1764,25276006548),(1772,16386965430833),(1773,8175715096754217),(1774,4088064374488601),(1776,1108825958294313782799),(1781,8597241179697190),(1782,3429009950399815209),(1785,64084191),(1786,17143947683481),(1793,6677217972756),(1801,1811173830294194124847),(1814,6677217972761),(1826,17136699139225),(1834,19528694905364),(1835,20440229001),(1836,55650955),(1839,2309849960702909694616),(1840,65134784),(1841,33484804777),(1849,64067260),(1851,4131100573209),(1854,8670639898856598),(1855,2180469704806582484028),(1860,17074673992220),(1871,25953123993),(1874,2199422119911302156368),(1875,2994802723142169),(1878,39131786),(1879,20079519484420),(1880,32528492181),(1881,8811378329066123),(1882,19662106279450),(1884,65392853),(1885,11969363722921492),(1886,8707407369032345),(1887,10915478741216793),(1889,16861685962389),(1890,16661983364258),(1892,25028950542379),(1893,147225),(1896,31325260429),(1897,896327513970438060570),(1899,174877),(1900,65392839),(1901,181077),(1902,13834129845384),(1903,13833189533832),(1904,24202295917081),(1905,8425243860378778),(1906,219935),(1909,4494186326666609826),(1910,17209454042763),(1911,4511425704489727115),(1912,12185801661065),(1913,203557),(1914,3948292176103945),(1916,32932193938),(1917,65383060),(1918,8177095005516424),(1919,8809175004832915),(1920,199467),(1921,55675557),(1922,52529829),(1923,8777776389260450),(1924,14593535063701),(1926,14868010840724),(1927,185137),(1928,16661569169067),(1929,32935062162),(1930,4168341099096118404),(1931,25005965375),(1933,10387094950403112),(1934,17137095488148),(1936,23380216818244),(1938,55650951),(1939,2227092307909439729813),(1940,17131724417160),(1941,32262643758),(1942,32529540754),(1943,31327619716),(1944,55658133),(1945,25012299413),(1946,31319215759),(1947,40026002959),(1948,1737062235410834150415),(1949,4349789520527447690),(1951,2818879385774088),(1952,2092913038010362900),(1953,65383064),(1954,9998695289338394),(1955,25146769567),(1956,9857679692672008),(1958,8777501774025392),(1959,33484825289),(1960,33483494071),(1961,17135753573012),(1962,13288140005535),(1963,4530109155565733026),(1964,17143552896681),(1965,17132664728724),(1966,4530109501844050594),(1968,23932512403),(1969,47270107673),(1970,63810236),(1971,146201),(1972,16593129939120),(1977,3416946066076180),(1978,31733154491),(1979,32806896315),(1980,8777913827689634),(1981,215833),(1982,181017),(1987,32812422876),(1988,8777501774012585),(1989,11758256690334734),(1990,4493834345506768034),(1995,62496963),(1996,12944407090330),(1997,2198555242800705986090),(1998,213819),(1999,8811305308611754),(2000,17068244107304),(2001,2183901134749724692),(2002,32132906127),(2004,14661852410516),(2005,33612203674),(2006,2310192798877575644322),(2007,19528694905369),(2008,25146769038),(2009,9998210889430041),(2010,4155611591496223),(2011,8777914769573026),(2013,4087235848452633),(2014,13219286302360),(2015,17143962128088),(2016,65398935),(2017,65045038),(2018,45665790493),(2019,3418323278641678),(2021,32935873156),(2023,38400704026),(2024,9857679023157780),(2026,4494256488447059094),(2027,33484826777),(2028,19526673773588),(2030,3392698029271178791),(2031,11969020535539732),(2032,4493904851952564386),(2033,6203878410051113),(2034,2713461426760724),(2036,42159861277),(2037,33481125529),(2039,17279518606498),(2041,4265431901958173),(2042,31316855437),(2044,31853726345),(2045,11424001565),(2047,2273154701721233337481),(2048,3392911074173196425),(2049,31316856463),(2052,11565310218886),(2053,17144231355081),(2056,4439684908055106198),(2058,17135753573000),(2059,13078217176217),(2060,10351428197436934),(2061,16513107279896),(2062,174925),(2064,19657938711054),(2065,19253279076872),(2066,4403621339513583778),(2067,17143552112802),(2068,14321487286926),(2070,13081841052814),(2071,187241),(2072,16592989691590),(2076,36544778832),(2077,19254487038489),(2079,4087720777363990),(2082,13764333998724),(2083,17142474166916),(2084,33484300969),(2085,16589230019214),(2086,6415673073930374),(2088,36543160334),(2090,4186389445971357828),(2091,8460221263743112),(2093,38401764895),(2094,1737170469836129591343),(2096,11566520275590),(2098,23034067988560),(2099,16042700419222),(2101,47270113357),(2103,2183161437765279773),(2104,4494115958587740834),(2105,26749511816),(2108,28493292685),(2109,1736990112672209195556),(2110,17144230531737),(2112,16864778488461),(2113,33193800340),(2114,8777492768830100),(2116,7444245411029359130),(2117,17133872687239),(2120,14868010840712),(2123,32939020485),(2126,38400704029),(2127,31862131332),(2130,17281662946454),(2131,1736990112672211292710),(2132,24202297252425),(2134,33483509464),(2136,19253279078937),(2139,47270111824),(2141,16587347818665),(2143,30657317513),(2144,19526681901594),(2147,61164169),(2148,9857682921763350),(2150,8495679439986857),(2151,17143423148713),(2152,61196988),(2153,13288141057712),(2154,3500820990655270020),(2156,65035292),(2158,3418941748950036),(2159,17140997254809),(2160,6330125138452),(2162,3527677907597695446078),(2163,6673179359764),(2164,25953136304),(2167,10527832438758440),(2169,4367592539003115170),(2171,23380216818196),(2173,16517133811766),(2176,17143548964505),(2177,8213862748890262),(2181,16586673047692),(2183,12943195455636),(2186,19662099986969),(2187,37033097),(2188,32275014287),(2192,19735516558356),(2193,2861375151289443315222),(2194,25543392915),(2195,2861373216079587585045),(2196,33350342356),(2197,8176613290488468),(2198,8809381163263135),(2199,185125),(2200,27686410886),(2203,8353908740159153),(2204,8600134121500818),(2205,8600134121514648),(2206,25140999832),(2207,4512130080474495138),(2209,15147331832453),(2210,8495682662785167),(2211,44898948),(2212,37558916),(2213,51715725),(2216,32932195507),(2218,13425310233113),(2219,17075645567670),(2222,6673722522137),(2224,8738530559813148),(2225,30659676804),(2226,4263158246033437),(2228,8742248285567144),(2229,7983292773917),(2230,13766481484425),(2231,181009),(2232,12938083881532),(2234,2180469704667532916784),(2235,21649759878),(2236,3392910653373043239),(2237,8316453934666884),(2238,17075377129693),(2239,7048439730082438),(2240,4330926289629263912),(2241,33337213025),(2242,6696445660651049),(2243,4259644135578883748),(2245,33468270233),(2248,65383108),(2249,8460632372908230),(2250,32530851479),(2251,37558921),(2252,32931145362),(2253,7933278745),(2254,12943195449400),(2255,28103232137),(2257,14321487269511),(2258,20079519484425),(2260,32122162831),(2262,7261197359677480),(2263,11566095552542),(2265,19529358653972),(2266,32126883471),(2267,32132126375),(2268,10351839440555526),(2269,20218434833935),(2270,63037151),(2271,114319),(2274,29980982970),(2276,15350261967935),(2277,22565638172),(2279,8774124707282998),(2280,58556577),(2281,33336360988),(2282,3826102565609973824),(2283,63291068),(2284,16455271796358),(2285,31316856454),(2287,24471752329),(2288,30914203273),(2290,32125833383),(2291,33336361006),(2292,17074671895068),(2293,33348968476),(2294,8457467893940278),(2295,20493045880330),(2297,4331880749499502729),(2299,32807696572),(2300,8672011197443750),(2301,5282448598629926952),(2302,31733954748),(2304,65134638),(2305,8738943407521850),(2306,17068248825914),(2308,17070934763584),(2309,8319617452302500),(2311,13769690358336),(2313,31865277069),(2315,50684064),(2316,16587347284640),(2317,15693991201412),(2319,8176613288129160),(2323,41492101),(2324,3418941755776543),(2326,13766487773828),(2328,32397163708),(2331,32927468164),(2333,22963063396911),(2334,474788352568642395183544367),(2336,12522136562737),(2337,11565310743172),(2338,31853726340),(2339,3842111726177807),(2340,18706885271071),(2342,4511883240118263450),(2343,4440002324123460246),(2344,17005571305122),(2345,32529540757),(2346,21243959942),(2347,8742248280051849),(2350,25953391264),(2353,21243959945),(2354,6415673073933960),(2355,2051487103507484191878),(2357,32927468173),(2358,13219129228831),(2360,7050437433840772),(2362,6624359466688554),(2363,3970782154280478853),(2365,4169151857939541654),(2367,11553609112604),(2369,22455852682),(2371,5922332856618116),(2372,4438310239204883606),(2375,1958964513591634729536),(2377,32927468181),(2378,28505897092),(2379,25550747299),(2382,7755433907398788),(2383,13693736313703942),(2388,16797136145044),(2389,42807445),(2390,25953136288),(2391,19661164658205),(2396,17075373451475),(2397,33350330563),(2398,4438310239204883609),(2399,8458018991940160),(2404,39132813),(2406,55405747),(2408,4438204754808360086),(2409,17144227934409),(2411,4367733418495402661),(2412,33481150168),(2413,7984500744217),(2415,32931145365),(2416,16523997569703),(2417,6677218491423),(2418,32274994855),(2420,65383095),(2421,26282950192190),(2422,8777846451187913),(2424,13835339641494),(2425,33476149947),(2426,16519568335424),(2428,8140671665646738),(2429,13214579453972),(2432,3241230900935193),(2433,17066897736249),(2435,15966583996457),(2437,30917873289),(2440,15693991201417),(2441,30914203275),(2442,6274233598238249),(2444,16262658077),(2446,55388804),(2447,31316855428),(2451,8178604278108836),(2454,33348997160),(2455,31455794831),(2457,17074686575144),(2461,17074683953182),(2462,33484298981),(2463,61978811),(2464,54077071),(2465,16518457089065),(2466,33483240145),(2467,8777432517937288),(2468,11016496293518),(2469,27686410889),(2471,7614145052089997),(2472,10505161318092839),(2473,7317582353863036967),(2474,22588495497),(2475,63289531),(2477,32932193927),(2478,63275710),(2479,16593533641416),(2482,10915271640109599),(2483,8775501783052946),(2486,27699004047),(2487,17144220045977),(2488,19527755643418),(2490,16656067552917),(2493,8776879538801800),(2494,32273441417),(2496,17132664727699),(2497,8777841881485974),(2498,38398606874),(2499,4088064375798298),(2501,6676138442269),(2502,4087236379032089),(2509,8777502049788073),(2511,17143550546585)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28220,get4 s28220 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28220 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a8cbe2268cda572a432057a176555904611e807a43292fe4cb90c624b830206f824e7818c1e54e504703284ea5728d920b58cee85d955605795aa32f8bce570843e7f08c3a1de904e23899221e29045572c2d603284ea450908a4bfccbe4bf95c33088cbe4e2d38a23a52ff56a9fc255a8c1e11c847a23a807a5009445422d32e371931921ccdc6410475b91b97fa49342d786c82d6139930d0b5d5ba13a8d9203282d62bc955685d42d786c95ba56d84ea03282d611e875a2c98c22123a6960ff475b11e847201e90ca13a8cbe36495aa0329fde0518d9a047a3ae2828a5a8b1a2524228b0a33e8c3a33288e221c92fe4f495c21d653d34e48d364f452ff4cd939e91e938d0b5d5ba36480ca3ab92fe2a28b1e2c8a2fa0b554df1bf83010b5cbce3648d9a7ba8a2a2878426537833a0088cfa1d7876a570830204082d673e55c3094824626752ff032843e2f384ea32f95aa30e88e221e9e0a4bb992255495c229691f64bf9895570cd9a7ba9fde00e842556ee3a656dcdc636e93bd56ac3220ca8471568d376567cdbe4dc55772c39fea98f847a0079569450d14241055676c09af620d9af9537e36a10f92ed13ac0ca13aa37a8688b0e36497de2e88c2a2a78bca2f1847211e9b1201ea46e0f494de33e44eb0328b0e36484ea5599026493956b0ca8bce7f0502740984e640b55674c384e686c530f5d1930d13ac4ea03295660328c9611c847a0f9807a8a49109559cc963ab83e610f91cd3abc4825578126051800e019a1761bea09913ac4ea2e08eae8e9509f4278145557c4722f3a415537d4de5509331404cb0e2a744eb40484ea93f54470519446550555b7aa9fd60c0555711c8bce90586fa439554301e843e051811e12351cf47397b954ecc9689588e9427c0660fb50134c684e64be423708d90126ee909d549cfae47953234c883fd0eac3aa0de83926e943ab6cc83aa6fe550f7e1a3cd53fcb1e3554fcf3f384e69a14fcf3f394b953ddbf620d9bf1537cc7a323948e8679d25535cc7a3239d25531cade5b6548f31e8c8674b543b2f3a3ca989a1a6109538b276a159123c48e65f848665c52ff12698e5123c48e79c52a75f0848e60351cf0619925442cbd261781825f050e70fc8b269934eff50e9955122d10a10040cb43980ca71d9c7a311939a473848a3648cee78193b271a878a63d938a9358b8a0dd8efe71c51e745f8dc647551cf43980ca71d9c7a31193ba43980ca71d9c7a311a3d1439c0ca63d90e632c9fea12250e71228cb20329c7a0dd83e60f498226f390df63d807a10f8146702811643947438c1917636e91e512ad0c60b68491032d2661d08cb203293264c240cb03287424738cb211e926643792661d08cb212291ce0f384aa4cc51cf1d08cb249991ce1d080ca11e92a60ff875e1da92ee04cc1324bf548b0d687194a9c74232c92a551cc1329414743122a18e1d053c3594966a58f9c0659c52634dd8dba4f044ab12a9c0212699b921bc13202b47434988742032875e1da92ee801926621b54079b6931f2138655498c74203292ee80197ba63999060e396f121bc656213a6da4bb465719597b91d0c48a0f480ca49987424ae92ee498875e9b6884e4cc865661a849e5ff474312283d22b780ca0c88cb62e18b5a78287421d7876a5f7926623a8a5e21392ee21b82da4519fde6c4865661a97fe616849e47d465764c992e19598e54bbcbea5ee4743032848a2e19e0a64187422d68ade0c893664d890427f78d9a2968e5e2c24beb05e9895032d2ee32c80ca122926610fa32e2fa525b496956925bde0e7bc8d5625b8b314bbc0ca122843e0f992668cb929e124880632d933102ac10604389e202a51cf50993092fac4924cc40cb122807a499843e501814604784924cc8cb251c92ee2e1931e2fa943e13f817a0328eaa66e997237a91cd0f0c3c20e39bf951cd4725ff838b0e2984151cc38e518c3ba6f7545b0619af9515c7de3bf49135ea9796244972550fd80e61a97fe12184fe3aa8ea237a9e029a84beb49987426109ce27379bde7058baa1278b069a98ef61ca8be22fa8ac222a9cd27979cd5501c48a01e9406051802250983768ed543b05e97d5509d42661883ba73654270f083be6105407122807a10f814604784924bb8492499848a0f48cb24cc53f7603986619697c14f4d84205e9995124df36124848e66e5393618817a66c448b12092aa122532b71c83b2713448b4ca9b5612298220eb9c4d4dbc38a6df532b4ad93294d2d34a5fa83c26e9534b0ea83a6618532b122932a5fa83ba6df532b12283a60e898414c9c4e64cc466383d83a60de97fd122c48212286624aa98214bfc2da94152bb1da92364dd52b712092ab0198f39487c8ce55851cf127a371437c952498466312284721208126198a22e61a4663499848a11c84820498146012806601f97ea61990ea2ea8ac619844ab12784aa65c4e2f2bf8d361d08e2e78784fd313caae484985a5f0831212a8e663a984fe1d09841) (ReplayFast.packedGroup 6 0xa7d30a53881ce29489a60a79dae247595f61e8d921f084525c8a65a33b815e33a994a350994e5d1a23230c987e221a69d653d30a53880ce534594b5c898ab520875212e947f5e5947d61ec7c2144529f01981463648cea04a9b7a2d79fc27f78bd935ad02600294ba36f94b51f0c432114850a1f08d6a3268d9233b930e6224d6b1f08c9a4c396191f0c50a1f0482354b800a4cb47c361e929e32a8c3e3648cee1718822019938a05187c204a8d6a2f6529f61e8cae2df8d9233b929e5c8988b409800a52c94b603394a961ed60a543586f23d87fe28988915c5d7165fe582f3f4981f35589da04358072b7987d477d30e5c891de6c890455fed7fa74b8c4674c57175b3a4ae5c557fb3148c6a74e57b3019a4595ebd53e31d9baa6ff837e73757ab487954954fd53e735574714097465e5cdbe51e578f2c38c3230a91662f2a05261f56bf14094825af947d5dac8f62d7a68d5d1d2da5c9c75252051d36fd9c2a12d9d2945ed77a82283f944ad1d23719179236c8da44a57235c8a14e6f757235c883826909b7d5c8d7ea0df98415c5d7163119baa6ff838261957177009bae0e098695bcd6f27498c6a74856f331d8c8274b56cf5b39d2a3119d255b3cc5e31d9d395b0c0b26a156bf1d492d9587d80e12b98554c3d30e5879cda0df9ba55aecd366f0569b2b09699550cf9e3e99e0277990ee5509b4670b83b60c455435508cfe6eb9e6e65a554374c9e6e66c50ef55098693d8c0b2898482351190ee2089d1a7479dea616482351183122b38e761ca8f625a69d2e1f788215a6cb327649c3512ec4ba5a656b37ee9bdd5a8ce0a32683ad2aecab22ae9ba9131d7c212c980d12ec4ba65c84ae65f44bb13184ba6f1569f1518576688569b6699bee12c9c215a5de9e093810d5a2db466cc84b265a561f587930d51de1a27ae545770b84be7414f63619986a3d8986143bdbaa6eb9ba65fa94566e743af0eb9ba65fa83c66df43af5a283ae0ec9861435d47637194791f0cd9233a878e0b587c243b8dc643556934018eee18592995a2dcda0ed98415a0dd3270b84c266c567f2878a2a778a3be8f080a6041820e200a4f51f0c7c27f0561f0e683866df561b5b39f41585d1f6639561364c98e612d98ed582c2d6416d2da43d9059411d04664b44cb64784ca64c55ff2bf9555511d4465c555fb22588e9572c75263255c343d98c9511d4460e1839e5fa482374e9d2e6ea9c326199bfe2ae88214f1d3c66da55572ae83b68fd8cfd550d80e79b97c154ed80e61a84c25f054476e998620e09bf94ecc8fe680505b4169a914b6d3b24b69c0212b9c354ecdc2274384b66fb538b8b688e29a5530f6fe9b320ec9bdd4b6c4ca12f9bc52cccbaa2f88f622b19ba5216c85a23a47c37bc8b321f087ca23a51f764c84ce625504764988366484e9379a8b1a8f099b605f98650c7dbf65ff817e65c42d70b59c026f184c265c42d70b597ae12d99b90b5dc36133997d053c07a10f8146702811e2eb8e9266040cb0eb837e608a3c26f3405f053805e34a82d671d80ca0c79c7231a93ba3648cee3718b0a411977a2c78a9e11c847a42c9085411d20a07881ca684431f05380ca0178b0e2a7847255d814e0328b0e2a7847211e82d60178b8a3648cee8409c6a0c791f5053c05e0b580ca364814e4c384824369045053c05e3648cee4b68c3e34a82d671d80ca2e0814e71c90b263d52db01782d6032914236490464b6930f93598f54b6c0ca0b5805e450904671d906671c8d9233b8c3e34a90b24e284794aecdc64e550b30dd8ab210f9c0a7648fa63e48b4a2cf87d62c0a1026f39c6a0f387de60850474199c723648cee11c956a2c98c226f3a2f241150672c38b8255a9085379dcc623881667bc405f0b59c76032805e379a1b28f58c6a31d9c7271b8b0e531a2322a79065379c0ca0b5805e11c9c768f58de62a750670f4a0b93abc3826084de72c3815731a9c71017c05e05581a20b598f5068e4d6364415711c848204982d66d5805e032930e051800e01998220ed838271ca3b26f3405f06895ba0b5a1b263d82d656a80ca01e843e01781467028022047998282e84ba055815a2c9837271987024b6405f01e90ca3648af230f9c763088c1e7f78aaa7d6805e3339c3d0c7c07a0f48146047a0b9068c0ca56e814f3ab8471017c31e7819c6a2b0876e01e843e0519c0a045811e72c9d926609a123e9814e01781a2379504730f9c761209b561718ac671a831239d872a3d58bee2f8883629b9c6e3259c722d087d623a44eb05f99810b5c4ea5238d9203282d6419904642c930a421956a2c983aa91b806e50950b30b584ea5238d924118cee33a93ba56a80ca37195a21d7955642c847a4ee8dc6568933201e92ba55694462c9954142cc75e4ae93b24198bce2a79ef24cc8b265de83fe48281e242c81ca652849a681504713a948e8f582d741182d642150278e592f90b5c2d641180ca40984ea4e2ccbe4bfd56a3089389411d5aa36482d60328cee)) (q (ReplayFast.packedGroup 6 0x6181560a741871888157523815671d404f061804a00a822a01345c76ac998243c9c6508accbe421822a0e0801e4bf422b3648cee32f84820498146171801e55a8c222c88859013c04a12e802a586804e5ff9bce05e9a9265ca28a9b6875d013c22a00a84ba012804e5868ac2025817a1da875e2fb8aee2a599b52fbca964bb4aef30f843e2a593924f4848e4454ac3013961a61998622ac8c3e1da875e6108d3661397c22a5e28a9b6422b00a84ba061961a012804e30f822a05e8a950c5de360c54a9732f8c3e1d7955e1bf9f4a66c996a6658b02126cd36555422b61984721208126017800a1da875e1268145013c05e364961a30f9c766089c722ac8a969499a122c080961da9c4e34d822a5398b3e56f92422928f960be8e024f68bee0134a9736484826d58cfe39d8f562bb91e9061c04a12e802a32c97fa3a984ba188404b12e802a0129bfe6f38c7a0618f0a188418700a804a5ff9bce2a58c960619bf52a5c04a700802a6ff9bce31e97fe12e805e0028a962ea817a65c98e68a59bf210f8ac23ea9bc52a5dbfe77a9b31012c4ba00a8a960128f0b3a98b0e56a8d923388cea4218bce1fe95693a9cbea01784973648cda33b94e2292a3010a7cd9233b8cda0a794d9012c02a12e8a96012957611c8bce1258c9656a876a1d7955e1bf8302403824d125c05e00290ae419404b0128a9612e802a125802a32d8b7e30f8d92935931e23a44971258f092fbc27258144970178d9233ba52605781ce684404b00a84ba3a98cb61208aae11ca28e01284962fb98653a9d8226d584723a984813c2d7ae3644a9712e802a2a586222fa8b0e8b44beb49991de71d4a973c28bea3258a964734beb4378f0a30f84ba00a8a96586875e1da94062fa4a977fa8a95437cf0a2a58c3e12e802a017800a4378c964738c3e017800a01e843e121d80e12184fe3a89e028a493f5437d7ba10f943d3c2c02a6088a9612e8f0a63d8c9671b982201ea29213a4f0b4379c793a9c05271d812630f814601f90ea77a9c6a39c9c7a3c28c961e49c6d2a5c02a12e8a963a99866120847204981860519d2632584953a9c02a12e8a9658692ba1d7449b01297ea2b19d5e3998ea613f849a46d97c14aec02a12e961a11c84828a3804a01f8bee1258c962f3a30e1bfa44e2f44497120807e1254bef30f97ea6168ac67578e761ca8bee2f888362ea985e32598692a5c4721209c4e6d58a968a3439334f8d420e44eaf3ab9b550e4dffe02a438f5d383920e39861477cc4671e511f6f394625ff44bb44784ba47797fe00a9bce6f783be8639bf9477c02a12e94626f344bb447802a12e83890e5e526364438b0e5838e0e243976088396713511f00a911e6f39b320e89bdd447c02a3ab936e6d54eaf0df837a713480f1988eae6d547fb3eb90c112ec06e0e0e46e364402b12e92ba3648af2988838266392ba12e8d922bd8af20c897de00a87fa9969482338a68e5da87520d08d3e0078f7a8fc946e64747fb00a98e664183965ee44bb12e838266388f600a87fa20188025fe930e44794fe99647fb12e92ba0e0998e23d8d9200a97265c8a65a3388cea9a287fa5fe8d56345911d1fec47e0ca8b5e34f8fae108a3f251b9b6912ed2ba0e0998e36488f633687fa201930e12e47fb336972212ee65a33b829e057439f6ff8c766fd438366392ba00a8d9257283822bc842a1fe8c322bd90460e796f2531978e61f8d42221a622203439f2bd8c322bc94d25ab954a12ea62222198e667198060e747fb5b392da5ea99250e0c02a364998e0e0911e2c78b0e5bc930e1fe94d233b8d5641189da84b438300a95ca66396ce1fe92ba3648cee05796ce663802a6538d9233a8cee3389f2e5b3847e0ca8cda5f7930e54f91de0e096a62698f5a8b58b5e3de960d1fee65a4c397222e787fa41196af5ab8db65a959a369c9a920df9ad9572c02a57292b9663c50a4ae598b0029209422d08a795800a36f952d657dafa31d9b01652d6f25fdd0465b6d6da4e652bb4ae85115b6c00a59443835b383824e652bb5b6842a4ae98790e0d0460e097f685f52bb4ae8c9a4c352bb00a994a4ae800a6578cae2df91de54f9a1e235964d4aed1de4ae9365652c02a652995f32a930d652d5ba0028cae5d190466c8838363997ba0e098dd5b6d6da61ecd9258697af33b98895b6c02a11f8d925c596d95d1d64e36d96555b6c02a4a796da5d18c9a639839f5eb90f6587839e40557af6bf839e5f557474a7905a5b6c02a11f8d924a796da5c5c06e91b56db0b58c9a3279b360c7839e131529f364950e4228cee002952a54b80ce548402b10c80291f0d67200293b900ad7468cb8d92336987a1f0802a996948233b875205784ba5e5829d00acd925d1987a11487c25b68cee057994a12e93324c38d9233a906e5c597ae4a7802a45753334cc95620339549652d72661e57178f9978d5b6d72612e925a5c591665b6930d5d1c7c2114987a6528d9233697229968cee057995e0a7974688c96f1) (ReplayFast.packedGroup 6 0x132c3e64aa44c73eb8aa27f0414f12b804e000802a05381568678185053c4ae0138002017800a00a837659483ee01e843e0518486047814e2e2a08e23d8bd28ba44af730804f000804e00a84c612b837613244cf13398f5132ccb211e8cbe6a68c3e13244cf64a992e625a2e22ac984d132c4828cf98f6648992a625a2e249e44af00084ae131c002013802a2e184820f984ba3258c3e0dd88ea213865671d982271e8baa1cc8daa13385c512ed1ce63d448f71d98226609c0a71b9c6a3d78f061e4439f71d9b566089c6e71a87da3b0404f30f8002017800a00a83760e7848e10f84ba001a28a9a54007012804e13f8eaa3a88dea78084c63d799b666ca3de2c080060d444c770b925265f44bb01e8c3e017800a0c5e292053c07a121804a05383164e4414f71d814e2c09c7112cc00212bc3fe00a448f00083f200a439f0e7807a8a4802a000843e2e08b722d6804a01e805e00295aa4329fde3668a5a54da63254a448712198210e7c0024ad82290a7c4ea71b422b00a80020fb40f33bf9ab1016de522669779000c02a140805a08a80023df829e6fe802a3649bde6a48d360c3834e5de8cee75ea12e23d9949016c22a000802a6a4830e1149bde6cc83fa0928576681400300a8502000822a016843203c405b000829e123842a795805a08a802a12b98ca43d830e03e80f61329cc20e7917912bc02a08a800210a83f9123c05a0a7800208a9e5664a91f6632830e123a2e20d3448f5de839f3458a9d0d3d2620029679016c432000c22a016839e00a85020a7805a0009e5663290f664784ae63b405b00a8502000822a01680f364b8c6a64a405b000992e0a7802a000822a0dd9e566cd96b22c08ab234d8b3e3e38f2a0169d9265f405b12c98ed000c02a14080020a7822a016839e0d39c31016c02a08a829e000805a047814a1378c6a79587c2123889a8a581923848f7685b905a21e88f205a80f227689ce0b9448f31a9e5611483768cb848e34990f63c29b4670a88468978d09123c4c6795405b016839f5bc90fe5fe405b795835640540030a7822a00a800266d8502114837670c9d2e2c098723a18f5612c8aba79596f223d87d62d18d2a372400300a8502114829e08a802a0dd80020168c6a2c08ab2795968a211805239c8e76380872a3d584ba2d0885a3a0405b70b99b22fb9ba5000c4de0dd839e31a8b022ac848e795968a5ac8d362cf8f8a3e386663999d5e000805a80c85ea17c937659c929603ea57e79f448f603a48e5f0439f6189b366e98066736857615e85463729a4a74d9cba06b8cee07a435743d9afd0c7c48e61542d329a97b90a7c50600a422b0a7831e00a829e0d582d20f89b320fa97fe6ff837611f9bc62eb822a43f839e14aa29653d422b00a829e6ff8356141822a3119c010d5c50200a42d300a829e0b4431f10c98e50b4c3ea5ff83e26cc80526ff837628d850639c8e025ff9972024831e2bb9a910a7c2d20a7992d0b4c02a0fa829e61980960f89baa0149cde0dd8506140843270c82d266d83561689d262ab90fe43a9d3a3988b0612da53d168db0243d9d0a1cb84ae237952d0d5c29e00a83e20fa98666ea8052141850210c9c320b499b60d3de5612b9d0a43d9b010b4dbaa0dd8f5e12c9b8e3988dca33b90ea2e2a1010a7c02a0fa83e214185020a78c460b4847e0d580960d38ac230b9bae30b9ce214083762118e6e3b49b0643d830e7438226730872e1688d2a18a4c2f2c38c2d2b0c3e2141847e40496cd0d3ca6a632830e637822600a8376014884639c8e022b042d30a78c4631d802a14085060fa83e20dd84320b48dfe0258ea643f9bae73888466c18e6243d86664b6834e7434ea70258c760f8837670a9cd66e88846398866665790f64859d0137fd85e43f98690b4cc7600a83760b480963a08aae3a98f966e7996a6d180563d78dfe2bb4f9702580522118e723808aed3a9c3766a899562fb9a713a0dc2a66b9ba22fbcf5e39888450b4d7ea5f0980e6178f5e2ab8e620c498590a7c02a14085060f8829e2fb85020b4a19e73042d314083ea632830e0c282d27308b8a7948d9219097f52fbc47e79590125854a6b649817e625435740498690a7c02a140850610c822a0a78bee43f814a10c85061409e560f884de0dd8e8243d830a3a98f0a6d19c222b188461cb85a239d96720d5872a29a88ce70a4f0b12b8bae6e6852a8a59cfd3a9e4ea12b8ec93a0c376349da726a88bae14aa2965594bef79583ea131d61e123d0f65f5429f00a8506140843279583ea0f883765a2829e1318096014884639c8e021238aef0c382262b0c0e6216c7d623d429f2b1850279583ea0f883760a780522118e7239d8e021ca84ba66b84b270a44bb02585027958376123830e08980e605f8d262eb997d123d2be655429f5fa985e5f0980e2b184b22eb8f5e4878e8108ad60a79541875358ff671d404b123a0b900ac02a0128d925c592b5013dc766f39c7271399827028ab25ae404b00a84ba012804e))) (q (q (ReplayFast.packedGroup 6 0x883da364830e7308cee1218117792a115039c50600840bf0c398c9008c00201480e697280e600897fa0148512123843210a992a63783b2641402300080525d4a3b600880ba02f91ae2c680e6144811600080525d4a3b602e9e6a10c8a6a0538d1a61b8a1a224414f2c6a2d1045d86a5b496d636a8b926158a7a1be8425039c002014842a14280e65a88b26586836a00b9569039c116030805210c850a039800210a83260eb961a8139889045c05210c850a03980020c98116053947239e96c229d8a862a28a8e9979e8e0c39fd63648bfa33e414f0148432000814e8f097b9053c50a0148432039811632b800210a8a862cb8b2a0d7814e061801201a84267d8830a6e4418704180fe200820e8528d9a8eb8a0a93d414f01484325ee4117000805210a975e8ef83625b5986a5b497c202e8b8e08a84d261599520c389e20eb9619039c00279a91ae32a82d1014c002039805211f83ca2c9836a0038381042c10a35540e7000805211f83ca03997fa045814e144848e01481860f19905061c05264a414f000805211f83ca0398116142814e05280c261e929e06183c67389c1612f9bb63b28309061dd320d59455053d87a4a796820f184e1045c002014847e0f2811605385125548a76988414f01497b9045c002014847e0f2811601b955229d8341045c50a045831e4a7411754e929d039c002014847e0f280938ed800e98f405304580021149baa05383760f683d6141850274b9cde6198cfe34d805239c8e763808f56061831644399b6216809203982260c39b010c5dd2e5bc9d261f88b49061dd2e74e97fa57f414f000849a04583161149baa0539d2e5fe8512061848d053c45205380010c5c0020c58e0a327a3526199d2605f99b50c5c50a30f84526ea979e5e8800274e831674b8cae2bf831a6199de25eca3c28ef820e20097cd0c5ccaa3a49d25061c3b2737411700081162c981861408315045c4520008186140811677897b28f0a3be277820e2cb8b2a8528d9a2818351045c186045850a5fe83ae123c5024c28496996418704580020618e0a12b851213283760f280b244396f21f084b21238d25132c4ae000818638281161328d927308cee46f44cb0008b2613244cf3cc8371132cc2a30c9cc22f29db222344b360397ea618985e6108bae2b18d3623388d62f9a05e2d244af1418186000849b2c983173cc8369061c11600097fa06185120f283d60c59e560c784ae6bf9b0669c9ada2bf849912bc0b2123c30e73084877f58fd20dc431f603831e61a43170458186000851236483d60f297fa1f09e5654e83162268cda7308cee388a16e3db8b4e79095425a643170c599ba05f9d290c5c31623399ae1309c29061c5060458cae000818602c8e7a4e28f625d7a4aa2cb8b2a1148a5e08783ae58693b2622431f12f831d061c11632b84de00084520619de25eca3c28ef806659f820e200a3ae366835328297cd061d7fa0008f3206143172ea835213099b20c599690d4db4670b83170ed8529061c1860da8afa08a831674c9bae0c6d5560ed8d2a58643170c599b265a83b677a43171309b4670b955634da4e908ac3ae435418743b986a3a5872a2cc414f8ed800e008a2f5045c0020f6802b3cca3b5001c72a764400300198e60019bfe0009bce31e805e002802a0dd818604583f210fa32e05341870c58115053dbce6f19972012a1de196411700a80065ff80020fb807a8a480060008f11013e2c63664007000800611e804e30f8bea4048155013c002001847a013814e254811612c414f0458002001802a0dd84cd045c0020018482013802a0f9876a1d78116025a6da21398f6473a23219541170008006045804e120802a1da875e9b6884e0f998f64738c96195411700a800200184820f980974bb98f5015c11e4c840070158002017800a00a83761328156001800200a805613283f1015c00200a83fe053804e000805e002802a0dd822a01e876a1d7843e0618aae05188f6045811e1f5804a431830208980960158c7a619817a66d40570159821025c486025805613f8eaa3a88dea780835229b817a0c6997d015c0967029c6a66080563d795c5061c002061822a01e814e10f8146047804a44297aa71b414f000802a053805e00283160fc837630f80050c5c0021328029053cc3e000805e002802a0dd814e0fd843e01e8315053c02a2e19da2013800256a83765f7a3ae0fb807a10f8146432876a1d7811e04a94760129b124319cb20c0a0e60538c9657e414f442848d013c002017802a013814e1209cc212b83e60558d921f0800a13ad65233b84c7033966912bc04e0539cc2000847a56a802a12b8bea0558bce2c38b7613144af013814e730800200a83fe017800a594848211e95aa2d88b8a78290465ee88e6213805e002917e3648cee55a9fc259a8ba64389c6a3bd9d1d053c00256a802a12b814e13a8bea05583e62d88b7611c8bce3eb8aa255a44eb00a8002017814e002837613283f2001c43e8cb8005) (ReplayFast.packedGroup 6 0xcf9bcd0c5c156067802201483160f98b8a0dfc37e0004317008a18e01483150dfc46a23d84b90c5c19e0c68d690bad9323179925055c002008819e0ba837e014846a0e2837605583565ab83968cf83150e5d92a649a2e223396c50e2c002008819e0ba846a800438371e8c5271c437f0baa18e00843573188c8674c433f0e3833d0bac05206780220d484ba0d5993231888ee21382e90d5c19e0148157055a4010d4c46a000433f0f097fd0c6c38a447431764c9612648992a6418ab638b42eb64c98e663b97ba2ec8ef5079e0364b1419f0088063115800100ad63a227965d008c02a11b80220dd8002014819e0fb83f21d781e6431a4c66c891e201882ea5ea425309482eb3178c8e71e425371b8c6274a419f014802200a846e0678251079c04a4b6815607984aa93183ed0b5cb820fc419f047909d026db16838896d00ac02a0c582e9018c2d66c99bf66e89c2a74a99ae7459cd62c18bb28dd809a046876e0188ace39f8e8e3c78de2151841a330819e72d862e796431714080210bad60a42240af3208c5e74c402b1418023008846e00a8002014947e01292da055811e02b83160ba90b613b90c242f8bf63009ad27bc91d223b91c623d431751f84ee18842eb5d9849e5e942ab2b8a679008c02a00882aa52096be1d492da5e542ab142802100ac0220aa846e01e807e01480021da875e00a818612a8c62931804a47897aa03c42ab00899a21d482aa36a80290aadcce6fb837e6e6418f36d92c9008c05235a802211b805201e818e02882530129089063c07e01e915e03c818613e8c8e23396d9061ceae6f341576f39c0a12d9c7903cdc6e0639bf501fc3aa6f3a2f271c407b20386626f3402300880524169089017c00a40940532ff8001013de0e81240230b5908a00890d500adc026eb837e73840230008ca64c34003008804e120847a00a805e000a5ca2fa805201f8022017802a000804e11ea5ca2fa807a12584820e0800e01ba3b6039407b008805e00a8002013847a9728bea014848201e807f0f380961da81321d7407b00a8022000804e11ea5ca2fa925a18884e663d404f000807e2c9804e00a8022017a5ca11c807a0f48156014876a8de91662e88c2a2f28bc6489955a03c407f06180222fa802a000807e10f876a1d7812208a925a3648cee4cc815d08ac4924a841a32c68b2a3f49cc6122407f0088472049804e01fa22e100407f008802a013847206180021d7876a048878e06881260dd83260f798120518a0e01f8892442839d068cd920498a862a2a22e21241870088bea00a805e014c00a59c8052730404f000849a068804d04ad25a18884e64a8412302c82da92a40e75099c7271383c6608404f01381860088bea00a805e000876a0328496556a3be02e40cb4968622139932a6d540bb4d29b5660883b671c405313a8d91013c02a0088bea017800a45f94ba11c8126000832601383ae98385ae029806680482460118252242a4ce7f59cc1013c0222fa802a017800a52e80022c68fce6d580ca713402b000804e00880ba039875e00a83ce014876a2a5809500ac0ba01e814604a803a00c80e60cf81220138022000876a08a9eaa0c0875e17286fa014955a00a8a960f38b2630f805e0c98d928eb9fde3369b12057a0f209889a20aa93d21dc8fb10aadc7671c9c4e34d90b108ac0ba01e800200a80f32c987220dc40e7000802a2c9804e00880e650e8479039c0021268029014c0ba000802a2c9804e00883d250e802211e805202ec00200a804e00884825578b261d786fa133402b000802232c8cb600a82aa0138ade0f48b1a1daa3b65d480ba7aa83020398b9a5c0a52679440e70e59b5900ac02211c804e000802a1da875e04c8cb22dc8b860dd848232d8aae2c68c3e08a402b0088cb2000802a120404f00880f232f8002039804e47c82ea0c583ce10f80950c5c2ea03c80224ad8401013c00200880f232f80e611e910e0ba847201e83ce2c9805e002832636490ca2bc81467f7804e3cc8d9a0dc8a5a72c83167f094029af431711c950e894981a7099a0a30e93924f492a623891b90bfdef25de42eb00080e68d480222c982ea8f080950bac00212680e503cc0e632582ea2e08b7200880020f484725578bce0f78b260c9a36e1d098122aa8a0e8d183723478022000830a51c80f10bac0e600880028d482ea3fc80950bac0e632580022c983260baa36e8eda34600b8a0e60442eb0089fea11c429f442829e60840e70088cb2039800200884820f48382003a3b50aac3d2201806e916422b0bf921260897ea3139869039c0e610f812610180020088cb232d92122c6805e0028326868822a2e08b861d08d925f7a3ae60481462828a0e28f8a5a23a80760c59472932887654382ea0c3919a25c85163338f7a902827e0aa8e323b586e218f42eb08782ea09585ce2794317225a0e60c380f108ac02232c818700a8001039c02232c8472014c07a00083d21c8a3b5008c022140805210c98ca0398002)) (q (ReplayFast.packedGroup 6 0x25876a1d7837a03c8002900822a112802222488f604f80fa53740f30038096029800203ca3c23f2a3b62a382fd03cc0022ff800e02580a60f784860f380f2068848a500837103cc096003800202e878e0aa83ce0c9846e0088bc223d9ef273140bb02983de1218d4a0f383262ed8b264399e0e500801e04040970008bfe03c800e000829e0538096117800203c829e003814e02ea659025c0960f2a6590a7c0020a7845e000829e003833e000844a03c822a900429f03c83e27304237277830103cc0022ff800e00080f208d851241b908a0c48096112822908dc0020b4845e08d829d0b4c2d208dc3c200383260fb800103cc0020ff845e000800e08d838e03c42370ff800211a8236140840108dc0020aa844a00383262c683da2e2875e1da88f6022841a0ea8bb608d441b4318c9208a43ff0b4800200383e20e383260fbcc022fda68e9a2877a7c6438f2b4a3b600b8bf60e343e314080950f2c4560eb42ff0c982aa0bf9ef260b40bb025846a02e43c300383de0f68b8a23d829d0eac78e00380022b48b1a0c98bf608d439f0eba6590e5ccc64ee438b0e29bad0e3c3262c68b96276819d0e2d96a1309b45012cd5627680490e0c18e4b0437f039a6590dec002003833f2c9833d0d5ddf6730433f2ed8c2900ac02a22f88a258c431b00295b50c5cdb659043130c98bb62c991662e88aa90bfde0e35242cb22a88ce59741870bf905d05ad67601ec00a4ef404b1f08dc663a93c1003c16a012807a01480020038bb63248c2a2c781860ff83f2355977a01b89da8224187000800e05a807a01280522ed8c2a2c79cc606188f600841870038002324816a061807908dcaaa7bc8ce27eb8301013d12a479804d067de0e775418711a83f105ac07a140800e01480022ed8c2a2c78c92012845e5de80bd01fd5260134057549a0e1012c00201e8052730807e012800e324805688c816a042c3965ab404b01f8052000810a9008442012410b0df807e0fc807901fc052730850201ec052000800e2ed835601e807e3248186028810a3458c29061c00200380520d582ca01e818601f8c922ba83222ed833e9228af6007a3227bc815e5dea232000816a06794e2534923e71694c901fc18601e82ca0d580520038002324807e08d846e8da8c3288ca5e6221816a0c489da472431353494da5328ae639742378cba232000816a53890be06796de5328c262359d2261787de745419f2ed89da3f0a6f62c88315061c2ca014800e0008d6a06183123248001061cd6a324807d05ac16a3238c8271c416b71b8c86748407b0b2800201e846a7fc809501ec37e01e82ca0d58052000800e2ed807e03c82362268c0223ba68a23d8a5e21a87f68c8818627a846e05a83162c78c36351977a35b8cda360815e067979613b977672f9ab10c5c38a3518ce21fe9e0d061c0520df82ca01f8186000423701482ca0008022061c44a0c640f300080960a7a68e75ca42501ec2ca014800235a837a0b2800e000807a11a8096476802101ec0020148d6a0b2807a47880f208d8c8e06142cb00380520008bb60c58c2a2c78c3222087ca88c837e0d58512115977a5c9838251194823528d5635e8d8246282ca89e93c50e0c10e92189da01c88090c5c002014837e0c584564c3843662a43170df8052000831635a437f0008c920034357000800e39a805299683560dec07e0c4caea0c443579968e6a0c5c4564c3431301f833e01b83410bfc00a45c409b084a691022c77e1e08a15008c2fe625400f000800e110802202283f2022802201f808a0088012014a65a000800e0ca8bc243080990bfd8f60609925026c2aa02642df5d18dba07ccdc65aa416b00e82fe9aa409b25b8d49022c0020038442022800200380220268952112871e478825263d9932639816a1919895026c08a02680026c8800e10d91e2094823603c9ba271b9d2a6fd9d160c4849e39981f273542375b688ce1f0409b026808a00380022f0832a2b48ca27cb9ef22e080022f0832a5a5416b63d98e60de98dd026c0022ff9cc1022c0220fb809a014802201e808a000800e112816a12e419f538a5b648f416b000844a2b48bc20ca809623d88ee9a28b5e1fa8a5e240838a267886e1d741572a89525026c022014807a0fb8d69022c052008807a0fba659008c00210d800d004c3560e0400f0088002003845601b83160558aea0c88bfe004a48a2fd875e3529db23368d7a3608ce225b9f562a387820598c1a0b78fae8c991d650080fa08d80c5004c022863800f014831605580020088aea0c8819e0df846a3529db20ffa436338800e004801e022809a55f8bbe23d888a05a82d10dfc19e0558b8a00883e2014837d067c0520558022000846a0678af6115a68e12e431b012947d067c19e000802201481562fd800211a8aea0c8831a12e87f29a2976a0e28d4e922801e783438b34487fa7bc410b01b8109041cb822df81050c5c15600080222ba83220c58bfe3528ce22fd896e2a395250cfc38e) (ReplayFast.packedGroup 6 0x3db98824a1a0163368cee87b928d065c08e730819626f800a023819a8f6a1627bd8f727b183d5066c196023830e292800a7a38dbe57b827e644868e97a99765008d69065c08e08941577df9f0e793408f0e0808e055828e1bf869a35b86769ae869a26f8a4a065a5e6495a1627bd8f726059ec623796ad065c0020708a4a05781e249581fa17ca07e3368586364844211298a5055c08e0e089be29281561a88bfe1428002364868e336819607ea16217c9ef6368a07e3dc8fc605798162968cee33d889a22d8cbe7b48b3634191564549fdd065c6a22ff8d92000868e36d958233b957205741570e0808e26f8a4a0559f5e495a1627bd8f726059ec6237960d055c9be2928e3a61d9ef63dba16260588de03140b32269f11023c6360e081c21c0848a0a3869a35b9f6219c8676052852611b808e900a65a13981ee0358e260668e1206596ad023c46e0878702346a5d27aa85e20789e6a39e842a10c80b20258d5629d8a8e05589da1e8808d122c48a1a880020bac68e36f82e9122c382070821e1c08d1a97485e207886a2000868e11b8096528848718580d65f2446f1409ea9106c8e2204438310686fe0a3869a35ba52e19d84220e088b62ff850a4d58a5a336815e07380ce24b90022268db67b49fc24ac43831068dbe0e092ae2b280ce057441b11b841a4a0446f057841a0339275106c68e1a880010ffcc223079fc10fbc9be0029dc26448f7244d956d0f8cd0e1bb94910f5cdbe5b643cf7828fd90f2cdb656643c336d92990ebe3ca5d48cb1066dec68b788ce06643ab36d94e90e7c3765a4438f2d98fb9018e606018438b15a969d0dfcd7638d42ff13782fd029c15e029437b0ca87ad0d4c686252434724287d1090c06a090433f2629b190c7cd167ea43135c2853902dc98602d42ff0d189c50bacdb658a421b5d78362086a0590b4c6fe1d742b31b880ad0aac1f6835988258b429f36d9661089cdbe089412f081812e80b4253418800a45d4237564800a4d1404f1ad804d08ad42e00292e1089d98a4a541f7269a3a9068e49a1f441570caa1aa3e8414f94787b104dc8d6233962d04cc746002928a56287b257789b28589ece7d741133d289fa43340db04480da03791fd04ad83a84e412350094a9047c1be77d98e9044c22603580d9042c9ca070861e04440f30838fe617740e734680cb08385dd02fc2824d440bb3408fe102bcd6219240a750a800a4b7407f507800a4b5406717c9589018cb6e49b40571879435014c272502404f1b986e24f8404b4f386e6526402349c86e64864013627817e64f400f63c817e6234003000800e004804a0f580222ff8511008c012142800e008801201283d6025a3c22cba3be382800210d9e6a900845e01480561c0804e02b8109013c04e740405705ba50604d8889014c00e008801201283d6025800299680b28ef80568f0845679a88ee23d880201489ed015c21e083a44e03f40535e697560ec9785012c0022ff804a00485120129cc200380520d6801201280220009e6a0c98d4a0aa8ce23608bf601f4053003801201280220009e6a02c82b20dc8b2a7308d5673089da4228436117a68a570991e01380ae1b0a5e9013dd2a12f9c29012c012142804a00880120039e6a013839e0038012008804e39e8b2a8d4975e012800210d9e6a7f58d560eb89da51f845e23d831e0ba9b61013c502004404b01880130008bfe00380120088002012804e39e8a8e3f280b28ed82fe730404f7fc8055012c00e004802202ca3b6012801200080e62ff8d69012c052003802200480b20008e7a5d7a3b62ca837e3529eaa3558d7a3609dda0584013003802200080120128bfe0f38056730404b0008bfe0049cc2013800e00880b292a804a7aaa4c9013c01273080220038002012846e60080b2874a099012c3520148012730800200380220f48aea02c83261da875e9b6a2ee0b68a5e9138162451813612e804a1e9a2c623f9eca6c487362aa8d6e522404b12e88f608da0ad004c0022ff800e008804e0f3805602c83de1218d4a0c9800202e8012479804a8df8066047a4c6464848a3c680a627697cd012c00e01383de00080ba00480220f380564798d4a33b82aa02c84860c9846e2f09ef201240571d789521da812211b404f00880be9329402346800e0d6840200080ca0aa80b20c980f2324908a015846e602a26223d82527cb89627f7a42601392365168d7258f404f0aaa2ee0138d827eb830d013ca5e02d804e2ef888903cc02202fa4ca500800e0d6840200080ca0aa8326324805611b812223da02a48d825297a963e07d929502fc00e00880b20f4848600080ca11a80bd032c0b21d7876a04c81220b6846e0f484860c040572f09802015815633540a74798ce276240978f08b2a029a3b6121981d008c0022ff800e02580220f58e0a1e380a68ed8fca000845610d82fe996a4020e296820ec84e1008c00e02580a600080f2008a3c28ed8b262ff801204a844203240230008bfe03c9cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x102cdb636c93b90fbe27677fa2710f8d14641b429794b82950eacbba77c8226098429f69a854a69b416336d941902cc16202c815e0a783e21a683aa0548bfe142935695da2520738cda5f78ef235b892e87b889a3cf8cbe7b498268688aaa56982310eacdb60ea43e302c815e1a8800236d868e4d0429f02c815e36d829d0eac0ce553429f0189381058c06202c828a09c815e36fa4020a289a69c298263daa0d65ab40b305781620a7869a0ea81ce2ff93561428ef2336813202c892d04ccbfe4938422093801e91b81310eac06205883021f1429f05781ce01881621a880021a38bfe1428d92336892e22688d622e900e7a68cb644e83fe57d427b2789ea234697020839eb209880961779df2089c026624416309e815e03381ce0ea869a26980620cd829e0899cb27929e62058906e49581fe0f58cda24b972a23786ea55243d77eb912236442270a783aa09e833605780ce07389a62928226336891e24b8f3e2379256609882a552429f05780ce01883d509ec15e07383aa1a680620c081e295699de0a78279089c9e21a68d6e7bb9fae7e08d4a364895e8338d120988416478822676243d736f944d0eac15e01883d60ea83ee33683e10fbc27207389a6292a2d6247892e3cf88de609a70a54543d705780620f58cda0ea83e35c09fae6fa8d4a1c68d1634486a2364850e868875e2fda5ad0f5c1ce26980628b5892e23794150eac0620c086a292e9ac90e0cbba5c0437f3db987609c87950cdc9e21be8d1a874820e7f58eba9ae85021788b1a8ed8b967929b590bbc572891429f0738dbe87380c50a2cdb636f946909ec06236f93ee0318d0e1bb81ce0188a4a48a81fa17ca0763c99e8105de15276d8a4d056e5265c58255053c57a672406305380660028db60568a5a0a280620568a5a09e879e019814e36f89d60818a622b2800a44c817657b427b0028062019814e36d8dbe0568a5a09e828b57ca6ae3e1427b189913206695ed056cdb6019800a0568336056806209e89de0818066298800a0a282ee0df916a45ba6ae4d5952a282829e02394b278384e629c8dee596437f03381590bbc15a053806600280ce579428b0568dbe01982ed056cdb6019800a59587b209e8066018800a0a2a2025629522056a73e591429f32ea6dd09ecdb6019800a0a7827a0cdc0ce59b427b019829e00280ce54a8066002829e07da0d609e806236f82ee033916e58d916a3da823e218965a09382f32fc837d0bbc00a131429f09e87b236f806600296da04d81ce304892d09ec14e019800a57995da09e95dd0a2cdbe01996d909ec1ce70142272a38a9a30a9f2d065e6de32ea091056c8ba0568c1685b8f6a08f8fd621789f60f8414f019800a053819636d9181065c062002814e019a39e1a3827e2929fd23b88e42065827a77d41970028a4a7a29169053c06205389d623f806609f82062988a4a0028196066a3061a382260c5879a0b788ce8608e3261d8ed63db8a6624f8d627f4a1120f2829e93d8409089c68e09f98823db81df61da1820b7419b2968cee8c89f0e1de824d065c0620538066292800a7309df633b81be5c0a1c28f6414f019814e46980ce0b7414f019827e018800a2788196053a2021a3819a56387b2396a181066c68e2df827e29289a68b581ce9b88cda38e98768058f463db89927efa16e1e1889a202414f019827e292800a07d868e053800a9b898763db82a9053c14e76987b1065c066018800a388819633697027fda3d9065c81a388418b22e815a139994105dc79a29688fe2df9df633b808e0289f0e3be41333ce8481028c0421de90a5019c0621b7806614080620bea42d019c06274f82fa028818a02890c605d80660189d3e0be820604ca3be0659fc69964197019925504cc2660959dba2759e662e79e4a0d889560ea84ee04c9aae1679a89028c17601980620be8206298833689282f25fb8a2e06680a206582ee9999a6201ba50d065c1962e7419b01882fa081a24a05d8066099825676e89d62e781ea02082ee698a65905dc06274f82fa05da42e062c74a6b2417701881760309e3a06f82fa0818a4a0cd82f209b814a1d887661a084de0a98e3e3848189065c1de8ab87ed055c68e000413336d9495048cc42721408f345a021019c7020189d3e0bea24a0a2820697c82f21d9850239e4063002808e0c381960198122070813201899da0788a5a0f2a2ba9aba40904cc12207089be019800a023830e7a3a40a09fa1ba0b74123019800a02383c1019c196023812205581322b289be002935633680660339ec656391363dc406700287b256280667dd41330fb88ce7a18131055c122002808e292925e047a1c249c8aca4a380ce4a24123065808e0c3821e7a38d1a2ff819a04889d217f84f22968cee0559df5048c00a0478d1a078971204895e60899dc224b8f723369ef682481ee526422723588ba576a706578412326f8a4a002827e644868e65da1ba235812258b419b002811e292927272a8e3a61d8f46) (ReplayFast.packedGroup 6 0x133875e60985023da8366122849e08b8cee296862a167422f08b815d0a2c0d627883e21a8a5e6057833619286a60a280b21958cda0ba875200d840a0d984920b993d64fa93fe0d285ee5d8945d0b9c2e6105440b3388d6e102441753894ce44994790b9c1ce0b994fa50395450b9c1ce09c8a529c28e4e39498762d38ec67ec891e56b89469b2428b03583e29798336192815e35b89e21a88656338828a14e82ea1d482e6122840b0829d8a78397de108867a11e84728cc833a48842e733686a6000837612683661498d3e10282e64d1440b125892e06f856e682976e71597728caa49d0bac6a292e8a7d0b9c46e4cb8d0e136428b417903240a904a44f901908bc49685b41e73648d961158d6666f418f10d875219d41630728485035c6a20008162137850a140840a900a65a0ba81e608b96c65aa84b623484ba74f818e18580d6070887d08be40201980b20a283e208ba55a189830108bc4fe49541e71a88002058850a10282ea35b850299682e6336861a36d844274f86fe0a3818e19d80d6070843608b81e63668e1e27c8a5a2d38416057444390086a200083e212e82720548442063845e189815e7e285fe2d395965ab445f12e845e138a1f5102c1621428409058c6a212b85b2058806219886a212b85b205880621da82fa18f875e4319eaa17182e634089ca1a880362ff875e1a98002336868e15a81c28aa957a7dd8606180815e386949e2969eca33d8fd63668d5e18d416316c84ae1a885c600da3ae1d7876a00082e60c0871a1348162198c15658941631dc820e1a880b229288fe2969eca33d89d61a381625469156581863693d9601134c6a216c875e1c684ae17182e636d86a21da83020838bfe00da3ae1d786a6000868e134914e50482323938b4e7e286c116cc4ae1718bfe1a8875e1a982e633682d2874a6ae296815e02c85b251996aa6dd95d116ccd0226b9f8a3cf8b4e3f58fbe16c93fe5128d0617f8b3627fa1c916cdf8a3cf982609c85fe75a95ad12bc6a21d786a61da80020b986620be86fe7aa82da8a88696483934e8b084ae17c81fa3439c3a66185b205e8ece38a9e911a5c6a21d786621bf82e67aaa2a21da82da0be86a636d863e4d1935a12b861e75f851a3b39c3a6618e2a05ea045198c5c61a8875e1da82e60c08696198871a1a6820e1a88bfe00da3ae4d793364ef906a1b786c305788fe2969eca33d89d61b046df2698a464e7469b1a886621da83021d7871a08385c62ff80368eb82e61a688fe2969eca33d89d636d90621b0c63627b9ed293d88e91a6c6a219886961718bfe00082e6336815e89488fa26ba4162bc981a33e8d6622d8a3e36d932e4d6939635882822de8e4e2d38df2247891620c856e1559ca5198c69617186a21d786a600082e6336a1d29ab8a3e2968662057469769f92e1198c6624d393364e7913e4ef466326b8d0236d93464cb85f607f882a3938e522d38ec6893891d171c6a2000840a0ba82d212ea40210286a21d786a6000a1d211784b65ab80c69c596c512dcdbe1a5445f900827205482c23938e5261d8ec636c96ae0318d027ec85f607fa24d0bac2ea1a384b50b9c2e61a880023648bfe117840a1a385c60ba84b5171c6fa123445f1a88d92115859e1a88d9211785022ff9eee123840a9968a5a1d480b217198c50b9c6a20008d922ff82e61989eaa900840a0baa6761a5815658846630b986a21d78d922ff840a1c6806205584b50b9c6a21d786a63648bfe7bb82d2900840a29680b20b9a676054823209c8e4e61d86621a5cdb238596a919cca2a287a2067f7408b2ff8d9232d808a7b48cbe7f08b822f3924d199c06612546635a981ce7ec46570f59e6268c464b2788d6e1a8875e94b848e0a48cea10884367bc819e7ba9502355a0ce191c2028cc463f481815649f46377f7a27d124c492425462b2758af68a1a46e57546271be86a294b8d6e08388fe29689d68748502366a4a210d85e219d8a224fe46234b0806648245ff26b8cde07388b10d9cfd20d945cb3d688da5a388c65a944db054a6ca3a784d913fcd0e13f45231488411171c61a17b95d1110c1c2272861e11045a337e8425167c50e7998f65082cb6296c41d303a820906ec1d206e456b55e85f6589454b92080c50b4c6960b4453b4b88dbe4b944cf133882a82d931514ac2fa0199239149cd4a255971625344ff17b9f6913cc75a905408f276808d13acd16276a5a5138c6ee1bc93e9134d5120549411133d33a2de9311132d4821da44c70d286ea6f844bf2fd9d8a7bca5d912ec28a99d44b75888db258944b33408d3912bc9be27293bd12ac8fe2748a5a33ba32277d9eca4028d96364a27295580867628a1e84f81a6023403700d801a05189e9127d3464cb9bda4d6449b13d9325125c8ce23793990f3c0860f3449313984f655841e7070822e38798767ec8db25ab418f06381e5123c6967bba26e364448b4c28dbe4c1446f4cb8c0e4ee44437e89d96810441726c891d102c40a74493bd)) (q (ReplayFast.packedGroup 6 0x41810a4604107003903e00f801a0768ffa20e9df645a40a3003818500bc5167cc401f00387420038252371801e003907e0189041007c01e26f800e1de8dc68c8916e458a0d60df9041007c00e0078ffe0028fed007c1661dea322086801e00b80a284182565de81060758a9a2a88aa62a38a8208b41671dea3222788166297a1be2a68aa22a98a8e2a082520859142002907e441a13a3eb982645f8f6a16d82a9086c2120be8217094806221c4213003830907ec28a00041e71cf8001075caa207941bb06e93de1b3950506ec6f61b29409063c1fa86440d713780d60404163593800a4e5415718694b5053d5f2002935d034d0aa002902102cc32a879408b034808a23f89d6083a4f600380b21a7a3ae73040d3003808a23f89d6083a4f627b8a621c4816e2f5970618e918d02cc08a34889d633ba5d9022c9d60838a8a053808a0558162022800e296814e18a80b23488a922a3809608389d623f8d6e034818e19785122ffa3ae11f899e7599e29063cd6e3488a8e0a587ce267a3ae1444163022814e275820e2a2869e055e4a60ea8935022c0b227588fe08389ee3488a922a38096055990e1798a622868a220d7816e06e8046022845a10b8141022c14e02c800e0838d2205585122ff88fe27589ee022990d055c00e3488a8e2a28a76025820e27588fe17797ce288a38a06e869e0de9f31053c0b23488a8a083835a42085de05387529ba9f51053c0b2083814e2a28d220d685de14190569298cf2730414f02c8a8a0839082348835a17785061c1a4a60d541331a395e9049e35e4f340b302c8d2208389d629688fe04997ce2c9835a2c68a1e18a85ae04c8d523638bfe996413333b8d8632ca659049c0b20838d222a285e217786529299f521d3a3a202c8d2208385e22a285de194a4a605340b302c8a5a8fe809623f89d60838d2226787ce02c8a922a38a8604c848211c812601180d28c3413323f89d60838d225f38a8a296862a1778132055a4a635b840d055c20e053c8fe275a4f60258a5a94e4133275820e23f97ce34885de42080b22a28a8611e865e78841230489c7e7238c4a72441230488c6e3159c95048c12272041037528c6631f9d55035cc5a3229d5102cc09608389d629688fe035844a04095d602ca4e1040cbfe33b800e73040d72ff800e03580ff33b9cc1035c20e2758a5a23f893657583ce02ce3ee93d40970838a5a00e408b2878a5a366406705399d9010c56269b403b27581d693b40374cb93064d6a62a4d1402789ca27608585d9004c272392a229003c6a2003850a2ff8012592802600e8a9a43689c1009c026003850a1a880120358b827aa8bfe32c83761f1803691882da0228d9233b82fa078815e000964a8a890c633a8c3e34a871e0ff804218f8dda3fa8f9223a87d63798b4a2f3999e072854268b40431a8800e1428bfe03580262e08cb21f1801200d83fe91882da022889a3648cee0be81e205780027aa964a8a890c633a8cda85b892e3db8b4e790878623a84ea379957e2f3a616682856e155996e7034027035800e1428bfe1a88d92493801259284f22f39eaa0eb87c691882da33b82fa07880028a890c6682828a935853d004c01200387c60c080d6003850a8748d1a1a88bfe3648cee09ea0fa9499cb2756a215004c0d61a8800e2ff8d9233b815e142803691886a61f18302278871a0048116102902e0099062446909a6dd91a9009c01e010803a05780b22699036407a452413401300d8131003c00e14080d605586a2004a5d234682a21c0821e05781e21788096009800204080621a381ce18f848652740270358d1a055870208785e23ba85021a88d6e0a39f620638d9a19d8e7a8d48a0e5b084ea2cba325004c00e140815603586a2000801212a815e078802603f8cea8a8828a98882ea019863e072848651b8281019c066040d9fe058848903fcd92115859d009c01200385020558a6203586a235b86fe0a3a25a086876294b848e0a4a59a063a332108842a009801601082127f080fe13a831e23d85ca3508522104848a01886ae14a40131a881560be84c9003c15603586a21da875e0b49eaa0be82da43184aa05781e20038cda8a8875e431876a0be9eaa04088ae1999a0a13b8012152410368284ee18880c696d801317c8395003c4aa078906e0008d4a3649ce68688c922fd889200d9ef235389da17282e614b802600c801610981460408412003801213098990bac75215642e70b9856e1559ca10b9da2a1509a3d0a2e33a0e2856e15099f10a0da46689854268e422f3eb80b247541e72a08a8e2a98a9a41c41571a881560c084c9055c6a2035828a08b81e697480b278b815654494125149621079c6a200080d61c6875e14083660a080b233b8a5a07942831c6868e544957a504949e17b84c508bc28a03589e21a8800214e822e97497020839fd60578cda0b9935a4ee93964cb9e2e0a088d260c42e7125892e06f858215b8262863a6fa6e1422f1a8828a14e80d61c68cd2) (ReplayFast.packedGroup 6 0x5429bb27179b5e1519c45032dfd63469ea69299e4a8ed80c9029c21206980a604582567f5a33296fa701045c0a61128cda1a0800e045819a08a92929c68cee599419b045800e292811e045800e02981a608481661a0869e33b81e267999ea31a9e5650c984a57b4117029800e56840a70668462003811614181a60848cda0598cbe22682027ac89d20788456002807a08a91ee96d80a5080c00e04582121a78ce233b804e1c4853207899e26b3811e0028dc60dd419b04585060698212100819a72b869e0d9419b14181a60598cb232f83f200c801606688e2051a36e11d419b14181a6045801682a411714181a606682d65de8d1a04541d35cd97421519739066c19a08482027ad81aa14181a60598af20068d8a83e82e632c419b08489e20748506069801a0b8840203d81990b8c21227881d2006833a066c046006819a72ca109095c1a6084816600382561138af20b895ce0d1866a0094347006869e33b8d8a78482e65de42e3423802633b844a63a99e632199d1095c2120958cee0d14257084822e069800e09583d60f6425797880fa0809e2690f41a70038b8a2e081a60f58b620b8821209583db23d9a79095c1a60f68d3e003869e33385321c4a3f1069cb823508212059800e06982560f79e8611298ea00999ea31e99d10f7c16600681e2645997a76181ae2498856011425734f8d42095a5be025820e84883de0eb42573509eb67868645069c212003845e069825686381b9069c2121178b8a19084668c881a5119c45e34f8212003869e95e840d069c33a86381ea069866d117cb8a11781e2190a321117c00e2e0821208b846277d844a115d8ea628444b002807a4b88dd64b94347078822d03cc20e0d18fe603c83ae77c4117278801a066a15a045444363898d510dc24a0c3437f298837d059cbfe059418306097b506ec30a08b404f01381b90f5e5ea01e83d608a442b4b3807a4be44275f997ca1639851010daf20109ac5059c466006800e3008d862fd9cc20ba9fae05984170c38065063d8167be818d104ca5e3ac440f42e870e369440b7289b861589cf50ffc2360e083fe002a3364a443ff37093710f8c3e20dec8ce23483790f8d64e23796510f5c8de23594410f3c07a4dc43974f594b601ecdc601e83ce18b83960ad871e08d8d1a1c483d60839c8a17883e237083790f8cd1a5c09fd683ea6b68ed43d70f3862e0ad871e1c486b200292060c1860e6b7407b36e80790f3c69e0bb43af96885dd0bbcdc60bb439717a86be16682b61c7830a26e4117045837108ec8ba30582390e0d5ea0bbc00a4d641237cc86761c1a331040da5e31e9a19035c1220358c720404133002806204c800103fcdc650840c73718b09025c382799402700383964dd802657b8d621a3827e0de8a4a018943263085fa73080c64a597020978cda9c39669009c3964dd8d6e00980c6343837a018943209c81fe7e786f236d8e4e394967a61d8ec6025966a269972a0bba6e1025ca5a77d8cee06f8d961a082bd009c3960eb83964dd80964a5837a018802650c86a620e9e8659a402734683964dd8096018943203f8a5a33b89d200940ff4a5937659a883a1bd9531025c3964dd809603f9cc233b93a20de80620c2409702580ff0de97020e58db659e40970e58096336870650c953203f83964dd827259a837a87b8f3e609a709025c20e4dd81be073966a2758a5a77d80960228cf624c82620f394ba0d08df68f0851225343cf03e9f950ebd67a36d83790e5cdc60de434b7f5970213a8ad633883490cfcd6635e833d0e2c2ea353437f087a4f50dec00e1f0433f300833d0ddd35a14693450d9c06677c822d04ac12a6cf9b4a1539b410d7e24a25e852d0d6d97a8bf43572f38291007c01e19c434b007863502cc01e02c433f00784bd0cdc01e0f5412f007812d067c01e067432f0078f790c9c01e7db431f0079fc10c0c01e2d442fb0079ead093c01e09342eb0079ef10b9c01e0cf42d30078b55088c01e08842c70079fdd0aac01e3ed42a30079e0d0a7c01e3e842970079d890a4c01e2aa404700780450a2c55a6b9a5be6e442832598982099427b48b85ee182861649742530c28067019825215d857d094daf21639a6d08bc22e0b1829d08bd9d66768546672406701999ed086d0063bb94bd085c2164be85ee4cf421718285ea4bc41d7075991a15898f9075c546640416760a9fae078412b04a9c1e1519c1104ac57a1589c0d042d3e6452410726f9111028db726ef854e6e1408f007808e783403f3468709006c10a003821644080a2006916a40f81ce018a1ce41e401b006800e042903e028806241e821644081d646083220cb8cee04a8165006c00e042903e028806241e821644081d6460803e00683260cb81da047830604199d616999cd085c00e04281d646080a20c8803e006832e8c58ffa26f903e076811e0188a4a41e830688799d667286821519111075cdb6028416724d81be1ee8682143410b37180a1041c00e3fe903e))) (q (q (ReplayFast.packedGroup 6 0x3cc062002943656683420af406f00792f24be92f64c08a420d4402f00980133708dbe004401f52d800a4c140134dc8dbe0028c3e11a817233b96660738a5233a8ce2004822a061801e0598bf60a581320ba828e54b8c0e01b82060238d6a13e802e1c18fd2178402f023952e33a81860ba8cee5998cda08d86ee36785ee00b8f3e24886d22d7977900bce9a3af84d616a840600b408f278820901bc00a36f801e0598172004822a11a813233b96660738cda4a489b241d8f52368808d007cdbe002846a05c8cee59981ce336801208a801e4a489b241d8f52368806e04c808f7de924a08d406f0028dbe11a817233b9666336801e4a490763d48e46294869e7d795e9007cdbe002846a05c8cee59981ce33a8ce2004822a298818627882060239fd6007819e362869e57a827e358820e54b8c0e13b80f201b82860b3a6cd03cdfd627884ea2d88b1a0ea80e501bcd8a2788cea7f5801e3468cee3388c3e0a88102039a5c203c9dc60ca890a5c6a0f201b847503ccd1a278977e0f89c8628e899e6b5886603c410330f91962ee831226782622658101083c68229488fa2989c8a6a386c69b8419f04c97de3668706833832d023c01236f822a081846a278800a30f817233b96660738cea3388a62061819e04c97de99f952e1208a0a303808e30c837a0979f3296fa33208380320058c6a05198b5097cbce02c82ea373420f145a5be8cc8032005814662c98ae34f8411023e67e2838d6e5f7820e31a808e7cc8bda96f831e8339a59023ca0a33a8cee338842202c808e833a12e1b49d41083ca0a33b9a5e96f8d5a0f59d46108808e1b4419f08d800a083417336f800a11a81725c082360678d92083c69e57a820e428419f06181660cd41730028dbe11a801208a818605c819e599417323f89d28c88a5a77d8aca05c80861ea825e05983fe363837e0b1425f364833e365419f0028dbe4a484820678186004822a11a890e071825e27682820ad8bf630083890adc9da2988d921a781e20ff972e6948d1a08787fe351428307188fa295800a2f78d921a0869e57a827e35882ae38c8e3a3b98f46119425f0028dbe4a481c612083de58e420f303952d067cc3e0de8481004cdbe004417329689d264281723468d6e0ff4013002820e4a4846a06796662968cee274848200486a69368d6e1a783ed004ca5677d81be004420f11a800a067966677d81be09786ba08d81fe7f28481067c00a11a84721208dbe4a48486073819e597820e58e88c25b88f3e609828284e82350a0c1ce002963a26a8cda7f58b363c5895a54b86f65ca420f29781ce0ad87be0d2820e34685ba9c182420c282810d2c6ba5038235067cdbe00284860738cda11c929212082b621387b630288a658e819e1228235067c46a30f8cea06189e213a819e0028ce203280020d282961a395ea02c8c32112448b07f86f284e972a39589423d3448711a848236f800a11c92925c0823607f86ba6c2447311c848336f816111cc9b2071827211c8e4e39498762d39ef67d9907615c9fa111cc2722afa22a26c8a520028f6e23286f654b41132958f9a5b8878a04443df1938c7a0f7446f002811d11acc3e730446720c8b39117c8ce4d943970e5807a46842cb0b282dd115c72600042cb22a88ce0b28dba5ad444b2839a950ddc37652d413704da41d0ebe4128b295b90e6c39a0f197d90d0c3424fc94361b595990d0d3f257c43232f38cb101bc06e23d85ca5be415f1d5830d050c15e579406f5a18322112845e01ba18e119843a53b800e49a8a2e28a8a26241890a25f8982115846e0d08a7611a80ee01181425bb90f219f853639e83ad11ac00e11a446f00380fa11ac30e5bb4467117a18e24188fe25f89664e9926a117a18e23f897e2598d5226d8466244445f117844a5bb4467119973215b9791119c572162971d117d26a003845d115c9062429e5a115445f2609dbe0c344575b996fe15996f5112c46a28a8a0a1188d990b8c15e4a3800a48041d70b881d6636444305e9b6510dc9d604b4277278a15901cc2762df88e22768f4201ca04e94a416f05b9959103cc2230782a10f7d6e280e88410d1cbfe141a735060c73a000417f05f81810cac32a0d1432f94b832d0d4c5ea0d443db36e92e90f5ca127cf40db0e5800a036439f590800a4e3439742491c10ddc0624be436f4de806259d4357073a4110d1cb0e0d5433b18485f60b9d592018933d086c39e086417b0db82e21169b2e25a812a003a592659817a69a84365f8412b04a82e1001c00639d412b15e85460db8166461845a6cb844604a83a20b98bae2b18c7a2f842e72b18f9e3e99e02779865a8d299928cb983d0b8c1d611042d76098f6a3958f3646c89427c5425709c800a1a0a13a39398767cea6e27f4825606f800e1a795e60e09df690142571a0800e1ee869e0e042035d697821519789056c0a6084815a032a2a2003840d069c42a0e5800a526881a52c419b62e855d032c0a61a78ce233b82120324117) (ReplayFast.packedGroup 6 0x634822288182c5009c1e2043839663a97c5004c02600d8012032403700d803e0094013003802e004802600d8206278803e880869e0ea403f1a7a2a100dc69e00f89e2035a15a0098cda004800e0258cee6d39e4a06f836a039808201b870a00d8dc6085403f27880d685680128f080121a7800e009809600f9716039805a1c28199025c15a009403f0818a620098012278801a092806a98e812e0e4803e355408f3719365020c00a01882e60e09ff6599405b1aa800a01882e61b68381009c00e0069fae3528d1202080260aa824e016816610b8c9a11240833708172567405b352801227897027eb9f82344805a5ef9d620039b2e0208d6a13d8025020dfae344970227880123529f820169d625ef8d160068b6a34c9cb275681d5016c2628638081004c9e2004805a5c09fae3529f8234482620f9808325a869e14c405b003802e1a880122e0a10a0c285060598cb20048b8201680f683e899a262897e2789eb2842a116023801a36282a21a79dc61c2a2ee0a7401302080968248d4a7e080260fa866e1d58011020c0a233b81aa79281ea020806a045a0fa03541170238d1a34f83720fe40a30288b82035c0260038011028cd8a33b89e235f808e00682a27f58d56266897e2628a3a20b800e1a780a61c290d20bd40970238096028811634f84020209d7a03541173528b8a0068096344808e2dd82c640e9cb28248d1a758802675688f61729b2a0598c7a64e40a30258d123469d6202380fa03d80d68248d4a0f981f223d80a1035c98a25f801a34f8cee36282a236181ea06a9dc632c88f603540979b789e235386428c89cb2756a6de2788d4e190a32235f808e00682a2362a0fa1a7815a0258a6223d8116020926a07a828606841172788d4e36184762f38116009420b3398cf60a4413f04f9735080c3ce08a41bb5fc83b20e641b301e800a0f641474ed952e1b895e904fd74a1589739012c04a01e86b64f240e30db80be18789ca33686822cd833256e81c21658f2e12c40bf47e80624a4407723fa571014c07609f805101dc0be4b440471a7800e1a0831a56ea40a09f8046296a4120b785d656e831a0339675011c0761a7800e011803a0598d8e359a4a60c2804101dc69e003831a90295ba09f9cc20118166006836e01880e204f8d8e7c3807635982fa0b4965e58e80ba543413f0c695ba1a0813d038c69e003831a90295ba0db827e730868232a80e204fca5a175a411038c00e56e80620c6836e73081660119be61a7803a0068d8e7c38d660b4a4a66cb80760b18b162c68b122d6961a0559bd60bf82420d6407700395ba018831a73081660118d8e359801a7c382d258e869e00ea4a60db8d022cd8ada2dc961a0559fe690495d60a0835a03897e6614856260d404700e8d8a35f804646780762989d667564077003803a011919e01d8d7e362869e2ee830a0749d66051404700e80461a7816604f847609b81be00386820c695ba0b7a40a295800e10182ae38c8ed60ac950d04fc166011803a06a9e261a781be00386820c695ba73082de902850632a8a56543961a61290fa186836e50d4047011803a1a78bba059800e2cd831a56e9cc21418caa586813e1c4836e1868d027f9a41224a90fa0b7413f1a7800e04f820e08785d279a82f504fc04e0c28da5011c03a1a78bba059800e11d8046298898e262a512298a3921c38201011cd7e3628ad60119b1295c8a39011c69e04f403b00e8166003801a73093560c695ba902827e0118b722d68b860b18d8e0b78a5a90481ce1a085d6094404700e800e73093560c6a40a06e95ba25a851658681b20828282086804607099f6683a4120e9893a6c8842506cc03a00395ba73093560c6a40a25a851606c42536ad839d011c36e018804506ec00e56e831a730896a145850608b81b309489360db806290480470558eb500ec1662b5803a362a67e06e8cce77c8cfa06c804608bc00e0c695ba730828214181c2086a5f506ec00e00e8b360c695ba730850606e817a081836e01881563409fe6011a41100ec00e00e8ad60598d8a99f8cce33e9e5a06c8046145868208b83060c695ba902828207099da015dcee01542830f0929108bc03a06d8166362a67e333970a796801600c8a62168814611d404736290522759b22098403b2b58166003831a56e8d8a35fa67e902827e011803a33ea412332813295e822d04cc682175836d011c00e05e403b23f8166003a67e006905227582822989ec2081813200ea206098804603a9abd0a0d05608bd0ba1c3819905ec30e08b40a3172817a15180a104cdd6604c41db076841504cc13211d4217085933e8c29319097c306631420f002836e0b980620e0999a54b413b16685f6146870e42e9c9d04ac00a01e92ea3748229010c04204e812a6a0420b0c1806507cc8f61728409067c1f2595418709c85fd04ec57a1538441035c0d6009413304e9ddd022ccf6339808a0a44103002a40a1a0810236d80f1040c00a1a095927f4851a1648edd)) (q (ReplayFast.packedGroup 6 0x4402f003804200e401700180160f48091005c0062b780660058cfa606869e332800e0c695ba00ba40a09f808a011870e42e80826db806d011c00e0c6a40a904802e56e85de087809601140170198006118800e00686820c6869e3398a5a902804a0058b5a082809a01d809e145a4a64158282015825d027c00e1a787121744077001831a9028a5a56e8ade01d80620db80e2081963a27582620998bba17485de54382da0b3899202e8f82597409b001800e1a7831a90284628a88082146809a0db833a63e409b00380820c6869e90295ba04e825650d40830c683ca08d401729695ba0c68cda001a63e53c862a005821a0a09df2070897604040670208066003831a56e802e904869e902827e022809709f8a521a082a61758e3238e967650d8ed63d18d621b99d7609a408b0c6a41204c95b9019c0660208047003812a0018462010868256e802e90480461a7943605396761dc87ba1b98e3261d98263db82c205fa16d019c066020c0062b7801a296a55236397be2d682c5019c00e0c680460db404b00189ce2e194f1011c0060cc86820eb4043113800500bc02201240131c4804e463816d001c0d60048006003802258680461a7809a00380220c6803a0db845a34b4013004807a01140130038012100850600b40130018d4a00380420c3830a091824a03d80ea25a9cc20598012006850632c84760fc8cbe5ba910e0a74043001800e019804201a81ae07681ea03e80ea00b800601095b23528166006850632c83f25ba8436020408706e808501bc68259d80f201b400701e800e730804602280061418401001c08a01e800e56e869e0c6a40a09f8006011868258696ca543809a08180620db814618685d63588086904996223f89d60b99b4e4fe892a26485ce20598460379639022c07a00395ba1a7831a902827e3629cc20018046059801a1a08096586950e0268a6208180620db814618685d6358a41265888fe33d89d60b994c20229a62092893202782ce771838e32b409f6e09be20e19ce9026c00e0c287120139a766b783b26c3409701e800e56e831a73080060118166006868214180fa32c8cbe00e83f22c9808298ca4129af8209020c00e1a7831a90295ba50d96760e7912e543400701e8046059800e1a08006730869e141831a56e8cbe100a40a0a0889a0308f0e644861e59d400701e80460038006356961a0c3822e983400701e800e08680460208005021d7f20218e0e5f940870ed8a01001c16600380120c39aea6bb97d26a79a6e6b88c6a2ad800633f408301e800e086a6aa0c3a22e631407b003802101bd2ea01e937900ec1661a78cb256e831a0dba40a301806209f8d02358803a0518dad00ec6820778fdd00cc30a147401300c80120c6803a00c8012003836e1a7a40a3408d62003803200495ba09f803a018869e10e84061a0804601b950e0518c063b682b100ec032004869e10e800e101868200e8052902808208a96769368d0235880ae7ce80463f7a5d601b408336d803a1a78032004800e9028052101868250d86e602b8ee2772a70a543403b00c801206c403300e800e008803211195ba0c680be070830e628406f059842e0038cb200b403b0038022645869e10e816610b804601b403300c9916078869e0a68a5a23f800e0c1843a10b9e86011a60e586840272b81ae07485a100cc00e008800e0c1869e10e803a0d980321a7816610b806f0039e7600b405b63398be1289885012d5ba0c68355008c05a01280220208062004868201b98ea078a5f5020c02e02080260129372004802202f80864d888d6207a5b5021d37229089b2500933e117818d020c04a00498ea00880be0788376185a5f5012c01200f860e002802607281e2004a5f500fc00a3719205009c0c64eb40231a780820048682008801e049842a0128a4a371a60248c4023016808200481e21a08096002803e11b80220e092725028a4a0414023004805a025800a1a080224a4822a7539665008c01201681e20c180820218026674816667a970e025800a014868229282a638c8e3a61d98263b58f463db809a0b8921a00889a67efa16e358823202b88363b9811a2eb865a2148775026ca4a1a09975025c20237198ea47e92d21859ee64d44083020802d021d0ba1c399e1016c0127a1403f016803d020c0a6824406f002929200b861617c801e56494027ac963a2749666002809e593403f002827a00f830601b80660098cda0479e8667299d20e8869e069403f002803d01bc3066e4405b016827a00280021188026047806e0dd8306628406f002861602f830667483be0ee99e686397c5016c012000403f02f86160dd40370c8847900ac02a002937d009cd1a004815e1a7800e059845a113803677d8066336803e069802e6319e9e182802500fc69e003844e004815e059803605e806606d8d7e362970a0d9801a0d7809a00ba68202d840e1a2a0620c08cad00dcd1a004801a078991623f89d28c88cee2968086351a27604f8d8e) (ReplayFast.packedGroup 6 0x27400f00180220358bfe0048cda00280160068002003802e0148026029807e290a5c658180be01c8029009c68e07380f687b9dae8d94023035800a00687e60058002009868e05040070358bfe004805a002800600687e60058d6e63fa0f200f8042008805608480320199ea600987b202d808609c815238182e100cc0d6002800663f8bfe004801a00f80221f9a0f23cc801600c80a6073803900fcbfe0048ce233a8006108841e10f843202c830288b80462c98cb100ec0e2084a4aa00e807900cc0d6002801a1f9800663fa0f23cc801600c808e0258092073821292a80f200ec1526514033269800a035a6ae28f801600688ce033807e00c807202f8826832823900cc032000400b002802a000803a26d80d203688c60738111002c0d200280d6000803a26d9f8a3d28f223848f3e08f804e9ab8a0e2ff81ce012831a01a8d021d180da17f805e27e80a220f878691d80ba238806e00f8b3603a9f4501be09681c8419012c00a0c6806a34080d6000803a26d80d2226806e01281ce7e2803e3d28f5202b80ea3848da27f98b3632f80fa13781ee1efa09603f814a8289df901bcbfe035406b03688ce00080d200e89b600289ae1d1a0dd017c0b603b818601e404f0c680ca000868e034403300d8029005c0d62ff80120138016006831a00187e6114843201a806e0158032030805e039406f00580d6013831a001801a1f98bfe10c845201a8012022819a017c21263f805d01adcb27564057004809a01598fe008404f022808201d9c52013809a0358bfe004804e01d808a0209c52005831a0018cea338805603098fe09d80b2008404f035831a3468076022808271480162ff801233a8ce20138706031a0fa09d80b201b404f00086860bb4017005831a346808201d80d66ab97425cf9e9e141802a00780de5f4810e02a806a7a9401702080766ab80160208452631401700080d601d804e1418015013da6616185821549ac2674a5be6aa400f003804d00bc00e00b40530038051023c00e02340ff003828103ec00e0b240f7003838103cc00e03f40ef003816103ac00e05540e30038821036c00e0b740d300395b9032c00e90240c70038305030c00e0c340bf003936902ec00e59740b70039665029c00e4dc409f00391f9026c00e1c240930039521021c00e54a407f003931901ec00e50b40670039429015c00e1c540473c083f6007403f141a199001c00e0018bfe0048cee07880460c3800200f80565f197166e24057003801e0368b7e67983c6676403f00398ea11b803e0728025011cbfe141801a00483461038b8232f8cea0279e9e23a400701e8bfe001801233a8ce25c58046015a20201940572ff80125c5805501ec00e00189e22ff801233a8ce2856807a6d38002949868601180b2371838101ec00e00189e22ff807e01180920159b4e003800601f8bfe0118092015801e00a80de278801233b9e4a04da15a3a2836a01e8085015cbfe0048cee0898dde2788bfe0048cea338a15a01580b277c40932ff801233a8ce22dfa202024806703b806613a805602ca2a1019e5be8308065024c01e7f58cee0249e4a0d88085024c00e6ce407f00380062788bfe004a5265c59b4d001c01a2ff8b820938506001403b003831a56e803a1a3a409016c0d62ff8059012ca0e28c8049002c31a024800a233807d002c00e54d836e50d937a09c8092292800a5818029002c07e003937a0db943609c8092292953605482ba0028e064a6a492064834e139825a007400b00395360db943605480924de800a170807e7e382d61298231002c00e4ea800a5984093003816901fc00e067403b1a480d500ac09a00380920c580d6003936200a958600e807e547800e024a55e3939f3a61d86ea07f915a1f9963607d92465ca8c12576402b00380d6024936200e807e09c915a04287e658d802a4a1a22a071a24100ac00e4d88092035915a1f981f658d97027f58cda0c0a2d607395da58b82f200a892d026cdc6024c00e0249639017c02277c401f003805e00380d602992320dd93ce4be801e034961a1f994b207394aa701a1ce529a20202640a702980af0039619029c00e4be801e03480a652a80d61f9807252c993652940a7003a35a003801e0dd93ce4be94ae7708f6a609863243540a3003952e018931900ec00e00e409f0c980060ba409b00392f20029485025c00e4d980620584093002938500dc1761629c05001c00600d408b0018455020c006060407b001891901cc00601c407700181e501bc00649340670018559016c0065f7405700181f9012c0063664047001847d010c00619d403b58e80624d8403300185be07e402f502868e4b440230018d6e0a38121005c0060a240030018001004cd92001c0d6059807a0048006005a18e00b40130038022003804200180168638cb232f84621a7801221e830a5438712016401300180168638011005c00e00880420058cb232f8006118800e00b801221e8031004c02e003869e0c6830a))))) (ReplayFast.packedGroup 2 0x2001800e002868e01880f5002c016001802200080a6002802a00d808d002c006008801602989a629080d6002800e0288bfe0048cda006807202f88ba062a5b60078196))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28220 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(zp true [14,26,55] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1881,(zp false [3,18,39] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u126 (R u86 Z2778 86) 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R Z189 u72 72),(zp true [26,31] [16] 1 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1238 86),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,24,57] [] 0 0 (by decide)) u6 6),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [29,30,39] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1421,(zp true [28,35,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [9,17,57] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(zb 3 4 (by decide))⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1604,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1604,Z1604⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u86 Z1128 86),(zp true [14,35,55] [] 0 0 (by decide)),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1966 u6 6),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2841,(zp false [23,24,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z244,(zp true [28,38] [32] 0 1 (by decide)),Z244,Z244⟩,⟨(R u26 Z1308 26),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u6 6),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3092,(zp false [33,51,54] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z593,(zp true [11,19,59] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1488,(zp true [31,35,59] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u64 Z1643 64),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2651,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2651,Z2651⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u86 Z1147 86),(zp true [19,26,28] [] 0 0 (by decide)),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2038,(zp false [3,39,57] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u64 Z2857 64),(zp false [23,39,53] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [31,59] [16] 1 0 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1324 26),(zp true [26,28,59] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.1.2.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,28,59] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1519,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1519,Z1519⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z992,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [24,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2672,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2672,Z2672⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [19,55] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1164,(zp true [19,35,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2061,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u6 6) u16 16),Z2061,Z2061⟩,⟨Z2893,(zp false [24,29,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1398,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1398,Z1398⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u64 (R u63 (zu 63 0 [62,55,31] (by decide)) 63) 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),(zp true [41,55,59] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1008,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1064 u22 22),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1886,(zp false [3,20,30] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u63 Z2801 63),(zp false [20,24,57] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z193 u72 72),(zp true [26,38] [32] 0 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2175,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u6 6) u92 92),Z2175,Z2175⟩,⟨bk107.2.2.2.2.1.1,(zp false [29,30,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,14,19] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1426 26),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk109.2.1.1.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u86 Z1133 86),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2000,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2000,Z2000⟩,⟨(R u64 Z2845 64),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [28,59] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1312 26),(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R Z3102 u92 92),(zp false [39,53,54] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z609,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z609,Z609⟩,⟨Z1493,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1493,Z1493⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,39,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨Z959,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1659,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1659,Z1659⟩,⟨Z2659,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2659,Z2659⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1152,(zp true [19,26,55] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2046,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u6 6) u92 92),Z2046,Z2046⟩,⟨Z2867,(zp false [23,51,54] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1330 26),(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1531 26),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z996,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z996,Z996⟩,⟨Z1754,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1754,Z1754⟩,⟨Z2676,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1168,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1168,Z1168⟩,⟨(R u8 Z2065 8),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u6 6) u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z489,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z489,Z489⟩,⟨(R Z1407 u92 92),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z755,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1583,(zp false [3,29] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 27 3 (by decide))⟩,⟨⟨Z1019,(zp true [14,19,35] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1833,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1833,Z1833⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u86 Z1077 86),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1890,(zp false [3,23,29] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2819,(zp false [20,29,30] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [26,55] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u26 Z1261 26),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2180,(R (zp false [5,29,33] [] 0 0 (by decide)) u6 6),Z2180,Z2180⟩,⟨bk107.2.2.1.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,14,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1430,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1430,Z1430⟩,⟨bk109.2.1.1.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1626,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1626,Z1626⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u86 Z1138 86),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z2021 u47 47),(zp false [3,29,51] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 Z2849 64),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1316 26),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩,⟨⟨(R Z615 u92 92),(zp true [11,26,41] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1509,(zp true [31,38,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z983 u87 87),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2663,(zp false [17,23,57] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1156,(zp true [19,28,55] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2051,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u6 6) u16 16),Z2051,Z2051⟩,⟨Z2878,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1365,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1365,Z1365⟩,⟨Z2242,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1000,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R Z1778 u102 102),(zp false [29,53] [46] 0 1 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2680,(zp false [17,29,39] [] 0 0 (by decide)),Z2680,Z2680⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),Z161,Z161⟩,⟨Z1206,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1206,Z1206⟩,⟨Z2081,(R (zp false [5,17,57] [] 0 0 (by decide)) u6 6),Z2081,Z2081⟩,⟨(R u126 Z2973 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1411 u92 92),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.2.1.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨Z767,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z767,Z767⟩,⟨(R u63 Z1587 63),(zp false [3,51] [46] 0 1 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1028,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1028,Z1028⟩,⟨Z1856,(zp false [3,17,24] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R Z2756 u22 22) u62 62),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u86 Z1124 86),(zp true [14,31,55] [] 0 0 (by decide)),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1949,(zp false [3,23,54] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [28,31] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1302 u90 90),(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2203,(R (zp false [5,29,54] [] 0 0 (by decide)) u6 6),Z2203,Z2203⟩,⟨(R u64 Z3065 64),(zp false [29,51,54] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,19,31] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1470,(zp true [31,35,38] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk109.1.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z883,Z883⟩,⟨(R u64 Z1634 64),(zp false [9,57] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,(zp false [17,18,29] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u86 Z1143 86),(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2028,(zp false [3,30,54] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2853,(zp false [23,29,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1320 26),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk107.2.1.1.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,28,31] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1515,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2505 49),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2667,(zp false [17,24,39] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1160,(zp true [19,31,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2055,(R (zp false [5,9,51] [] 0 0 (by decide)) u6 6),Z2055,Z2055⟩,⟨(R Z2888 u128 128),(zp false [24,29,30] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1383,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (R u63 (zu 63 0 [62,59,55] (by decide)) 63) 64)⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1575,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 25 2 (by decide))⟩,⟨⟨Z1004,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨(R Z1782 u102 102),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u6 6) u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z177,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),Z177,Z177⟩,⟨(R u8 Z1218 8),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u87 87) u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2100 u72 72) u112 112),(R (zp false [5,20,39] [] 0 0 (by decide)) u6 6),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2986,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z512,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u26 Z1416 26),(zp true [28,31,59] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨Z775,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨(R u63 Z1591 63),(R (R (zp false [5,15] [46] 0 1 (by decide)) u6 6) u16 16),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z1037 u92 92),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,(zp false [3,17,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u126 Z2762 126),(zp false [18,29,33] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1042,(zp true [14,26,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1882,(zp false [3,18,51] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2787,(zp false [18,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z190 u72 72),(zp true [26,31] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u86 Z1240 86),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u6 6) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1423,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1423,Z1423⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1610,(zp false [6,30] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1129 86),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨(R Z1967 u6 6),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u64 Z2842 64),(zp false [23,24,54] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [28,41] [32] 0 1 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1309 26),(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102) u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3099 u128 128),(zp false [33,53,54] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z596,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z596,Z596⟩,⟨Z1489,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1489,Z1489⟩,⟨bk45.2.2.1.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z936,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z936,Z936⟩,⟨(R Z1646 u16 16),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2652,(zp false [17,20,29] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1149,(zp true [19,26,31] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2041,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u6 6) u16 16),Z2041,Z2041⟩,⟨(R u64 Z2858 64),(zp false [23,39,54] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [31,59] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1325 26),(zp true [26,31,35] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1520 26),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨Z993,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z993,Z993⟩,⟨Z1731,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1731,Z1731⟩,⟨Z2673,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1165,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1165,Z1165⟩,⟨(R u8 Z2062 8),(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u6 6) u16 16) u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨bk49.2.2.2.1.1,(zp false [24,30,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z472,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z472,Z472⟩,⟨Z1399,(zp true [26,41,55] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u64 (R u63 (zu 63 0 [62,47,31] (by decide)) 63) 64)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1580,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1009,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1065 u22 22),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1887,(zp false [3,20,39] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u63 Z2807 63),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z194,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z194,Z194⟩,⟨Z1254,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨Z2176,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u6 6) u92 92),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.2,(zp false [29,33,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,14,26] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1427 26),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk109.1.2.2.1.2,(zp false [9,23,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(zp false [9,17] [46] 0 1 (by decide)),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u86 Z1134 86),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z2017 u47 47),(zp false [3,29,30] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2846,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z309 8),(zp true [28,59] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1313 26),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk43.1.2.2.1.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [51,53,54] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1497,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1497,Z1497⟩,⟨bk45.2.1.2.1.1,(zp false [9,39,54] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z960,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1665,(zp false [17,29] [40] 1 0 (by decide)),Z1665,Z1665⟩,⟨Z2660,(zp false [17,23,29] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1153,(zp true [19,26,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2048,(R (zp false [5,6,29] [] 0 0 (by decide)) u6 6),Z2048,Z2048⟩,⟨Z2872,(zp false [23,53,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [35,55] [32] 0 1 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1333 26),(zp true [26,31,55] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,31,55] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u86 Z1547 86),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 20 5 (by decide))⟩,⟨⟨Z997,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102) u112 112),Z997,Z997⟩,⟨Z1755,(zp false [29,33] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨Z2677,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2677,Z2677⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1170,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1170,Z1170⟩,⟨(R u8 Z2067 8),(R (zp false [5,17,24] [] 0 0 (by decide)) u6 6),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2942,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z500,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z500,Z500⟩,⟨(R Z1408 u92 92),(zp true [26,55,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨Z756,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨Z1584,(zp false [3,29] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1021,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1021,Z1021⟩,⟨Z1837,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1094 u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk45.1.1.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2834 u127 127),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [26,55] [32] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1292,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1292,Z1292⟩,⟨Z2200,(R (zp false [5,29,39] [] 0 0 (by decide)) u6 6),Z2200,Z2200⟩,⟨(R Z3047 u127 127),(zp false [29,39,53] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z565,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z565,Z565⟩,⟨Z1432,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1432,Z1432⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1629 64),(zp false [9,29] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u86 Z1139 86),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2023,(zp false [3,29,53] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2850,(zp false [23,29,30] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z348 u72 72),(zp true [31,38] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1317 26),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R Z616 u92 92),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1510,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R Z984 u87 87),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [18,29] [40] 1 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2664,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,26] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1157,(zp true [19,31,35] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2052,(R (zp false [5,9,17] [] 0 0 (by decide)) u6 6),Z2052,Z2052⟩,⟨Z2879,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2879,Z2879⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1371,(zp true [26,35,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u63 (zu 62 0 [63,60,54] (by decide)) 63) 64)⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1572,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u102 102) u112 112),Z1572,Z1572⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1001,Z1001⟩,⟨(R Z1779 u102 102),(zp false [29,54] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2681,(zp false [17,29,51] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),Z165,Z165⟩,⟨(R u8 Z1207 8),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2096 u102 102) u112 112),(R (zp false [5,18,29] [] 0 0 (by decide)) u6 6),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨(R u126 Z2978 126),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,(zp true [28,31,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R Z2294 u112 112),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zb 0 2 (by decide))⟩,⟨⟨Z772,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u63 Z1588 63),(R (zp false [5,9] [40] 1 0 (by decide)) u6 6),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1031,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1031,Z1031⟩,⟨Z1858,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1858,Z1858⟩,⟨(R Z2757 u22 22),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u86 Z1125 86),(zp true [14,31,59] [] 0 0 (by decide)),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1955,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [20,29,54] [] 0 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1304 u90 90),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2204,(R (zp false [5,33,39] [] 0 0 (by decide)) u6 6),Z2204,Z2204⟩,⟨(R u64 Z3070 64),(zp false [29,51,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,19,41] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1472,(zp true [31,35,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1636,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1636,Z1636⟩,⟨Z2628,(zp false [17,18,39] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u86 Z1144 86),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2029,(zp false [3,33,39] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u64 Z2854 64),(zp false [23,29,53] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1321 26),(zp true [26,28,41] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,18,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1516,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z1516,Z1516⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z989,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [23,29] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2669,(zp false [17,24,54] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1161,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨(R u8 Z2056 8),(R (zp false [5,9,53] [] 0 0 (by decide)) u6 6),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2890 u128 128),(zp false [24,29,39] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1384,(zp true [26,38,41] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (R u63 (zu 63 0 [62,59,47] (by decide)) 63) 64)⟩,⟨⟨Z724,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨(R u63 Z1576 63),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u6 6),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [17,30,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z181,Z181⟩,⟨(R u8 Z1220 8),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R (zp false [5,23,29] [] 0 0 (by decide)) u6 6),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2989 126),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1417 26),(zp true [28,35,38] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z776,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u63 Z1592 63),(R (zp false [5,24] [40] 1 0 (by decide)) u6 6),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1038,(zp true [14,26,31] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1876,(zp false [3,18,23] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u126 (R u86 Z2769 86) 126),(zp false [18,29,39] [] 0 0 (by decide)),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,41] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(zp true [14,28,31] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1884,(zp false [3,20,23] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u63 Z2795 63),(zp false [20,23,29] [] 0 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z191,(zp true [26,35] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u86 Z1242 86),(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,27,33] [] 0 0 (by decide)) u6 6) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u63 bk43.2.2.2.2.2.2 63),(zp false [29,30,53] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.2 63),(R u63 bk43.2.2.2.2.2.2 63)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1424 26),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R (R Z1620 u87 87) u127 127),(zp false [6,39] [46] 0 1 (by decide)),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk49.2.1.1.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),Z35,Z35⟩,⟨(R u86 Z1131 86),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R Z1969 u6 6),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2843,(zp false [23,24,57] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z300,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),Z300,Z300⟩,⟨(R u26 Z1310 26),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,9,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [39,51,53] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z602,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z602,Z602⟩,⟨Z1490,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨Z941,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1653,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1653,Z1653⟩,⟨Z2653,(zp false [17,20,57] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1150,(zp true [19,26,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2043,(R (zp false [5,6,18] [] 0 0 (by decide)) u6 6),Z2043,Z2043⟩,⟨Z2859,(zp false [23,39,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1326 26),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1522,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1522,Z1522⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z994,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1742,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1742,Z1742⟩,⟨Z2674,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1166,(zp true [19,35,55] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2063,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u6 6) u16 16),Z2063,Z2063⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u26 Z475 26),(zp true [41,55] [32] 0 1 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1403,(zp true [26,41,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z752,(zp true [11,55,59] [] 0 0 (by decide)),Z752,Z752⟩,⟨(R u63 Z1581 63),(zp false [3,17] [46] 0 1 (by decide)),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 26 3 (by decide))⟩,⟨⟨Z1016,(zp true [14,19,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1068,(zp true [14,28,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1888,(zp false [3,20,54] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2810,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1255 26),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2177,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u6 6) u92 92),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,14,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1428 26),(zp true [28,41,55] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk109.2.1.1.2.1,(zp false [9,23,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(zp false [9,23] [40] 1 0 (by decide)),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u86 Z1135 86),(zp true [14,41,55] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z2018 u47 47),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2847,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z310 8),(zp true [31,35] [16] 1 0 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1314 26),(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z613,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z613,Z613⟩,⟨Z1498,(zp true [31,38,41] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [9,51,54] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z971,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z971,Z971⟩,⟨(R Z1672 u92 92),(zp false [17,30] [46] 0 1 (by decide)),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2661,(zp false [17,23,51] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1154,(zp true [19,28,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2049,(R (zp false [5,6,39] [] 0 0 (by decide)) u6 6),Z2049,Z2049⟩,⟨Z2873,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1360,(zp true [26,31,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z665 u78 78),(zp true [11,31,59] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u126 Z1549 126),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u102 102) u112 112),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 22 0 (by decide))⟩,⟨⟨Z998,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),Z998,Z998⟩,⟨Z1771,(zp false [29,51] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨Z2678,(zp false [17,29,30] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1173,(zp true [19,41,55] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨(R u8 Z2068 8),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u6 6) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2946,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1409 u92 92),(zp true [28,31,35] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u62 62) 64)⟩,⟨⟨Z758,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u63 Z1585 63),(zp false [3,39] [40] 1 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1022,(zp true [14,19,59] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1850,(zp false [3,17,18] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2731,(zp false [18,24,30] [] 0 0 (by decide)),Z2731,Z2731⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u86 Z1122 86),(zp true [14,31,41] [] 0 0 (by decide)),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1913,(zp false [3,23,39] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1293,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨Z2201,(R (zp false [5,29,51] [] 0 0 (by decide)) u6 6),Z2201,Z2201⟩,⟨Z3052,(zp false [29,39,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z579,(zp true [11,14,55] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1438,(zp true [28,55,59] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.2.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1630,(zp false [9,29] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u86 Z1140 86),(zp true [14,55,59] [] 0 0 (by decide)),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2025,(zp false [3,29,54] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u64 Z2851 64),(zp false [23,29,33] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zp true [31,41] [16] 1 0 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1318 26),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨(R Z617 u92 92),(zp true [11,26,55] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1513,(zp true [31,41,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨(R Z985 u87 87),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(zp false [20,39] [46] 0 1 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2665,(zp false [17,24,29] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,31] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1158,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨(R u8 Z2053 8),(R (zp false [5,9,30] [] 0 0 (by decide)) u6 6),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2885,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2885,Z2885⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [37,47] [32] 0 1 (by decide)) u102 102) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1381,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64)⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u102 102) u112 112),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1573,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u112 112),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1002,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R Z1780 u102 102),(zp false [29,57] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Z175,Z175⟩,⟨(R u8 Z1209 8),(zp true [19,55,59] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (zp false [5,18,54] [] 0 0 (by decide)) u6 6),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2983 126),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [55,59] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1414 26),(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z773,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1589,(R (R (zp false [5,15] [40] 0 0 (by decide)) u6 6) u16 16),Z1589,Z1589⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1034,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1034,Z1034⟩,⟨Z1869,(zp false [3,17,29] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2758 u22 22) u62 62),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩,(zb 63 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u86 Z1126 86),(zp true [14,35,41] [] 0 0 (by decide)),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1964,(zp false [3,24,39] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [28,35] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1305 u90 90),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2206,(R (zp false [5,39,53] [] 0 0 (by decide)) u6 6),Z2206,Z2206⟩,⟨Z3076,(zp false [29,53,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1473,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨(R u109 Z2328 109),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u86 Z921 86),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u64 Z1638 64),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2646,(zp false [17,18,51] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u86 Z1145 86),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2032,(zp false [3,39,51] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 Z2855 64),(zp false [23,29,54] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [31,55] [16] 1 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1322 26),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [11,28,41] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1517,(zp true [31,55,59] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z990,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [23,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2670,(zp false [17,24,57] [] 0 0 (by decide)),Z2670,Z2670⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1162,(zp true [19,31,55] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u8 Z2058 8),(R (zp false [5,9,57] [] 0 0 (by decide)) u6 6),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2891 u128 128),(zp false [24,29,51] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z455,(zp true [38,55] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1385,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (R u63 (zu 63 0 [62,59,31] (by decide)) 63) 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(zp true [11,41,55] [] 0 0 (by decide)),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1577,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z1006,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1006,Z1006⟩,⟨Z1807,(R (zp false [3,5,29] [] 0 0 (by decide)) u6 6),Z1807,Z1807⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z187,Z187⟩,⟨(R u8 Z1221 8),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,24,27] [] 0 0 (by decide)) u6 6) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2996 u90 90),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1418,(zp true [28,35,41] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.1.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z809,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1599,(R (zp false [5,39] [40] 1 0 (by decide)) u6 6),Z1599,Z1599⟩,⟨Z2575,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 31 4 (by decide))⟩,⟨⟨(R Z1039 u92 92),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨(R u126 Z2771 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1057,(zp true [14,28,41] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1885,(zp false [3,20,29] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u63 Z2796 63),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1245,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1245,Z1245⟩,⟨Z2155,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u6 6) u92 92),Z2155,Z2155⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [29,30,54] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1425 26),(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 7 2 (by decide))⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R Z1621 u127 127),(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u86 Z1132 86),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1996,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1996,Z1996⟩,⟨Z2844,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z306 8),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u26 Z1311 26),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [39,51,54] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z606,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z606,Z606⟩,⟨Z1492,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1492,Z1492⟩,⟨bk45.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z957,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1654,(zp false [17,23] [46] 0 1 (by decide)),Z1654,Z1654⟩,⟨Z2654,(zp false [17,23,24] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [14,41] [16] 1 0 (by decide)),Z87,Z87⟩,⟨Z1151,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1151,Z1151⟩,⟨Z2044,(R (zp false [5,6,20] [] 0 0 (by decide)) u6 6),Z2044,Z2044⟩,⟨(R u64 Z2860 64),(zp false [23,51,53] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1327 26),(zp true [26,31,41] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,31,41] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u26 Z1525 26),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z995,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1749,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1749,Z1749⟩,⟨Z2675,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1167,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1167,Z1167⟩,⟨(R u8 Z2064 8),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u6 6) u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z478 26),(zp true [41,59] [32] 0 1 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1404,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z753,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨(R u63 Z1582 63),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1018,(zp true [14,19,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.2.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u86 Z1076 86),(zp true [14,31,35] [] 0 0 (by decide)),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1889,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z1889,Z1889⟩,⟨Z2816,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [26,55] [16] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u26 Z1260 26),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2178,(R (zp false [5,29,30] [] 0 0 (by decide)) u6 6),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,14,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1429 26),(zp true [28,41,59] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1625,Z1625⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 36 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u86 Z1137 86),(zp true [14,41,59] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z2020 u47 47),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 Z2848 64),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z320,(zp true [31,35] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u26 Z1315 26),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z614 u92 92),(zp true [11,26,31] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1503,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,53,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z982,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R (R Z1673 u92 92) u128 128),(zp false [17,51] [46] 0 1 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2662,(zp false [17,23,54] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1155,(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),Z1155,Z1155⟩,⟨Z2050,(R (zp false [5,6,54] [] 0 0 (by decide)) u6 6),Z2050,Z2050⟩,⟨Z2876,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z406,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z406,Z406⟩,⟨Z1362,(zp true [26,35,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u107 Z2241 107),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨(R (R Z692 u6 6) u16 16),(zp true [11,35,41] [] 0 0 (by decide)),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨Z999,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z999,Z999⟩,⟨Z1772,(zp false [29,53] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨Z2679,(zp false [17,29,33] [] 0 0 (by decide)),Z2679,Z2679⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1201,(zp true [19,41,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u8 Z2069 8),(R (zp false [5,17,29] [] 0 0 (by decide)) u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u26 Z2962 26),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z764,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1586,(zp false [3,39] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 28 2 (by decide))⟩,⟨⟨Z1025,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1025,Z1025⟩,⟨Z1853,(zp false [3,17,23] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2734,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u86 Z1123 86),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2836 u87 87),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1301 u90 90),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2202,(R (zp false [5,29,53] [] 0 0 (by decide)) u6 6),Z2202,Z2202⟩,⟨(R u64 Z3063 64),(zp false [29,51,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [11,19,26] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,24,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1632 64),(zp false [9,53] [40] 1 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u86 Z1142 86),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2026,(zp false [3,30,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2852,(zp false [23,29,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1319 26),(zp true [26,28,31] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z618,(zp true [11,26,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1514,(zp true [31,41,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z986,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2666,(zp false [17,24,30] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1159,(zp true [19,31,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2054,(R (zp false [5,9,39] [] 0 0 (by decide)) u6 6),Z2054,Z2054⟩,⟨(R Z2887 u128 128),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1382,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u102 102) u112 112),Z1382,Z1382⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63)⟩,⟨⟨(R Z696 u6 6),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1574,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),Z1574,Z1574⟩,⟨Z2522,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z2522,Z2522⟩,(zb 25 0 (by decide))⟩,⟨⟨Z1003,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1003,Z1003⟩,⟨Z1781,(zp false [39,54] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),Z176,Z176⟩,⟨(R u8 Z1211 8),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R (zp false [5,20,29] [] 0 0 (by decide)) u6 6),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2984 126),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1415 26),(zp true [28,31,55] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z774,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z774,Z774⟩,⟨(R u63 Z1590 63),(R (R (zp false [5,15] [40] 1 0 (by decide)) u6 6) u16 16),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z1036 u92 92),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1873,(zp false [3,17,39] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R (R Z2760 u22 22) u62 62),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u86 Z1127 86),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1965 u6 6),(zp false [3,24,57] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2840,(zp false [23,24,29] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1306,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),Z1306,Z1306⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u6 6),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3080,(zp false [29,53,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,19,55] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1487,(zp true [31,35,55] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨Z2329,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u86 Z922 86),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u64 Z1640 64),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2650,(zp false [17,20,24] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u86 Z1146 86),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2035,(zp false [3,39,53] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2856,(zp false [23,39,51] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z360 8),(zp true [31,55] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1323 26),(zp true [26,28,55] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1518,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z991,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [23,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2671,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [19,55] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1163,(zp true [19,31,59] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2060,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u6 6) u16 16),Z2060,Z2060⟩,⟨(R Z2892 u128 128),(zp false [24,29,54] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z459,(zp true [38,59] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1397,(zp true [26,38,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,30,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (R u63 (zu 63 0 [62,55,47] (by decide)) 63) 64)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1578,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1007,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1007,Z1007⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u6 6),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [26,28] [32] 0 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1223 u22 22),(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,24,51] [] 0 0 (by decide)) u6 6),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(zp false [29,30,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1419,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1419,Z1419⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1601,(R (zp false [5,57] [40] 1 0 (by decide)) u6 6),Z1601,Z1601⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 31 5 (by decide))⟩,⟨⟨(R Z1040 u92 92),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1880,(zp false [3,18,29] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u126 (R u86 Z2775 86) 126),(zp false [18,29,53] [] 0 0 (by decide)),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
