import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s38316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055535644) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 1008911876090232860) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663206) (lf 134153170223166) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 110512261177481) (lf 116561320263764) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094107699) (lf 8265006123018195828766) (lf 4094107699) (lf 4094107699)) (node (lf 5436416017) (lf 9002839848374808018958) (lf 5436416017) (lf 5436416017)) (lf 136905775554793)) (node (node (lf 44531361898505) (lf 1144050655733727352) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013887643) (lf 1116992774689718316) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 6789203550022498926628) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 10478020865789331144716) (lf 8265060158517142978576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853765) (lf 7527172407557188288576) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 1507384) (lf 16577847527) (lf 16577847527)) (lf 3408225))) (node (node (node (lf 1597587) (lf 138551552344092) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 1144026463994478620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 42333143932939) (lf 927847087293972544) (lf 42333143932939) (lf 42333143932939)) (node (lf 4093943829) (lf 9371864810638310735902) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229322158224) (lf 6936714443421567451156) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980599027)) (node (node (lf 936828446616682632) (lf 6346391609265000529936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107757) (lf 9150503889449974857772) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 127554355527716) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522845)) (node (node (lf 12819095695) (lf 9372062961325334003728) (lf 12819095695) (lf 12819095695)) (node (lf 15503843527) (lf 9298086860234290741312) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 1605700) (lf 136904835899593) (lf 136904835899593)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723149) (lf 6346436652957855711262) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300559) (lf 103363488743436) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576213)) (node (node (lf 112709673787525) (lf 1008916280780783688) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076626847213796245654) (lf 7379472340983537303592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 9002812830075578630164) (lf 729159) (lf 729159)) (lf 139105067245805)) (node (node (lf 2080563207) (lf 819749699845455888) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117047) (lf 900825490804768832) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 1351843) (lf 864783491727163420) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 9371900862525073948744) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 7674674294856513683506) (lf 16040943787) (lf 16040943787)) (lf 3539325))) (node (node (node (lf 1122313) (lf 864785697394393132) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 9150359766565317345310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465229) (lf 107761535320076) (lf 5436465229) (lf 5436465229)) (lf 16712130791)) (node (node (lf 43432789794823) (lf 1008922877850550356) (lf 43432789794823) (lf 43432789794823)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 7674593222366639472676) (lf 8120901705) (lf 8120901705)) (lf 1720444884563640382)) (node (node (lf 1515669) (lf 1135007171320184848) (lf 1515669) (lf 1515669)) (node (lf 12953559225) (lf 1144026467752984652) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 129753781469226) (lf 16443580645) (lf 16443580645)) (lf 3539277)) (node (node (lf 100616656707719) (lf 1116987273641295900) (lf 100616656707719) (lf 100616656707719)) (node (lf 5167996939) (lf 9371954909019137376334) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 9002947957855609290808) (lf 130307497500845) (lf 130307497500845)) (lf 1008895936393117712)))) (node (node (node (node (lf 1138821) (lf 112161125400604) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 918844280247222300) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 101164197019656) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976937) (lf 129755526299716) (lf 7449976937) (lf 7449976937))) (node (node (lf 2885787659) (lf 123158390030432) (lf 2885787659) (lf 2885787659)) (node (lf 4094058533) (lf 7527172388865490616350) (lf 4094058533) (lf 4094058533)) (node (lf 114912858316945) (lf 8781505941087655018510) (lf 114912858316945) (lf 114912858316945)) (lf 136905708437736)) (node (node (lf 1225023080250851336) (lf 756683904920027152) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1126004373065187482) (lf 7527136367765052981292) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820749) (lf 97867541135396) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 85837127663780156267462668) (lf 8265069165716397735952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 127555966140476) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 100066498166814) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 1135020364117164060) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 78074720927756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528306159701)) (node (node (lf 42334217707533) (lf 1008911880586788928) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957927) (lf 8265096195010743402526) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711230532) (lf 93468420816916) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17114816747)) (node (node (lf 801725406134829203) (lf 7600770206279531741200) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16980123837) (lf 9150512896649229615148) (lf 16980123837) (lf 16980123837)) (node (lf 193520556802136) (lf 134151425392676) (lf 193520556802136) (lf 193520556802136)) (lf 3490079)) (node (node (lf 1581215) (lf 100066161573916) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 9298113881832055013440) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 134154378182736) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 1116999920575774750) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 7527028273677414498334) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 127552744914956) (lf 131405532717255) (lf 131405532717255)) (lf 139104664461525)) (node (node (lf 918813498284261508) (lf 954875284275494988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362543145) (lf 9150359772062875484200) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 101165002326036) (lf 581655) (lf 581655)) (lf 139104664395965)) (node (node (lf 1499287) (lf 7822194185559232315408) (lf 1499287) (lf 1499287)) (node (lf 140200551833759) (lf 1008911881861857344) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 103365502009386) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 1351717) (lf 954855485616750620) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 9372081006510169096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8781496953679609561138) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 9740205152083120300038) (lf 1008900885470511148) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2886000655) (lf 900819991636017182) (lf 2886000655) (lf 2886000655)) (node (lf 44535523123217) (lf 127552744914956) (lf 44535523123217) (lf 44535523123217)) (lf 17114783975)) (node (node (lf 113810124972175) (lf 1117015863829921888) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819341467) (lf 9298113868637915480104) (lf 12819341467) (lf 12819341467)) (node (lf 1007691) (lf 93469494558756) (lf 1007691) (lf 1007691)) (lf 140204511772862)) (node (node (lf 1269787) (lf 7600923328666862616592) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 1135020368009855054) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 114361155321906) (lf 15906676933) (lf 15906676933)) (lf 3490127)) (node (node (lf 1035927981128999074) (lf 109963377180700) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772278987) (lf 9298167936022699835476) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 134152767569976) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1135014318145765392)))) (node (node (node (node (lf 1138823) (lf 116559171977244) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 1117002666804314140) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 127552476479496) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260479568) (lf 129756331606096) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13624254603) (lf 139650191876222) (lf 13624254603) (lf 13624254603)) (node (lf 7852154917) (lf 9150485867354883948574) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556937) (lf 8781587005880947834894) (lf 123709085556937) (lf 123709085556937)) (lf 136905574121656)) (node (node (lf 114908697059469) (lf 900799095143366672) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 9150449846254446313516) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 9002839860469435924516) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 1288063580369010710) (lf 8265096187314162008080) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032805) (lf 1540156) (lf 8121032805) (lf 8121032805)) (lf 3178861))) (node (node (node (lf 4630618117) (lf 900809546275553310) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1135023662652096540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8781388846397831544844) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 81000834017446539126980612) (lf 1135012667535654947) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 9150593953745941037086) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 101165002326036) (lf 134705007206597) (lf 134705007206597)) (lf 2072701)) (node (node (lf 1946329093) (lf 9297870661063897497616) (lf 1946329093) (lf 1946329093)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 114360350015526) (lf 15101296848) (lf 15101296848)) (lf 3162411)) (node (node (lf 15101075615) (lf 927828389891653660) (lf 15101075615) (lf 15101075615)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 134155988795496) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 9297915704756752678942) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071971074416656582) (lf 1146892) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1117027414004498644)) (node (node (lf 1171471) (lf 1144026468625399884) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 1008906383364194344) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 107762072190996) (lf 1630359) (lf 1630359)) (lf 1139548161054572732)) (node (node (lf 12282224791) (lf 9371720687753653223440) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702584) (lf 954873084379824200) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 129753781469226) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 125905692598437) (lf 1144006672784883740) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 9371900864724097204300) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 127555295051826) (lf 7315497005) (lf 7315497005)) (lf 107212047613968))) (node (node (node (lf 11342520455) (lf 1144021519279570988) (lf 11342520455) (lf 11342520455)) (node (lf 1360147564766511142) (lf 1008906382693105694) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 53331750395977) (lf 134149814779916) (lf 53331750395977) (lf 53331750395977)) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 1135030259721961539) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16845873331) (lf 9298275998224501112872) (lf 16845873331) (lf 16845873331)) (node (lf 1810635) (lf 104464611000356) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 2080595987) (lf 9298023783451228373008) (lf 2080595987) (lf 2080595987)) (node (lf 46734143692805) (lf 1135023666544738388) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 103366441533496) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 1384489) (lf 123157516910620) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 9372081013107238862932) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8560226102284798001212) (lf 1957999) (lf 1957999)) (lf 107212987154460)))) (node (node (node (node (lf 1204363) (lf 123158389325852) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 954875276826345500) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510062301325) (lf 103363220307976) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317388120144) (lf 130857453863016) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11476885643) (lf 918839882200645667) (lf 11476885643) (lf 11476885643)) (node (lf 7852236857) (lf 7822338308443889827870) (lf 7852236857) (lf 7852236857)) (node (lf 1008921229322191048) (lf 134149948997646) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389615723)) (node (node (lf 9731940489) (lf 1008885487810871312) (lf 9731940489) (lf 9731940489)) (node (lf 35738221912093) (lf 9150485875051465343020) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980386013) (lf 103365099356196) (lf 16980386013) (lf 16980386013)) (lf 3391773)) (node (node (lf 10671579287) (lf 9150593946049359642640) (lf 10671579287) (lf 10671579287)) (node (lf 4899528711) (lf 9371864829330008408128) (lf 4899528711) (lf 4899528711)) (node (lf 66527500509225) (lf 1556542) (lf 66527500509225) (lf 66527500509225)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 954849988058570782) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 1144037459110920220) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758551566) (lf 7231889365801174908940) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389566549)) (node (node (lf 95117487743115) (lf 1144019869408149568) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015642742935) (lf 9372062969021915398174) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960574849172) (lf 134150351650836) (lf 120960574849172) (lf 120960574849172)) (lf 14020088513050675347516)) (node (node (lf 14295408773) (lf 8264898028930557345808) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 9371954890327439704108) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 123158188507280) (lf 1134993975837704220) (lf 123158188507280) (lf 123158188507280)) (node (lf 99135754527523827993837576) (lf 7600977402648716738632) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726091) (lf 1933420) (lf 15906726091) (lf 15906726091)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 954870334661230632) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 7379472335485979164702) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 7674692288364302270476) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523817079)) (node (node (lf 5301739535) (lf 1135020368882270286) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 7527136365566029725736) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 129752305074196) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 1237129) (lf 927841588460765200) (lf 1237129) (lf 1237129)) (node (lf 175926223028280) (lf 954875283403079756) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 97867943788586) (lf 7047258149) (lf 7047258149)) (lf 3490121)) (node (node (lf 1026913085091496068) (lf 918828887084204060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1044949476249747592) (lf 9298276018015710412876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 9002857885863061717048) (lf 139104127639725) (lf 139104127639725)) (lf 864770297587589136))) (node (node (node (lf 11342520453) (lf 107215270101056) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 129751902421006) (lf 53331750395921) (lf 53331750395921)) (lf 13872496543863466033208)) (node (node (lf 927828394254614662) (lf 1144037459110920259) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819259547) (lf 918834391085056044) (lf 12819259547) (lf 12819259547)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131)) (lf 3326211)) (node (node (lf 1302683) (lf 8265042144118633463824) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 1144037462869262432) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 127555697705016) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 31338833174537) (lf 900825483422728220) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735119) (lf 130854501072956) (lf 8523735119) (lf 8523735119)) (lf 107213926793244))))) (node (node (node (node (node (lf 90117) (lf 107215269134364) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 1116998268757737500) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 91268592222216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877774) (lf 9002947964452679057476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13490266249) (lf 123157516910627) (lf 13490266249) (lf 13490266249)) (node (lf 3825623077) (lf 9150449838557864919070) (lf 3825623077) (lf 3825623077)) (node (lf 6510223377) (lf 101164599672846) (lf 6510223377) (lf 6510223377)) (lf 136905775554745)) (node (node (lf 44531361882121) (lf 1144050657881211000) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845791403) (lf 1135007173199233068) (lf 16845791403) (lf 16845791403)) (node (lf 6510321741) (lf 6936777502612443775012) (lf 6510321741) (lf 6510321741)) (lf 3178765)) (node (node (lf 10478164980977407000588) (lf 9150503874056812068880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 7600959383852160712768) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 104466221613116) (lf 16040911047) (lf 16040911047)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 139648916504604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 954876376337989660) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 129751499767816) (lf 130306960629901) (lf 130306960629901)) (lf 16846315699)) (node (node (lf 15944059559941) (lf 927848738507571264) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852236837) (lf 8265069173412979130398) (lf 7852236837) (lf 7852236837)) (node (lf 1008921229187940496) (lf 9002749779680795328532) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980599019)) (node (node (lf 10403094675) (lf 819742003263946768) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 9298077842039919706156) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8781713118765142343716) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 105014031999119) (lf 9372080975723843518480) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 9371873836529263165504) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 127557308317776) (lf 136904835899561) (lf 136904835899561)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1116979577059827742) (lf 11074183301) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 819747501761691678) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405666967751) (lf 104463000387596) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028069)) (node (node (lf 112711552868493) (lf 1117002671837872200) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 7527046293573482151976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 97866467393556) (lf 974937) (lf 974937)) (lf 139105067245757)) (node (node (lf 1237139) (lf 7084324422609508073488) (lf 1237139) (lf 1237139)) (node (lf 12819292319) (lf 918839889314283584) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 134151559610406) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 1368227) (lf 900812289282998300) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 9371954905720602493000) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 8781478939281100046386) (lf 16846250155) (lf 16846250155)) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 864785690951942188) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 9297933719155262193694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 8781587004781436207116) (lf 44535523155985) (lf 44535523155985)) (lf 16712130743)) (node (node (lf 5301854223) (lf 1117009268907638868) (lf 5301854223) (lf 5301854223)) (node (lf 1116998273120780456) (lf 9298023796645367906344) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761931) (lf 91270471270436) (lf 761931) (lf 761931)) (lf 14093884496544902529086)) (node (node (lf 12416360585) (lf 1144014370574942224) (lf 12416360585) (lf 12416360585)) (node (lf 106115624304824) (lf 954876382914707534) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 134151828045866) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 127005875314855) (lf 1135001672419213340) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 9298276019115222040654) (lf 13893214411) (lf 13893214411)) (node (lf 139104127393965) (lf 114361557975096) (lf 139104127393965) (lf 139104127393965)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204357) (lf 112163272884252) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 927851479636181020) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 103363220307976) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 134153572876356) (lf 7449976913) (lf 7449976913))) (node (node (lf 9597722763) (lf 136352529563768) (lf 9597722763) (lf 9597722763)) (node (lf 4094058517) (lf 7600959365160463040542) (lf 4094058517) (lf 4094058517)) (node (lf 123709085573321) (lf 104463134605326) (lf 123709085573321) (lf 123709085573321)) (lf 136905708437688)) (node (node (lf 1225023080250834952) (lf 774698303697944592) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1126004373065121946) (lf 7600923344060025405484) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369941) (lf 6936804524210208047140) (lf 8389369941) (lf 8389369941)) (lf 3375377)) (node (node (lf 10478164998020038557708) (lf 9150512881256066826256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7822338331541218279556) (lf 9298059838636526469184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 129754989428796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 107214598815774) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1144027563506122780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132620) (lf 81373255860236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131123)) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 9150539910550412492830) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200349672429617172) (lf 8707628896098669903892) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2089211)) (node (node (lf 1220629) (lf 7822131135164449013776) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 9298086849239174463532) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802128) (lf 93469628776486) (lf 193520556802128) (lf 193520556802128)) (lf 3522847)) (node (node (lf 1843359) (lf 864777994168942620) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 1704016) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473785))) (node (node (node (lf 1006706695) (lf 1134996726899245086) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 7822176178857304195102) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 129751768203276) (lf 113813078204559) (lf 113813078204559)) (lf 9298276040563618513108)) (node (node (lf 918828891648401546) (lf 1008918479804039244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120705081) (lf 9297933724652820332584) (lf 8120705081) (lf 8120705081)) (node (lf 974871) (lf 9002857866071852417044) (lf 974871) (lf 974871)) (lf 139104127525053)) (node (node (lf 10671546515) (lf 8264916043329066860560) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 1116998272918945856) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 104465013653546) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 3020234789) (lf 1008898681950502940) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035269) (lf 8265069198701746569292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 9002857882564526833714) (lf 7315742797) (lf 7315742797)) (lf 3506559))) (node (node (node (lf 9740205152083120300036) (lf 1135001675037114412) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449436199) (lf 918834390145531934) (lf 7449436199) (lf 7449436199)) (node (lf 6510223439) (lf 8781713105571002810380) (lf 6510223439) (lf 6510223439)) (lf 17114783927)) (node (node (lf 113810124955787) (lf 1117015865977405536) (lf 113810124955787) (lf 113810124955787)) (node (lf 16845889725) (lf 9150593959243499175976) (lf 16845889725) (lf 16845889725)) (node (lf 614427) (lf 97867541135396) (lf 614427) (lf 614427)) (lf 140204511707326)) (node (node (lf 2080612379) (lf 7822284257551779889168) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 1144027567264612430) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 129754318340146) (lf 15906676901) (lf 15906676901)) (lf 3539279)) (node (node (lf 1035920284480454790) (lf 112162400469020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 9371954912317672259668) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930401964) (lf 104466221613116) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1144003925214478352)))) (node (node (node (node (lf 1204359) (lf 116553870237724) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 1135017065582231580) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 129751499767816) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370664) (lf 130855843250256) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10403045515) (lf 139651064447102) (lf 10403045515) (lf 10403045515)) (node (lf 7852154901) (lf 9298059819944828796958) (lf 7852154901) (lf 7852154901)) (node (lf 114912724066449) (lf 114358739402766) (lf 114912724066449) (lf 114912724066449)) (lf 2056315)) (node (node (lf 9731956873) (lf 918813493921284112) (lf 9731956873) (lf 9731956873)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 101166076067876) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 1288063580369010702) (lf 9150539902853831098384) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 107764890763326) (lf 8121032777) (lf 8121032777)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 1144030862041055260) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 90169349013516) (lf 61028331806735) (lf 61028331806735)) (lf 66528306045013)) (node (node (lf 81000834017453136398098442) (lf 1135012670153392192) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802102669479) (lf 9298167906335885885470) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 103364025614356) (lf 134705007206549) (lf 134705007206549)) (lf 68727329366077)) (node (node (lf 46731190509573) (lf 9371657637358869921808) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592287) (lf 9371900847131911159852) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 127554489745446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 1581201) (lf 954849988058529820) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 9298276011418640646208) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 1900648) (lf 7315742763) (lf 7315742763)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 774711505823563816) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 9371702681051725103134) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 97865930522636) (lf 936862535504150670) (lf 936862535504150670)) (lf 1135041812513980628)) (node (node (lf 1140973575) (lf 954876383787122766) (lf 1140973575) (lf 1140973575)) (node (lf 136902151184567) (lf 1135007172930797608) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023575) (lf 8560226080294565445652) (lf 2023575) (lf 2023575)) (lf 1139548160517701820)) (node (node (lf 12282159239) (lf 864791193677463568) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1008916279908368456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 130853293113386) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 774711505958748292) (lf 100067101212700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1044949476249747652) (lf 9150593979034708475980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 129754318340146) (lf 68726792233005) (lf 68726792233005)) (lf 878288798419763216))) (node (node (node (lf 13490004103) (lf 105565330604067) (lf 13490004103) (lf 13490004103)) (node (lf 1360147563424301070) (lf 1116992773750194206) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 5436448841) (lf 103363622961166) (lf 5436448841) (lf 5436448841)) (lf 66528306077753)) (node (node (lf 927820697673220230) (lf 1135030264486920288) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12684976283) (lf 9372080988917983051816) (lf 12684976283) (lf 12684976283)) (node (lf 2056413) (lf 107763145932836) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 2080595979) (lf 9371810759746200797200) (lf 2080595979) (lf 2080595979)) (node (lf 46734412128261) (lf 1144030865799495764) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 104465953177656) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 31338833174565) (lf 136351656640540) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 9298276029010826690656) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735119) (lf 114361826410556) (lf 8523735119) (lf 8523735119)) (lf 92361661374492)))) (node (node (node (node (lf 1335435) (lf 136350381572124) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 1008918473160097820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 104462731952136) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 134155988795496) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 918839888039215168) (lf 13624500363) (lf 13624500363)) (node (lf 3825508373) (lf 8265060166213724373022) (lf 3825508373) (lf 3825508373)) (node (lf 8265082710607389065360) (lf 90169885884436) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523833459)) (node (node (lf 114908697043081) (lf 1116971880478375952) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723839311917) (lf 9298059827641410191404) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832804045) (lf 104464611000356) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 10671579279) (lf 9298167898639304491024) (lf 10671579279) (lf 10671579279)) (node (lf 13893181639) (lf 7822347334334842257472) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 114362363281476) (lf 136904835915977) (lf 136904835915977)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 954849988058832926) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 1135043453861691420) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758518798) (lf 8781415867995595816972) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7852564565)) (node (node (lf 112709673787531) (lf 1144021520621748288) (lf 112709673787531) (lf 112709673787531)) (node (lf 7010591510958326464662) (lf 9372080983420424912926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134155184283796) (lf 1212436) (lf 134155184283796) (lf 134155184283796)) (lf 14020088513050675216444)) (node (node (lf 116558232961156) (lf 9150341744470226436112) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575607) (lf 9298276000423524368428) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 303139) (lf 1144001175226662940) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1949806) (lf 15906726059) (lf 15906726059)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 100067102187564) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 8707709956493916209164) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 2080497675) (lf 1144027568137027662) (lf 2080497675) (lf 2080497675)) (node (lf 12953526441) (lf 7600923341861002149928) (lf 12953526441) (lf 12953526441)) (node (lf 8120901717) (lf 130851816718356) (lf 8120901717) (lf 8120901717)) (lf 1720444884832141422)) (node (node (lf 1515671) (lf 954863186225037328) (lf 1515671) (lf 1515671)) (node (lf 175926223011896) (lf 1008918478931624012) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 101166478721066) (lf 7315693637) (lf 7315693637)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 927836086473162780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249731208) (lf 9372062994310682837068) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 103366441533496) (lf 130307900154029) (lf 130307900154029)) (lf 864780748316999696))) (node (node (node (lf 13490004101) (lf 109964250497096) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 130851414065166) (lf 5436448785) (lf 5436448785)) (lf 113643491687329514818043960)) (node (node (lf 1187857) (lf 1144037463741677664) (lf 1187857) (lf 1187857)) (node (lf 16845889715) (lf 927841590339813420) (lf 16845889715) (lf 16845889715)) (node (lf 2056347) (lf 130852890460196) (lf 2056347) (lf 2056347)) (lf 3514795)) (node (node (lf 1269907) (lf 9150485859658302554128) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 1135043457754038392) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 129754720993336) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 57728185999399) (lf 918839882200645660) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 76974940848136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 134153036005436) (lf 140203773485263) (lf 140203773485263)) (lf 12214099996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109962102112284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1135012667535654940) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082885) (lf 91268592222216) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663182) (lf 114362363281476) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 7379454313395251101828) (lf 123157517459552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825623061) (lf 9298023791147809767454) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 8781496933888400261134) (lf 114912858317001) (lf 114912858317001)) (lf 136905775456441)) (node (node (lf 10035389073414974177288) (lf 1144052856904466556) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 855787295240175770) (lf 1144014372453990444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 8781451909986754379812) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 10478164998020038606868) (lf 9298077826646756917264) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 107764756545596) (lf 16040911015) (lf 16040911015)) (lf 3473761))) (node (node (node (lf 1089541) (lf 139651063988252) (lf 1089541) (lf 1089541)) (node (lf 10994736873683535806474) (lf 1008919572671741980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 130851011411976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1126035163149394098)) (node (node (lf 24740957921293) (lf 954868685058244672) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852236821) (lf 9150512888952648220702) (lf 7852236821) (lf 7852236821)) (node (lf 1744981) (lf 90169885884436) (lf 1744981) (lf 1744981)) (lf 2072827)) (node (node (lf 12013707411) (lf 7084261372214724771856) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 9371864818334892130348) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401323098192) (lf 129753378816036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408159)) (node (node (lf 855771350710796430) (lf 756691601501437980) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503777927) (lf 8265096213702441074752) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 129756331606096) (lf 128108474212521) (lf 128108474212521)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 1116982328389730334) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 7084306415907579953182) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912858267791) (lf 107761535320076) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028053)) (node (node (lf 112711552835717) (lf 1144024269602144328) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 7822194198753371848744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 6936804515414115024916) (lf 729111) (lf 729111)) (lf 139105067180221)) (node (node (lf 1302679) (lf 7379472327789397770256) (lf 1302679) (lf 1302679)) (node (lf 17114325175) (lf 927847088569040960) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 97867943788586) (lf 1892515) (lf 1892515)) (lf 3440961)) (node (node (lf 1400995) (lf 918826688060915740) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 9298276015816687157320) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 9002839868166017318962) (lf 15772246187) (lf 15772246187)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 878307491996762156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 114358605185036) (lf 53331750412361) (lf 53331750412361)) (lf 17114783987)) (node (node (lf 113809185431691) (lf 1135023667417153620) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819341491) (lf 9371810772940340330536) (lf 12819341491) (lf 12819341491)) (node (lf 1007709) (lf 93469494558756) (lf 1007709) (lf 1007709)) (lf 140204578889967)) (node (node (lf 1515657) (lf 7379562399781945344016) (lf 1515657) (lf 1515657)) (node (lf 565315) (lf 1008919578443251790) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 101167015591986) (lf 15638241445) (lf 15638241445)) (lf 3440975)) (node (node (lf 127005875298439) (lf 1144008871808172060) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 9372062995410194464846) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 127555697705016) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1116982327450206224)))) (node (node (node (node (lf 1335429) (lf 113262784528412) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 954873077803057180) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 107761266884616) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 9003056057440805912656) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403029131) (lf 138550680248444) (lf 10403029131) (lf 10403029131)) (node (lf 7852236851) (lf 7822320294045380313118) (lf 7852236851) (lf 7852236851)) (node (lf 114912858284177) (lf 8560226076996030562318) (lf 114912858284177) (lf 114912858284177)) (lf 1121531563521933496)) (node (node (lf 79724190736521) (lf 100065222033424) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126003272882405530) (lf 7822284272944942678060) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 7674674287159932289060) (lf 6241820701) (lf 6241820701)) (lf 3408145)) (node (node (lf 1302559) (lf 9298086833846011674640) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 130854501072956) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1008922871206674460) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679253)) (node (node (lf 80999653353768227677749252) (lf 1116998271643877440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669491) (lf 9298113863140357341214) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262711230484) (lf 93468420816916) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2056435)) (node (node (lf 1946329107) (lf 8264852992934283558928) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472877) (lf 8265096202707324796972) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556769360) (lf 101166210285606) (lf 193520556769360) (lf 193520556769360)) (lf 3227941)) (node (node (lf 12953313425) (lf 900806791724777500) (lf 12953313425) (lf 12953313425)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 129757942218856) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 1135014319085289502) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 8264898036627138740254) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 130851279847436) (lf 131405532717199) (lf 131405532717199)) (lf 1135043461982863588)) (node (node (lf 918828891447050372) (lf 1117004870861127756) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120639529) (lf 9371720700947792756776) (lf 8120639529) (lf 8120639529)) (node (lf 1540295949652901910) (lf 103364025614356) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 1139548161054703836)) (node (node (lf 12282159251) (lf 9150359758868735950864) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1135012671428460608) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 107763548586026) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 1116985074618007580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 9298086866831360507980) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501005) (lf 103366038880306) (lf 8389501005) (lf 8389501005)) (lf 3539327))) (node (node (node (lf 9731907719) (lf 1135014320024813612) (lf 9731907719) (lf 9731907719)) (node (lf 4228210703) (lf 927841589400289310) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412305) (lf 129751768203276) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943)) (node (node (lf 113810124955783) (lf 1135030259721961507) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685041835) (lf 9298167911833444024360) (lf 12685041835) (lf 12685041835)) (node (lf 1007643) (lf 101166076067876) (lf 1007643) (lf 1007643)) (lf 140204243271870)) (node (node (lf 1946378259) (lf 8265006115321614434320) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 1008922876978135124) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 134152364916786) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 8486322021408760414342) (lf 113261912113180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 9298276022413756923988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298226494919463764140) (lf 8707746011679214305340) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1144021517400522768)))) (node (node (node (node (lf 1335431) (lf 116561319460892) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 1144024264971190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 1114120) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370640) (lf 134154378182736) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11476787339) (lf 900825489529700416) (lf 11476787339) (lf 11476787339)) (node (lf 4094107685) (lf 9371846796239801221150) (lf 4094107685) (lf 4094107685)) (node (lf 123709085556881) (lf 127552879132686) (lf 123709085556881) (lf 123709085556881)) (lf 8523849851)) (node (node (lf 114908697059465) (lf 927820693310242832) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575901) (lf 9371810775139363586092) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 8781496945983028166692) (lf 15101305045) (lf 15101305045)) (lf 3522833)) (node (node (lf 1288063580368977934) (lf 9298113855443775946768) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5302198343) (lf 9150503900445091135552) (lf 5302198343) (lf 5302198343)) (node (lf 8121032745) (lf 114361960628286) (lf 8121032745) (lf 8121032745)) (lf 3408241))) (node (node (node (lf 9463472261) (lf 918841536971112478) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 1117015860944044060) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551622) (lf 91268860657676) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8121131109)) (node (node (lf 81000834017453136196747268) (lf 1135012667535679552) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015642841255) (lf 9371954882630858309662) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 114359142055956) (lf 134704470204565) (lf 134704470204565)) (lf 68726792364093)) (node (node (lf 5704491029) (lf 6346436645261274316816) (lf 5704491029) (lf 5704491029)) (node (lf 8523358271) (lf 9150593961442522431532) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 129753513033766) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 1843345) (lf 1008893184392282140) (lf 1843345) (lf 1843345)) (node (lf 99135754527527676485877828) (lf 9372062987713613070400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 130857722298476) (lf 16040960235) (lf 16040960235)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 878296496611885096) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 819749700784979998) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656526) (lf 6936804511016068513804) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1135043461982748884)) (node (node (lf 2080514063) (lf 1008919579315667022) (lf 2080514063) (lf 2080514063)) (node (lf 12416639145) (lf 1144014372185554984) (lf 12416639145) (lf 12416639145)) (node (lf 16510402710) (lf 114359142055956) (lf 16510402710) (lf 16510402710)) (lf 9335178535360133824700)) (node (node (lf 1237141) (lf 900819990696493072) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702584) (lf 1135017069474971720) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 134151828045866) (lf 7852597349) (lf 7852597349)) (lf 3424585)) (node (node (lf 1026915284316102818) (lf 864785690750451740) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 936859236700815496) (lf 9298167931624653324364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824868412175078228012) (lf 134152364916786) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 100066498052112))) (node (node (node (lf 9731907717) (lf 105565331415104) (lf 9731907717) (lf 9731907717)) (node (lf 1360147564766511118) (lf 1135007172259708958) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 44535388905489) (lf 114358739402766) (lf 44535388905489) (lf 44535388905489)) (lf 13872496543863466164312)) (node (node (lf 927828394321764490) (lf 1144037459110920227) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845873323) (lf 864791195556511788) (lf 16845873323) (lf 16845873323)) (node (lf 1810587) (lf 114360215797796) (lf 1810587) (lf 1810587)) (lf 3227907)) (node (node (lf 10671579283) (lf 7527172381168909221904) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 1117015865104990304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167)) (lf 3490133)) (node (node (lf 22542605918217) (lf 138550679928860) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9372063005305799114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 127555966140476) (lf 1040495) (lf 1040495)) (lf 92369915805724)))) (node (node (node (node (lf 1597579) (lf 136352529055772) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 1117004865827602460) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 8560226073697495678984) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846332147) (lf 134156257230956) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 918839882200670272) (lf 1155085) (lf 1155085)) (node (lf 7852204069) (lf 9150503881753393463326) (lf 7852204069) (lf 7852204069)) (node (lf 941365585509941392) (lf 6567779561946705330196) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833451)) (node (node (lf 14026940557) (lf 1134986279256293392) (lf 14026940557) (lf 14026940557)) (node (lf 68723839311901) (lf 9371846803936382615596) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353237) (lf 8560226089090658467876) (lf 16980353237) (lf 16980353237)) (lf 3473693)) (node (node (lf 12819095707) (lf 9371954874934276915216) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 127556503011396) (lf 136904835915945) (lf 136904835915945)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 954870333990141982) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 1144050653250650140) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920480632667160590) (lf 97865930522636) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 139104933028083)) (node (node (lf 112711552835723) (lf 918844288233209928) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925158) (lf 819749701456068648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154714382484) (lf 6789203541226405904404) (lf 134154714382484) (lf 134154714382484)) (lf 14020088513050138345532)) (node (node (lf 1237015) (lf 9297915697060171284496) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 9372062976718496792620) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 8560226090190170095654) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 319523) (lf 774711497837576220) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 8265069196502723313736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 1998964) (lf 16846282987) (lf 16846282987)) (lf 3473789))) (node (node (node (lf 13356032135) (lf 107214598930476) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 7822194193255813709854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 103363488743436) (lf 44535523156041) (lf 44535523156041)) (lf 16712130803)) (node (node (lf 43432789794827) (lf 1008922871206674467) (lf 43432789794827) (lf 43432789794827)) (node (lf 136902151184553) (lf 7822284270745919422504) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 134150351650836) (lf 6510288969) (lf 6510288969)) (lf 1720444884832141374)) (node (node (lf 12416376969) (lf 1008906381753581584) (lf 12416376969) (lf 12416376969)) (node (lf 12953575613) (lf 1117004869988712524) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 103365502009386) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 1368103) (lf 954857684640038940) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9371900865823608832078) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 8781505964177399201848) (lf 139104127590605) (lf 139104127590605)) (lf 864770297789153296))) (node (node (node (lf 11342585993) (lf 112163273752652) (lf 11342585993) (lf 11342585993)) (node (lf 16308920467) (lf 7600923336363444011038) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 134149948997646) (lf 6510223433) (lf 6510223433)) (lf 13872496543862660726840)) (node (node (lf 9346855575561) (lf 1135043453861691427) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819194011) (lf 954863188104085548) (lf 12819194011) (lf 12819194011)) (node (lf 137453719077018) (lf 134151425392676) (lf 137453719077018) (lf 137453719077018)) (lf 3178761)) (node (node (lf 1269899) (lf 9371846788543219826704) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 1144050657008795768) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 130854232637496) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 57727112241161) (lf 927847081589604380) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 78074452492296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452495) (lf 114361960628286) (lf 140203773452495) (lf 140203773452495)) (lf 12215148572))))) (node (node (node (node (node (lf 1106053) (lf 109964249595932) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 1144019866924613660) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323595) (lf 93467615510536) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630414) (lf 127556503011396) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1006739467) (lf 123157516910659) (lf 1006739467) (lf 1006739467)) (node (lf 7852204083) (lf 9371810767442782191646) (lf 7852204083) (lf 7852204083)) (node (lf 123709085573325) (lf 103363622961166) (lf 123709085573325) (lf 123709085573325)) (lf 136905641238713)) (node (node (lf 1225023080250851340) (lf 711647907975233552) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1126004373065187498) (lf 7379562415175108132908) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321693) (lf 9002812838871671652388) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 10478164998020038606860) (lf 9371864802941729341456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377182341) (lf 8265042170506912530496) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 114361826410556) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 872488965) (lf 878294296917508126) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1117005965339246620) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 134149546344456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 42333143965709) (lf 954870336271843392) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852040213) (lf 9371873817837565493278) (lf 7852040213) (lf 7852040213)) (node (lf 64327135043605) (lf 91269397528596) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 12013723795) (lf 7379409277394614468624) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 8265069181109560524844) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 130852890460196) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473695)) (node (node (lf 1302673) (lf 774706000279355420) (lf 1302673) (lf 1302673)) (node (lf 8486430125394151096454) (lf 9150539929242110165056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 130855843250256) (lf 136904835670185) (lf 136904835670185)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 1116979577060089886) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 7379454321087469649950) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 114358605185036) (lf 131405666967695) (lf 131405666967695)) (lf 136905641205973)) (node (node (lf 774698310208405636) (lf 927853686511222860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 9002839851673342902292) (lf 974919) (lf 974919)) (lf 139104664527037)) (node (node (lf 1237127) (lf 7527046280379342618640) (lf 1237127) (lf 1237127)) (node (lf 17114325151) (lf 954868686333313088) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 101166478721066) (lf 1990891) (lf 1990891)) (lf 3473729)) (node (node (lf 1466531) (lf 927833887449874460) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 9372062992111659581512) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 101167015591986) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255))) (node (node (node (lf 9740205152082650513412) (lf 918841537910636588) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228210727) (lf 864791194616987678) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 8707908114877520871436) (lf 5436465225) (lf 5436465225)) (lf 16577880247)) (node (node (lf 113809185431687) (lf 1144030866671910996) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819341483) (lf 8265096200508301541416) (lf 12819341483) (lf 12819341483)) (node (lf 761883) (lf 8781415881189735350308) (lf 761883) (lf 761883)) (lf 140204511772910)) (node (node (lf 101165137297544) (lf 7527136352371890192400) (lf 101165137297544) (lf 101165137297544)) (node (lf 1614019) (lf 1117005969500340302) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 103366038880306) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 819747502366670982) (lf 105565330604060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980235) (lf 9150593983432754987092) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598572) (lf 129754720993336) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1116999919636250640)))) (node (node (node (node (lf 1597573) (lf 116553869975580) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 114358336749576) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 127557308317776) (lf 7315726417) (lf 7315726417))) (node (node (lf 11476770955) (lf 138551552819324) (lf 11476770955) (lf 11476770955)) (node (lf 3422855189) (lf 8265042151815214858270) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573265) (lf 8707800029585975410702) (lf 123709085573265) (lf 123709085573265)) (lf 136905708339384)) (node (node (lf 9731956877) (lf 864770297587531792) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372394033306) (lf 8265006130714777223212) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389369933) (lf 8781478931584518651940) (lf 8389369933) (lf 8389369933)) (lf 3440913)) (node (node (lf 1288046537603203086) (lf 9371873810140984098832) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8412670170696942895236) (lf 7600977398250670227520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 134153036005436) (lf 8121032807) (lf 8121032807)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 878307491057238046) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 1117009263874179100) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898083468) (lf 90169349013516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727597867093)) (node (node (lf 81000833945388945089052676) (lf 1116999922857476160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 9371900839435329765406) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 97866467393556) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2056427)) (node (node (lf 46731190509587) (lf 9150296708473952649232) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551351550124) (lf 9150539918246993887276) (lf 138551351550124) (lf 138551351550124)) (node (lf 15101305041) (lf 103365233573926) (lf 15101305041) (lf 15101305041)) (lf 3211559)) (node (node (lf 15100797073) (lf 918821190502694940) (lf 15100797073) (lf 15100797073)) (node (lf 44535120437257) (lf 9298167925027583557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 130857453863016) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1144003926154002462) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 9150341752166807830558) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 134149814779916) (lf 131405532684431) (lf 131405532684431)) (lf 1135043461982863572)) (node (node (lf 918828891648401540) (lf 1135019269370642508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 66524816023593) (lf 864791195288076328) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 104463537258516) (lf 2023623) (lf 2023623)) (lf 1139548161054703804)) (node (node (lf 10671546503) (lf 9297933711458680799248) (lf 10671546503) (lf 10671546503)) (node (lf 35738356260921) (lf 1144019870683217984) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990819) (lf 127554758180906) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 95119098552453) (lf 1134999473395925020) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 8265096220299510841420) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 8560226096787239862322) (lf 8389500973) (lf 8389500973)) (lf 89619861569552))) (node (node (node (lf 92918464454791) (lf 1144008874291871788) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449600015) (lf 954863187164561438) (lf 7449600015) (lf 7449600015)) (node (lf 5436465169) (lf 130851279847436) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363702)) (node (node (lf 711647915559436422) (lf 1135030262339436640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12685041819) (lf 9371954888128416448552) (lf 12685041819) (lf 12685041819)) (node (lf 1558312547454107674) (lf 103365099356196) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 1148555360443678910)) (node (node (lf 1946378251) (lf 9150449830861283524624) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 1117009268035223636) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1458226) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 116560447045660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 9372062998708729348180) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 107764756545596) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 89620801110044)))) (node (node (node (node (lf 1597575) (lf 123156241842204) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 927853678659469340) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306960662733) (lf 101164197019656) (lf 130306960662733) (lf 130306960662733)) (node (lf 202317522337872) (lf 129757942218856) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 4094107669) (lf 7600977379558972555294) (lf 4094107669) (lf 4094107669)) (node (lf 123709085524113) (lf 130851414065166) (lf 123709085524113) (lf 123709085524113)) (lf 8389615731)) (node (node (lf 14026940559) (lf 954842291477118992) (lf 14026940559) (lf 14026940559)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 9002857874867945439268) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 10551816850382935736334) (lf 9371900831738748370960) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 6912811079) (lf 9298077853035035983936) (lf 6912811079) (lf 6912811079)) (node (lf 7047028777) (lf 129755123646526) (lf 7047028777) (lf 7047028777)) (lf 3441009))) (node (node (node (lf 10000343173) (lf 927848736225869854) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 1135030259721961500) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322785372643846045710) (lf 93467883945996) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 8121131093)) (node (node (lf 81000834017453136398098436) (lf 1135014321366990912) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135801968418983) (lf 9298275992726942973982) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155184283844) (lf 129752305074196) (lf 134155184283844) (lf 134155184283844)) (lf 14020088513050675347548)) (node (node (lf 14295408787) (lf 7084306408210998558736) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956063) (lf 9298167914032467279916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1359910) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 1843393) (lf 1116979577059786780) (lf 1843393) (lf 1843393)) (node (lf 99135164195684672269221896) (lf 9372081002112122585152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 134156257230956) (lf 16846266603) (lf 16846266603)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416623758) (lf 101164465455116) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543)) (node (node (lf 43432789811215) (lf 1117005970372755534) (lf 43432789811215) (lf 43432789811215)) (node (lf 136901614297257) (lf 7379562412976084877352) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288981) (lf 127553281785876) (lf 6510288981) (lf 6510288981)) (lf 1139544861982818492)) (node (node (lf 12416376981) (lf 918834389206007824) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028284) (lf 1144024268729729096) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 1392682) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 8412490009117514285188) (lf 900814488306286620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044945627757707400) (lf 9371954907919625748556) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 8781496956978144444472) (lf 139104127639757) (lf 139104127639757)) (lf 107214598701072))) (node (node (node (lf 92918464454789) (lf 105565330628672) (lf 92918464454789) (lf 92918464454789)) (node (lf 1360147564766478350) (lf 1144014371514466334) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 6510223437) (lf 127552879132686) (lf 6510223437) (lf 6510223437)) (lf 13872496543863466164280)) (node (node (lf 927828394321764486) (lf 1144037461594194016) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819259563) (lf 900819992575541292) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 127554355527716) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 10671579275) (lf 7600959357463881646096) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 1135030263614505056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 114361557975096) (lf 7047274535) (lf 7047274535)) (lf 3539285)) (node (node (lf 57727112241189) (lf 139650191573020) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 9372081019704308629600) (lf 59928820162573) (lf 59928820162573)) (node (lf 909391) (lf 129754989428796) (lf 909391) (lf 909391)) (lf 94568939094044)))) (node (node (node (node (lf 1335443) (lf 138549404860444) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 1135019264605519900) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 114358336749576) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 134156391448686) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 918841539252813888) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204053) (lf 9298077834343338311710) (lf 7852204053) (lf 7852204053)) (node (lf 1008921229322190992) (lf 6789140490831622602772) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114833147)) (node (node (lf 14026940553) (lf 1143993478645252112) (lf 14026940553) (lf 14026940553)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 114360215797796) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 10671546511) (lf 9298275985030361579536) (lf 10671546511) (lf 10671546511)) (node (lf 13490512007) (lf 9150512907644345892928) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 129755526299716) (lf 128108608430249) (lf 128108608430249)) (lf 3539313))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1144052852273938460) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 101164465455116) (lf 131405666967755) (lf 131405666967755)) (lf 136905641320661)) (node (node (lf 95117487743109) (lf 927851487487967304) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 6936777493816350752788) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14020088509751603462204)) (node (node (lf 2080563219) (lf 9371702673355143708688) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 114360350015526) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 352291) (lf 100066832744476) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 9371873840927309676616) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 6936804531906789441586) (lf 16040943819) (lf 16040943819)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 864785690750451747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 8264916051025648255006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 7674728317161321299980) (lf 53331750412365) (lf 53331750412365)) (lf 17114800375)) (node (node (lf 2080497671) (lf 1008922871206674499) (lf 2080497671) (lf 2080497671)) (node (lf 16711688377) (lf 8265006128515753967656) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 91270471270436) (lf 8120967257) (lf 8120967257)) (lf 1720444884832075838)) (node (node (lf 1220745) (lf 1116992772810670096) (lf 1220745) (lf 1220745)) (node (lf 12953575609) (lf 1135019268498227276) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 8781713122063677227050) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 10847144904496058220550) (lf 1008900880973791260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 9298167932724164952142) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 104465953177656) (lf 139104127590573) (lf 139104127590573)) (lf 878307490117713936))) (node (node (node (lf 13490069641) (lf 113262785380430) (lf 13490069641) (lf 13490069641)) (node (lf 1089971177395601554) (lf 7822284265248361283614) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750363153) (lf 1163278) (lf 53331750363153) (lf 53331750363153)) (lf 13872496542763149099064)) (node (node (lf 44531361898509) (lf 1135043458626453624) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845889707) (lf 1008906383632629804) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 1343524) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 33537050976269) (lf 7600977371862391160848) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377215173) (lf 1144052856032051324) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 134152767569976) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 31338833158153) (lf 954868679756480540) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 90169080578056) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983758) (lf 130854635290686) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13087719452))))))
set_option maxRecDepth 524288 in
private def p38316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af2429c8531e722b327a9c3171ea53d363e2877e9e8f14a43bf87c51e7b1c8c3e18f3a958b144c79e4ac38f121c7c0c248539e8e2afc42983151379214e5618a411e8e2afc4298ac51e9a26f27b3ce2b1ecb0d547b1c7871ec31e243a44f51862e3c327a3cf4713793d2e3bf8f498f8a1f0a7a3c853158a189c0db8ac1158d2b0e5618f469e530c747864ac390a63d445624ac1826a3d2a42ac77f1c55214e313864515961a5442984ff0a3614544de8ac3158e0c8c35d87b70f721e0442a8a41034e3ca429548558d2a3d3c42a8abe90a7191456586950c4e214c0b48179148226f428983231e7a2afc0db8855158d214e429864515963d8456386950c4e215419189bc90ab141435d87b70f7e1ee43c487810e3e14ac29484dd158206cc0d489bd126a290423c816b158606140958f0690a719145658f61158e1414323863f1e92189c4298855157e0c5c7868f4f0f6e2af452087b90cc60d0c0a8878109aa14a426e8ac1073a39c42a884fd0b8a0c2a7b0c6451596189c4de81b7157e0c8c28981ab148205ac79ec3371e793d267a48ac50c8a3d8456381b7065d3d867a48ac50c8a2b2c18886270a0a0cbc79b8acd0d2a1aec3db87b90f0214ac0d9848312693d7e36e8f5d8f861f143a083549eb717d436f4f4f866e14147868f410f6e130c7a74f5987360f627abc7b90f6d3d563dd877109593d267a48f51036e2b1a7a8c9bd0a1a189c26b8f51026a12b27a9c6bb1cb638aa7a8c4d7137a14343b78f4f8f721e0429447718f521dc27a4cabf062226f479c8acd1e9a29043138f489e9b0cdc79f4f4b8a1a3d127a4c1350a1a3d147a3c1ab158d3d1626b84ad1e87399c7154f418d2a3c3436e87b70f721f1a79fc50d0c4e05ac09a81850e321c6c3dc87a90e4a1dc40c884c509593cf634a8f0d0f6e1ee439287c71e7739440c84f398d56197c374834515793cde355865f1e6b0cfc3744f338ede1ee43924f31895a1dc43d4871b03093cbe2bc86e69e5b1aec2948e5b9cb61eda795c6471cd21542794c47912693c9e27686ba9e4b18f432185509e471e243944f218cc61a2a78fc7b90e313c76269868a9e3719e478cc7870f121eb278bc3551e2b1c8c789c7c50e813c460a4866b057d3c3e32f86e89e1b1a5435d4f0b8e463c263e287169e0f146c1bc84b89c930fac7244f05811e17ba781c5890b0e1352780c5c10c013bfe3558ee18cd61ba2767c1c30b123b3a766c1c31d9a0acc26a85891dc13b360e181e905c619847664efd8a9614fc02881ea9df700f40664ef9811e031a77bc56d096a195277ac55f0b553bce2b085aa9de3157c2f4455d84b21572763c57f1d8d033e2c286008197032c00480ce9ddf134c0b34eed8ada1932131c5b504c53bae02a84d49dd315e43004ee78a2a12ea772c6631dc7169c3464ee180ba07aa76fc0950455157601e80cd0aba0cba76ec00701dd3b6e0e3861f04fd1d463be87509db3103c21184fc9daf0e741ec441f883e13f276ac39f00453b4e2b085ac9da3011425a813a9d9f01740f64ecd8b121352735c0451cd53b2e2da85e69d9305f40bd80229d8f015c0f747058f661c12762c5470c011bc637880048de71bcc0024ec38ad6179a0d1c1a301dd157636586c51c4d0e461b3842107210dde1b2855d094e0dda711c1c11c453b0620e840b09f93afe27b842a8daf14cc3c887b10f191b3e36784f30dad3af602c84d49d770d9c1c84eb980ba135275bc5790b593ad62bc85aa9d67070401f825303a53ac602b81ea9d5f004c09d4ead8382011c2b881d89d570da402c844f0b060e9a754c5e51d4f16dc2dc84fc9d4b16d430041e58aa2008c0f28551004619b4751c15305853a860e0856f0c3e076c005827e9d3f187c3264e9d800e00240f5853f04551cc62dd822a8e071cc43814e9b86ce011c2b8838c9d330d9c0238571071d1cc63d88730885f16ec2f44429885e13c4214474f8e0e1e843a74e978382011c2b881d68e5b1e843964e95812a17be2e0822a8bd717ac29b85ee9d271c2c748c7c50e453a3e2b185a881ef15a436640f581ea004407b4e8d8c3e19421a7cde31be60d3c6fe4e8b932618e44cf4e899592165c58c4e879c3a182470f4e85813613f2741c6590cfa3a061ac8a478f4e1ea43a245b18b62291c2ca8a909cff1eac3abc79b0ead16c62cb8593149d16be2d885350b5d39f624383e308a539ee1e084d49cf3170430145c38b8608aa73bcd790c1e35ea73ace690bfd39ce1868e718d5e1ab42a84e6f9c7606940bbc177004539b61ce839f03dd39ae1b384b50ada0e42734c5bf0b7a13f2733c7811ccb1ee43b74e638a1a12ac0c18e618ee21ea438d4e5f8a0e060c2938e5d8e32396e3dc87809cb30c5472bc2cb06a11da61f584588df71bec3b44e55836e26aa729c48b1c9213c42984e5189961b72727c39b07c612142294e4d8916392e1cd84569c930e6c24584529c8f1aac3754e458922390e28b85308c0f1a9436a46058c0e14fc3024e418dba38fe39487890f9538f63368550860f171427e4305860e13ec1824e3b829605d40d24e398bf603ca71bc5610b5138d62eb85dd0aa138ce23d8e31814e041a717c5d90bbe1542716c4cf01060f5a715c4d70a0214a2714c50308f20ff2713c08d012213f2712c54b0a6e388e02181da839b049413f41bb83760732710c03d0191) (ReplayFast.packedGroup 6 0x29947f9c5291c56130c52e8f5f202204ac8154e9d90a6295c164831120362982564c1e51fe62b244348179028a409c0d28aff0cc60b6474e82c2a05713b42728184a05304ac09a90111659409e564834315fd2b265648e958686198c0a8900705b20afc16181c71d392b2674a86a515923c3c57d8b0495930d1c58285070622214c164833106aa1d243c487870a521374261852b08b61d043e287c30dc217c40d08ac8a04b11b428383df203a1c2c38887c50f361d8c3c28437203f13042934ff383ca407c74a834310a60c447f98eff15f62ce2811c4db026a18dc28684aca03b029c23181069dff0d0c77f4ff38592141c80e8ff2a0431d2c1ad501f83ca3a54188885315fe2c0480ec2c920373ecc80ac7870f121d241ad4e959d2a0d1c77f8af49d2b2c3c58a8af502a20d0c803831110a6069c4a18e951622198c16c90150585406630b87998f361e6280ac8611d3b3c0c7584e958a0e137c16686591e3614a458687810f0e14743dc87890e321eb433e86790b32189c58384b709760de40958b09014e062a49ac51f0d9907960f289351fbe295255fc37f096d24d6352834702f20c2418581c702f20d1c0a281a5012a08ac2e08e4690df19ac74a8f8483cb079449a8b3d14ca05e443786a5028a2c141a190070cc60b64184830b058609e474e493583ca24d455f901514c1405e19a8358a02b214c16483151bb605846669013826a2974808c6451f393a7604a80571d3a3ac42a180229fe7377c0d3894c9bbf0d6c6c1c74918371e243c38acb890614aa55fcacb157d2bee19a8d9895970d0c5658afe959b1d041ac4acb8686214c1648507066206841ac87410e921f143c487c30f0e14a429584c309ba116c37085f115932b247258af695932bec2fc83590e821d243e287890f861e1c37084c30a5124d60f28a57162205e4352893506162bd4803809502a2198c430822b0a7e3ac416c82c28e7b1d3439e41e590a6079458a8b39059e3ecc3c387890e922af618a835a83cb214c0f28abd157d2b1e1678358957f0cd418a8d82957b214c1678331157a0d0c5208a5e957b0cc442982cf06b21d243c487871f662bfa520cfc31f6526f63e4879b0e7507965878a5702f2141c26f886110ca196435281450a521e1c3c487ad126a0c2418581a5012a2bd413d8279059a3c6c33e8679161a1664313851d097612dc58384fd02c204e41bf85c503c924d61a18af490a72b1c0db89bd157e3fcc4298ac915960b2c5639011148205ac1888abd1dfe2b3432c83371bbe0d547af81650e821d0c27281b518361f143dc89350e461c640c980fd030d3fce55e83451fe62b3215ec679057a1eda808c1ab158d403e06a900d9ef60d5a7fdcf570e852b2e55e8acb1ff53a56355834502f23a548034acb958e06dc56589bca0173f5433c4ff3957a0cc41a18a4102d62b1c4298ac90cb206d449a8fc181aa064c394c7290f121f2c7cd4acb90a62b2455f8659158e0c547e08acb0a2618c47a08337035629027e0cabf062a3f0455f8fef866a37aa7e0c6a5158e14644298ac90596196455e83310686396452087410e8a1f143d48ff30f4e13147e04ac79fde2af45638feb1599402634a9002a00f0544802c1790349400e19186311f952b1e4de8ac71fde06a419c8a40a003029c0c14fff8f861d8c2f980d70db613a421c4ac790a62b2456384df0a0e14a43bf87c520023ffc520500190a62b2432c8fef0f861b742768723032603540d989349fff06a47f74ffd87c613f27fdcfdf15993fe609b80229fdf2af47fc8fef1dfd3c6e26f8e2b0c6e3c6a7fccacd157e0cd44298ac9158e2afc4de8ff79f661e1c3c487491cb13fd618a83549fdf0cc455e83431fdd3eb628286951f593fce39187c303223fc627686dc9fdf29044298ac9158e2afc4de850702d63da472c4fed826a143431b8f309fd70cec77f42bd8f721e9215dc2bb09a60af27f4c71f0f121efa7f3ce4103213f963358fb89fc713cc27a83089fc318bc2564fdf868a3bfa7eec1911e2a0d627edc44701e93f6678983569faf04d47984fd59cca1e927e9c07500da008a7e8c2cb1f9f18dc33c4fcd8cb23d027e5c4df1e5b14147964fc986de12a27e3cf490f453f1633286690aa13f0e7b183589f831b447dfc6270cf11d2e3a6874a9f7b1f247ddc79b0ecd3ee634f86e89f6f133c1eb4fb58c6219e27d9c4df1f63141c2944faf8b9a164c70b4fad8dba3d2c2944e959d2a0c2a7d5c4e10b2619f27d4c3391eb5149626e847d0a493e9e0748e4e9f4b389c0114fa386523e3a7d0c04300453e7e2f9843a9e7b15940ea4f09830a3c2479e4f9d8a3a12ea7cdc5f50dc13da63a087490f8a1e2439187871ed206427ccc3370bea0d5c3a087c50e461f0c0c884cb0dc13ce62fa86168e571d3439548539e72214c345866315793e5e1518d089f2b173470e4f938cc219742a84f179e2e06427c8c7b90f6e1af27c7c6a50da13e363a087490f8a1e24391878703223e2e27385289e273c4c3e14f4d9e9a1c8a7c4c6a90d4e15427c3c6a70c493d863948f6106ad3e1635583470ddd3e0e28d84ba9f030de425b4f7f86620d5a7bec48907c6109a7bdc7491e46064a7bcc55f0bcd3dde2e686be9eeb1e243c34f73854232ea7b8c5190da13dbe2bc855f0b593db606a81949ed7032c0538c5c9ed313142944f3985b2)) (q (ReplayFast.packedGroup 6 0x6f40ef41278c3e049c155827e9f03146c7c04abf8a3a2afa1bbc03306ed3b1e0e18ec69dbf071476f4ee585ae3b92758c1c31d613c160e28f049d1b15bc7464e6d838639b283dc5851cf1170e0e285c283b707040ed41d9838207621c4c36707110e3e1b3838e83ab07040ea41d78382075a0e9c1c103a507b60e181ec83df070c0f741eb838607aa0f4c1c303d1079e0e181e687db0dac1f6438b86ce0e2a1c6c36707190e9e1b483a684570714115427f838e09fa0e6c1c70399401e1a19006a0f31a7c787507786823f927c3c6651f0d41d62fb8dbaa0e70e7426a507188ee1734708506f831e41b62758436a0d341ac58583d907ae124c1b69069161141ae1cd848d07b141a62e683df07f5419e1f1842a9f8f3f1c33c50638a8216aa55fc649157d3cbe3348f2ea0bf1a7c3b34b1d83ca2c74587906320bd41961cd84d4a0c72c4c191832f15ea198c0a4894909aa0f141cd8df308d62c2a830c29f054e342a82fcfff163a1dbc57a86630292252434584d50afa191c2d64fff963a0b6457a43c9879213523dbc34302a20afa3b7c7b71ffe1dba7aac6391ea91dbe0f28b0d026a2c3c26b8b130a2614a43c087b90ede40de81b84ac8f6f2c343db8b0709b2079458981ab14ae41760b590318c7240c282dc7bf0ebf1e243af4f558a260c8c7aa50578eea1efa81bc63916251ede81b81e516262c1c31c81e516261a5458784d90a2614a43c087b90f6e415a827c14902cd3d5635d81351ea940c628983231fad2c76818904f161e2c444298595036a2c742d78db2a0b3145c2438424a0af0c8c35d50558cb21a5428983230c620af435d50538f4a19d2827cb15162207948048b12a09311f430b4f3d83823cf2822c595202d40fe09584baa07b1d041ab4ff58d461a842a84755891210923a6c7a90ea91c863a687208f871f143e186dc9fcf3c6433e4f479e8e13142618fe69293198c16c868e82ef05d40bb476786923b82391c0c100451c6605381868cf712dc7c0837f0bd1079633d871903ca214c3b382c9066606d47fa903f02d61c8c3a047678e321d9c0da867b03ca214c19b903d05922524817503d859205ac81e87238f8a1c8c821c0d5032540f63a08ff4929304ac09a90111291405e1ac87410e8a1f143d487230f4e0644265867c9f3f3c7c3a14b198f26185a3b3c71903ca19ec28c816b0a6206d480b876716324112594c5b51f892c6638c8519036a214c33d81e502d614c480b903d0ecf1304262845b10a60cdc0c887230e4e1f143cd87410ece2c642458ac7129a2ca406b8f9e9633214c2d78ac71631405e38c81b5202e411438c81b5202e214c33d903d859e410c7228d81207a3f7c171503d819640f4628504390a616bc820c5951b6540fe4a88fdf1281405e0f2867b0e32214c19b90411c8a032c81f894d202e2c82820c8530b5e2c6481fc2cf0b2a3a0a58ccb192067165c6d94e0786de381a33dc71903ca214c33d9033206d1cee3cd873b04ed40ce0da89430a3214c48198b0700c630540af9011197604d4586503388b639142458b09161617cc06b83df2053407421c90018ec61c2a33dc719162219ec2708b071fff06d458ec9430efb391480d8b088cf740dc58888530e3219ec3be4a418a2240023bec5950a321a9436685310b92116c81986190f4e1ea43cb467b9622214c16681e50e3219642ca85190c4e19ec3d187c51622196429881b508b6250c7ff8b0b1b66122c2d7471983ca29043be8853163a40a418a82c902d62bfc7ef8b39066e40fc78b874309961ee47af871920553cc62868f30963b1df452081e510a6413c26b84dd20824124331814905b23f7c58e90431665413e3be81e51482214c824866305b23f7c82750518d1e15f426a504f8a0e05ac18a90410d16189c3228fd71665413632f868aa0970dbc1da50498a0e05ac164831520821a945828f0f06623da41a850418a0e05ac8204a4194822bd2823c135030929063be8b0f0cc6052416c904714823f7c58a504789ae13745868b072087191428e84b71cf61a32520c1e506722902809c51f0a3a2c241b78b0c9483079458785070a521dfc3e287c30e4605ac0c884cb1f351df6520877d0f0f3f7c57f477d90a607943c38a41166a0b3c59c83370cb205ac18a8e591ebe3c5c3a1874509ca13143dc87a90e321dbc3d38185202619e40958b2d0c4e3e7237bc0050efa1bda520ca412086411659e8fdf1601410e28381e50f0e05ac4299041866e3da481fc2c91fe917be0e285ee948307943c38853059e0ccc520503d92a2029c592503b825606123c3cb0f1622137c28388530b2a14a43c387890f5a40ce81990398cb240de8188b14a06b08146005033859a19f2818cfdf15e940b632b84d5204f052457a5013826a40b20f2c85303ca06ac52b90270592404c817ccbb02c2360280ccf1f0e19404e09590128f5740643d5502783ca06ac81347758f121dd2816c6370959409e5308853036a24842ca8db30b5e391452d901b8196405e0538c508e2b1d3438a47638f8a1d8a7f9c035018d3a7632c8e9c8e6307143984e9d8bea185c3708ac99e921e4a0f2c6a503ca2b2452f8e9d10a6295c164831120363c3c5328507066a405c3a187490f721e2438c87871fe5406e0f283311592297c74e885314ae0b24283831106a21d0c3a487b90f121c643c38a55068a) (q (ReplayFast.packedGroup 6 0xe64267837087c32c3c5869089160e0e2c588850108fa135c29385930f0a1e6458585f70c2d037626b847d0a02149c3c08e650956404c1b78b0906da03ec0d38a5702d6037472f8b0b013a3df21c5cb0d21122c1c58784d708fa140429387811cca00a409584ab06de2c24256862702c2057c4ea876f0f0a1e6478f838b20260f8452b81a70c661a8e1f18179221518ce5878b0708fa12845858c0f0bee18a61d8861687c32184432816b030a2bd418886630d4a1b5434685d70bba16742a8839784f618921c5cb0d161e14048448b0708fa135c29387811cca00a40959036805327543b78b0f21122c1c23e8b0d09ae140429387850f321e2c38a87830e9a00a4030807d12860e2c1f08b110b260eec1c9839516160f8c86c839687c300a41f0838b93aa1dbc03e894300f22c3c8448b0708fa2c3458484a301960e2c1b780a718bd0f864ea876f005201f40dc894300e201e40b2815900c21e6c5879089160e11f458684d70a02149c3c287990f161c543c1874d10c2219428f83e107c64364737819d0d4611642f8810b0c2a02742e4842d071e14d429b8643209a18021f0cb0f21122c1c23e84a11b5500a65878b0d21122c1c4ea876f0f3600a407d81b9028a45340b343998d3e13f40cd8397a21211621b8c6ef033a13f2014c1f108fa135c28085270f061d343c08e650e72218c42f9027162245340148b0906e204be26881668053164c1b783bd095612a41da8029025e18cc3148399072e019437e86f10a6602841f085cb08010dc62c98943034e295c23e84d70a02149c3c2879907de147c06e8b0b09120f8c22884530be2043c83f861081bb164c0b5847d09ae140429387830e9a1dfc3b1886310be0e541da83bb0caa0dc402580dd00ca1bf437f86f10e0a04bc0588e5e8f3727543b78b0f21122c1c23e8b0d09ae1404293878b0e2a455c030807d128606e486c879aa2af455c8accb0f16264224583847d161a135c28085270f061cfc58885930c5e40e681c8674a2af27543b79027a04e454a8aac5a30aa11a8e267839307420eec27e858d0d463c94346515385c2059a8a8c0d50cab0e5432a514f8ae23aea8a6c2d515e9452e7dd8784a293132421b50d588be422a844cb0f161a140426b89d50ede422458890990a514226041850109ae0b842d385290f02399486a812b095a12ac313836d2111451e2f9843b087213248a2c4eb031d450e1cd849ea283163430c50d5a1aa059a89fc5b50bd144f61b68627096d44ee05390faa27315e4301513780820e32877d0ef0f9144d61ee83faa1ab134426983d721aa1a32899c36d226304ac25c512f89ee10b2896c0d1034944ae20091298ea61c72893c63718e144962d385a30719448e25b841322431a94366511f8d2a1964880506f81ae41ba88ecb090bd6032c889c5cd2225446e1a39116a2331a547aa51178d561ba288ac6270d15444e0538c6ca2231ba437383310be2065421c910f9f761c9a886cff509f9442e35284fca21317c430b51078d2a1b6a882c58d0775440e2658678a20317cc36d50ff8b1a0f5a87ec5190a6143ee2888f1f0e72060c87cc4eb07f943de01e80c6a017408c31b900aa1eb0f9421250f389d21b6a878c38107a943be7dd8438a1db1a54875c6590db50c0e18184fc9c83035419c8e41032943a604a85eea1cf129c33a50e58b921852871c6590db943862fc86e0a07f189c81f50df9cd211341f650dd87f2185286ac62721a9436e1f384269f5b19647d650d981a2042286bc5670bcd43561b684a8a1a70f9427e4153811603320a6c153029943463e590cf9e460652866c6591e35399e73384a88d8b1b1427e50cb8a0e14a40b590c98efe3a440c750c78102169c83550c58ea61dca861c43f09f943060688438a17f10ec7de86dea17b12ac73287810a4d42ee21a86110df71bec3ce414b8296008a85cc659216f1a5436e50b5a0561aea859c5cd0c2942262d3908907ad42c62b6838ca15f0f8c22846558bee10ea327c6550a72193a856c3df086d42ae2938e67095942a60a58128a14f16140f750a59cd2180a851c331034942862e486cea13f1a7c37546f78dee13ba834c4bd077e41a284ec5630719426e0b484fca1331e0473290229d4707847515091a12219d284bc5150a6142562e68610a127011c2b881daa123131c1da508f8f0614b2846c69f0dcd422e1ef8434a113133c34650878b4e1a427bbc5070c4e191458983231eed4216267868ea10701141c650818bea1b6a794cf29016141fe2e4842aa0fb0de47a25061880e13f27ebc5f308693d4e7a48fa89e8b169c1ed4f2b8d2a3ea2794c1df0e0d3956331868c958b04ac7c14037806e00ec25c47c582a61ee602984d48f670e0c25b47b18bee18523d4c39b07a91e9e09584bc8f43010c25e479ba00e2bd20a6c14d00451e3e31f8f2a8f1b14347eb47898a0a3d4a3bdc5011e891de618e8ac48ebb0a94830475b8a263ca2112c1ab1ca906fe0df822486eb0d941ba47138f121c4a38fc7890e3d1d663c4875883bf1e840ef46f38f661bca3a9c79b0eb91cde3cd87368e231e6c38842ab8f520aaa39fc7a90f4d1ce63dc875a8e6b1ee439a44cd8f8a133237cc7c50e711bd639f87528a671ec429946f18f621bc2299c78d0a6513be3c78532899b1dec27742ab8ef21332002c6f90009077e37a8004837b) (ReplayFast.packedGroup 6 0x1aac1844f8f9e923caa720c0d7228a10e258ac5a70d1d2c4e34a90809623035c0c74b099b42129c65d4b078bfa17ec2a84a57897612dc366813913ab15a41c6438b8dce1ba42f88331071610ea4a1c16b03211df61d384d48edf04d4666476589524314201438b8ed61cac0c940298efa2c1c01481b5128627543b28b09014e1444065876f071614640d58a5702d62c4c09581610306315c38d873f162a189c3228b1109c2164c634867502fe40b258ac4b718e23a6c14e8c3296271df45838029036a250c4ea87651612029c28880cb0716425c22d876f0a3206ac52b816b202212e425d8c2d16220db474d862709c2164c619915705421c6c0c3477d805206d44a1877d13a92c3638b8e910ec62c2e8a4818e8ecb0e2c014909708b61dbc28c89d50356295c0b581b5128639142438b071616035c1ca87650f46448c3138645162213842c986750996063c39385f71f7610ea57ace27018d0e2e01489d5161a14343b785190356295c0b581b5128614c41c5812b16262c2405381830e3a1c4457a8b1109b6398c1b78b0709162c2c06b901c95eb0e2c095802913aa2c340da894302c22c4c58480a701961dbc0f28af50cc6252434585a7211d2c4e014876f0a3214c422d89d50a1a06ac52b816b1c8a121c5838b0b09b21d9438b876d030a12b418886271f1d0e2e586802913aa06d44a1838b1612032c053813518590e2e014876f0a3214c422d89d503ca06ac52b81b5128639142438b071616136406b838b16221d943b690228ecb00a40d58a57036a250c3b1915087170e5401485190a62116c1c5843b0eca1d348138af500c244144a4476f8ede2c4c01489d50356295c0b581b512863ffc58a8695212e390422d84871c8a2c2c58385f301ae0e5421d876b1f761cac3e4818f09961b6a7ffc029162627547208e45160e44ec7ff8b110b260cbc191911d1be93ffe01481ab14ae06d44a1876f212e121c58580d71c8a2c4c4ea865f065e0c8c6438fff22b21a3c0aa84d50afa01641d34fff85c23ffa89dc0290ede145458989d509760584197904d06462c443188dfaa23b158471b90b58a821932847cb09161a2c1c1b78c610ada0e22720cb13005227540da911d12851dbe8478b13216a00a44ea876f161a06ac52b816b22762c5434a9031005206ac52b81b5128613142618e40a27700a44ea81ab14ae05ac32f868f0b4e44ea8a6c0d518fd423e588802913aa2c4c0d58a5702d6423c586513b960e44d626c9030a16b00a44ea876f161a06ac52b816b05c22c44847c4db206140e686c8f779cba14a26f3cf750a512c3e30e864c90c3022c06343bd8e7e19e20bfc57d1c6d00a66f3816102be00a409c817f077a19240ed862713aa2c3c28388611622137c29487830e7e079481c858d04410ef60148de713aa2c3c28388611622137c294878102fe04e4095851d096e0ef4584847706da1ce478f85072276250c0d38a5721b20c4435286d50b9215a41fd838d0bd20f741ef85b516161234432c39b08a10ef6014817f0a3a12dc1b68de713aa2c3c28388611622137c29487830e9a079409c8f8107062c1c0ed847d0b2645341de83b500c20e4c57a814909aa19b42d4822090c32c3c0148de713aa141c0bf81390256147432284b706da3ddc583847d0a4a1e0478f873910c22c241c685690d4a1b5418890d914ae05e427e83dd07fa029c0d3894290c300a44ea817f0a3a191425b81e505c2218443283830d16197433090899c6a421e7fa86cc9eef00a40bf8de713aa07941708139157e169c04181db0441379e014817f0a3a2c3c80884b909762c441b6862709be379c583847d0b26455c8474de7961e05fc01490111622137c28e84bb0c4e3c1c58484770a06149c3c1873f0556214c0418af5163b0b5482742ab8b2a0b3433f417f80522c3c589850502fe04ac09c89d5065e2c741918de716220b841558b070a4a1e0478f8f571eee189c85a4f779bb61a446fd85a3053a076c68c4de78646141426f86310a521e041d5cf1f1eae42d2155c2e10b4e421c34784b51c5905fe5878b130a0a00a44ea8b1d1bce2c4426f85290f021e0c3c287390e7e1d343cc817f160e11f42c9914d1eee2c242f585cd1c22184424c84a30be201f40978c230556045c1d5913508b13dde28d8f830972189c1b6909082ff27545878b130a0a379c58884df0a521e047ab8739163a00a47838083161217ac23b85cd19b238447bb86270d7e1adc0bf906989d210027bbcf07161212f41b683cb080641a405389429bcf275458e8b0f16261414014908905c22c1c29287811eae456458485eb0b9a3ddc70e8cd9053e379a8acc9d51626146c7c184b90c8e0e1419781db064633346ed829b1a31455e39f874d212143660b58184a1132c741708b0f162614140148f07210e2c2423b8f770f7e3dd4295507f80e2051c8a9503789f210aa809c56d071d317e1ca908a90c7140426b847106de42f242fc0e700451e6e02b81ee8daf44bc36a42ab825e059c09e902d055518ce2e4861887c33d3429343998dae17521c5c5f10be62c541b8c69f01bb197c3734029961e4224583847d161a140426b85270efe1e043c28f491cca1e644ea876f03e200a409584ab095a0dbc3138b0907162c448ac8593202603740dc83e107c60dc458a86590bea1b6c30886930b921b321b8d1090d3e)))) (q (q (ReplayFast.packedGroup 6 0x2b639680aca5031a547a3527f81f603d293ec0fb019149ee19a8a66a4f3176c2a8418382d6141c0c152778a5614b427184c1086d451626b914498130a5c14d8d168e9f080c60440af80620dd43a780ae997b49dc65e82a11a0149de1458289193d49d62fc86dea4e717dc23584388573134c37386e90b0a0ae40f75211806a04349084bb988ee2ee2938c46108ce2eea5dcc46b08fa2ee2937c5b50bc904562288459022a128a936ccd51a3e0a6c6f1526b8a3a191425b510d8a3e4432934c4ad1cc229023b2c4d90ec9499e2af85670d11499626e84650a4d024e09180930045498e26e91fea4c31374296525f80ae481a92ec4c10992149c7a68190a2af13842c99156a4b711ac2f9901f0db6130c263852724b3452c21a501f8f921f2c7dd8f75203e10d2929cc4119de08fc6c552478b461a32921c03b0ac60f3c1c651c58b7615ac12585e8900f092401f80cc8ea3164c40345dd9f72199483c83290ea21b3c8e285dd0a761a7c369851d0ca11d461949247238a17741b38fb9099e41e434f86eb0cd23bd43a8851f0a920ca400b801d06d614640d4860306c606cc0b292528ea347142ee8367065241e43a892430971494e07783d70946114a901c4df240614b2925c7990f09480e9018784a463147428f8ebaa3a70ea42d451c5838a0ca40e38304980715a42b686ce97ff16544e14b2997fe080c0fb8c028bbb1a7c19492530a6e41e43758fb90cca19a41b18b2905b648f492585dd0da21b3c71791d29dbb3b746c84bffa4622ffa76eccff047631422eec69f0652177429b83631f7219a426786eb20f2159c2b686d3238a06cc27881a902ca0f5c30184a308a6474c12e8265011e3b7406451d386523ee4332869f20ee474a925c6690cca496436785b51c5e492a92cc56f0ca1495e00580c8a4ab3624624823b19ed2ca628e8b288bbb147c2ee86d29d13214c2ca8e88a4a70ca47dc869f0dd63f142da85c123e21b4a928c13b02cd493e0fb8ceea49b007400780cc918323ac2c988c0a49715ac3cd81d6a49315ac0eb50ab89ae42aa923c2db06c5491638a878aa4870ca40b08362a483121c298523f8ade075291ed1610b5548ee01f81d296530ca47dc869f0dd641e43a886d301ee2ca291cc5b50ad61e6c0ed52379c4e43da91acd6f1b020a1c14282831b7a32ec8d88cfe81ef147432480f7096d48ce1488cdca32b465433e523183fa337a7f3c4df0b2a3f9c294522f9a8a35ac1198ceaa45b006409d522b9c4e479c0635229896e04ea913d2272452341c14f8c9ca4530a7414d8cc0a44f371465e82a71a013fb626d8feca44b15ac0ea5223807a04ea3cdc00d001e3f120c5c5850f3506060c084e7031548862bd866ea43f137c294521d8872138c293521b8a06149a90cc50308ee149a90bc0ed242b03ac01152138082484604580c8a41f023c064520d8086011c25c520b8a86152430152098a6e180a903c1ef0cd216143775205866217c472352038f321852900c325030d47fe2828526a3fb071c0e28304a3f713a421a51f98c3e47de2b3864ca3eb38bc36951f38c9a15b425c51f189e613d418551ef9fea2c3a8f6c39b088e0f628f5c007019147a678181ee9f7f3efc25e51e7807a010425c51e58b2638628f1c55f0435467601f919ca3c3022c0794f358d563cd28efc4f70849477626883d6a3b7124c1ed51d98746039c22951d78a8e19428eac6390ef542a60ba90a8a3a713d47f1830b04fe006411551d18a3e42862f186d29cbf135c2868479014e149c72f878109d61ce47328401214212b2002c0a30009473e01a80c8a39b117c8e5c3df087147261918dfaa017136c80551c78d4a0c228e2c5190ea1470e06a8106a38305ec13f47519f721a7c33286d10ea21b4a0a5c14f02953f5e23983df072a3f5a8dfc63916f546f632c89f6a3771cfc33e47658a120dbc3b251b9989e08c46aa472d8e5a1c1a8dbc5d30d7946d68da91b71a9208ec61b51b7845e08c462051b599de30bc11a8ce4a36708bc1198d8aa363010c8d7c56f03b546b62c98e9ca357011475d51a989ca14a28d3c6e1234b3d2c29351a3878a13528d0c57d0af613528b0c56122c1467e1178d56a31346247cbd19f1f2e37328cfc28d052234628c4cd29231237ea8cec56b04ae076a8cdc36f0955415e82b8f0c9f8f18c434a8fc70db9466632c8b72a32f19e48cacf190a4d464e32c8b78a32318840e6518f8c3e07328c6c0090455462e1288730a3130a246ea5187845215428c2c50709be3dda8c1c5071f66397486c51818652458a8bfc36f18c145f619482d322c545ee19e8362a2f311e40538e5ea2ef452c21d51758c5e19e28b9c57f03dd45c613d8652a2df19cc634516d85a63c82850c62721413cce0c88f33095945ae7ab86baa2d3391458d5099a13238aa002c0a7013e0dd437a8004a2cf00fc06351658b1a3ce28b1c33b06c545862af86ce964b147c5924ec38b763b0a8afc69506723d1a8aec08f04552c5e23c847f162d456e1b584fca2b33dd4715515180c604227b6c3391ed9452606c843aa28b1404293513b8bee10e2891c0d5021144762c68616a20b15e47c446a989a60692353c6e90dda413434786a90d4e15e42b08550a18b13f4185908f8b8a026c1155081807e076a816c6590cf1409e2cf85a50aa11d462b3865089df13bc3a883749fff) (q (ReplayFast.packedGroup 6 0x4e8e7fa93a2a27b196499347058ad2157c1e946ff8e0a1bfa33fc73f0e9a19fc89e83b4a66f4cdc3d253c588f602a42e88400a7873a4c08353c18cd61b9a9dfc12b0c4e3b9a9dec36d0c4e4b529ddc36d07f54ee62af85a8a76f0cdc5bc53b58c5e1aea9d9c3551e2e1d0c2768f9080df01bc01153b18cd21bba9d7c33921714eb632484baa75719242ef86d4a7531d8c21e4e4b891a392a9d3c59308e6185a9d2c46101c6472a037c14d03c201bc07383a300bd065e23080e3032e443c8e553a38da61b443208e2ea74314f42a7864ca73f00fc9a650b58a6a42d29cecdd90542344265eccbd1a1636fc1478cc4a73714ec2a6864ca68b07049a2539983de0e842c28458a72f3c0c0f653638a6a4d8a9cac5430a9a19bc98853938a76150c2d45391a34216a2763c2171d8e0882962c54306d215241b592c4a71f14f42a285aaa71b0524161538b809e03ba8a7c047229d300e6018388a47b3cbc91e5389808607629c3c04326a54e161468dc6a707079c0f4805b1e054e0677390b125694dfe1e6803707194df62e880a918954dee1cf84d4a6f307040e2825a88070884813936e87ff0ffc2718402a6ef468c25153758b26383a9b9cd7126e30a2c6b2536f8442085c2bf8e369783164c5e0536da6d615a427e86af0bc942761e5909c9fc3136c7f0536b8ad216e42f253698ad607629b3c5bb0bc94d962b090b50b554d8e29f85e4a6c314dc2a3864ca6bf035c21b535da6aa47da96bc69525ad3b861a08ee0a6b715b40208ebaa6b319ac37652d7a5ae42e29abc61f267d4d5629c85470bc9407e1ef845f0bf2407c370521b88be486a9a9c56b03b5217e072885ea6a3089c185534f86723f1a9a6c56f03b13f1e32c8fc6a6970e8c22c53498d3e1b4a9a3c33f1c8d399e26f85030c6e399a9a2c1c504b9450e1eb914307b54d0e06b838aa683088c18551ab8ad246aa95cc39b2571399e238836f1cce149a99fc56f0c994cf622a84590736128a742c6ab1d0a0c2a8ebc53723ad4cee2768192a6730c5c1aa8f170e8613b499bcf57266b0c5c31886baa66717dc8e586fb0c294a9e32c85f5066a4a9a998c47b0bee472c37d90b2a39717dc8e54ffb9ff60d5a997c007001203ba996c48b1eb13a0e19b931f098a3a0a995d10f086d4ca6189835aa64f0cdc78b84ed1ebd4c9635e906989ca41a2991c66d26430e8426a531f8cb20cdc1ac8fdd0e8213b43e1531d8c624c6e2e686b8a6333a447a4819309da438a98bc75f0f3946ce67c91b31aa14c5632c8b4ea62718c431b8ba8a6230da426a530f8ba2185205cc0b9017e008a94dcef50abe4a6a986cc4f094e30aa6a6cd9f04723532094c14302514c2e0a3805ea61348940ea856f0d994c1e0e381c305814c161cf805ea6070f641ea93018ac63aea7e7c4db1f9d2056408881500452ffe3ff87fd004501ae2c98bfe80d3472c37d8616800301a4000806a8cef19dc261867e9e8319642878631062e3d023d5c5f30dc23ef48e542ab8c6e136c2ca87ab05554bfe414882b0045212e425884d00454bf637692fb8cd6199413f52f992c242e44b1519b8a12466a73bce771aed1c662888718a1bf13c486f47898c721e2297bc333201d49c623592708e9f08043a750ab8a0242aa604c29f1811436628390d88ef305ac3bc51558ada4552920c51724810ae602d82b8900f023c40346238c42151c2a086030c461bba85ec4d70a0242f297ac4db25d14bce2f991fb0dbd4b9609a92e4a5e31a5419b8f46a5df149423e92ed8f0a1e6430c44498892180a975c4fd21bf025c86f42bd8cb20af4786405380a60f0c1d352e9a06213b47aa52e782f21a9428f84fca5cb140426b9038a5c70da4970c65f09a94b3e1b383690a8614ec96752df90ce21b42e888cea5bb150c29d85aaa5b718dc31888e4a5b301f42d648678b9a173c43352d78f8e3d5c35b505986ce0dac82c52d58a2a12da964c36b0a920da42a1848f25914b4e1b3836b0a2e125421252d186ce0da42a1853b092e4b3e1e983d5010216aa966c4931bad4b2e1b3854d0a76193425b52c381064b0a964c60108a14b1e9138cc70506328a962c60108b14b0e1b3836907ad4b06265819085fb0bf427e52bf9a8e08cc6bd52bd8c4e4aee26c878c9e671a943694d0f8a1a343a463c369117f19ac68a48bd917a117c23888be917b231c23288bc9baf0d9c1b4807f07a92ca65948c1119ee07d46994dc986d2370e3318d1582921352687c13502d63cca682cd051a2a343c1448dd69a2b0a0c1408d149a0b34146e182951b914ae607283eb08a54ade93785e50b6e1b9a859c47b21654ad628a84b8a2ab12d41c746bf8b3a45522dec5790b7a1542353c65f0d4d1ae635c84e50d7d4ace2e78614a56305ac7a3528182d64a027a6c52b1e9a064a957c72b0f9a43821c8c0410ad20e4207cc007001203e2956cbb50bf22e7a955c1c7038a0c328c5c08f23154aa63128550a54f0d6478986e0a54b00340665249807e4922951c11903714a8680a8e2aa53f15fc0f4529d8aca08540ebc03903ad4a461079290a53714fc2f4529987be1a5492d529787a2021294ac1b90232059a949ca7f06de29e2948c57f00a207b2947c58503d14a3602b81e6a51701440f5528980a201962bf81ea809703f40258064a50f2b5419c8a42a50b407c36f5283a0f6086a396c4dd1709) (ReplayFast.packedGroup 6 0x433c3e584c51eea5012867d2750f96038c86755118d2a1b7aa87d14b086d54361d08452a6970f8c9a54fa19d463e84a84550b81c62b6aa59c47d2965542635f8220aa0f173c35e55058d2a540e19c9274a0db1d8c74880d7032a064c264906ca3bb020c8ee53bb8b924eea3d6c4df0f5954062c0866ea573123495c51dda3ba059aa7fc333158d53f60118079025d539633593070d3e0d149e08309061609ec16185c129c953ee1659466a9f308d46ab54cfa99e1f2aa7bc15f043d4f7616793dca9eb120c29654f392ca11b45c154f188fa120c4b254ef8b06180aa76c42d08520f8c25054eb88fe11944b454e98a76153432854e78a0a3c32a72c58520f638d42a883e30daa15b421654e384f204a2a70c07302cd537e24494dd87c61152a6dc5e30da9500e3189402a9b30b2c80a54d78a0212a2a6ac5f71b4d534e1658fb4a9a301840b354cf9eea14b2a66c46d01ae2c2e3b18e9109da13a45854385870a12e24c6c0e31319532e06b9146a9930ce47cd54c79be61acc7084e4181ae3902872c3e3090a530c21585f121c9531606a85f71c833904264843aa9870f8c2428864a9830f8c2fe94bca97f018458e54bd9ce213f2a5dc4e70a4d52e61ef921d81ae2c2a81cc7271d223eec3bf921c9fab18dc8118fd50ced34f628390389a3b0c7c0c34c1d983a34740fa8d3c9c7b199c71e54b7a89e2e72a5ac59325dd3dde2838f77030552ce2358b82a96318dc3ab54af828e3e92a56d1a10b55407e281901ea9573c649fa53a5a74a1dfaa54c58d0c21529e2f989fca94b19f433a8299053e0612a51c45b215d528671380cca93f0f8c8ec549d88fa11dc5c0549b8ad23aeaa4ccf5f28f60d52a4bc125008604ea71bcf2f277238dc366549589c20ccc80b5155808a4552a49d47f06a952463a48f7524c1523e23e948ea86f11f429647ad8f4650dc3d6548f8efe4982824c5932091523625c90b10975522e1ca92610efe1d8c86a51bba3760d526f3cde70e9146ee78b91bb0e8950ae28f80c30bc650aaa44c04303a5521e3a1835a9fbb3f745689485898a4112a41d47f29030b2c1ac547f89be51fa024c139009140ee81d84baa8ff1d043a494379e923dd4a1b4abd85962af2a3ec1c703860b12a3dc7431e3e40aaa3cc315230551de2ca8e82a8eb1d242738de6a8e7492c30b547185964a9aa37c641072d51b60688e4ea8d70c641ad54698f161d2ca33c33306b151964f48fdf1429518e18c9430a8c33f7c5a3545fa3b23b22a2ec3390325516ea0294518f023c7ca2854599eae4c72a2bcfdf13cd5156191931ca8a715a42b384b6a8a30c8c86c544f88ce51361ca80e32849512e3b5872b031d4e963b193a4a2533f7c5a450698ba650c489490688ba7144c19285d3286251267f486bca88f0ce45c654458c4e12f2a21c53f0bcd50461669410a88330fc11c8d46a87f0e14213543d86425072775c0591dd545d626d9174a87718bc3ab543986ae3e7c0c34e63814e0dbc7315437a352438aa1acf9f06ad50ce2718186a86314440558186a7874f0c0c9542f8c4e0ccc72cce5906a950b61c184bea8570f8c244842aa8531d2c1ab542782d60c7497b54258bee1beaa11c0a5030d50862f893e6a83f3f7c4f5541d8b9e1ae2992d1e7019101261c0803723ce48340244f619ec2064262fc5cd0a26029c23d81870e3a1c843a987c12649117622e8c5ea8370ccca0cc0e32019505e1ef912907f9505626f9404a82704ac7f0c50b1fc150462cc8676a3b70de403f91da9f8f0b2c19b8fc6a81f119c30b540d86f20f6aa05cf6906ad502606b900c948f291c1aa54078c9e13dc2798b0f0706159c212533589d2138c99a54058a0a14a292cc4e9072a119492c519789be465a37dc6170df610eaa01c63716e150061998fdca7ff0ccc881502185964fd43d7d0210f5d4ce63a58776a2070c5c31882cb06aa1d1439f91032672139c78b5103898a440a72cce591e2d4f4e31593d2a7fb110c26a51bb899646ea776c4b91dda12ea9fdc74327f30ccc1ab53f78666064a9ebc50f0d7a13a41fd513d8f321ef2586c0d707be2c340c34e598e8a13149eb467f86663fda31acfdf13e918ae2c984e10e7e19fc2638faa877b05ac97b40a18a2205ac18a82cb0cb20cdc1de913d1cb23d7c3158635027e05043a087430e8a1a747a48f1f0e7e1b840c281870cfa15d409880a08eaf11cc3ab40a181421bda798c4db0c6e3cc2895c0a722561c62798c16b026a0c547984fe78cb23f9a856c45f21594fd616693dca7e7186438a879ea7e316542c98ad6a7df0dbc9f74e81866e3a023abc50906de164c3ab53ef89b61424254537b828e4dea98fcc51182a03f463f4e818cb24c7c2628e80a7db19b483953eb859e2b429f4c03702cd4f9e33583450dd94f962b483888eaf13843ab53e38736123498143bd866e19649938355098a0ef43a253e18292020c16a8166937b18c431b8be884eb26f413a53df87d23f12825c47320954f3623d80a9279a4f129e7c48b0a61424674d93cf07191d5e25487731cca1d5c3d29090a7bb165433b4e819d0219e2742c6ab1d0a0c2c9edc5c507d94f6619b90b8a7af1cfc88153d58be21bb29e9c74506b54f461cd848b07a93b561b48ed4a79f15a412e53cd820e1d8638a8760a66711ec99953cb81aa1c2c08353c982564ad29e3d1e72701))) (q (ReplayFast.packedGroup 6 0x577e471863911fd53be26a8e6929dd52be0a194aeabbb19647e7500f82d6403aaedd47f06ad576633184d4ab9f1474ad455c39e16411a69dcddb1a3207cc69d539d8196147c713523d9bf619cc6fa4cc58d3e48f23aeccc50eba4e72680c2a31a0136fe1468dc49a17342c143829d1a05342e68582911b7d177619f85dcab5f01cc03d935180463b249a850478a1a411a877c46f1c81341e1708b14932b056c26a49939a0e4e0a4c8c5f901b243bc36d496b8ec63d2484584c70db5256e32c8f1892570b4c33182be922f570c4c889932b5e25ac4ad83110652265448b86950c62144c35d87b503523d249d7892a92b726444c995cf2b5e25ac4ad95d585a24602ae7c9950c9e18c46fd8323122d541e3188de8a2bf144c1929506932f11dc2954991ab5e25acaea8f37132e06a449595cf1322245c283816b22be2652aebc66306760b7c0a482bf22da25242b09170abab256cad7917d12d5574e29a857f2ba3194c34655cfab5e06dc4b555cd8cba07327adc6951eb54a162fc83df250956fe1a39078ab5f56bc4cb83352b7e57044c889170a0e572e1ab87410e923d247ba85290986557a7d6c4df1f59379e6f38356ab930cccae255c7866e440aae2c16b063a3d82ae0d5c12b8756bc4cb55c1835624ac19b95c12b561d02ae0c3572b7f0c5448b55bdaa561d02a3bc2cf28ed56ee8698550ab73121ca6e55b7a05643aaadac05d03d556ce32f911aab63197caac55af9fbe256aad6c2e11dc53bf61078efc9fe355bc3bf4e518e8239447b48f4909863fc2ad5c5f52a5556a636886910d1615ec7fa55a79bee3464ad2c2331ab9568e352832b0da540f619b952b2079568601b948cab3f145401b9380a95b157c3484ecf817a031401144ef86ca13ba766c65f0dd9372e2bf8eb0824f158409394ac9a2f08b42f44d0785623b322d9c089037f16cc0df41ed9d9e07b402d84d49983004400480848513341c6e5959f05460a246604d07ab42341c68b82931a05341e14582a51a0d568664e8ca1051a328aacfcdcb197e0a446654dcb854e0a841478dcaab3b484c90883d49dab3b54011807307a952e602791e0a82f1d8c748816b29714cae2888ee725aa04ac1b6941703014976071833303264974995559b80fe146c1bc8f07092601241ea81371daa02ec86d4acd866e3db456647ab88c21eaaaccd59905360a3c6e3559999920a0c661559783ea34daacad5952b2e32941458d08ab2f0a841448cc2ab2b3464666828f1b99564e60c83b11bdd56461f48458ab1f004c00c80f2ab130024ac4558d8be655baac5c5010a06141c50c50c982d643242955589812a5492ac3c5110a262f528cac4df2329060e28381832b0b3c7c3c0852aab073ab40ec856507ad560626f90ca9e9b05ac7a6557f88f202a4abed567248b4914083557b8d563ff2abcc34702f2445c72384d321d2069278cc4df0b26149478c8674aaef00e4abac56503b11b1636586c4aae736cc3068daaaad711b4aa7525fa04604d43bb87210301494e00480f2a40f494cab546a9a5d61aa21ddc4c509920eea6ecc1790d563e14874830a829f481c92f814f034937166ec8d071b960a546e24dd9aae6345c1418dd8aae70a041448d108f871a5419b816b063a3d841ab84cb0f8555c626f852caadf1d8c7a490f2a3e7146c8f98f82aadb12e43294c9f993e0a4c6885253aada312c11d9252aadb08f411f8c40aad733e4617824124a555a6781877c9ee31a7c7b8521d8ec63a4490e55678a0611e429555658f261e743b18f750a5614b427184c1086940a61ef846301b240a2800d0012039558e28e869f0d99558666e8de9053634a2aafc3351f3555762d3953d81064cb2353c3450d4d1bbe33586eea1e710ec21c84c721e53ef63708fbd0879512e2368e410efe54f4a2546e3832a064c26484cb09d613b421e8fbd0dc5556e06b816b031e1c9c388901caab31aac373437587620dd2aabc24b26a5331e07d94f109022e1a662ccc5198e0a8c64f55558a3a19147d14edf8b763b7aaa9c875260f052433182d9260d55462d0859b1f1152ee0ca8193098a52ea720c7631d22390281cc72720723eec260843aa89714ac29684e32895553e282852aa6bf41b43bf935eaa9b005400d80ee8f67191c3d951cb88c2472a86fc4f921bd538e0bd94e2a9af135ca6b43978cce0e5a9b5c40b26d5466e26c919aaa9711bc30b52698a1a49a252bc51d14ad4bc628292f08f1f1e3c7c0554987ca171aaa3c6451f01551630f8652aa871dfc7b6c3391ed95506322916caa5b0ce42fa952caa7f0cdc2f9952aa67716147804f6d9d224cec7b65533866e2dca9afc0d708da54cc29684e709c613040c9910f26bd512e262944aa677035499d553d89ce14aaa25c0d7289610e2a9dc4ed25ed1cee39d8726aa7339c47fe553788fe4982a9ac2c906b554ce236852b20da1dfaa98c46b0a5554be276916ba2d61d0a3e1c7c30e8154b63bf952b9d223d2436f86e109da4b02a94c56f0ca5394619b87410e923e347a48f7523523942a93c59725dd5496130936904b5548e19095069edb3d2474883391ca23db2a90c6392879547e0318597184154763bf852aa1431a94850551b8aca388aa8cc59b0d1d545e2b38652a85b46bca1681daaa2b0dac1b3842caa271a5435e50cf8672433a979c6e1098e4bca867c69524ea) (q (ReplayFast.packedGroup 6 0x19641658a40929b25340db9471005125360c181b5036e00a419a8b03129a27840d58b1b14c12c0e0a490fd0cc62c0a598c16b16570c547cc4b038db213545818b238bea36ea58dc315201d2c362408a629607110c3024a63866a46b2520c3152931278e27c8424929f0e4c8a4486d8b26185a0c1c1831fde00a20c1c1830352298a435c66704f60afa0c1c183161a2cdcb388e2a830751344a78b0d166e3dac5318183164611e4ab3877f10d62caca0b89e290d72c3459b944d129e060c59195670f023c7c23c85032cf22c6c581814920ca195c3318b3b10d6278c38c8a41054a0a5c8cb486b9ed6298c0b589e283073dac5318b312cf22c6c4f18b0d166e141c7838137027204ac28d8379289a253c436886b24b614ac0c1877f013a3a443b18ed5090a2caca2580d7228e17c459f93e71605496ea26894f161a120c59b4f6b83523daa86dd66b2acd3dae0148b0d166e51344a78b3113c6141c0a29679163621b44358179062a3dac0958139026e397459183790a365a0c3bf87810f161d8c78f874b03020614815809d1d2613ac76a845b090a2cac92d8437167e0e4c45f8b029dab436c76a5683961a2cdca26894f2cfb141c5654e5d814e559c72e81809ed7278c0148315065e51344a789e3166259e458d8f071ed62c8ab3cd44d129e2c3459b95372ce2298cb3b8fef961a2cdca268feeace32c0ca26894f0efe3f7cb385677835200a242ad63310a951360d9967700512c360da8b0d1646253c4f180a7036e00a4065831522d30cbc62e4b0da2d2145c29881ab14c62c3459d845b090e164ca268b2aacef278cb3b8b3f2cfa59e40da8b36acfb2c3459b85072cfa5a063c5874b062a59fe19a8356acfb2c3459b886b1c5614a42958b3109ba2c6cacd8477164559ee06a816b06660c548064fef8a46278c1a6886b03722c0c1a1832f062a21bc7f78b3eacf32cec0d3867f14c559de7ef8b02961b2c340da894eace33db459f501b88de59c2586c9e30356298c0b581b70052406c58d8b0d16560e5423480d72ce22cfc32f86ab07152c3680d8b1b13c606ac531816b036e00a49208b2308ea029c586501b81f6278c722901b16450e6630a869b0d3a0e62979cf490ec617cc23792f29e2f05ac18a8f16aceb0cbc437567381a2401aaadc4ed0e31400606b955b09924002b38c3372cdd25ae23085cd0d2a544c2f9896b0f6959be2f990f301ae1b8ab36cfd90dbd59862fa90eca6b30d249ac5569a41a46ba58bceb92ad1251e0b580d52cc1251658b894708e22512785c16b21b23c2c0c8566b9cba1c62b34c3d10945599e183830ea513083c944566589a638b40418e6b02cd598e0458e2086eb00b41ba5661814e4f0ab2fc07d037159760c7877f2cb7131429351058cbe3b3488286e8acb334bc63982691a9119ee753867a9ef73dec1a856578a22118ab2ac5f92051594e75386cc8aef08b484941bd809a15dc0fe81bcaca308b4b27c03903a5330600880c695eb00d466080c68e031b0c3648af480cf1bd43808066ac9b133c344564b8a8e194ab24c6732c85591e36393610bd9590eb2180a501522872b22c6311239590e4c180ab123559062a385ecac7f46bc9068652ac7b08b4065563bac722882a19c0d702d60294083870b0e1a487478f94329e2b410c78a9466ac730c54b1d9639154206d41de8986ac7758e4550867f17ad58e6510831503562f5ca6c8fb2ac6f05ac18e8507281558d674b84bcac670cdca9550f38e561f343938fbb01ae17cc8794fa9ac1a38fc7d45631862a0d5a58ac66305ae2c52b17c1b9028a4012387c14b09a90eee240912301aa1c2c3878e910e9a0eec0ca562d8cc62524769868aac570b4433582c2ac530e54234843aa17f17e485f56278bf23fc67f89144ac4b1cf43b55491a9220d6236ec16b1ec20d5c26587410e863d2478f902b0db9588e2839621814a4912b0fc51d2022191493586cd008a3b044ea561d8662416e32f91168607416c35e430186020c0ab0dc011019158662d383d89dc7197c7715019a0320602978c51d09f942760b592f08daf0cac36b50878a3214c4322926b202204e4af8868b0d22198484e85630826421ab0bce911285585628f85e32b45584e06c956eac230b1c82a560f80f2059ab06c0d528b9582e1889046ac130b2c1ad5245a48a14aab03c35b02120b1ca684e9381a23dfc0d24b0da0863a4c8e1446382d6029c2318b0ca4030294900560580fa059a821c3332085407e19a901e8b7f16fc1f656038a6a15e43298688a50b140c22f9284ac030c5497255ff89f213d4249837d0182109a36bc51f0bc61b5aafec3e31c9e0e6c213810d07a957ee20a9212abf3111c30253898ade4e22670c1c703860aea1bac55706e930760bc86ab068e0c2a0e4c1c919c207f460e41c98392080c60e500187be400421b55f7859e166432c9194a7631194709528f83d24a3c9d855bd8bea56f4a3352ed9596120c97655f58a360de421255f38a1618bc7e655f182c23b9aaf7c66305b2252434585612a8957b62fb8276abd7165430b408d811a0322af4c1c7038a0c3a1fdc3fb0c120ed2a12c0d92849577e1528352a5b74b6caef55e7812e03caaf2d5e5156e18e455555e58c6218dc55640af876202ba3dcc1470f71578e11c8ce4a88714d4a214e8b9d16578631b8916a6274c4c5d98639174d) (ReplayFast.packedGroup 6 0x13fe23790f2835b06b445e8dc911110fee0d681ab1a2222f20d6c8bd106a236c45e887107f620d427f880d08be140c2fc88cf203e06b406888d3aade54720d6d007035a21e2467c45f0a06130c26385272296422a27fc4ff08d6203227fc4ff2b66234227fc80d035a227c2f986d9066a13fc295887d0efe401c068956e89ff148c27f84e50a0a21fc467483590e222f441a88d3101a11ac94c920b11a24f9c43e48d3917a21c44694c6380fe059a469c80d08be140c41a93a50a5520d6010800f002e007441a92fe909701fc1eb48358a92150c406883518c620bc301845f27ce214488085f3109645143bf876311a5318e40682d306763cdc4289101109a0ca41b1445d89ba11721fdc871117a318c4068e4108da148c1b38369093e323c3588c9301ae20d44258d0107f6451442888330f0a17cc1e987992239324e291849f002e0074078880d19263902647c523093e005c00e80f1101a390423685490a76179484e865f01b2323c23692dd26be512c19893d4a5bb20d42e6884ca13b14ec2a485e50a46127c406846d25ba41c484e4c9388da324a631c8bd10e256cc4068e410a46003c2a4801d0a860324a0b849f0bfe318c43e846d26222362631c00f003a032423688d1104a029c2fb8c62a13b42744824e5f9cbe029c1888180a623029c2fc8c62a5bb4274468529981c617e419c90390dc54406281929891a74354263901e90e322f446988711c8337243eb48d3901a22f4438852322024b744699311104a17dc720531191a620342fc944a91a7148c438910125ba203423688510be6234c29596130efd4b7679b81b8a20320341b592e7282e223c88088dba82e236c4495101828a4c4432b869508da148c469852b0efe3d2488048719b9221c246bc0e328b921c60078021003a005c5ff93c9203a20342a4854328f221c42ff92dc90e3241446b961510e20c7c97252dd86ce003c010888f0be649ac440813b25b951e69e4901d101a433c44953c9834e003c010801d002e4bfa96ec13519b54b3628d84b8a03b1aac2a485430c06037245ed01d117a4b7292ec36706d6125428b8426917b22f480e880d036a4b3447588c309ba11940d988af103a141c293877f279254fc48148bd917a23ac0da901c917b207480e81a7109205ac406901d119a069c4248503117a0f7c92e81b3115d4b760d38848a03b203496e901d109223ac3f3881d1c8217c444593e70bf2240a720c50702d611b406b90391c82597280ec7e725ba212440680d7002e007407885490a8606dc457881d02d6410c3938fbb0e224074466860308de17dc64896290922230a9e4c369117e222a96ec88b003a005c0799006a5971dfcab8528586ce0da41e983d501064b72470c62f11c1358606185e691cf239c3178904919f23cc4679285120909661b3800f06d6007428b8491084e109406382591b0d117690c914b08b9323606b8c8c87f711ac8a287830e9a1e0439c850109ba0e541ef836f07f6522a692cd2518da08c46b0528181ae326292dc51b2595489e31788a6a2b74ad48d892d4a0a71aec7ab9052a26303cc0d2509d901a15242a185f30bfe127c7094d11a82e222264fcd11244e0a1c1488c9e9a03482c1b848d59b8a23546808d0a91ab371414c8d0a87c30f844a1484b86ce003c010801d002e20f4935884a91a7234c40c85130a1a2352469c5050a0e140446948db828a4b8a46cc00f0042007400b8bfe91af0d9c473926b120923561b388f324d62382469c367001e008400e8017102a49ac41048a38a3221fe352915a906f198c988480d90fe372446b880d24b6228c84e88db2c3e20dc19b88d911aa0d9c7988a412792234a84ec369117e21fa46cc87f2262235c406925b11460d9c1b48663117e4a0446d8837213a0c5497288d924d6234a898d13128f220dcb0fc87f003a005cabbd007034e03caa3cc8d924b64ffc4515131901a1a94abb915b106e496c45183671e6251e489888d2a2b705e48ad5577901a3ecc3c08e650a3a55da92dd25b11b2575443f5577a046234a92dd5770f023d5c40681b711aa141492d88d706d218c41918f0d10fe22fc46d5577901a496c46b81b71f662352963c5152595344691392c7050a0a3c688525b90fe45f492d544d842a55da92dc87f24b614ec2a6865322d9505e3319280a4b721fc3319281106e0d9c93588d9036e496a940c1512621499626c86390f19496e46a85051e6e236c4068dd786724a0245ec45b1bae22f2896c5f7174504160c3810502d244b2929c2f309f947ee28e84b6a3d70ca419385eaa3c3047406551ad815602944c351978ade55128b9c2112699452620a80c8a28f022c8f591e0a01f04ec00392529fdf1d4c1fe4f6b9eea553a76ac36724d535e6a0284c3216d188e311827e9677085c8b9822095ef147c7fe494da4ca0e548bb494188d6589a42ec6a52c3d216e0d581b71af225340c1894113a600a442d885d1601251e23d894690bb05ac28c82cb062a3cc41ad8afd0e861d1478f871915f2425c722845b0c562bda42dc16b10b62174014908715fa0c548238f1f0e860d5c1989079167525064a681b5128138de32286d09af3253452a4b3b866e2c124a6c94d16752cfe34f8e36967706dc0d58fdf13ca29940b58029062a4bdc0da8950966f0e5423385f323f643aa58dc0d11c652c0e0f98d789483))))) (q (q (q (ReplayFast.packedGroup 6 0x42de96090b6a7370a6414b877aa72b068408b81b8a1af1b1c86b53938ce62c829afc2191192214a381c70301614d1e01d949aa667158c1ea4d498b6a180a625cc4b1a9230dc11b8c409a93090411c8d489897312c6a882351b154cc6a208d7aa62305ac34a8fa8a61f332c5cc530d8a6a14dc30052d3802e00740774fc99c5e568a708c4d91f913716aa18e2a9a170b843474bbb977611ec23b8978977725d42418bba98c30b8417f868e87ef0c740b5900c87eb0fd46308e0507ee3822225c44b09f90fd66858e1107ea31b2685c3f307f23192665d63b17b530261ac8f130dbd1d763ae92d31812328414e8cca91ab23546858dc4a5bb43f40dc4dbf8026006407748d59b7e2352131c6011e02098a969c75d18120a5414c8ca2a45b002491652d18a2e146493742ff8cc6197c1a542fd85fe0bf2964d30d18894b1661f8ced0462351a7ffc1791ffd263606a898ca5870cdcade5281960e0dc28d2c50509be46948764f4b9e9643b292ec62f27dd394619b8e509bb30d1c6ec50c981165622025c5072191009e013804aa4930524b1550a18a3e4282761c24b1d8548ce32f8688a41716d47bc4111822257ea8f2c5072b0d40063569000a2e74b140d65131a59206b2895c03922e5447612b92488137026c9ed47b38a361eca82cd05903593e8616b8fa0880754242014e8589e23a12002c3650009442e23794c4a20311bca65446181b24cc2034c46100d1438628d942ca1430ca485050cf88f64c3a831c0d92665407626e9436a003199ca374f5b8a2a4f1a7aac21902ca086a7a6c61724964512798c6610afe1a3a794c6610b3a1a3a1f0c50707c1390623c957c9ac314446b084eb09d2512438c4d618a22029c200912b0ea613b43de86bc9a6705ac9004cf78632508a1cbc6ad072d337e01a808f0236031a64cc21326992c2691f96349607010421083d913a9241614782931a510e1628d838491cf2c246de41f79a6233d40fb8da29193239c4648ced03f633da473ccdf1a5a080469948c983ee2c0a463cc1703ea344a462c5372c95223e9198ca49113091c8d848818a72418a43dc5071e99203619a8f5a8e030c641ab43fb80fa454a070c08701c23ca212cc4d71ea906b640681ad0e020fec462816b1ac209647d9877f1d2221ec23188b690f706b4462880d0e02358412c8fb30efe3a440b5887b08c621e243dc80d035a1c044628d6104b23ecc3bf8e911fbe21ec86788ba90f705ac231c0e327ed09660d6870107f6358412c88ab11e6222446395c711f5096640681ad0e020fec4628d61031a19c42a6801d0a76005c963864b036a03c412c88b7114e1f7c317928084b306d433892c704b23cc4ae042598ce24b1c447831d0a26118c12c88c910fa18bc46387792c710966447831d036a035c2a686710a764b1c325901b08de09649c9887b118e239c64c487b910221ec3178c8c911f0da480d8905117e223a6b0c1b3035a19c41fd939b1ac206dc4628701031a203400e801701e2390447987e301ae18c464c4e419f661dfc80e89050fda53348014d61a4164d1a470c8e111e532562a4853b1ac132362c98e1a918b231464681b7103132361fd880d0e0220840078021003a005c5ff88c7219e2092462c80307f61c040d68821106a571c41248359fbe1ffa3e9d61500510fee3588701101a1f4c1fd88c51fbe22243ff81b50fae11bc41a900110b6585443e48c58a92150c2ff83fb0fa61c040d68671101a39042f988fb104a323422d88c51c8a4b4446890010fd92316380818d035a19c4406801d002e4e4c4628593036a03c43f680d71929323640681ad0e021f4c1fd85490a8617fc72085f311f619c49429393118a119c2c981b50e020634406801d002e03c464687ec9c83390447d88250ce2438472292d1250a23443f6845b20014386338939323ca2312720c659066e43843e58f2301c61b8a1fdc7d31c8206b440685490a8622ac87988bb0bfe17cc33883fb112e4e4c8f243fb9006003c00e8e4525a2227c06483fb0fbd43ce7ef88788fa743cc7208701101a11ac8808fdf10f21f4c3ff5101901a11ac38088bb0fa62092879c701191e203280ec4df02d63ec43bf8e9111ad39060d9901d0e021774720880ca13b0294083501d8a92150c2ee85ff203a06dc47d501d901a17cc6dd4e41991e1fb42fb944a991f11ac94c47d38a0e038c1998f4c8e031c043e981ad0ce2007400b81452aee4e52641c51d10fd214619a8fac909b17e419a86e08fa70d1c0bc801d002e05140d391308e032034380884108d606b43e9901d10a217cc26f87f10a0e209ea3985268fa7164c419858d0b2a4b0c4134701835a06dc41782cb191e21343f881b7105e0c540d6867106ce003c00e80171c8253a495a816102be06d46ed8c170fa603c41958701190603f462b501d801e008400e80171fbe4bfa720cc9302d21fc4352851906ce4b54368883d06223fb2647c1ad0ce21ac496381ad036e20bc007802106d2007400b883d0fe20c7497f88bf10a222f619a95f287f7029c63741ad87f606b464788bc9ac34b4c6b0925c991f003c00e8021002e372497f41ad835a323c45e8dc910f106b60db81ac991f22f46e48c8e99270dac28c910a991f06b44068c8f1926224a680c46f2cdd324e80d81b50fad323e80e88bc91b7180caac487182d6064a41ac3192865) (q (ReplayFast.packedGroup 6 0x5aec8cc8b330a6606a45568aab20061a54b74453383522aac3589077155e17d441c883b0366245c2418fb324061dfc3c28f490f3243ac79c95eb0d3a1a6c2c885930b1e292c2998a8d0f224f842ea812b014a0c7ca8e4b33ad7646645c88bc10366245c87283271fbe141c59991c981aa120cb1041bf83be1ccc0df50e59fbe193c5f78bf10c6247225e0cb9102d6141c28f907717de137c7d981b30efe1e043c1878b0f0a245c74887631e3e1cfc38a87990906442c06a91c317ba012c04e84cb21ca2f04a5256df83665b7a5c8c50703662e4448b56bba8064662a64c1851e1a1d7609586270eb9500e1688149067624ac8c095eea3335aec8cc96bb16e62dbc7d987810bba3d5c5b88b6f2806193c191943d15fa0c9c6c75199835229bc36c8b6f23323ecc3bf8f4929915aee79b8b7303525aec53756f19ed61efab5dd6bb1e8f141c0b583391e8e1a545b856bb8a3e4284b5d85d706523e8c35281b3122e2bf4052831f18ba589cb508d70addf3f7c51956ed8bf211acab756eb8f023ec2b74cfdf155d58de1999636adcf3a4482156df8efe3db448b4dd78a0e375ab6bc72912851c8e05d8722ab574804276915eab1710541324d1daaf230725e8c0a503012f3e32c94c89723120caa1852a96b3029468e4a99867256aa50ccb5917a25b5c5e78a192b162e44b6f8a99062a069c48b942d866a50b2ac5d58b0366245aac5cb5917a25b5c5e7958b090614ac3bf81a91eda2a627e1cfc329e95b5eb6b81b717215b960b5960c8d5305e41a3911b0d52391ab71c5f520795b8603f906aadbf28645ac8b3117a15b7618a9534adb73da4b184b599fbe2d62b6bd6d72db306d448b56d783562a64b3d8a18adab099412d945326cd5b4e04d82fcabcf145c7fe444b80b213f422595e6ada34ad420a9096ad9f09fc14456cd81d2401ab65d1b504b6214ab64c03f2ae95b1e18b9658ad8b3c9436756c39db6532ab60c2e529955afe70888c89acb32c46bf82931ac95a76b5a9222ab4f058cad052bfa3ce5282337c61b0cdd48be91792bf050a5a72a7cd353235e1b3a94fc6a506194a466c894f918a146ce94f8d571a6e099c6cc4e1199fe38449488d8103e634da8cfccff1c2330540ff8d809ae336448cf8cfe99f30da41b5845103593396ad38d7119f208dc6724d71ab4e08f48d94d47936a038c5124ced8a123842117cd711a8e08bc67656bd8a3a1a8432086d0ad770ca479956b98c6e28cab5bc7ad20594dce19c8beaa54b006c9524d679ace32cc6584d67a6e632ce65982971acd32ce6598281195d359e1428d66ad6b006400580ccad3b32a4b4e8c9aad67003400f813aad63004c003813aa57f4afc67656ab89be149a94ec039253a46bc34855e38a3a424cab491fa897f147425f4c2b985608e465b5599aad212da774d6ab19fd34962da8ee8985f3494617823f2bc530be6178233186d352e67f8d57046636e2678cd4b19e1532eacc94cb19495abe0e58cfead5b006400580c6ad57355c1188c50ad5336e411f8c509a97365c1198d4aad3b088cb4e56a7854e32c2ab0d5612d475a8c14e96a5853e3292b51ccc9054e344ab50c56f21015a7e1058f3cad3b4afc14d969b995208cc65b5699814a497ab4bcf37067e16ac75a86690dd95a56241887aad270d049245691928e2d7ab47c0d510f53c0624191228ae715cc780568d9e064a2ab45c179061540a62fb9028a4af006492b476981d61da2762c5411d895a2635294db8a3e536ab43c7bf0e3e0602b42c53903b153860a394e0ad071aac79755238a3612daa76c51f29d942fe06c90bea01f563c807430388f61734181475587c61d5284ac4772129428e282952299ef141c67b87012c4605a406890a2ace359c48a94e5f88f2451409a87811e3e397ab3cc1672ce305140dc565b8e161c4474887852cb6063ab37d1071592184287cc6ab061d1d7e053871f0ebe43e438c566b86ae1d043a4965d9e923dd46bc564b866a42e67ec90b8ac73144c23d80a70b9a0c0c38c56358b26120430b484b899e212ab15d2711739589e115908f02fa13f2716c5a51c59587e091813aac2f26fc16789f2ac27389c77d55fba5d60692af9d5f319d733ac6b6828319f933ae14e828719d557ce6bf8ced052235926b4cd691aee0a1c6d453ad8a3a4eb2ae0c6370ef556f67348f9285bb0b7435f86908757144c1d55589a5aa420c7735587862a04d48238e619cc2466a7ffc3471ffd2f4e04a80f28ab311ec2418bd284070cd41998a948377156410181ba8c4b18f431252a9838a0bdc95455858a363ff2abec51b20cd55de26a81a380aa068aa9fc56b04aa388aa8ec5072b0a0602181c4eb09da0c0c2005333a66616baa74c717098a585aa66c0c3085522169838884a997344c1428d08a7934e249e454c583c60b0aa45c149058b2c5c16253f7a6264fdaa3cc39d1329505ea3786470d1145b6169941722d94b0696082c4a8df158c2b084b6a8bb4c1c446544986ce4b8c0aa84b8a883120c4b0543780c60eeaa16c5071b07360c1ab4ffb9ff61af2a11c65f209a505e2b0868ea7ef193c6fd53ef934a06ac4e5475d8d1a059ca26875ca7b7015c8f453d58c8e491a8b5d16b06b540fe289869309e63c7c7ab8185207e1aea9e4cead0ade55b29e3c0432ae94e960b08eeca3c715ac8f152c185aa264a788c2d91e21) (ReplayFast.packedGroup 6 0x491e9238550a80704d465d50e588ee18527fdc5cd1ff52fbe19994349557135c974467f965a19fc394c72903562aaa57ec5f701b258a2555cba715562bf45988bee95fb3f7c5b747298cfe2dbc33f8be70a0e2cb45d3802508ee14ac3c587150e5220e45554729834e401c58d89168cff1ca433f90e515fa06ac5374afd836a245c1de833306320c744a38afd16e2585450c50e58cfe1ca48728fdf035651c455750e5836a59ec48b4f21928e2862573c16b207a0d5c80685f10e86034478f95b9280519fe39490e50cfd297619880d12c5d19fe5b687290cfe2b9c48b8f21004a029c72080d1200e2972790c7291fbe51c45f54ae78cfe1ca457381a714b92b9e0d38aa88cff1ca433f816b0666502c57382cf1e41502e19982d5157a1d047488f491286132caaf8beb068a0b2c6b94729965a502c5d586590e5206d448b81ab14fe3f060b58e3186723f02394cb2d28162e94012847709be48643c587150e5229fc5a39007034e03447188916a84b0d1cb17540b965a5182a01c71914314f8e0bc86a50a320d1c7dc86a91c8e19a492090a4a62f096c11484029f3f51ac7cf9462a19f433c98b93c4a75f2cb45a353739e9220329a0d5ff1d913c86a429400965b3c8459681a913654b661f485c6965b3c8496c8b2d22fa27ba596cf2125b206dc5168b2d1432140c23b85dd146628bc26f96df0a4d4b6679089ef1e42575c5178fdf146628c419c8f21036e3eb45165251a3860354b2d4f2183523c8453795d524a13c865968f210366286448b92b788f2029cab3878b0e2a470a944c07f27c5494679081a9165a28640d98917014e11e4ab387810f163c7c38a91c3155a0c8cb1c4f219e4206dc0d48aa90bba2cb450c81b3122e4dcc4a3524981062cea907d20f04b9428e2e881829e433c840db8b6c9e433fac0d481b703662aa45f48f2117d541d6aa195669fef173435e8f8f9f1e1ed27e1c0072c353e8619c89469ec7197c93392b69e97029c7204d618b9a11ec6b04f458d221974329446981ae0e54234838a9e434c4448b4b2d836e2cb26efd60d1c7e4eba5e0c5790d1d2cb61f78025145a06a4554816b0366245c5e085dd17d63ea47b684e50e2e2d648508b2c978306cc48b81a9155205ac5f483231bbe4c445f58f3717822f9a6efc32706c22cb42e78b91014a36e43498c51246a323e1778ed897db18346c44bc18c9e26f46fd4b918a26457c7f49200965f164c41ec3952849204e26f8fc2901f3d8ca0a453385b21a340b39289058513de16c8f2084e3189c78c41bf810659c20b9c4f309ee109a0b8c07f25b1009650c853313de2e444ff8b2f172227bc0a4866305b200940b889b302f2401c3db95ef0cc6147c352920282e3148c06fc18d0371009641e89ef05b2198c5c889ff0292204c4078333178228c42828bdd14664f9c1a28f110be20b0c13c81dd0b0a0c5c525835700fa454c3a087431ed204ec37c8f5709da05c40b9802504ee09c485186bd01be06fa5eec333062e59aa5e0cb9113fe27bc7ef8a332dc60c4c4ee942b191e288a5c8c9ef03520cec4d98b91145e137c0d9891709060354a7a877f0f161e1437c8f6d0e2a1e6451991c30bba4f9c924809d146217c40ee92b30c2a09cc4ee85c904460c9c1304b91a80627ba597ca2f2dde2a3619a9482907b069c4d947d381c619522ebc34120b514ce50c85330bae141c5c8883d0fa63f7c5e08fdf174e2ea45d584df0bea3d2c29447d38fa6147c0a4850714ba21fc0bc90070686069c0688917151a0c542418acb1bbe588c922878b058e02743a594e506562af45974a8d8d4a147c6cc8ffd066a181483a8bdc94bb439455547d38a0e29fc5d3900709be069c0688529122e1e2c2418715213a1f4a41ecb9117da4d045f682d90cc6494416c8663260e05242838523155a3fdc18e93e7068a3c44161827904f6161452581b900fa2c7491692230276010c022883d0f0214942958a8d08b63d1241ec12b107a198c2838f1f1eae40ac85186bd14ba17247d0822904bd4d0616c866314fe4946af787b697db2fb47ef8ff70d4a147c331814902f2401c0d39203889613527fbc507155e0c547a3c3352b952fb67ef86a505b2198c0a4850714fe2eac0bc9007068617d40d380d10586245c0ee84830a5649143bf80a50df200a4139832b26812f065f68bef17822fc25f6c3351fee3d1c5f651998c4e41da872cfb3062a53625c8cb91168e29bc0d389170a0e2dbc18a82cb1bbd41de195968897830c54a6c941497232e445a38bc116e60cd418a966b16e13d1e18e966a978356cc5374b9197822e445a3891716e6318618a942c97232d1c5c88bc1ab7e29ba5c8c1a7155e0d2c57d45d78a66175c50c483b9e3e3d5ca6445d79076175a5a8c3332db5175e2eb8b470cfe2dba599c31d16e1175e2eb883b9fbe20ea525c1eb2516001c928483b8e5220e618a816b0a0e1e46199940a8e5305ac5d583390bea54ac3bf8fb1098a130c39481908baf175c41c961d0f2205ac2838f6906ae2d1a41ccf4716e51e4618a83231751175e2eb879102d6141c1988f6906562bf43808b468baf175c3c8d079168e05ac18a8f9916e5175e0c68523037206341a583710a3e4d242eb86a52c2a1e446308f2f0c06122417f8d0715fa0c7c6f9847d16a11e460f293090bab3b748c58d7088b311640d645339432))) (q (ReplayFast.packedGroup 6 0x14346f346d78dae500c25287552c022ae236bc3152806135c2868a9f280612943aa813515562fe40d389a109ae1434715877b1cba1e043138bdb1e3e39940c084ab013a02941b686d71679500e25287552e2e2fd2976c3bd134148561998de6a40704ac7ec5199acbe2c7280cc2e705da0afa7ecc07d16393cfeada82c29dcb02ac4c04e6180f24852592c3432e0d21368df9486908b3f6442645339cc2060222ac3dd08a9129642285330eaa2c94b8b90fd036a116c25283151dca561c3318949026a163428c86b1197605840aa815f1e7e0cc41ab87430e8e3c7c3cc97132806186279fc2bf04f2488c09d932f263d3b9618a8963126613dc1998f3e964b06ac29945c7a406401a299c7550a665c5c2e34b1b80ea01f408c8fd3044e54922e3c50d0b8e135c58d81352e152c6eb8e971e8b8f539455a4533ae2e21143aa9019163604d416c86630f6e09e413d900701a205141a182c3034e37249838e2b0f0a1e643c587150e961e047328f1f09ae1a9428684a50ef612ac313836d0a661a34911815f201e04ec2c6857f00863ac4a848ee507d246642418e3325da33dc30b85c90be2171c1768229164a181a8ccc97d10c64bbca768986963738ac3c587150eaa14340d38963026a0c546c1877b2e36466458d571f862a379a80cc13516f20c540bc86a5028a198c80381a701a2267480c8bd70a3e480aa76c5c929d95c761998a7696370d34198962f12c62c6c5b0571b869a0cc4b178b0512c60344241909cae33198c0a48532ac7356d416050898a3e422203bc0771675570e2c18e74ab0f0c5487e81ab0d62561c1958d90ab0f04d422d885b2e261c74388909d01a229dc0b5943316d6121c7298b612b0e2d5aa42d6dd14a53df628f8f7c8dbb0cdc36e542382d645c6ae1960c908b21148b894230eaa5c5ca428315035658e455d5485ae2e268a974c487215d2116aa18844a4cb130c3e39106908b0c748b8875524ca06ac42292e9077a5212974c1ab0cc60c748df92e90e8613641ab8d070405521618e948514a556d626a8f032b6921168b881ab063a508c3aa89330c722112932c31d22e2508c3aa8963035629dc0b5905d237e499426287250e862d5c588953516d6557456a5717862a04d4a3d5715a0561b6ab89d6ff17a2216ab81cf49220d46fe09a9702a2e3508c252834d237e198c16c894922e213da9b9d3730f6945c62b091710f6e06e28dfc755062a46fab88cf390cae16343474ed38d163b4c347570f8386070410b570d862a51ee19a884928f60d5ab84d0570959508e0da9422aa871a5418e8848a8471d5418a954325ca0ccca118f990c722fdaaa1d1bf026a5c24aa1970babfe1deaaa1d543034e2acab84d7091556069c55d5709834e2ad28dfc50d2e1246fc5bb9543826a18e41d59542ae132de45558b7e9f3305ac7cc57078cc6052416c95ef057d550e3e3880ca37f135c54f50dd866a29da749c5f5066a1a54b364a9f866a379a424c5f5066a59b23aac3152a861d52422c33328451d5654f875503563f7c53947559d260d340dc8315026a5c1c26b8a9f1d2646fc28692e51c561dec42288490f021e2c3c286271e3e39943a5879906ae0d6c0c084ab06620b1c04e836d14e6052433593e7072e0b0c2f885850eaa437454e47558a3e38d4216875507ca180ab83ca9f2e0b3f7c5ba4e93862a04d48df8a9f2e0a5c1c715877b0f021e2c3138f1f0e96411c0c08169028a0c5474980a520be5bf483b8b00ae0f2a7c8df905f16e9406605390191c655c160d391bf153e417c4af50dd88ee4372b81c639075546fe7ef91beae0318e45f951bf953e46fc5608b7497c73914920897b0716262a231ce9108c52f16243849117c61f4c5e24e6389b2398a93cc5e124f15bfe18c831d10b55bf65ba8f4b16b90e2e071839508ce0e2a3e9c4670fa5419e28b848720cd5bee59496caadf30cac84756f79c7609fab74d6e91f095bd62bc92091d69423684685d91f895bce1a38e46addf446cb74c34709a64012b73c34702f20c3ab48c2c914855a0e204841909f958c612e96c904c1572e12e939f04c153a616c93071b921a9a54fca9f2b95508e0b594e8a8071724ad14f15a4ce5bba54fca9f02d65ba47ef865f0d561b9c2f884a51e2a4134a11868f0b1a5a0ca0190fd08b6185cb738792a807197c35586e720b60cc432985470c064904a1396909e2b05ac1638f14953f5ba432f86ab0dce17c482d833103565bcca01868f0b1a2a7c87e845b2c612a7e82d83310cbe1aac373831506ae1d0c3a387990be2197c252904d0d1e189c329858d2d06151c30b860308f6490454f813507555bcea019422a9d3411ca74878cadd35ba4a72c16b062a5392b18c6170f3e1d2cb1856ef8a32190c36654618a825182a01c16128055ba60d58fdf2dbf06d44914a939526391454f56dba4822d7a5aac94716d22d7c2348e4516a95aee7c480dcab97572c1a695b303715a261988d82ace320ac4148b0701b229b2b1cc16b2b86410ab11cb0701e9586e1de8a70abff189c27b55cbab96135c28685290f161d2c32f9117066258c2070c0e11615572e0d383152a8656e67ef8a70a9b301f458e812b29b1550e0b594e597de411aa6ccbef030953267f486b8a90b04d431c96dd07561d0a1a4c34920b549ce06c9272a8c3151c30154358b2e185aa05c52125d5) (q (ReplayFast.packedGroup 6 0x413434482e102ae39ec7b7483996da20e453748878f323ce2058c10501620d340dc48339066245a427cf1f1eae1aec86c8627158920ce86d802488c73ab425e43f782d60d545b284630e8102c6082898907ee02c2383d0d91e3e1e047d88333098a3c2a1fbc8390e0e0c544198a491292163416c93070292198c4278ed307ee318c3d3812b110d29264a481492341213e27b862700fa2c7458a812b109e221ea3d8aba909f0eac3c087c7203a203454a4833862a141c419969106b61d043a48f491eea14ac80e847714ea20345348a6b109e566a419c07d062a29d428387a714d620cc295901d08b641f453448338efe3d244068a7687ef566c8328aa114922a5cb6e85f307ed1e9e28395248e0f3f7c53a86ab0cbe0c543d387071066221c03f848d20ca3d641cd83d502861a1c25a8ead2d85221e283905b0662379c26e8a6890672ba4535851b09120f8c7c18ffd23b204dc09c817d25fd1c1e18a87070c4e2dc482d833106ae1d0c7ab83ab29da04ac7838a6a906304e41c2470795d229ac7c087068f4f0c54283807d05c2221c313863f0c8e1e9c5b8905b06620d5c6f387430e9213747ab83ab1eea20cc41894ed025614ac5838a89025e528a3d3c2e100fa0c5428385a723b62f7c73683d908b614ac3c08f1f0e723d5c3d38a6a97bf01f410f4305860a47041854b71862a1c1eb0e85070e0d221e170904c9107146c24483e32a463ff48ec83671d911c1e1ab8de70e9213747ba953115151af628d954924f255a21fbc7470e921e647ba8617203a11ac545959b152d02c608280b107ee0c5435e8f9917ed1af6058810507ee1af427b862705b2052433183150ef205ac199941b17c20d5c832874320a22c945b88ed28d7b2ddc3e18b7887ef0c545598e93156902c608289892b723f7c0b5865f062a03ec5bb85130666220c443941b17de57245b28185030e04f40a0813f06ae0fdc832812b02621d0c06d8b530e723d5c0ef87070d7a189ca76943d01611af62898f8316b611cc35e47958bee503a308c61121761e542748f9095d3141c23b852b0f023c7c39c8f570d79292e86c8f0b1e3e1314b754989894a041452580250a0e262418a814905b22f7c55684770a561e043c58f1f0e964364a9a812b2c0a2ba25efc98905b20094283866308ee14ac3c08f57222a53b25b8c12b07f5292e25281051312198c55482d914962fa45f5868b0c4e1de2525c2d902922fa4289816b0cc60c541a28f11058609e413d95d329b2292a592c31d075526265378b6d2c6e2dc2082c1ab02092216ac78e3a8b133c7c7ab8f270e3106fe9258f38820b04140d384a5037e16243f4d0110fc704acb8645c782f2171a2c4c917239a16223adc75b2acd16260a28b6d062a198c1a1900705b2034416181dd066a17d4b00967e837f04140d384a5069a2c942c4954318c251740a281790fd2258433181be8fab4c1c3ea47e1866a59aa3adcf650f1516265928179028a16244428d112a862ddc3318343200e0b6415f84d50586015c13c827b1e063ac4b89965f17aa191cb2a8e7117be112c07584b329f916260a2817913361f8c3f0895d0d2a198c1a1900705b2135416182bf00ae162413c8eb1066a597c31386470eb639c43da844b1e9212cc93a8b1d1cc22622592c917164a473601296812acd2c965f4831d16493d963a5967e9c53559c72e90db1c521e0409584ed06da3d5ca2286ba9c53029cab390db0f0213ac39c8e288daf3d94ab34105834e129436b867b0209171e33185c696c3029c0528bd720ee2ce2082c315020910de02c844f17a5041625281a70dae56ccb8b843716c211e405381450a0e559c72e87810f1604ac78f87391eae1c5438c84eb09da0ff41b684bd0c4e1aec5bf834302092d8621b95b32399263e8d09712930f3c0cb894437828a141cad98179086e261c068898f0cc60d0c41b947d05b213dc4a490510c7e5c4c24193771b55263e4498b7f11222d843d9851b14ba120c86994d116d5261e1a696892c5d10de0bc89a3130e258c3f587ed0f66146c52e8663200e263c26a80d108d610dab8bc6d72b6605e41a688fb11ee2de43318151037f0d0c80384d500b20b643db82c304f23c0cada965f0c8e39c422584b3037e059c7308b16ae271ecc28d95bb9ce256ea812c0d92049534626a84378726141c295877f086e1e02869c6611f2639c486944378ec64c8421b51cd8a2254944d1514b88be452c8e6532189d60f7481f84fc94bb3ff43578e711f264c823c7c51b0f1d1b5e18a891729a256fc36b80a70a222fac48b834d1b06297472054d1922e5c4cad986d717d62dcc28880a708f23974ab38151068604ac3c0878b1e3e1c54082c2d929a20412592c917164a2dc45b6851306060092b89c31d2b662fc2181c0a70606317a81dc4f502d240eab2fc66305ae1a2a80fc66309aa0b5c58a9051074d233e2fc88cf203d58063a086f904ed2176a298ea88cf7191428e81790d4a217436886cd065619ea8a5d14b0a55561e09b8128aa4b11dc29587811e3e1ce47ab87a7a636189c35ec5cd0f4e1af2a76c31d26351e8684987a08f4f4f5c815836d0f4d500e1bf84bca1cb1734872485d82f22172976c4d500ba085a54fc1e12b691d5675385e68daf00945f544a5ae2e0c543aa84a5153e2ae497681b50dad2a7e0d586d7862a500c36b833509ae) (ReplayFast.packedGroup 6 0x5fc0b5833301aa3dea0bfcab9149e22fc59483bf02fd0ede18a803705f21f8c0d592b506da22440da8f0712020cd41ab87410e8a1d1c7a4874d0f3200dc1de8a910bea557c24086170986131c2d894bf076d224601b82f9035622440da8901adc624ba448c33506ae1d0c78f80372dc62124aad8a9c8fc720cc17c80370fc622440da890113132684497869f0cd605ac5f149018fc6224441982f91c8a23a69208fdf006e2ae45e38be502d6410c88787d291231f8c17c80371122234e0da8fdf134122463f18833006e224419883331fca2ae2448c8330fc600dc7ef8ab9128e2f6a419c1ab05f11f5613d86a68f8b11b42fc88d28f4f111426a45598bf2452a1e1d1e7241a097a17dcf6b0e910be61e182f90ab20bec18a85071e8d0bee283803705f62ae22acc03717ea2cc455842f987860be42ac87a706862bea3d3c145094a00dc33f89031202069c4d084832cfa1dfc3c0878b0ec63c7c3a5871519ee05e48038b3d01a238cc5ed851b2c2a2fe418e93212c0e49cc09c8137242e2f922acc2f9028a00dc1e184a50cfe23ac4748bf502f2069c80383430bea0cd44cc8dff0c0a4c34afc844f1bfa13542ac866d0a3654e217cc3c305f21e9c0d38315006e50b44af47a7806e2df222cc36906d61162353c14925820afa1e1c3150d4e3f7c1e182f88d4f0d1c35581792bd2051480281a7094a00dc33f86a70a3a320c27e844b117e135433287a725f6073444293ad27bd1e9e35596e72df23ffa353c037034e1a9c1a38145200a0344252867f1fbe446c33287c523e60c5401b96fd006e267c3d389828f8b446c33286ab1fbe04ac0e696e71ffe55e41238cff205e1c1e1418d6e8d4f00dcb8243c38a0e0f0c0b58790878700dc53942fb82d62d4217cc03716e904169de931a816303d44c68c8a806f02c408286a70faa0f0c3838b310c8a53a418a83c3006e0ef40da89a2806f0f0c18a86470c4e198c0a484d505b2145401b96392b6a0b0c17d82f905ee0b940da844b2cb100de28a833306ae1d0c1d5812b163a4f8401b87c48e0f1f5433186a70162052426a82d90a2a3b9c96a868d027251bc1e091a1071a20cc2d643c38cc614540a482d909aa1c1c27b86450c8e0c54a748abb28f604ac95a8167006e0f0c3e2c8932b3d1c1e331814909aa0b6428a87070c4e18fc448812b256a059c0da80370f8a0f0cacf80852482407a449c66305b205240b387c51b924c1ca718ec9004629741f38b1709fa0b0417d82c291230c74592874328f60c743f48357066252140a4866305b20b0c2898dc9260e06d4499830315423a8c0f18887ae2620c476447e99efe416a383c31d0cc6052426a8dc905b24c1c28a8ee725aa1c1c346812b0b1a51bc73d958928f61fa2419cdc905b24c1c0a48663072e5c4c7648ea303c20be416047e9836a24cc54a84810fd20e8c44348299ce2599c2a847e992662a5441e8aa68fab02c435381050fd220a441987d51122406c18a833702d61b741ab812b0e86404478f8b690e325b6a448c89316fe224484347d5836a25843ea87d7210d20ce0b585150cbe055c82d86ab28921c1c3739417036a5174198863f160e2d544b04829905206d4a138832910f1ecc28a813902aa3b2452e48399d925c4a419c7c312c520a618e816b0a2a197c82d86ab28921c1c3739417036a0cc41de863f0faa2c1ca0c89588fd320a441587e9210e29d23f4c3150fd23a4c53b47e98a2a197c0ab905b0d565124a0b9097036a0c5419886e708b617c4383863f14ea20a44918b071fb659c45368357190e1d043a182e90ec64c8421c47959a0e1272383d5f120991a9e0588105094a1a9c3ca87e9036a245c19987072dfe585479047078e0e1fa687e89490b1a116c18a8fdf155e0cd41ab88870e8d1e5605886a7020a129453781b5122e1e5418a953302d650245b98ae716c51e560da89172c3a1a7c1de83112dfe474479046a7894a04143ca87e9106605ac6e482d9260e1a9c5958bf0906712940588795020a1fa418e87068fd32ab418e94e91d262aba3cac0b1020a12945998a6f0e0f0ef4b6c47018cbe499c96840b18162041425287e91066404409587010f2a0c543834795a0223f7c095831528f60c54322866305b21a342c69307202249ac022836702561474800885914ca29241648a53224a169c2ce86bf1c6a2a541f2847d203a54743c2809d014a1e6421589330f2a12245534701906620e418a8fdf202204ac36e88590d4a0c54322866305b21a342c6930702d64044935804506da04ac59c83330e023d843a18745098a132478f874d28c606045eb8b612a8e26745e18883076a119c5f048598a3a191433182d90d1a51bc983926b06ce4044800832b20ee181c841859b1c5d20e6808812b062a3f7ca3d8ab4906720e44c4802502d6141c23b852b0f023c7ca31878b0e960b649838149069a0c54b6e883321b204ac1fd816729c6079442c832b1635262641c80250a0e11dc18a852b0f161d2c7ef967f155d20e67ef8beb16622aa23f4c1050162129441c89890fd240440958a89066e0c545254a898a0e055c808812b062a436478f87430f025b74b3e852b203a2b544b1846b16ae431c5b547e98fd2055c53b4a49862a404409593290e861d2478f8f75030240740558a952a8e2a824c4c1570fd22de20abd26b2022191432f83712ac6)))) (q (q (ReplayFast.packedGroup 6 0x497a21cc31502fe0b2c17c817902fe0d341ad87410e861d1c3b18e650e222de44ae86ab284a03447198b5b0872408c5b644398a3613f47fe83dd16ca17dc2378438955b1a548af4aa792521e2c3a58abd02fd2a86286851114312a5e1679044952b119c353c5930d4d2a4e19595a323fa38ba548c881244129ae0658c5c94a7136c3179708927f557c789967e924f136c2c990e7077120ce9f08b168fdb173ca6483e68fd711bc59747af8f5e19e23f1d52f06ad0be60bf82cb062a0be401b867f06b64ce4811475faabe0cd47ae46a78be6185c3c987631e922cda17cca6d0ebe1a9c0a482f920023f7c0bf81ab0d62145418a82cb0fc605ac0da87eb0fda20ccb1d8f9f10b60cac493897d27da38bca178606924f0be4358817f03561a9c3af82cb0fc605ac7ef88332c763e7c42d832b0a2a06d418a84730c56376c3a282d52dba24fa419c75f0d4e3f7c0bf81ab05961f8c0da816b1c8a25f42c994948fc73f7c0da89328ebf0c541de86a71fbe14540bf82cb0fc620ca353c2f902fe14543af81b5124e0b2c0b581ab0d4a0c5429886a7283639644ac8627090e4f3c52b4927acf61d7e3af81ab2dbd1d7e18a8515124e05fc0d582cb0ebe29aa419c83302fd249e0bf82f903560b2c01b81b514a6249c9538932924f14547228b3f124e2a262c98db294a705fc1658a528fc706ac18a87e31c8a2a52529c2f90d4a14540da96152456578c358885b14a614c40528c41187e0584af892b50d8e10149298c2e84eb557c2fa827494df461c1854a6da8e205fa534c3e3264644323f1c4810fc5294e18891d12dfd293e020914892d7143c4b54a4989f23a124ffc2cb12a5267e331916c931b5224584498b8d565b9a0ddc02b0375189632e862493072cb44ff49299f6605fa01bc671006d236e8fe95ae88075c3c20148d38c8a573a422d70f2a11049e34381268ef315bcb1f46dd8ace591a0e4c0610391112624695fc87cf144c69943858c3e3bb21c1ce2726490c7678f9200858b145495a8ee7058a0e0c85a817d07ce52f2162c5151dce3bb41c286670c3e053416242f983560be40bf831d036a11243bc90970a2a1b7424893cf108a406c4c18bcc908b05fc16588448dbb06ac17c831d036a11243bc909708b60c540b5817f11a60cdc36e83571ec204ac3a284c51dce1cfc31382cb2059234e0bf8bc905961f8a3bcd09708b605fc28a831505961d7c3f18a928893268c5988930863b0c74289817f05f2425c22d81ab036a112418188db0ef258ec9208e4505961de418e85150fc6234c5df48db8a260c740da81ab05f2112418189291c8a236a494c31d0a2605fc338834d261e1a54165863122d5236e0d582f902fe0c74289909708b60b2c31887e322d61a5454a47e382fe14549e9444982fe14549ff851302fe24cc165863120aa3d4427087b5124e3d249e7911f12510be617c8449036a2584b3d81ab14e911260bf8671069a11221dcc59309c20ee217cc17f05f20d3433884490d5606ac96385150c622af43a18b2502563b9c77693a1216a4d84332861f0fc601249bd8ec9025213f401183eb11b51f8e0bf82cb0c620c740bf835b0e8a1cfc33b8593077a29a217cc34d02fe19c4224831d035606d417c86a70fc6255a17cd24102fe19c417c812b1dce47cc85a93610cca236a353c3331245112635592c70a2a4f9c1a2866b117e05242c1947d0d4e09ec776813902c20b0c02e8ec909fa39a42244989a8de4e424c1c31505961d7a422c17f0a2a20ce338834d062a1d7c98746a9a126456a252c1790d56401c97593e685f305fc31882cb063a2c94a43417f85f2129401b817f16dd0be601b884505f21aa40bf8b5d16fa14440538315066a2124276943885f30c5417c88330d521a94422851502fe00dc5be8989066a59fc0bc87411ffa4bcc5b346a990661a9442282f90a2a260c3548315108a26260bf8037077a29ca4c1c2f90d4a1ac407d85152c2a216c9158891814a3142419c83311210ede06c83b692034ad428a93251eb6484c72448d381ae0c74289816b06b61d043a1921d16163c7c990916b0c4e40ea448c84502fe00dc539942716f5211617c81b502fe00dc4af47e7a8de16a23f2cf071dda187ca45475f814e11ec288835b0e861d2478f875e8ef30c74289816b066e1de434a86271dce04ac784475f8ebe44cc0c045b1826e538a0bfc037094a19fc17c81ab02fd0ede2fc83352cfe2114b368741098e13a49d4417f82fe00dc1db8ab702d616c417c8891133e410c3938fbb178a425a1dbc31d0a2616c417c8515006e0edc0b58333077a240433588910fca1f9cae2943906ae506c09e809d0e86262c26a903f07c6121c1d188d32bcd240617c8037036a1f0c4d043b7863a00dc74983b691d3579c1d18ec891a750fc76445b18b6205fc01b88d3063a3f7c5fc48d390660be40bf803711a62adc5ec8333128e06d44cf48d385f200dc4698a9d077a06d44c148d38a26224418182f9006e24bc19987e2912306d417c47e38a263fec1ab84ed0e863c7c7ab8185277e4c6a2d8c315106605fc01b8e932dc62ada0bfc037094a05fc33f43b79fbe2ae20bfc2f9006e06ac1db817f036a262417c817f0fc63c1c1db81ab11d105fe1db803705f2234c01b82f9069a1f8c0d583b7062a14649d68ee7256a0524298937f163a059c75682c71326) (q (ReplayFast.packedGroup 6 0xba417782be8f87144c121863106620be42aa87bf02562b0a34ec027176e1a740da87c312e51a760138bb70a262ed40da897306062e649208e450d3a2e8a3e1c513004e22ec45c816b06062e6428b87c317560ef441887b30662035443887251e3e06140958f0711251f0e0b5802720ba46fc89a84c50f8529060c88927133f009c494498f804e2d0c4c4d657168924a60da8952924f009c9888b4c91f318e48238fe905f113fe27f85f3162244042658fbb0f92441a3e1c725171a063c58880d11c9e2e8a3dbc33904851d7e1f195f48ccf39c45374077800e073c03b43f3804e2d32167c027168505fe333827b0f6d03ce0bf87c3059e03cc37882df065a06a441f884114e205243319541129213dc4cf84d520a22aa431e8ff5026a38bc8e88ccd1bee2a6c7358def06de0fcc54783c51be503ce167817f0f86009c0148a81028a2d2416c81a70cc6009c45588a90d4a05e4195900706861edc18582c304f6089c114805701e64c8cada8f25248d0b3e0bf87c3059e06a452f8ab515621d7c554813520461db43bb8f490e4217d4adb475f94e22ad428e85f520020cec0a4832d108206cc496875f15464c8c54942cf82fe1f0c0138029059e2a0247acfed17490b3e0138bad059e2e940d3896d24be029cb0a8b92859f05e43528145004e22ac28e82cf200e069c1a19001089613543368a928f871ac4013885b0a321f0c0db81ab105e20b48438a7f11e304d4352832b2b461b4466685df0bb205840aa8f9320a23c92476c3a90b2626246fa48df8706316246ec3a90b26376c6fa815b13111f0e358885b035606dc0138a87150619642fa87c314fe04d4811876d0eee3d2439097148f870cac01381b7150e17d4352882d105e14640da89250ebe29f43e18a79157e122c0248a67029240049918e450aa229ec1f4847b014e4bc40468c588f872a0c1d485931bea51bc53385a902924c8a3afc43101b203d43028c848dfb17e47de469d8fd62e320bfc02702fe00a434e86f18352297a34ec17f0d37009c2ccc1b7005115d678380848aab052477684bb0cce187c15f444d8c7218dc5fc43518c720be62898f0c82ff05fc1a8844d03522acc55a82f9156217d42aa8aa9026a18e488c83ab24c9155619d82d1064e0524495827b0cc60b0c8fe8513035221040d9892d06062a6c41884d51e06017441c444d8292009c5d78a811762069c1a1817912da0be45d6866305b20b0c15f827b2e0e009c5d78513115622a4781971306062e4a1a8c1b70356009c5428a8706a22a0c22681b5124911362fa86950a2606ac013882d105e0c0c53d83f714fe44648df84c30f8e1b6a1fbc2d90cc61a542898149077a0cc436f87c71e3e3d5c7868627072e40ec4c7868c877b198c0a484d505b20afc161827b1e0601744434351804e06ac54282f98a2618c478687b51e9259820bfc2f902fe0c560d48a7085f305fc167c0271691090e31885131f9906460138b4e82ff06dc0d5802714cd05360538ad8826719b4a6240db829a4192017c1492d7a03dc01740a1a3f2532a01bc627072d009e18a802712521e2c3a5960902fd00be9918550804f00dc013817f05960c54050833702d605fc32c82f91ebe0d5499394991cb2139434e869b0e821d0c262813f028204ac313963326323c7c8dd8575030e155401780871f3a539446e88df0ded028619b87c302d605fc17c88ed11e20c54a728f17148239645f484c50256189c0508f8317a901be3139020806f2a9c037802705f200dc19a817f069a0c5416581b902fe19647ec812b293101be17c8037149a009c0bf82cf0cb20c543af4027862a090c7ef83bd04860fdc0c881f105f2267447c88f502d605fc199941b1ec20d5c8068be10992132c09f81410e861d1406d8f1f0e7e1d340378beb0a1a50e40c2812b02664f843788bc30dfa009c493406f91f623dc7ec82cb026e04e47d5806f25722f0a0c8c2f915de05fc16782f9133a05ac1998f7b06a2038c3a08be11d22064426290170b1a1664b708bc287ef090c01b82f90899090e1de8aa7155e090c03e82f9066605fc165816b28020fdc26290170b1a164c8358b52955f0be4199817f059605ac7ee428f9ade0a3c67f4aa785f200dc5384a6da1de11bc58c43bd862a00dc1de82f9006e586a1dec2f9077a11367ef8ab48873196449f403794da00da18cc1ad01d245ca121c2f912b900de55381a7006d053e6ba84a71afd00de557843904863f7c17c8319069a08b4a128ac5029e05fc1658d8102ca058401b414f845a3ffc60e8dd925f6423cb5692e7157a310201bc34702f21aac0a7834d006e0be41168ac5284a57a4b79911b2af219944c5827f00422214b568b07089a4eb48f192e709fa19fc6178abd0d92424c9644ac5865e347255ec0a51dc92ade065851b2455090e55784391fbe0d1c0bc834d05f21aac18c817f006e4fac171814f1ae634b4a35874312ba2b4439a8267014a072c1214aaf8872069c17c8319045a26740528d9118a2032c17c834d065e2abc352851f24562faa4eac9d504c921360b094f688732a9c21c4589a8de16aa21cc4390b123f7c17c8b3906560c546c845898686069c0bc8fdf05f20c540bf8037133a2fdc1658631109a144c1ad8beb0e863d5c2c483ab0d7658ec09586930fcb146c7c18ffd23e6199c3f24439834e10e2557c17f062a) (ReplayFast.packedGroup 6 0x294286813503021c6c38e87710e221e640858901133b032c62849018922121c53c8a7d09b217cc25583b12a9512be469822d004e0cbc0d58a8514fe144c34a91190c720d4409a84c309b21ed43df8a791e921dd436d84af0be20db42f98a7d27a2557472694c300f6593c0a985eb240d23ee065876f0bd6316c2e785d1172d23de065876f18b9234e01388d311d206ac41648d3845a009c19781ab150a1a54013822d036a24940528a6b004e2a1428a822d0f66173c5c881690fdb1d546fb4737805e1cdc0c8476f804e1dba39bc737004e06ac0da8a83124a5a6453f476f814a02ac4b3442fa40e46d4a29842e8e6f08b401381ab036a2a0c49280a50e6e1dbc535802714f608b4af18925014a145435280f7156e174463686c70bd257c4af982ef1d4d1dbe0138e45248229e454a8a7c8e6f009c5418515065e2a142898695048618c435d83310f7e1c7c0c08187025605a41628eed1dce18741844191805e064439b89010fda009c5d882df11f623dc017822d03660ca44ce80a518ba032cb5688d3165a488c3b748d38f66234a3f6cbf7004e2ec401781b3133a0f9c39087c114822f5c3f69521165929060b58c5e8fdb2fdc0178027176206cc4ce83e70e3a1c4405287ed0c4e3e045e18481238524060178027176206cc4ce8bf5120208b40b58fed165a1474052832918ba1a94915490197ea2fdc3188027176200bc0d987ed13391cde0db873690d305ac06b909d0e161c3490e8f1f09c62d6239bc16b004e22e443489010e6e23a487e81b51756116c4b9850d030e267e38e871123851cde480802702d608b45db832f0a261cdc5d5813503121c843e095208e6f009c39b8bb69203009c05281b512e51cde0b5822d004e06d44b980a507ce1c7439087370f82173ca1e8b91048a189c14e86931dce2adc0b08c5490d3009c5da8869004e05ac5da81b512e63fb45d58891845a1a9455b889090d3009c0da8973176e18c43f64191804e064455a81a9176106460db802703562a1a079c0d512c500be0798191005e267c4808b391482052433182df06760afc13d82c310d205ac0d9894b2c1a3db439587170f9a411c38c8b2d163e555452981832a0a2c9a529c1490cc620dc4189323153e20e2520c02f133e06440798b79036605ac52995551481294e4ae931116ed290659690470e2e3db44ae499f805e06440798901167206cc57f82d106762cd40b5894b1fda2cb44cf832907ed267e59a81830c620be43e187bf0a361c7c38c8b1e91eb23d46ed498fa326402a480c901005d155619c816b0486266cb068f6d0e561c5c3e6871921c62f54815851b02561552480c3271b2123d61af8dea870b0cec168832706c50b161c284ba805f06440798027005200bc16280271762009c5d2816b11db411c46fca990e2d0b16162802710b22d22017c191004e03cc0b58bad11ea03cc0c8802700522d240138149058a147445588a90d4a0cac80096150da61764717802f27da58ac24c8df28f6f23e45d242c5804e2ebc1628bad17622d2434a84f70c4e0be436acf530f690b1601387b71761064607982c5036e1ac442d8519004e1b540c886630292554c16c84f71b9218f4ad190511c5d0646358885b0daa0644358885b02d6237c476867f11e3009c0da8fed12dd23b601381b50fbe1f6c4b790010656052428c88ed12ca4fb47e448df82d6237c8b8867e91bf1ac442d832b02921464013961511be23b47d08b9491bf585428c88df11e24f3c0138fa1170123c60138fa1171d237e80081490a32009c21896571a0206b45c0833127da2a4a36ac6d50a32237a474ced5210d237e01386a506561b44322887510f223c45a346d5933e1b5433f816b004e3fb45a546d5836a146401386a50656585446e86d516862d044c780a708f6122c46f48dd804e2d2a36ac51911da23740a181551f3a191e76d8cb2832305ac01388b91176064432390fd036a421c27b845b12e62eac31390470f1a1c5c26284c109b23a443b1906f171a122c5d146478c8e064234ec15f2b3d191e0138bb502d606d44b98fed1756400419586a5029222ec45c85190c8e23b41668b8d15ca391404193ed27c24c3c71796570daa2e8c73593d08c8f009c5da81b512e6146446e8b8d1c8a4c3c23d9657014e376c5d181610916240462c43f7867237aa162c0f3036e009c520869d058a0fdc32381b512e1191e01383bd28462ea21dec16b004e06d44b88a531062198c0a484d5260e37241de83311a023ea45d0869311d10fde1fb816b036a4c4427fc8f9122d0fde1f881b50d2a144c01383f71fee259a1fbc6630292135428a851305b24c1c6e4816b07ee13fc8329323074629bc31386470c7e0be473885510f7e0fa438f84fd030a3b2409593e894df1454ac4946f0d1913fe289802706062e3a1fbc16b09fd0fc66e493070bea0fda162ca410d3a0b1401381b512e20fc4529cfa1172d0fc65d992411c8a2e843f58b8a858b1a54289816b004e0b14989867f05f204d488c87b50f7e133452984d90e3e1dd45c48189095e39141f842c582d6009c0da82c50faa25ba162c16b004e0b143ea8c5f17290b160b580272482391416284ff173d0b169638515004e090c3e18a4d0662058444a82c494bf3db438b43f187e22e523eac51504861f0c19881611dda3b9c30d87d4949b1f0c27096109127))) (q (ReplayFast.packedGroup 6 0x16ec58c4b1b8882026a58cc6a52c4d2c562b394ac9623177c8464b0b8c364cfa0c5cfdf03152c26b58907e95f74c343028e4f1d6d2bbe0038cc095d308b41154ae786f23a3a56ac08f0492459a568c69f23a12b161d484a291f715e447d498580724d321e4c68107922612063c22d018d2b0e0948fd293c713d44f14ab583aa074c29b918c956313cc75f4aaf89e644ba554c4f5206d06960a281a48dcb39a42c086e50bfd107e206841e954f159475b4aa189022eea54fd0852c312a6e29a865094df1a84681828519411a86141829b197d16f635091610b7929ae2e09138815f021c07e80ae94bf056426a4a538c7e1a2a526c51b28dd0ae62a085812c05052e10b8b3b05723ae205bc14b034902ce01f80470859000e0598003016d260607889811d7929068a783cb212d26163dc80849303015407841ed8afe07b24bac3a9071906ee07d80ee82bb057426a40ad9d923b02015c02b015a06ea496c4831225015e02b8bd29257492c90c42b38566135208dc03502364a5a2a9c48308ee24aa057c55307f202ba495c47d12e9249e2b4913683db1a140f64901a88e29e247dc4471cf123e65c98ba506de2e1a47bd3b7169123c6a538a0691df03644fe48edab2637d246fc5192691234e2fa883a910749c45de8473179521a6239898090c3218406a80e312d1218649280d914f9210606a80e3122920fe4db8593135920ee2fb8a2a8fdb243c06b89fc8fab1bf45d747c38a1e544a3bbc5f5123d15562aa90a317a91d5651b85cd14351bf62e68b928aab173c2e68b1e8a670294055898489ff14e42a385e6895f009c2888513172d10beb4d8c9a87e34a4c53d41898a1a3f843bb87710e421eec0c484ed27690f9e0138925014e29ea1a8c2ed24690c56a29875485f3009c56742c58f42074a121d18f19990646798962c821708b421740b18a72590204bc22d246900be04b81b3005e025c1948d90805f025c0858191005e090c0b580b1157a47940c387210f820b144cd89810d2a46da162d1e502d61f52058c02f0322042c04b82430162266c34a83f081630be401781910216025c12180b1058a575c5bb42c5832205ac04b88f9165902c6017809705f2064408582c504862ddc0a4833b125609ec16f8663058623bc0d48a53067202c2162c02f012e064408582c504850be601781910216025c121816b05f226644cd895d1fda0b44596851b0f850be601781910216025c121816b014a0be459688f924be2fca17cc02f0322042c04b824305f22fcc5bb82d106761552181d0932b310be60178191058b297c1f34243835224b455980a50a260d44596824306062a6a121c1a9125a2acc11680a504861ecc16f8841107e0c540a486630676252427b82c30afe189c31f855105f21efc38f818102563bf40b3424383522acc2898ab1048618c492f833105f22cb43df88310a361c7c0c3818102d204ac1628eed21c21ab4184836129950d4609a968706a1025e0858191005e009c2578097034e2a040138b9302d6237ca184097821606e401784af0216009c0c88097174a009c09a8b930156497c2998bad170e0514013896d2caa2e745a4839b2bb1025e013810b032212bc27f8b49004e2e4c352817925e2401c04b85b1200214740a2802712da22ac454844b09aa59543368b9d07d203b42a8802302724eb227fc02f045a12bc065810b004e2e4c0559168895f042c01384af150205ac0c884ff11da2e9227fc10b004e1bf425781b9150213fc45488312b3640443228b8702c22d24331868d0b1a22a432286a5110652da37ec4af021606e40138a8102d613fc0c88bad1fda2e9401388a910622eb432c816b0a3e22ac35286fd0f6f12241f1945f1ff91bf65ce86db86724abc46b46a98672038c37e44af89fe042c01784af004e2e940d3896d014a497c5d68027034e051428f86a50b8e2d22257c02f0216009c0d3896d014a08b425784ff8216009c0c88baf09fe2a040b587b70216009c45486a92b362e1c28d84ff150205ac5d78513005e08b419781911692052436d82d90cc620ec39287c7067242da36dc027175e29345d646a9821606e427fc1910216009c5d7869509fe2e9488c8351098613643da8b871e921b6c2f894c30bf22e7227fc1a7021600bc0c8802712da029428d8831028a08b41978baf18ba2adc063886109f6023c0d28d5d0662090c5d687b303b6346411987ec821706dc08543bd8ba231b2085c191005e08b408583bd09fe1aa40b58869154206d43b788df030d21a687e845b045a06d424884870d5205ac0138869122e259495d862709ee254a434c16b004e21a45cd8b4517064af427b46a98d5223a4448d0110c8a071c39bc1612be513fe27f81b5045a1dbc4ce44ff89fe1cda3eaca5f030d1cde33f816b22e223c227fc1b5077a009c448924112de25a47228a9512c912be3528ab718a10ef61de822d065e06d4116802711f50ef60da83bc87e3457c54c87b4877b12bc0b58027077a0fc427f897087e305ac01383f122e22ea2388c12524450fc634a8b90877b009c1de897107e2254a1dec711077a249a388c3f1124d12be0da822d065e23dc116832f004e4fdc721822d065e1aa441884af1a32029462e841b018e37dc04795a4895f05ac013896f12e21f54494410b832200bc11680270e6e234c25790fd036a06ac22d892514fe) (q (ReplayFast.packedGroup 6 0x10e4352832b257e216c05485d118da1b1caf892d518e2315c1e5916e876f035c1db81ab00661184353850f09520cdc7a044a9804e12a44d646a7804e28244d784e11f8d11860d5831116a22a121dbc1ab212e122c1db80330622118419b90b8876f009c5eb8a8481af009c01980d7076e58ec5198a150d4e11d419589e5015218dc2e887648d4f00ccb1d8027142a28cca1d8a3e876f0edc0d586b101f600cc188832b0196216c3538b510e351a9e32c86a70152449c26d862717891a9e0138a47135d0ede18880d7076d12a62708b62876f2c3445e40d7804e00cc1db963b1466142425486b10a3206ac9e789bb14560f7c06b93cd12d512a601383b7146628fc31780332c760c4498d90210f7e27444fb877528264f8221cc027135e406c50b43b7862210e21c5cb3313f903860178a0280670edc0708027006649040d581b7036a391435584a90cb61a644b4896f02d6197c1c544a9876e3f7c0708027248206dc5a281b70a2e06ac92080e1076e1aac013853108b606d4254865f20b6218417486a702d64d0c264911107ba13f2353c3b70356038401381b70ab73f7c53344a9836e00cc07083b71fbe23721dbcbbf01c306dc1db9457076e06d47ef890d076e3f7c92089ed076e038401985170a62116c18886a70e823f7c3f489f2876f038428b853108b649040db81b51c8a0edc4fc89fd0fda281c478839508761dac39583390dc50ede0709241035606d418883b7122a2dc448f43b7876e5b8c51543b781ae406c07a883b0c0a31ea070c0332482145c298845b035606dc0da8e4506221a644db89ab1362038432f8697072a26ac82d9559066217c406c843b28521daa070c9b1076e26ea019d2410a2e06ac0db81b51c8a19c401980270952038459f855b0cb6164c07a886118ed156e25480e10066156c28b853108b649040db81b51c8a0c44013816b0d3e19c459f961500520294a198b831fda164c3fd867e81c300cc2ad816b0952009c28b853108b649040db81b51c8a0fbc18886ab065e3f7c116883f0cb625a43ee87d912e227fc89a80e1122d20fe7ef8027168a3f7c35387a302d6009c41f84e10b2611a432b8b4d0c6219d241fc02716811fee9158c488ab700cc01381ab036e391434b924114fa06d43f5892489532efc019c033036e06d44878e4513f249042ad40338a2e14c422d9241035606dc0da8e45062200cc2548fdf05960d6c3a0890d1fbe27b4353d06d240a43ba254c69917b21a5a019c0330d62145c298845b248206ac0da8e450d4e585442d84a91222245454a891e89530b2c99487450e7e2cdc32c901b1f56282a019c6710a2e14c422d9241035606d472283ef062228a47ef82cb13ea12a4019883f0ff528a63538a29123a2d6448f4a2985960d6c3a087451e9228a49ec8b3796d62852514cf490ec6284c5148b37147d2f663f589b097af406c5144a4785960cdc52395dc97ab28f45e6cfdf13e52f2e51d802717652f26514802717412a16542802713712f1e3278e14978b0b2c3d74bc3805e281a5dfc52317770c440174b53804e27ca599c3df0be6433a53fc34b061d26ce5a889b892d70cac42d4461804e25ac5108461145525ae0d58027135e25ac4d8410588f6041241fc15f23e64ad42a0866500a7014c52f46a7937626c435389ac901319fc4c147fb804e27ba3f9c08313811e9644d802710111c6e53f802713651a664928027120d1a5e53c80271359196e4b28027122118ae5c48afd173d08ce1198b32826317d4896412dabc225ba070c63102d6144c2c984670cee18ac3d187a50e361eec1d581870d7604c409680e081b74ae406d455b8fd627f2277cf8f2a2512a60138bbf17760fbc01383110fe60b2c1ad87410e861d147ab873f006618c435c86770b1a164c30484a9265a2f145e144a9804e27a2019c35b0e8a1cfc3a18f571cca009c28584db0c5e3f845a9917509521ae433b86990d2e196c019855b0ff6164c27747f3859619ac1a2814927ce17c41f7802706220d6c3a087430e8a1d8c7328f570e7e1fcc31893350d7219dc2c685930c1e20fc5e184d5072610d45058bc5892250325e1c9b321de288a41fc58d004e121c9968d95066620fa3f9c0270a16136c3178fe116a645d425490210d7219dc09586990d2e196c019855b0b262c743f984ee977f1aac013891b136e27cc28b802706224f9c2f893f90e8243bc51383e321364bda5ded3e7200e17c48604bbba7fe241a5dcc35b28b21d0a5b8c5f3207904167ab810516e12db601387c10e962db44d44b9196a226ba5b9d3730f852dc601387c3263618e45194b6f85b2413a082c5cd1eae041439c8f5727ad2db619b83568f8717343e14b6b8e7e164c240862b2d7219da5b4c46f2b192d963cb861896c300bc4c182bd16c20b1c09581670292279a5b1c6950cb24cdca694b6189b618bc285970896bb26ec9ff8a3e96b3009cae3890696af040c6144b5593f649744fc4b538a164ed25a8cf6d0e8259fa598ca3d0bf2289a45ec027142a284450988bd14190af6285862f09b60af2119cb31046608c46354b339abe30ec11f8ce69663348c11c8c30965f11dc4b34b258af23522159c00b007a5b3a067c5b5019d0ac615882b2902f2c9440b410d821a52e2595cbad004e28d2441cbb911052c9e31f8688964b009c4544b1f8b7607147e295589633) (ReplayFast.packedGroup 6 0x2cbe2418b2e9667483c1324b27959e2d04292847d0b2e51ca550c6091b4d2a7e9c48ead008648a2543c66120e521b6241886c94af164401446238cca3bb22c8c31f17a1163e442862287333ecc3c287990f161c543bf8f49090642747a58f390bea16442c7839921d51ea624687a893ab3a6c4ea4a5388ee5bc218cc3190fbd291e91e8dda8d6f02941928180841b50543c1873f0f023d5c26f85070c5e1adc304867483db08340f644d989b2412a13ac33504e929060198dda945303ec55046a1852a1a824ffca411d35203e324880e8e372cb438d49b38cba2c9a4d6c65d14a5249e2108926933f00cc7b846bd8a7e1af24ced379262d171e0a885c69313170495445598a061562357c6af2ccd25ae14e96a691bb1984828483d890220f245ec0331b2122ae79490b4907f009cb0b483b8b4e2a7a407c387097d1d9619b876489cf0cdc27347fb866a576a3f9c50124291fb640c802711551fa65a487dd804e27c23ecc03313e11ebe4dd8027150d1e56b548cfe8eeb1ed4b2e87be8ee72a0401389b48ecb0d5c273c7411ca23a447a484e709ca3cea3b0d52d1f651d4e5db8027147d1cd651e8b3d01ae2682396ccb71b3e129c6db462589ae1cb2309cc371886099c61a4509838e07144c544a98b9e02ac23b90688887492c959443988d617dc7a643ff8b9e184a1f3c47f08f22e021dec80f06b50c767ef8b4a81af144c06b42cf8b9e52d215ec513282a0c743c0426d84da355a06bd67d0f023c7c7ab95aa806706dc0da803301ae1cd415e86ab0cbe3c5487e80dd20b614641ff832b05d20b9c17280cb227e324c3128c2f03824c249408794857b1cd401982bd01ae1aac18881ab0a3206d425483e714ae1b1c167838307fe1dbc1de43e78e6a14649e7831101ae0af41f382cf036a05ac28880330d5606ac87e84a90886116c01383ff0ede1744a18871d0ea610041ef843912d10f9e15e87350a3206d406b86ab00660c440d590fd09520e0c0138a8307ce142453e848b167e1a5c2c98c688a130af40d5831100661cd40da90fd09520f9c167845b26561b1c0d582bd0e6a14640da8699059e035c3558033062212a41c1937d07fd0b3e188803301ae0af43558735035606d425482cf088743f422d8519036a009c3358fe5278222fc19885f10726110c2c1849d10c2180c1df8e69256a05a409585090a22061438b8e910ec621c48458a7c8a13259c53d9343171d12a633f84a902d63fb428444a9804e2a0c1f384a88e6b0af406b803306221cd47ef802707e6358449447359fbe0b3a284c16b004e2e544b780a70e3211ec4cf4439804e26221c5cfdf07e50af60da80d7057a0e2c28484388dab035463c4509864e3cdc4f04439857a0ffc06b8fdf121a0e2c01980d708723f7c18889e713d627d44d489f30a1e416c198953b1ff510e67ef95b313e50e2e06b86ab07163b8415e832713a50e2e15e838b07ff1ac44b5438b81ae3f7c0198311283e279c1658bb913e90af606b8fdf121a0af4054822d0066267215ec033283e035e0db80d6820b1dcc2758fee81c3401cb7b40d7977e06d415e89f7057a208c08280d711d228cc87e86b101c2252427b86630292189c195891f08b6216c05485d10eca468c50a42bd857a200406b810521fa1ac4070803311d20cac4c18509121e032c42d80a90ba20e2c636848b27ca45fc4fc42bd86220af40d596e30d310af608280e10d6200cc19580cb10b602a4628410581c20c44082891d121e2dcc48f410581c20c4415e8a07147e06ac4dd810527f50ede1b78da0857b038406b8311057a1a540d583b713561b543e143b7862211ec3e185cd0f7a2db43cc914112910af650281ab1365091605485d1020e1d841ff40e18066288401989fb122606ac1888b9081af2efc06b80e1036a246a070c1b7062200cc06b81ab036a244c483891f121e0cdc32c8b590596247428c90fd08b6291c7af8355122e1a9427684e509d21d0c72c87390c4e4b549dd86cc81af06dc291831101ae038406b80fb0066009c51e8a1d057a14640d590fd136e0914517901b144e1a94195848b0706295c4f086c72c860ef2122c027035626dc19b90fd01f600cc50e831120360d5c51387430656122c39a8e6513c22844676919b2c8617441538244857b035c0138a3d179600cc0138a1d06222dca06bc0d7057a148c1888bc2857b035c15e83b708711a9e0af95a0876f00cc2918311005e27ec87e85190d4a0cac95f80f7005202a42e88c6d0d8e44fc52b83b718dd10e615e80d7087112a692f871a8873148c188802f130618dc195803313f603ec01480cb015231c436383bc857b035c0198311057a425c32c8523005e27ec50286950a1e18c478687b51e9243b41db89f909c2164c82943b7891623c215ec0330622035c15e8523262600bc4fd8a051306142482b8b54857b035c2918311005e28144c182bd16c20b343f940d781ae0edc21c8027212e06ac4dd82cb0952285427080332c76145418886a50656295c95f89e52bc6189c05482cb004e315c3d78c3302ca05848de81cb163a2742254c6b1006658ec22d80270622122c515835b07be1d043a1921d0e72139c9e2896a88730edc01381ab16b90ede06b83b708721ac40d5851500661a941958a57257e216c31386c726fa009c4d7846185963a0221cc6b10356145484b80330916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120cb3e877f0ec610ec5d08d61171d083e1068179025a017c0d480271172083c28e864520221a9427e812b07ba59f41fe878117323c7c83b8a56841b04b407d820d0352148ca12865f1f0a05141b2844f09a90d960d48523025a03ec106942501a2120cb3e878b0e2a1e0478f877f0ec60d1cadf8145201e04247a58061004a059c1b282d924e6163c275960b1ffd0d96013894e841b04b402f81a90a0e009c45c8bab041e135c24186a50a4e1e0478f8135057642ac85e80290c4e0caca6d8b9906de40945c68ba311622d3a0bbd585074605da096c05f0352009c09695bf167d04b6ad9836480bf04b402f8179028a06a42838027041a11043528c83157e4bc41ee83fd06320f9c44d8b8f20ca0fa471e8b4287fb1474283956708f2029c3c0873907fa10041b685c909721b4c09583111cb91106106805f0db205140d4802701d622ccb3e88a10efe41947a48657162508360968179028a06a42838523004e2db4352851d25e208341f78591034e25bc59785f509be196445a8331200a57ec7098441093d164628e86a50b8d0836013820d07cf05e435286d92b0a181459143658352009c5ae420d834e259a096cb71041a04b40d48027177e59cc5a3412d86ca04b472f8b70873358f4628436583520834013889d11320d9409686b116e2017c5a1900701a20e6409a88b117290d965b881a90a0e009c543812d041a2dc40d48507004e0c6472f8b8e825b1b640d4802701d604b4452420d82f20fbc012812d0d4a147c7fe83ef004a2dc471587811cca06a42838027063208348118b9e841b141c5b8831907de0094096851f01f606a4013820d16890aee09a8590825b135c36c81a9004e03ac88c88b280bf05e40a281a90a0e009c0968b5506ca0aec1f3852b0f021ce459386a51906147497883dd07d20fac5b080a716d60ff4324864106da12e409581370272397418892ab0aa2008c90b83a11e061a9c02f4b6186ca2c9c64186d9025a2d5415d802703520f9c5b08507113614ac3c287991e722d0c2c987c517292c9e36c812d16aa0d9415d8027035203ac459889b164e21d4188834323f92d86283802703520f9c295878102f2051444b8895170203ac0538b6b0d4a192432092f107d215449918b40857705e436c81a9004e0f8cac2851b25ce1ab407581c7038621d4aa98343274a0aea312c2990ce90d965cd812d16c206a401380fb0a46331c2518365200e2d04312832b168e300c702836f1685189607d80270052032c0528c4686cb148c5cd812d01f6128c01381a9198e2d8435880d117220cac5db86250cfe300c702836506de2e5444c83988c4b06a40968b9b01a22edc28380270c4a14a42918cc70f0a1e645df8b730c4e2f0c431c13510c52f0e79c87e516852efe7a58a189773150c2a4860119f12ede0138f4b17012e6e0968b5516c21a8e28f86a296c306a401386d901d622ccaa98b609723141c013962100512dce09a90aa96ab148c09680fb094206a40138b550db218142fa8e129143141c36c81a9004e03ac18c88a0825b05e436c81a90a46009c5b981a70fb653c42fa80eb025a1a944a9958525e2401c25190df1c252dce5b88b6d0a3a1a940d480272966148c5b985c7834e171c4a94b738d4a05140d380f712ca12844b7939126e92db60d480270db22d765b68b5c96e31b640d48027025a2db60d387da96d73e748fd812b06da43ea3f2c58d0f670b6472a412d8f66069c0d48027122e04b456047b381d606a401387b3034e245c09a87e51162254a45acb2f0bea469a458c145200e0b643318343058603b43bd86272b5a019434647e5826a069c0d4865b10c61a940bc81a70352009c57b89668f6703ac0d38027035225a448b85f90f66259c22f8ff12ce6254a3d9c0270352147c4a9820d8d4a171a075c1a9004e083c5ae80eb176e2ed40bc94150f023c7c106832320062d3c8158b270d260d0c09587e5261d08360d4802701d62edc1078bb525ea2eaa075cb5d0352083c0758bcb0352009c10680d1200e2d32106c027116a22c41cc40eb841a2d7410790090352009c2838319173e22bc5a590070b6203b4075802310622e541918b26841b083c5ae81a9004e08345e590991751083607d81a90a461a543d98659282a3eb43bf83311e9258bc10690ec8f6706a401387b3174d2d8628385230352009c31285290efe3d2407d869516c219647d690ed066258bc106c0d1041a3d2c0124b618352009c3129119174d2d760d48027167e009c0d4820f034e25bc8048970967f069c4b94b278a0e38a2543c3191735253e5558ba08f8b051480382d90cc60d0c2d880ed01d60b0c01195b50272583a3d9c4d722310c6606c87c4841f0c640bc81a9004e051410788bb176e59f42418aab06461dfc5d58d610ec62e6428d87b321a6297426a8131129e2e8a107c02703520c6407d820f02f205142838b5d10f22d341708323155617d45938d61168e36ec5438b431d8a5c4a107c671028a2cfc16c866309ee25241a182c30ac25c1cada820f1e62454c73884b30b8d0c660d480270632069c4b889730d2a0c8c2fa8259122e254c34a8179028a0b6427b894902fe2374313858d2e263cb44b38b2f09861734b374b5d8352009c5a68b4f2cfa120c2fa877f0f0a3d243cc9711220d2d668d08b2896ab53aca794b3f9b9222ba59bc0d90211) (ReplayFast.packedGroup 6 0x1aac1ee4401965a16547ea42db89f213d42138257084901560d9805482f701144ea4127921a034c4ae405585a20b6c02a817b0bba06a4093435f873a0e8424e412786be03be9438d9880ab06a419382db024e43240bd80ef05be4a349c5805900aa0d7c0db85dd0802155c26a8a911651049e1af82df05b605ec2ee9173064e049c7f186eb0aae4e0cb5e815b02ca2d6454946eb82f606dc2ee8400824f05ec16d81b70bba0c9c0f3816502c210042ab8f9d024e2ca2200c2c7165a100437591bd1e3627c2375c0d3131d18ee29183048c5b0ce46cc417b836e05ea315cc152b2e33fa311c4132b15181e7e2911681df432407745cb9442173451f45c78a7209fa0f3c1e903ce1504009827e8b23258c97c83391245163e2e5802e82f706a40bd82d10b1e171c4f8458f858e0c9c16d817b05be0b442c78591250e290c47a86071bae2b4a303c32315e51646163817b05be0b442c7860714ee29d4303859114e5181e28386071bae3f9c5bd460796fa06cc079458f935227dc2c789f48b970c8c5fb458f93e6137c9a743fd82d6377c4ae4305864600ba107c323133503ce7d987830e7e1dfc748850709be083c18284cb2b0203cc4a1430589be3ed2107c20f12c105ee0d986071e6e0b6c193817b15e211e44e6417b864e0b6c19f8f371fbe1aac94786eb222e19a433283051cf2163c1fe85570d560f740bd83868b1f3f7c3038f37080115d6575805f139915ce48d89b72896289a200c62b16e90f7600e840082f71aac28d958507ba188c0bd8163153e2ca22abc5730aad10060088009003210021eec83107ba172c59443dd9062058c3dc8574870f163c1ee83868c57034c4f946078c0e0b1c19f91171e6e193c31589bd1b7918ae32b8f1b165918a623584831229181e7ef832705b60ff4820860687fb3cdc19f888107fa5a5c0e68fe328dd181e4df847915a5172e9a6855681e70ce407945c7805e0c8c5bb459189be41522c7d3252da90f7628d8fe323e23b6c113800b01922ccc2b383dc8ae73ab49c4934d0972002c76d8fe2870f146c7f18387097a04e40e6935516650e1e2b9838700820f722b9c0c9166615a41ee45579d5a12dc25e8fe302725a140e644eba5a645ca23cc3231b2111360a4866b2b6a5a4a201d3570c3e100a220c6631e7d10ee6eb8b7c886f0c94a0e43fd8b5e5a5c29a83fc880347f49a843fdad2e3bcca0143dd84b6099411485e486ff375c5824373a2e6045c5dc42bba82a1e047ab945482df11dc84a924b2a9d05b652987c2825b06cc49940d381a6177400240d3965a135c28385290f0239948118005165a04b41bf83290d4a135c28385290f023c7c3bf80d302d604d415d877b22f2189c7b68b3d29b62f6a069c005165a04b41bf83290d4a120c26b85070a521e143cc87811cca3c7c07d805f0a4629cc4218847157204d415d833b0bea0c6479c877b0956298430a8aa50aae189c31694db0b922a7430391791e960dcc2e584f123e205bc0b680d101a61bdc2b9933c86ff0b7c0028b2d025a0ca42ee80fb00be45f420083fd245a5ac4b5980ef22e604d43bd837f0c4e07342a383dc8803001409685dd01f6017c1fe922d2d625acc077917305be0014596812d1cbe04d419484d700be141c294877b0f02189c78f8fa30d9e0f7415d851f0bb2296a1fec2df000a2cb409a83290ef6332414c8ccc87bb1a2c34891611f250dfe09a92e50ef64e6c9c24005965a04d426b837f1eee04b4283852915561e0473284ab0f0a1e643c587150ef618ec31b86270efe0f7447e80d51eda120c8658109089a2dec0a0813f27ce00142f8862887bb2cb426b8f3709ee083a1bfcb2d0a0e04d426b812d0a522aac3c287990ef6189c02f95e51e6e2aec2418a751e720b4c331858d0d190a3602f850714ea083e294877f1eda2dfa106ca770bea43b4539412d965a06cc096820d041e177471590990efe2a644d0420f80be4264497420d825a06cc5968e8b158104b60968b2d026a4b943bd939b0c4e0a3416f970b0d163324ae68dc6825b2cb402f81b3026a5c2c49140eb9c9e4a2202fc05f07ba04b40bc86ab2b0a08347d987850f32148c0d4911b034e509406880eb041e009c28496f30bf63f1422385f1099e120caf5886d176e0dfc71687052b3a0fd456c43dd80be0d9688d86692de63f7c0d3834702f239e42c790f8825b009c0d4805f0a46069ca1280eb090604b433f84d70a0e149c3c08e6507ba0d94811805f02f208341f3c51f2af50d961b284472de50f7601381a900be148c0d3942501a203ac241812d0cfe135c28385270f161c5484e80290f0239943558347035a0f741f3832b110a403c7ff8c1d11b64bec2c7805717a63e149f08007073e408cac196f516522b821f3c12d0cfe03ac24181a9004e4c4c5b943dd804e06a40758483025a19fc26b85070a4e1e04732877f0ec6408c3154365a6262f1a107c0271e96227a106c0eb0352017c29181a7284a034409680271e962e52075c05f0352069c0138fdf12a5017e02f81a9004e22e407581790d4a0834b3e877f0ec6083c5d592f107ba0ff45cc958524e62e8a107c1a900be009c096820d2cfa1e047329023176908360d4805f004e2cfa096c179025a03ec0a281a90a46083410792e32b7e197ca1285091f0a135406885f107263aac2278583086e3074188878f004e)) (q (ReplayFast.packedGroup 6 0x14429181b300aa0b4415e862705ea0c0c3d084f30a36076c55b8553094615947078de32c92319217ac05103d61ac4169c2d10676052409981b310d6015416980cb0a3647cc3f3815f04410b4e168833b06c601543ca8ee923d60bcc84782f50a3613f20f5c1b300a21ac422682d106760524435805505a6189c85a864d267e47dc2b0856d057a1e540658aef23e607ac0af8fb705850b4e3588055058a0b4c7c085eb01961e52169c05505a60af215fc2bf20320bc455b8ee885a718c4b51815f233e035c49d42bd85a6141427686950e6a0af4167897c85a70c947968fcb09ba035c4bd405183520142096c179130d01462eb84ef025a0cec02882d30c4e5c640958dd728a21ef2169c05102920b4c02a8dd70f7a0c8c3c0878b07561c540958167036601847808950876b130cb81405182d60cec33182d3064a014421b86270d1a5c642c6812b1496436438b871d1e3e3a443cc87811f6213140c7826f07fd01460b583250952035c19d82d30cc6052416185050f7e3dd438f85252a9e4364235812b02ce06cc02884cd26461152096c5d709de175c33182d300aa04b4532890706461dfc3c087831e923d5c3a68b130f86539c26184c714b6189ca918f810d1a0db452c858d08fa0ed2096c5d70cc60b4c06b87b50c4e1a342c6812d155a17d44a747b581ae10dc3da87bf1e923dd40968b1309865012483c0552cfa06cc490488582724fa23dec0552cfa06cc4a8445582d60c9425480d705a60cec0a4886b106e338428287b50f7e3a447ba871f1f621494aa790d9030e1314261845b08d604ac0c780d10366133422a8887235913364bb8f0712fd11567a48695220e13342f8845489df141402a84ef134e26ec2e783210bea544c3de87990c2a120c0d9890689df05243318505110a173c4af8627064250f427787bf1eea149450a81b320ca24ca4afc8850b9e198c16985050d620154346858d064213bc9778a1503663e0448f85eb01964df4510488580aa279444281b31215257634a8f2c929f44f41ff44ef8a0a13ba499d43d0f7e3dd4314954e91fb269419c89d082fb05f4113929e91eb18fc1cb48b59532523a458ca990ed922869c188c8913b141c958489b88fa27a2434c48d259d01560d980548d4328a42a9886912f10a0665e86a1052e0a0464e48438cc22f0239dc73b01e61bda39dc51f0bc64d1437b420d81aa03644d841098a3a4e8a079c01b001a03249bc4055821203cc8be81b700a9049e969845880ab042407995551e6e428402a81a9024e1cec5384127824e08345bc8fa116b5083650d8a3901aa2c8c23d820c824f2cb40698e2b0efe3db44fb4055836e015408480f32aaa049a37bcff523e9163e756920d269a12da02ac0f300aa4602084c0f300aa46040844557921a017c4ae44799236017c4cc420d98fe3f6c6d54109821208340d486f6865b136c31b813524d10836106816b021206dc23c895d0b1e2dd2106c109036e27c2084c1a901e6042423c8557124629cc196967d041a1dfc53b83311e9219647cd4557821206a44d4410981e606dc23c88430aae0cb4084820c908711e4079890d2c2a27dc83a89ea8ebf3cc40f4473b81a626a237bc1b714e11bae242875e82130cc408445919532120c965458fa32638c45bc455792be24344ae876112c511e62ee80f2887755349699622856f0adcada44258bea4392201cd39180a07fc6714385937a5c045f340f3836e0e1407943279b8a2cb2079c0f316ee109402a832706c60cc40d480f30805109607989f48807258453a94412d1d10062a0859d0cc257421fec60f1b110e1e9b88cc8867f197434543099e8a1a3a146ce711d92008c184827d0ccd03ce0db80f282130354b4a40f3864e11e41c280f300aa0c9c8bd40f3935203cc4fb86f7121903ce79b89a913e6243414689f1067e0c9c0798055282a1e2c38a877f0ec63a448fe86ab01aa1ffc241910b0c62470c08489ed013a01841c393610806359c184815502723b241d184d50cca2c2c4ce43879afe36a46c78c7d05023f6c6df92fd1ad90a364f9832713e22cb402a862f0c9e35fc9cd8d8e81e70e140798ad3051a0c9c23c428d937e03ce19381b7035203ca107c6612a3103ce0798843051a0e1c2eb86630292015419d82c30b1e00bc0ee820f06462acc0b5833901aa17d439d960c870f0a3407988431e6e25745bb8b79262229c2146c0f300aa0a340a4833b08810a360798843070e0ff44218f37051a083453a84c50662250c748877f2cf90ff623c8842870f11e44b040f3835203cc19d820d80aa0d8a079c38710860ff41c3884308023ecc26f877f1e921644146820d059a03ca1fec3fd16e91006539843b16f50e1e19f86ab251e210c1c3800516ea0b342004387867e109402a8557070e1bac464489983e63002421c05522c6210a442cf6d0efe2206241954e90db5ac40b34843836e06a442189f7121a26a437b89f490873f7c42148479a4237940ff8c208e73246448d84df0e71210e0db81a913ea3cdc48689f3135227c4a0a850509be120c2ca80d50f161e1441387150f3217c42fb91510c3227b44f485cd298627aa3c7c5f51e722b248834739923a246448d94052c8a52aa1fecb7907fa29c2382d1cb2c4a57b237bc33901aa3cac3e58f751e4627c424194ba8dd72934b4b43fd87fa2dda212c327067e) (q (ReplayFast.packedGroup 6 0x36cc3048db883cb09348ae413782923c0c04c8149021719b4056c2c305ca0b0204cc66d0092052408595e301323c0c16182c127da468426a935f074a0bdc2a285430a3a46d46728927096e12e436081371f4902660a48f0305aa0b64168810b2bc619b402481490a3a4fb48d084d507260e940f58627013202b490381e510a62ca4030816309720db44f089d7282239fc1dc40ad8d4a01240a4866d09aa0e942a285430a3a389c12840998092042c16a814927da468433684d5074a07ac2a285430a3a1b0404c89271c4e3fe425c40998092042c16a814927da468433684d5074a07ac36095e30a3a02b404c95a72df502b6af185450a86147412080ad097109060b18b291dba214a0f5d5e30a6a14747ce84b7026e058c8418b2910a607ac2108b192d9507ae2a28543240e1c8c0f5410b8092052433684d5074a042c2a285430482099412e808f04a316c40114241829219b426a83a51e0646842a285430a3a163c16a821f00fa090412881371d9e0bd6352838284a3052433684d5074a4fb42a2854300921474a4685b11d9d09060a48f0305aa19b4160813302160bdc130417b82f6368c6d6860b1b5d05ee0bd860f0c1a36d20bdcaa11b49042e0a480490a3a178c085858f03c64fb48d0884d2919042e2f1804902921474085825102f612dc9f6909082f7042c2f1866d0a8a150c02481490a3a1b0471393ed09aa52341d2813701723882085c5e304b6042c2f181490a3a3e7425b93ed02f5042e024851d0d8202660a49323013619b42a2854327da135427e948d074a02647fc40498292147409c88310092483412082f502164c8c87e8d911106347c1508cd48217003409c880f1f3a1904007810b0a3a090437b42f58216090409c8f9d0c82203c28e800f001a1bdc0a4851d009220c49918499036a1272085c2410a3a48348f388310d620bd4085885a85eb14740a4888505aa0b4409c9011009220c47ef835d0052079442989df13b227844f282f513ad0d7628e8241241a479c76e42f58a0611c4afb42418a3a05244428139001a09041a1817905e9090609c8f9d0a3a052444282d106563f7c0198627058e40448f3883104822eec4da8a01146a3a0451c432780be00ba17ac51d009220c4004800709720d9c9d690010d4a052497882f50aa220a41f482ad0ef90bd629f932307d909060e5824105ce578c77442418482072a169c2c905962732167d18528610afe503833913550906af1824105e63ba2120c0510d4a57a429181b91fbe0dccaf192f1211e09043638c2e84831a9428e81491f3a12dc09c82bf048214d49f6838c857f1474b294241a0021a9407b85508397014428e83110052009c4ec81cb13ca12944d38345004e41e44f082cb09be51a490c41cb80a200a401389d90396269c0d3875b1215072e02887650051060632284f6819709046dc405183663fac16891810196014451f833b035218b44dc40cbabaa0b4419d81cb06c6014402a818301a6032c0c0830309e6146c55b853318a1060616782d281970c44028805503060cec168814910d6034c4c682f5013a032c8f9812b02be06048cf8f1f127a1e04b3e41cb81a601540288183057e052441b866306760b444358ce103963a8c09981830a0e0c7c193816b06ba268c052848324a10d7618f83f6864f017c0c18931014a310444380ca8397060c4c6805f0a0e0c7c0e5893d239229420e5c1cb19dd0afe168833b0292198c161805512925a7c15f4051836606a402a86b100a200141ae89a712160c9c1facfdf13c90c9e028832686bb01445968e2b0f023d5ca904341812a423c2e184fc858b0b1477443158472355a162c2ed2be50af64e881f389be18c44ae41eba40e3be467240f581ea325a028c1a903663fac0f9814905a2014435880550a460cec43581eb0606424c99f87a103b615944c6851b0106450a0f5c1f3058a020c16881490d620cec435805503d601441b18221062216943268f811b7a18c415e42c585a20cec02a81eb03e60144429805506c6467c188815f1e0e0af4a0a87830e7e5a8c9fa42bd967a05b459041f380a21ac40f5814905a201540f9833b10d6148c1819093267e1e849a981db0aca13cc28d8ab7128a128c6f18e0f07ea4e4c70a41f383d60144358852303e601541688149067604cc43582bd1b7a55840af82210b5229344a284a31a3e0a746f142bd8a464dbc0af91f3128a128c93641f382920b4402a85af131a214c7448d211bca211c0f9968d1a8107ae0d981eb0292014428282bd058a0d0433586ab20ca1bbc2f885730c52137c2218526858b01443588523057a015419082c527c2020c09c8d91059e0c0c84981db0aca146c8a142cf85a205241ae886b0106015411082f50b4a032c3268f80858b01544c6805103d61ac41688149067621ac02a82f5019647cc0af919f11fa366215ecfeb0a46015415e83030a36154c2518daa857b014435882d300a207ac15e86270d6201441678055058a0b4402a82f515ea467a167c505139a0b3c4e142f585a20cec1b180550f2a3ba48f582f30a360c5215ec5050d62148c15e873911021e047ab943c857b27444e6895b138507ae02881eb03660af49f080831fd604ac35880550a460bd43138f810bd6032c3ca90931c4615948a142f5864a0eac3c08fb30e6a539c3df871f21b21adc49742bd9fd6) (ReplayFast.packedGroup 6 0x16c622a881d004e22ba2ccc22b0a021414472436b87de0dac221823f000a08ac22a8027004a22dc31788ae888708ac22a800f0042007400b8821103a18bc40a436b88aa08ac2a6853b0c9636f211fc7ed000b001411f881885f7153422a853b0456192c96d8e1c847f0014254418984562082002c055005208ac00288f3064a115447588e1165a153429d864b001e008409d81db204604d43b88ca303121eec11f86b88457115417d8443004e08ac47580d3115d08ae221802705f608ac1b585990fda20bc3b088ba8b33110c17d822b06d6015401480d309d62ee422a81ad0a92150c29d8489091a232c2f4924d0b5223042e880ab18cd110e17d822b06d6003c010801d002e209440a87f11032110c254c0510ffd110e6e287d1100621542f88cf9022e116217dc36b226213ac115c2fb00aa00742a483290d4a08aa17dc2fb11461fb217dc36b001e008400e801700be209440a845500be207426f88031c561e0c39f82fa86d716c4254859906d64b9c4058021002e003c00e8815103238ac3c28799035a140422a881d06ce153429d84770ffe4d6480385f10ca2034422380e90c2a18dc22183f91c0516c62cc84a91032008400b800f003a20542ee88031c561e2c3a587f108aa53ec40e443b835a15341b4853b25d210ec73e45998a76150c0d68455067a16a4254881d0ea236ca254c5dd08e3009c879433d8a324f3a115c22b067a5a2a22ac47100aa00742a4853b08aa17a492684a88ae701543ca802888ab11c422a81ad0a92150c2448cf91e6e18022a9cc130762367a285c8bb004e2092266c7d1004e1f7a11ec23d19fd12a611580550052003c29d81db185d115623881a908a911c66e48471004e21e2238cdc911b1115679b84ea889b179ca8a44499dde1a3a130cc4b04c200a211bcd911aae08dc6dc44438fa2491440c43f58836390a1bfc7e30f210dee34f8e3686b7139c19b8e5686ab139c19b835485f719647e8418389ae140406fc5290f161d2c2b98d828053060c1ad80df05f6009c014837b2aaa0fd20c1c0df004e00a402f818300a229520c1c0df004e00a417d80d32aaa060c79b805106fd0fd68be855301be009c01480d315fd0dee0c1830501bd0d6e06f802700523cdc17dc0df05f60d6c0c1830501be1a6c17d878686b7037c01380290bba0bec358885b01be009c01481b312962cd459c86591f820bec06f802700520d6c358885b0de10d6e17d80df03060c1406f802700521aac1ad8ee114a90d6e17d80df004e00a40d88feb15fd0bee06f80270052017c0288a5505f6037c013802900a20d6c0c19009160a3cd406f80270052014417d835b0306402458284df1f621e0478f8323200640ac09580d30cca47cc15d8af886b7009c01484df1f621dfc7a485dd179e2c1217dc0df004e00a40288b0081bf274c254802901be0cd41fa41cb88d60bec1ad40df8952072c4ef885b08e2279401480df134e0d2618b96e281bf06bc06f41cb80520d240e589e106f6060c22189e513a61dd4282844c888700a41a481cb13c20dec197845b01be1fe43fb86ab08d6276c23b847d13b2275c1f188651c9e4764874934106160d144e9437b88b6037c3fc87f708d611dc23e84cd13b627644eb89a70a3e0f8c432954723b211242f8844326820dec42a94c113c9072e1a4845b0052037c3fc87f708aa060c23889e50396269c4e9814908d651dc23b847d13b6214c4ec89d700fa0b541f196e107360f547278c6323b2158c1be809314d1115601486b1065e3eb44f284552206269a266c0df08d611dc23e89db13b23e9c4eb4349899a037c3fc87f713a6072c4d3929913b60d2426b84df09ba110c4f089d70cc6036c246839b08db01d48784349aa5a14b20e5c1a701bf274c0e589e101be269c236834913c911b62a989df00a200a428589d7121654dc3c5874b066a0d64b3f80df134e072c4f0846d0ff21fdc9cd87c50885037e2a989df00a2037a285c553095206e4236839b0a16051426a44a98aa612a44ef450b8396278433189d28397154c4ef89d300a206e40e5844300521fdc2cc81832cea142c4f245998aa6277c4e980510372166482f89e48b33154c4ef89d300a200a40dc81cb088638ac3c5874b066a59fc2b9d39b06b1154e2cc885b0a670c5c45e450b89b6142c5b144ef8d2a1e2222ac7f708a911b623684cd93ca11c67ef89d288db276c48580d90bf213344ef846d289655bc4d3877f08e255c44f044cd921617e406c885b0d2a06ac0db89a700520cdc252d5031c7e1b8a238d67712161fdc1a681ab13be0c644f289d32b7e59d218cc46d066a0c6427284e3217e131c4c8445590de274a0e5c4a513be12a425289df08aa274c01489d90a06137c3fb81cb030659d45b189e483970d0c0bc851d039611c222ac4a513be20c448584a900520b2c3fb87f913a6401c2d880d1242e276c236845506b20d6c19a831110de2792254c05113a51296013967688e31a9486244558e821d243b18f7524ed113601481832bfe3d42221cb2d0052009c4ee44378cd605241a2947c87ef2e4c0138a1a87db009c50b43e9859a2b7a1dcc51d27550e36454837380be20021b1c9c3138e273454a89d086bb215c01387f484a307148c34137948a009c4d24099826e02640b08f9c848355cc6dd4099829219b426a85832342026436381eb9b76)))) (q (q (ReplayFast.packedGroup 6 0xb1419782550216073409c95f3000a0b14197800d24f215ec12a824f23ee545c25988ab2ab2083c70891b305d60ba4ac281c28807292c522438580660c444d289c113a2273c7a789ca838700cc188834b064e13f44e589c71386101c46993b08273001408581cd0abe0b141978255049e00349b18e7103860c3caf991f72a2e1a0409c83851d924dec2d64385800a04e476481470f724bb20e1c10b039a0b14197825505d257cca8b84b310b9042e00282c5065e00340e192790afe055408541c3858a0cbc12a81c306e733fc6c0829d1b79070e01981c326ba1a042af815511263aa21b5c03307090da6962801f2be60a7c14e81cd193507a60f881e911910b16002805509fe08bc014800d058a159c86b95170b6a16dc2dd851b0d7a3ba4210956d0b6e01540d99236858b08bc1b482c52be60bbc1788ed8858b0da402a82c500510da602a822f212654fc96688e716590d9e0e695f28407080c48041f98806231c0fc889886a330bc96286c7003e25acb5242fb800a510c2f3854b0b6a5aea066c2fb1aaa03342538ca885f708e49644281850235141428ca8850330ac11c8285187908c69988d6b050a08c2117d1eb1b720ca402a80330aaa08bc014425d80aa00a411c83511aad08c66158caa845f01442e885cf16bd070e2598520836301546178028819b353461c401fa37233f200dc2311a250036006801583620054aa988ac802b06c400680cd06e600340d8882d002a22cc06681c1038e200484c8fb3114a1e0478f801f0c4e08bc00d401f9f3a04ac86c83112311006e00681b1019a148c45c88750cb220047d987830e7e137c0e081c3205a19d416382cd0b1a215c8cc815f043900560d8800d019a2004117900911710036066802704ba003400a93ff0fdd00564288027031a0052006c027001900560e281c70502208a006c01f001a006c00a82fb17fd0a064c587ee84bb0d9c12e8281004e033440d87ef004e07140e383691316208a1b4c2cb038a071c3528179253e0c3c188833129250a0601380cd0382071c140836910360b2c3fe8fdf10460d6c1b583111f2d0dae26f83372d6d0a06066825d004e206c40882cb1e361964140882286d307044484367804e207a19dc0270fdd0bee983881a85134054a7a4271804e206a066c271004e0334140c4370ff909c606681b1045f3f7c43a40f3920a223a066c22f036207140e08817006608ac11f80cd21fa0fd408e80f323c103360b08033047e153c0e0800d003614f40e382890ca65b44066422f845e071c0e082d1006623549d0827104bb4c1c01387fc845f0b44019823f0382071411581c70a3208bc46a86c105025acc0da825d156d0a060e081c7050229ba117c0330382071411780290a320972168c1b1102d09c60d88801060a22ca066d097019a0474079425d800a153c2a2853d036a1cea11fc1c503824de48da8028845709746728028836306c4194823f06760154014854b0a7a179c115423f80aa00a42a5853d0bce08ac1688ce0845722340dbc5cf1b7106c602a8029038a07046b841ada0ee00a2093c5352411029627991de803b0e8c073930a802f48940e9803f04c1003e00286cf162a1464ad44005800a00740db84a910310016002800f0a3a0d9c25c812b002e049c02f801d00a220aa00bc01d024e014400b84df00aa00a400781ad06ce3ddc04e80a501561f5c7be887c824f003c00e85dd00aa00a4010c31f005d0076002800f0a3a0074010802710fe20ba010c01d000a003c28e887f0fe1007600e8471106a007600e88030a160014007851d002e0d9c25b862708c100760c684eb004e005c2858659000a003c28e8367036244c444b87ed096e141c138400f824e008400b84550a92150c29d85e5001e06c42d4801d112e22dc7d7889e803b009c29d800f0362049c2a485e51042202c2e6801c8363115443481ac803b005c22a85430a7616a43a88e16801f14ec09385490bca005c22a854d001e009c410880b0c6217343268e1c801f0084266800f003a049c064853b0a92179445b889f2226200a093c45524b60012010c055000a1154010925b2499008602a80050a9214ec010851b0899008602a800f0a9214ec2f681db0ae5005e22a801711d606dc2d8401788aa16c4028888a800b005c013854d08aa14ec115864b0a86110c40e80050b521d4470d400588aa00140d6848b2509005e00b822b116e015400285490a76179c82c92df05f5005e00b80550052173c2a4853b0456179c17d4017802e115491388ae802f00840938017000a06b42a483690a8618049744127824e008400bc54d08aa14ec115864b0a92227c2f28016824f00142a684550a7608ac3258543192a10ec82c8e4503624ee444b8c8d0b61008629d822b07de15242f2854d08aa192c7ca401780aa219c70e40058456001400b88b708aa22bc453862f06d6227c2a6853b0c9615242f28f94802f08fc09384df004e0dac00b85f10042202c0c4c92b21c900860138188802f009c115882108b233e408b8455045608fc2cc81270a760dac2a485e5004e1534325800f0042007400b881508b24b4c26f8cf908b6149c3bf8f490c5e38742e6880d2de62342093c36b047e115411581ad06ce152429d88e311fe233426b85e520e248642e6877f0f0a38247a4879906de203487288c3120617c424696f3024d) (q (ReplayFast.packedGroup 6 0x3dd4acd889b2ae1221e013834d00660c443f489f3121a0a2626f82cb0511221601987e891070c44a9a4881865628da43fc02706220d5451e487d804e284243cc535080110b62bb842c8b7b071484f85bd22c217042a186e881fb31d407e8c4690df365c69a82671aa121ae6db8da90c1e36c2357c6af0fed0bee2b582fa90d311f46d548678c0a36ea213c429084e15ac1f285e690bf1864925852c90bb35546db8239189d1cb66a28d6b047230f2066c0cd0e59155629f83e50aa9216e013805f175d21666298c2d052631c242bccbb1ade0a4c6de45eda8a617b2429c07d024108b67a194d683b708b40ed42fb845a3b2a058c22d016105f611682fa802f08b400b402982fa00a21a0c22d06810ee61dc802890975334014407780ee00a2084c109005109461288028851b0a3401442db85b600a2383c7070051211e59980288c47188c01443dd87ba00a202ac055005121164ea8028907308b4a214837845a3fca41ac22d156920be1168b1883af08b40eb482b95a200a227fc22d09fd0c0e1168302905308b491d4825845a43da411c22d156d199e333802887870f0c014482190b200a2336c66d005118b631680288e6308b4398481dac6200a240dd5cb005120668e88028902f08b4a504153845a054a40ac22d29f12046116969c901f08b4b5a480b845a4a92401c22d2739200611696128fff08b4a8d47fd845a5a823fcc22d22cd1fde11696268feb08b494e47f1a85600a23f7c22d2bc51fb611696ac8fcf08b47bc47e3845a435a131c26300511f7e1168cde8faf08b4a4447d5845a3cf23e8c22d23c11f161168ede8ef308b43bc47c3845a3bc23dfc22d24151b7611686dc8f7b08b489f47bb845a48fa3dbc22d210116c62d880288f6b432401447a1845a423a3c4c22d21c11e1e11691ae8efb08b49a94775845a4e1a05cc0b900511dc6116929a8eb708b491c4755845a43a22f7c22d0bdd1d4611692248e9f08b48d8474d845a3bea39dc22d1e091ce61168e968e6b08b475044a9895200a22edc5db005117662ec80288e4708b4712425584aa00a212bc2570051073e0e7802884a7094c014432b865600a2124c249005109361268028818b0314014424b849600a2123c247005108a61148028817b02f401441d5845a07520e9c22d03a517ae11685ea8bdb08b42f6426584ca00a212fc25f005117862f080288bbf177c01441d183a200a212dc25b0051179e11685e6865f08b419740bf817e00a2113c2270051178e2f180288e3f585401446f78dee00a2061c0c30051076e0ed81d504fe00e458e471d8cfe28bc2c98a0c8e2f24e402f8908825b17042384005800a04b2084c00502111bde00286f684a30014128428d800a0a320bbc00502ed1c3e00287c48e0f001476746f1800a485a303c0050c0d036e00280da8ddf001458f45bd800a16f2371c0050f6d1b06002870e816f001405b46bf800a5aea35ec005110d199e00286668d6f0014add469b800a20e2336c00524f1192e00297128c5f001452e462d800a2c42314c0050e45180600296c48bd300147c942dd800a0b722f2c0052b79177600289888baf001494045d1800a42222e1c005220916e6002885e8b63001446d45a9800a52ba2ccc0052aa115ee00288448173001405c4573800a1afa2aac0052219024e00280928aa30014764454f800a47ba2a6c005204d152e0028b068a9300147fa4545800a3c922a1c0051f8914f60028f888a770014738450b800a39ba275c0051ce513360028e34895300147174471800a1542011c005004511860108a3488b3270cacd89c488ab211c3a790351a2511360f8806b0b2e2842221c0551dba00a221dc00502c62b0a21bc1cd2ac10f261668b4a86430c841898a04867f2d342e68b42841f29ec01389ae83d315543aa8055004e1f5208ac3a90b59042ea598b8708ce2e72050c115067e042c162832f04aa028208ac005067e159c107800d0c7e04542da88430aa1045608582c5065e0954b608ecd041e042c162832f04aa532c17782f1022a3b04966411580660b1419f856702160cbc12a93630bca16e421b8115037200cc12a843b06220c9c0a2816703d24f8422041e98066095421d94cb1db6002c1e481e923ba26fa21dc4a30d4249b21e4d669079249b42d386a082e338ec8038eda822b532c01981710d1e1124842884b023e0454441926c82e305c40b3814302923b6a21bc2c502160cbc12a94cb05de0cfc10784b126d90cfe08582c5065e0954ab0420f82160b1419782552ac2532c2b395448217083c08582c5065e095419f8b1506110cfe3278372849f07c4450420f841e042c162832f04aa26cc3478663039a070a107c2c5065e0954107935d06e5083e162832f04aa083c8fb8372841f0b141978255049e0b1419782550bc2146c00695f305de083c9b59522841f00142a094bc8217001408585790b6a083c006855f1d8a1542107c005021615e4006855f0b6a1544738926f0cca083c374946105d20b94ac2864f1f0d083e002810b0af200342af85b50aa21994107868a85d7279c16489be841f00140858579001a157c2da820f0aa1093e30f81c2827353c4663896c8217042c09c820f8c3e0b141978255038733fc3838d808273042c9aa8541058a0cbc12a8397027257cc310868b27723e04b5892488273150419f8ef48217) (ReplayFast.packedGroup 6 0xc5c4e047e39832309c3598c228f1b27e41918b8a81ff1e3448740fd81fa03fa3c6c30512e103fe60f80ff17f91de60e782648dbb0d341998255866a1eba07ec0fd04a913fe2f184288503017c4e042318aa20c32059c74f0502076c11891972a52151c05982c70f0e00243fe87e309fd08c60ed85770e9e4b34117832e83b70a0405982c70ffa1d3c36386dd03b61e8411846dd8d921b0c363828101661ff43a781db058e494c11842f3850202cc3fe87870e9e0bcc9ab864f26c21de441886dc8ef30b1c00484ff95d208c2179c28101660b1c3fe874f0d8e072c27f823085030bcc14044ff8f0e002457487ef23ad0a062e480b30ffa1d3c14081db8e9e187c2b787870016076a27cca0300be2eb2179c2ed01660b1c04b40b389f20cbc1798db90ffa314411c8d5701661b0c36487a109f913e61b08d8085e71d3c2bb86c70bd613fc9669516816713d405986c709fe1de2059c8990f0e13d427c80b30ffa1eec2b781c10c4e0c0c8eb82f326620b54117817902d200cc17486071b32227c0c088f71012060418884d70f1a279a44fd27b0f5d226e3508daa91331eec17087fd05e64cc2096c579025921a610896509023009c4df480182320d42375c14905b211020f9c1f310011abe5a4805f13cd19fe4b6805f121d149621f85be87570bcc35742bb8d9a24d40f9c51d102105b6077800d00aa05b43558fdf13ce2d2c43488990576017c555867f1686299c418851b0dc603544a9416d8a0a0c440f9805f155619fc1d58bb515061a540b68b95109e1e04295852508d62e243758b9e909f141442743ab80be00cc1889009282a18c45a787810f060eac39f812b27ea466457241f38622280c0f98a0690d301544f388691689226602a805f14ce00cc1888b4b09be3ecc31895810f021e0c1d5813d09961cfc0958679058e0b340dc816700fa2b3a434c05500be299c18888691696137c7d990030c6256043bf87810f0613a426484cb0ec63d5c39f843d0cea182435c48979d221dfc3938fbb24361304856486980aa017c0718a6690a715ec27b438585f20e122bdc2d90cc601dc2bd483ba71226140b3457b829256d405644018232097a1bbc0ef001a02e412f4353804e06044d44229844e008a03bc055006606e403b8fd90452052433182e1001a02b41a981e1041602e409281c286a703bc80c80ad0416097a114c07703df198c685414b85c22c240f7407780aa00cc0dc82e100ee01f4114814b06a6091c176857b29962cec31f8eae829708a4195805500660b8479481b900ee01f4077800d20b61aac32f80dd05d21a3c68386030ae618fc0a5901304a6100424483768803214c214940a84530cac02a803305c23ca400685370a8e08a4329835320b61afc32f82e90bf6341c3258355093236aa1a9c055006606e403e82e1069636641a982bf177609b408b883b10d2080a136c26d18fd07be20081ee8deb0b8434645219652059446444a7922e25941b78966820336841d68daa80bb01748f440ff81fe2fea07ec10101f909565ab8c7481df225c07786f5094e09540b28521111e1b1c2b395b31d3d14861888327111e1b1c2b38e9f05b20b8429089be912f1bd412a828e91271b1c079489199d232b41538d6281df129c0b284a704aa015407781f1132618aa077c6f504aa0a3c25388910d8e159c74f868305b20b84172911701dd224637a8255111f33fc65d82a71b79223617c8709934a06044e046f582c2129a148ccff1b7a0a446b74521a70618aa253c32b01410dde32f80330a421aac82d82e92186556205ac03100aa0ddc25386f50e1202d4012c027004a2e9220bc41720c10a3e1478cba911714ec18747f382c203ce0798d090fe63752443ce011a360a9c66748839b8234341488de08fe70a9c661479188ee11ec4b64765830228021bfc37f173a11bc4b6437f890611ac4b4435b86224b9401243558066042c0c0803306b60d542338a8e86b711f42358a8a86ab00cc551818117390d4e0c090dc85a7009c16941cb8fde3a320c0c03300de072c01383111fbe5b8c51c406f83963f7c1bf8027062201bcb718a3e80df01bc0e581810cc6009c188876506660d5c3a48f751c5640745198a150c8a56b20c0c181004e0c443b289d08303072c037837f004e0c441648355147e220c3a48f751c560604519406f804e1fcc1a9879106fe0d4c44386a50fe6072c013800d0622137c1ad89d111061d247ba8e2b0a5228cc2818099200258ec07b806f0ba1221e013834d06222f2c1ad8a3e8fe7072c7ef81cb05aa1fcc43fc2cb1b011fce01383110eca28f21bfc1cb004e0c441bf8fdf27fe221c51e4791939a0b2443f4743ad6201921bfc1cb05b2198c282831106661e441ab84ed0e863d5c88a86ba86a73f7c0e5c333004e1fcc4fa888b0d5600cc1a687e90a0a0c441a989bf05d654d47b381cb1bce3da44f789ed098a05a4ac293b30b9a27aa1a9c0270fe627d41a9888b05c200cc1a687e90a0a0c44446862706fd22360138ee313d2137490a488b80660d343f48027062227dc443c3332cd51fce1a98033069a1fa401383110fe61d944fb47f380660d343f480270622055c4f784d70fe50d4e013834d00660c4444387e913e6137c165888b09960ccc7c6835291170b2c019834d0fd2137c013800d06223c6c4f78333242a0d4c281874913d6))) (q (ReplayFast.packedGroup 6 0x8437b44338a46243c2198021015e1a941dc87db021202644a944338a4603fa180c339060110260d5867e880f1dbc48780a913f50f26331868e8707204415c437b8a861b9a037c91d00de247a1afc83f07922b3a15cc28115bd0ace1938a012afe27ea105c859047238746e9829319b105a66ac8cad0526358a057c05112e5005e0b484f301ba3c3c28a8517002e05f479b81b50566197c01982b9041615bc8a7843d06be1eec9cf881b1cf256cc7ef838327a210cc75b840706f6247418b80ae880f10241f9435f8cbe0acc105843d02d2145428b914f002e05f427980dd05723c3c79b81b500660d7c1308e790706394c2038027086610244b8443da89a143a219c52f01f910260138967094e17341918dec880f005c0be816909e6037428a82b900660d7c1308f0f1cf2197c0da838304163f7c29782e10d1e513407e890c8707113c04a957686f728144d5890f13f611ec2e686d51fb63692057cc0b015e31021afc1690a2a005c0be82b30416465c27984f5036a00cc56a830c8417005c0b484f31e1e145c0da803304ca10cc1154169802e05f4159800d006614c40b482650456023cad8835f0572082c29285d286bf08ac132865f282e18fc2a5905b2da6102417e420bab62005c01981690456490473c4169ab62197c0b4868f0a62082c0ad93fc84b71aac1c1420b8566197c0b4868f002e05f4a30843c815f362c6c48c73015e36120b4c2b30ade14c400b817d1e6e06d4006865f0066170c12d859d0416169c35f853d06be098401f8e2706f6127420484fd02d206744c08407004e5b1c4528bc9150a11a448e440790c231fa1bdd24101910d7e535843f05f9096e159856f001a1a1c298801702fa197c01993c90f7620742a086bf1da629ac47d8e5282fb00cc46f401784b605f41bd8531036a0fd424e8f630d3e00cc00b800d056618f432f92670dee3cbc1af88e926b60f5c1b881651085096e32f9267056600349208f630c7a175a0bec37b0a6200cc00b817d04b6166420385d385fa416a2cccf632da641e20bec6ab06f605f432f868f01ba3cbc6a4437b89e61c0406e417d856600cc0be837b0c7e10f617093c882fb14c415980170cbe499c0da800d006605f47b195170bb6150430186be82fb44ac343882b06e218f4254914f093a160c1eb40178cbe499c159800d006605f428c83710c7a1ef426683f5108620bc1708016869b3eec21e42b3836a4134919800d00660acc109859d0b461afc1a685c10b6a08aa1a6c00d24660acc2ce85a30d7e170c8268213133e00cc2b986031f0e490417b8f6304550ace1a6904d246600cc16c86ab01ba3cbc75b8f6f154e14dc29c82650456180c39d92410566211a1a6c65f246616842cd800d0b32170c35f85dd0b4e267c7228f63006608ac1a682608ab3207c01388b289df218401388408867023c17b8e212b290d369cf96c9246509663bf88c28467013c011406f869a01bc5ee869880df238c037802710a2246a037c4ef001a245c0a8866309aa009c803834311ea016416c870f088204cc48a86bd119e244a028c8e104660964028806f06522582037c8e100de08cc4a9805180be00cc02881b884b32384119805f00de1ac412c8051065e214c0b6425980de254c119869511c2096448b805f06220154491816b0ba6255c42787250f021f1c7d8954f098a130c26e818f220e255421985f129862562119c06f11c2243c028890c80df2384006834d004e01bc34c814504662474428891b11b6245448690070cc60b64068817f015a13bc48b80050ab2244a46dc027121a2384037834d0d32009c119891d10a2246c006870f09de245a119c8e100de0d3434c8027001a0c444718233122a0cd43fd835712361d2438788da84672384037834d0d32238c80380d106561a940bc86d908622504b76846b0be6245c3c9861501321fbc28e92f11046172473a87a10465238e013890c91c300cc36c8bbb12311d7633182d90292140426b8e2b0f023994a6b875d0955236e8ac891691b3009c34b8a1510aa283a287d12b0d1d02c605880550a1e0ca444b48d5957a286c054891891a328f402f8bf4919b344c69487318ce63482058c5bb0162345c02a460d888618346c6823b19f5110e6c3823b19e902c628783290ad602c4221450f8bd601521bac5110a1e28da058d19d231601546b888cd01dd019e2b391f7161e3b64058402d87620dd40168066885b1e84398842c919b06ccb1e48af8066146479945c78b7622ba063c0fb018d074e0e981d50016171a44bc8971ae11cc639880092aad032e6c880cb18a1005e00b84a4912f08dc8ce929088bf0f7c22f833301c6225c0ca94bb0992543a465d4051af2131486848c786e2413442185fb0a89230e28189968dbb1194a6792748aab14dc2aa42bf8dba0afa460c46f166d0ace01f82b286430b2c5a9431f863e0c8232ac4670ca91fd643487f48a9f00342a748bd821e598a096c1c502590076036801c86f714741bd4029865600a245dcc2f04bd22de00688e8915f2ba402a42ad855a46420e3c1c70c3e11c2122c47b0489064616c81908ccf47f433344a5a522096a180c0e30bf21292132d20704c9026e04d830091532e0c0138a0a914f1d4c1828a068ef303143bc487d90fa2e22452ca13004e2e2a451cfdf169922860138bcc913f0c8c5714899939e) (q (ReplayFast.packedGroup 6 0x1eec3ca420b801a1d3491181430246237435b41e780ee189c0028013034e06cc0a3806d02ce3b44b58926b070a001c9a6875f03f1019603c81b300ee00143318949034e0524160857b0afe0cbc94580650c8a21b203cc14b00ee001401980792cf24e240e1407980ee00144c2815f299501de03b8055000a0b7c34887d50d16197427b843700aa1a443ea95f280ef079c03c80770e6d079e03c807701e501e627b8079039a19740b0868a80f301dc172888705da224427b800503ce099c6538ce3054e350a03bc07905ca416c27b80051d5a01dc07d820b278e55d425e800b04fe197434582c702d20972105c07701f601e4172905b000a3ab427b80330d221a2416382ad097a06e40b4c311064e00cc44282930d5d01de03b832f01de00147598ead048e00c203cc00510ae4f1c0b08690806336e46288da11aae00c404485b307f21c0a03bc00500ee13dc03c407786565abc03b40b38302095203bc077058e001419484f70166223482d8005065200cc29e83110cf60c9c15c92a1139102ce17287f280f33acc195875103a61f5c105883502d101de00284f70d161a4478e865d00ee4f1c1b3407782ce513464f82ed04fe0cac4008019094e0da2002c2e1000a01dc3488f1d02ce0854ab04077800a41fc28882e1001a0c440a580b300fa020c03c82dd01de01dc24c81792b660c9c028830729960bc430f82ed05ca038445d867f24225a0c011926d29c6120c3ec4307801a00cca26843d0ade1974184864b060d12660a580b300fa0cac16ec32f0fea1b1c3618795100620da059c00505c2454c58e8145028601dc76d80b32995052e1948059829e0152002c51105c2003402c800505ba126434086450a8a088402181db027601dc09181a70aaa59940a54499800a016432e8663039a1444170800d0d22168c2a4849909ea1b34a9f95f289330b8434885a7001a016432e8511000a168c2e885490ae6197c1948663039a133c019849b034e16a408b84992b22170453f45a9806635a43e38181293a2212251c6cb1d4d126e01983078946226a16ec00500b2197433181cd0a220b84006807d010601e40a586910b4608542e88ceb05b9052e00680330d02191436485450d8e04ec0918e690aaa128c0bd400582be016432e8663039a04ac002902f1ade0a1c6de40a180a2068498f400585c2016432f86630cba133c2698511001a00cc340884d044254fc44495290e9e15bc25a84b300aa094c03b85e90a760f5c0bc81a7000a39a496c93db00a2126c07e40598a220b840198d070d161a3c8aa83070142052c0af8155029e015403b911b034e1354028931f00b210a444d414b82be0b8434785a3001a1444183868b0b5211c431f814f04a601dc10b817f029516a601e82e10d1e168c0068511060e14ec3458547118a12cc2d4814f04a601dc10b81a7000a389c71043079a0e0b8434591550a22003493586c90a8a1b1c91683072446048c39681a7023a01dc87a874c8e5b1554710430785c21a2c36186c70a2200342a286c91a0e4554935872d00f210f409d88bb02460c1a396cd0705c21a2c8aa926b2d62055419586c703b622ec80c8b3a8c931904324847087fb0ff46c346e7939e017c5764639aa4648b2142c0b3050a0bb431c46bf8aa2222a309ca5103022b8a290c0330eca1dca220c03328490a4e95089ee8473401c1a1866305b205e40a284d50882112c38784b3106501367aa8521139900b62bb82930c720b9443486e710de184c11c8d4d1a56353c60383f903fa0134016436b8ede280a167c311004e00842e982cf0d7d0a4e42e872d05260daa374c6e915d112de25b961e8e7712dc38846e98fde48b2222c14510750e9e3028e1286b70cac1ad437380660b4c15c435b86e6158474f81c2824b049417292fb0dd1016602c91a3088a0e9a057c73b1d5901460288027015d0b3e1ad816b059d1dbe01989830ede281a2e9ca030ba62e9a02ec05d09a91f1e3b98477041d1ef62508af709450c8619089e68edf4334500473b8b4e3a62394c03314021c060b68a048dab00cc5d6816d17950a161428d648c7302cc31c93308ba7009c019831109f2174c54146a18e5228ba16ec03309461a84441425d806606e20a6c14d126d08be5ca80271439053e0a780cd0daa0bb46a5414f865e0d8404b40cd8daa02cc2bb832f06c20b741178b2d019a1b5419782dd18a208bc1b080b30ffe1a4412e40cd819a0bb4142814f19610a16380829f050a35b2380ccb9050e32ba31cc85d053e0dae6158ca884bb034c12e8e1c845f0cbc39d822e85bb0cbc11785770166003441487b70a6e14e416e87012a46034e596836b0c7218dc0698a3a8e77146c1814701816636f2373c2a9040e074a36ac32f06c20b1235fc03315022a0c4d590990e3519fe04a808b117519be337861b153517763248641013211c22e9d2e517590146028891e8b3336e46dd860b1b5514f656f802713950eae35282e705da0eaa288c2e11e51041605385111cc6466c1b781048a4b20642f18aae8a1f14640198f29001e18f437b41c58382071411544a789a620dc41281668887110c623446988de12045c1443f9c8e1ba4219c5b50a8503fe07f8409037103fe29180ff087e10cc48b443f887e25cc4b78409124a243c4589022887f14644878523015e1f6c4a984f71292052431e86432342) (ReplayFast.packedGroup 6 0x33fc14d8cba806b05946c0803904a61ff46de829f0072467412987fd006a059465d8097065e0bc415d40398112314201ac165011202b401a8c57007230cc0d8829d038631c201cc03500aa00e40a7403580aa00d405887fd0fea15dc6de81190ff258f431c87890652034a058c0b103520152058c1650162108c21081cd2ac21cecaf941cd82ca070e36382c4835302b46a54169806a022c1194129815a3ba412640b580aa0dcc16982cd0da9007e056801e8113022404e80ad1dd202d2075c00505c502d6044809d015a0932044c169011204a47568039269a02740a7803302be06a40b28d8101d612f41fc8dbd016a32ea0d4c09d0072053c0af8129269a03bc70e8cd9053e05c60b28d8082d302b401c8129269a358c0af8165195a0a7c6c04129815a355c04e82090072053c69b826918fe099c0948d98829f1df4066412980aa00cc0d08113037103ae705829f19a103360568db9062a3142033c6c700cd02b60568161019902b605682ed048e0a3a066c0ad05da091c0e14031801200c2056c0cd015a053c36483aa819b03340758361058a0332075c6cb0d8e3e8a066c005019a0bcc3ca80cd06524d840f240cd819a0bb41b095f2819b02b402a8329019902b6056824701d61c8c374832e81d70bb442b40b38a3e10b2056c2ed052102862e0860680f3396c90c4043858e010c00282c700860d7c05680a1029220eca6580b309721b241978078816705240b38033001a15b42588e9f0d8e17747ef83270372318c08c811f0d4e1e541f2884a8143010c05680a108c65582056c0270ba602b416680ea8143009c1af8149008600cc09580a12be602cc570815f056e07e2059c027059a0fa426f82b91a7a2912056c033004e174c16683e92b822b72050c0430fae0cac03cc02706be3f7c5dd83270daa05b416686128087009c6ed807906be05240508ead107637ec143829f1b9a33349e39497008637d452391fb26d22b845d9820502be1f8a050c0791bb6346414d80a1199901e66ed8079015a37ec3458287053e19746e681cd199902b60568d19269a4e240058646815b0a0c14d82431b9901e66ed84f7029220ec68c829b00f1028668c8ddb014200bc7ef835e8143009c02f815f183207fc5709183148901e63318fdf064e00bc01381491e7e56d41988d3b080501de66c8cdb0c12335a03acd8717da3632036c03305ae07bc8b0850e80cb43f420d87d080b33ca42a24031918a2ba2012c5bb0bcd007628c80330d3e06d4181882309490016012800500ee00c40a7857a800b001403b802502920b6441d8031003a00cc32286c706520bb445d871125290096018801d00ee00148c78edb05da0b94005905b269a016432286c706520cac01988bb19e210bc40780b307de279c09a802480b301dc002801d1db6002c9a682e520b6050c00982ed0062189c02c81b3065e0e1407780650d0e0cbc0778401272e2ca2032cedb0286463c200816680b3016412e803180ee00740028145006201d476d81a900264e5c0328165006618ac1c1406580ea06a400295b300ca01b4175816880cb05140d3800500ee007403a8edb0066463c0d4967911ba019419780ef0026006417680310c3e003435e91cf117501d603281a7028a007403b800d0cc6252416c95ef0ac2468429d8239015901960d38005065201dc3638645003a00c40a2803300ca198c4a482d9015a0d0c19581710e860bb433f9679106e0d42032c6c71db60cac17687ed117500c69a6844500160b6476d401d80ee00c42b7800503aa091c4c28eb3003a019416f832b00ea01e412e95b3014101e6187817904b901d6279861d279101b618895b3064d00c60328161051d007607d8077000a00747598ead0ade075412380ef0061007603282df05b2069c00e80770c4e001403c838500da1a1c9c18b28803b019403681a700ee1a0caac85f100ea0b64002938300ee1a1c00e8b2920b60cc403b868305be0014019853d026e1c240c0816b2a16064c56d903926f60d5203ac1e720b60ba409482e700ca01e416f832f06ed01b600681e700f201dc03282df000a261403a806d0aa204a421d832f01de02e411388ba83cf058403240eb826a2b7203cc0770d861b1c364864500ca1a1c002800d00f20cac3dd828f245a1e54911803d0e9a048c37186052d0605ea03cc0770c7a190c0328683000a00341b890790bae1b0c36386c9001a0ba4173832b0f7622ec27e94ef1c4e051c0a186290b7d019603b800d00ca197c34785610b861aacaac82e91e5e01e436488c7214901e603c806503660cbc07780770cbe1a3c2b08005001a170c17380fb01d63acc756803081d7019432f868f00ee158403c86ab1e5e00142d681b3065e03bc00685c305ce556445d80bf021e079c46280eb0c05079e032865f0d1e003403b85610b860b9c17480792b0e4dec1bb406580ca01e40d980770c4e00143af820b03ce0954126824f088a13cc27a8a7e84ab0cac0d98247034e5afc1c2424f83ce082c195800500ca01e40d98077049a11142b7858f069646cc184424d81de097a0f3c20b06560014032807903ce06cc03b8627001a4e7c12680bf0172050c46e82550ac2093c0d3838484ab06cc35f81a70695082e03c81b300ee00143dd832f0c8a1b2436386430c7a09541d5922f245a082a12ac07700f206cc19786c7000a))))) (q (q (q (ReplayFast.packedGroup 6 0x14333425d800a4a4212dc0052d790956002860084a700149a4424f800a098a126c00504c1091e00285b0848700143da4239800a099211bc005298d08ce00291fc84570014601420b800a2922104c005198908160028d0483ff001492a41f9800a45820f9c0050949079e002834e83cb001427541db800a1b420eac0051b09074e00286d2839b00146fc41cb800a08aa0e1c005061506c60028df0835300146974181800a0c320bfc0051be505b60028df482a700146fd414f800a321a065c00500aa032c3be80090b8e225a0a5c005112d032e00280cb00a904ce002823700a904a65c3805f13f10496013805f173903e61f1950c81df0014252841b045503ae019871e81c3001460e40d38bba0b8a066c363004e2b9456b8ae1152a2b6a02dc3a509aa016c2c540c184e222b205bc0050ba902d66d58da1075e3052058c0051b2102b6002924f1b1102ae0028d18812f0d1c05b40898a863e12037c06f123101e60138a0e80cf0ea48aa4051804e2822026c0051bed00760029349105e0072021c0050a324d244179290807b009c7ef890c8073001476e4035800a110a019c0051ae100b60028236803f0014367401b800a032a009cec129350016026800500360cac00d80550026019c00f89ab0a422a1442887af1fbe0d4a00fc01b00aa004c0c0832b0e51004e00d80550066009c0098311225200ba009c027003601540b6801306562a12009c01f1f661e0473290230f061cfc013801b02da137c009805500660c4469e812b06562ea41c583f30ea6466432c8ead00863efa00fc01b004e015400f4013804e006c02a8013003f0cac36a4013803603bc02a8013015a00cc18888bb013a030c195801f150a1dcc10784df00f24c7200fc01b00aa12bc0138033062205ac0c38f1f0e421e043e08fb3175e1bf431886b88037052c197802d006a00e40268051003600f43638775003e57cc14e82ef1866128c00287c30e62019c01380ab1729019e4db8181140501460b08038809b069c009401b815a4cc462b8d5b0eea006a01cc14b00720b940028035065e1a9400980ad001a00f436586c71dd236642b584bb087e069c16782be807b00d40664039806a052c19780cd0d8e215a01ac039006a1ff442b803902960cbc01a87fd0aee12fc016803f02a61edc29c880f05ca09fc00280e11fbe0b3c15f8d98806b00d40d44039805a052c19786a503e500d6016814b0aba052c19786c7233a004c056889305ca221c087826c805b052c19786a5005a00d48ce8039191e224a01cc02d006a10840a5832f0d8e004c060851f0d4a12dc76c4035805a052c19786a5126a1ff40d4402d8252004c0a5832f0aee3df43528035019a076c0a7877510ae0bbc20b8121034e03e2009c039002601541b08329058a0332009c039015a00cc18881b9000a004c193802d065e05e4352803d009a0dac3f792f1185e1b1c7ce91fb02c2102c2038c56809b00cc0dc8005007a13e4016832f0d4a05e41888013064e01440a28039015a0b1c19082cd0686401c0bf8373061e034409982b3000a02b40068088807b00f4016832f0d4a00cc0dc81790622004c1938051028a001401c80ad001a013403382c706420b4c1a1900702fe04cc18780d12afe2874044c51f099a30bc0e586cc80cf01340098051005a00f41978311006606e41938005007202b499492a10e921a847ba87ef2ace54dc6178a1d14221b1c7c0404d8026014401e8311051100f6016832f0d4a00cc0dc81790622004c1938005007202b42308a0114720b2c99486590e8a1cfc7e78a2d0fde4bc461786c71f3a47ec0b0840b11aa315a016c32b062200cc0dc8013064e00140168a01146a28dcb258a38805b0c4401981b900260c9c0028701007a0b2c016403d862200cc0dc8013064e001401e8311006606e40098327000a01343a987fb1409013618883bd02d900f6501802d91a21f845e54013806606e40a28039006a02b400686ab1dfe00f401684411316446cb79812525f6059c009801901d638e40e88542805b3bfc35580ad1316446cb798735024a074c3ad802d04260a1201ec1290073052c01c82530ffa4674197963d0d4a24d201cc039029600cc0dc8005006a00f40b0835b233e08841b98d80807b052c01c803d017a019c01981b9000a013428d84b9149e10341958179280e13f201ec0670072001401e804d8656193a01ed25700ce052c01981b9015a00f477f8edb131500f601a814b006606e40a2803d02ce495c7e1806700720014056831100a20c9c044808b0336068499284f30d924d8485a830f038e3b6c2b08b1d05522ca4373804d057a14f2044c311064e00d40a28167058e001401980970662022450e8a030dae28d204bc0ef028a02b4006850b034a13d41e1408986220c9c01983310112280450d8a391e822202044c33106220c9c01a814502ce0b1c04b8b1d055e18ac04440979db60a3a044c2810dae271201ed2571f86019c01c814b006606e40a28005006a0034188803d02c222f4911835b233e142c25982210e2e14f415c85750662096c1b986d72926332a033c039029600cc0dc800500ce02240b0888e811300d4019835b233e088405a86e72a0e15d2033c32b0073052c01981b9065e58f40bc86a50a3e00e4366840f0d8900e60a58033037205e40028067035100d60af8171006a) (q (ReplayFast.packedGroup 6 0x7402180792a6e1e143cc80890be24122044c347213d010e0198043034e1022021c0330a12042c00e80fb0d5605e41a381ab034a06a4adf813909f205343de80430fd600cc09289fc808700cc1a386ed0cd2199426781ab2b7e13e407086ab0086114415b84f10b8a1e8404484a90506448431387571011053601995bf09f2164c06885f10fd6185c3ce8f750e2654dc0838a01173a029c02182b6825300cc4f3410b821606ac88d866b0479042e0d380330a46007426e805f068e391ca1285f11d56042ca7891ff0f0a1e648248a03028a4b82085c3471c8e17c400e8079282a1e143cc904880f356cc0138eff13e5010e0bc83e6803b0074013804328c9003e006800e808701e40d58079008606d4019865b0d2e00cc00e8acd004e27a408582cb10f9042e00e8027100a0c4c16e82c9015301b403540798066010c00e80270db201e40a6887d0bea02a434b88d9153228343bf88c314120c4c16e8645035902a6019801d004e053443e80790086069c32d8319058202a44f4801d004e2014387939b1419010e00e804300f2014619a893f1092130c2728de6808700cc00e8027008624440d796e30d2d010e019801d03562d4434b401d8066007432d81b500a10076019801d14f206ac028401d806603544fc818d003a21c45a08fdf04050076019801d05ba27e45c5851300862e1406a816b00a21c943938f1f1eae3eec0c38719030a02745c0812b1dce189c35d86b909d2172483380a908d244ea00ec03300a2010c5c28515031a03ec44a88b710fa04a45c6899f04a6007496e85670c8218b42f1854b0939010e019818d00a2010c5c4801704062e344fc810b0066132c2618b4109ee189c6874043808600cc26d89f902d640c45c54043806604a45c689f902d60144021832d1701010e28c825304c20fd402141298cb2042e0198fc113f101460198b4100663f7c5c681290d2e01e44fc820300a21a4c44e4051806601e4094869713f2141c44a8a990efe14ac715845b021604e40288b8507c6561441891d90aa10536546807881bf140419a84d701bd01e60198079170d04de54c93ca819b4e340a48b16815300cc454406b80d600cc29e80a9004e0bac4e88335029a04dc0c889091eda41d42c880d50efe27144e688cb1c5654dc06689ce832300cc0a6813700d602a401382eb13a214f41ae8a990bea1dfc42a88c3203a11644e4414d857a00cc054802705d6274419a806b0a7a3a544e6947f05a60d62066c9c32a8e2722054c2bd1fbe00cc4e0806b0572291429e8ae501522b3c0198339113a13a428381490cc62a643bf85290982130c26e86a915ae419456d40a9806601ac15c8a450a7a2704572876115c101ae066803300d602a401381b5126e05340d58a450066009c98890fd15c505362458491006602a4035802715b617cc0da814d126e1b6430280d9189a451c63d40cd819a00cc035802721fa2b8c01980a900d6009c0da893703564c4452240cd806601ac01381b5126e02a40668ad903563e8452240cd806602a40358027090e2b6c0668ae1036a24dc0d58a45159e3404331819105b20cc49c640cd806601ac01380a90db219c41048ad9090e0332104c0330ce216bc035802727e205b4150803300d6009c0da8937014e31a41f78ad704122b741158e06841314640da82f4815300cc035802715ca01ac01980271fbe2b3a035c2e70152271417689cd05de27441048e4500d636ca177c033015227144e081b51212148c9f7901b2482271a176c033015227144e08523002e49044e881b5138e242480d93ee81530bbc01982ed13a20b9c0be85c9133e159c1ae847b015218b42ec85f10a8618547dc879f06621d2c0198017139a52044e042ed80660b9c28c82ed279e270c179847507de0d7417c89cd11d2272411583b685f300cc4e18a6313810bce17382ed12120bc624790fc85db0bb4177c1b512110bb64e382e70a321a940e985c920c502a607d83ef01520e62173c2e705d73f7c15e42e99562112a173c0331382273c4e883171d2506a6019885b140904a60198128815b02b40d442e5806611bc4fe42e380664a8a150c0330542009c44f42a180662262055c2a101550b7e01980ff062e247216ec0330f1a0c5c45242cf806606e2166cdd10516335a150c2a305423372055cd2901560a9465242c580662d32160c3350bea0d64604874909ca306a15ec03305f226fa15dc149028609fa15bc03313f6017c1fb42b380660c7a157c0f91d4a5372028c033293a11dc23e8050847b00cc3f440b3816606ce19b948281670ccc01389f709be02cc4e894ff28ea2a5a059c2d510fd00c601c814b0062146c2164031829602cc018878681435bcc1a380a101c1032e2a481da806706cc0194055816e04ca019c033019604cc02a40338066032c01c80548067032c8c58032826702c411e8db8806700cc02a40cb81962b54099919d01950ab6026816d0c12073203ac2351aa500160028074855300141fe41c5800a0712153c0050c190a76002875c853700142924293800a1de2118c00504610a4600285bc851b001440c4289800a2052143c00511d90a1600291c6801f0014007423f800a08fa141c0050771042600281088503001437b4271800a0a32136c005108d09a6002862284cf00141ee4265800a2112131c005148d0986002882a84bf) (ReplayFast.packedGroup 6 0xd7a190c033064103fe01980fe86ef00cc2774373806615621b5c03311dd0da6019855a86cf00cc3a943658066229a107c033041d0d8e019877286c300cc3c8435d80660dfa19fc033067d0d6e01983f6857f00cc15f435980661eba1abc03311e10d560198bc886a700cc5424131806604c21a8c0330d310d3e01987a4869b00cc47c434b80660fc21a3c03312510cbe019939485ff00cc17f432d80664c52195c03310590ca60198b4e864f00cc43b431f806621ca18ec03310e90c560198b98862300cc5c7430f80662d0a186c03317250c2e0198952860f00cc4b34303806627f2180c03317450be60198a7c85eb00cc5a242f380662e72177c03317550bb60198ba485d700cc5d742e980662e5a173c03314010b7601989fa85a700cc50242c18066281a15ec03311710ae601989aa853f00cc540427b8066299a132c033069509160198bb0846f043c064421b806606040e1827b0695071e594821b00d506e611b8e1480df00cc07f802700dd069630f82bb038e160c26a41a380661aba0cac0330719064e0198a0700be2ec20c3c51d0c8a076a0c1c07f003904e623e801c81b70f6c00e40c184ba006c761803880c303040da8061034a0302030c0db004e246c8a680db004e246c03081390372061c2238dbb0bea065451e413981b603541998c8b01b6009c19981b9030e111c6ff85f51c8e28f2030c0c10372061c92080330326036c013891b018204e423d81ab136e035463a932f00c200740d1836f0d421454a37938102aa4e42030c0db004e246c0c181930b1a04e423d80c1035626dc199824500c2035463a932f0372061c1cd9097260509161dd8c0f0487020c00e41938066060c06d8027123603040dc81872a7a00742408da3035626dc06a8c75265e064c09c81a306de0ec4350869d181d068e00e848118ea09146cd921304c9064e06081b92482061a0c1c0c10372061c920806b01b6009c48d80c10372061c09c847b035626dc19981830916064c7ac8da302ca0564b468d7703f634c20c9c0c101b6009c0dc8187123604e423d81ab136e035403583330306122c63a932f1b2a0e6c0c9806126064ccc28a85891d6a468443283eb0345064e0dc81870182036c013891b00d604e423d81ab136e0ccc0c1848b0736035463a959d188e590c60782432715060e00e844d286d05368cd8ced053e577a060c14d0372061c06d8027032626dc06088c3058204e43518a3a818300cc06d8027032626dc3bf8f49057203045e5880d17a9030606d802701820cd45ea40c181b6009c4f9803301b6009c0c989b708f205e40a681b9030e03048038343050a09e40c186f100921a820c9c03301b6009c0a6833303260d5c15e8bcb05821dfc54c8bd4858300cc28280db004e0304461901d1c562b2c09c801d0d42566c48d419381b60ccc0dc81870e821d247488f75118640740c9813928da007215ec0330d4a053406d802701820af43508313050627cc04c8108857b036c715878b0e964e6ca3342b981b6009c0dc818701d2401c4f94195868a27ca0c9c195032613147c542a18dc21b7c26191a8841711944a641b981b6009c0dc843104162cc451e822f860213b40c2420b9142036a104c0d12dd106e606d8027037226dc2188b310be25bca0dcc0db004e26dc0d2822f054206e40a680db004e082c2498139119e082451e420b81b6009c150845b029a10c423c849f0a3e0c64ab2820b14790a8601981b9029a10c406d8bcb06ca234419a88cf2a2204e43e584931eea55ac23c422f806606940a680db004e26dc21880c108d60e9c70981270141082e3d885c904a50826019834702f21a7c235843101b6009c1f783df04164bc435091450efe1d8c5de89f28373053406d801d0086119426e88d1066a1b7492c852c834b036c01381ab136d036e01981a512de036c0dc8a82840705ac2839039031e131426491770a4d036e01980db045e4ab45da8187140605ac0c2c0e30602235c36d84e90e4e131c1a640db806606944b781b500660824541818501b605348a2877f1532080a06dc033030a082454181a512de280c06086a10572007415e814d0a0e14ac5a5877f01b60a8215ec033034a25bc15c801d091a425c35040db891a0e6c236866b01b50ae60198b4b1fbe00cc0d2896f036a053426e81851406141c293877f04122a0c150ca99176906161508185003a11f40a641858066116c0d2896f140603041cd82a1029a141c23b81392986061403f96e12b361e041ea85790d4239941b6856309ae12ac2d5920316950a8601981a5036a25ba104c033034a25bc0dcc1af09f1069601981a509f203ec0dc41a5806603ec50181a50412061c06c85f7205204e41178bb50c0a2da438587931182041c79c861500c202742c685c905420074b14876b03561cacb728a828543145c24883d919222aa4174422f80660c72104c033140606ac541924102723e84101c31d1769069623d848102720646722801c830f00cc5138027173d06160198027018259f44618e2b203a25bc09c86a12b3600720a6c033165504e6019822e824b0f8c432801c82171a940e940e1919201aa044d03300d501e60199456808702249f180e100f21f7402140e1a0be022203cc0790113010c013810b0c6901e60d3804300f2148c00e80890b2611f493087850f32185ca1085568113))) (q (ReplayFast.packedGroup 6 0x1940b394e102860aec0144065806607040238571229e3a6c918858f007612ec032808304a609343208b1d202202342e095010115023601980470ae2453c74d9231007612ec0328c9903d5022ea3c86488107020c0458236810700c40ad858f040e12ec64c80652022070498280830032042476b811d0191020e01880230172023404892f10a9e0e7426a858103d500a6014802280cb12ec32081c1006212a41ce858f0bb215341258cbb0162355c0328207052e3602032c21f1a6e265413585811b75015633484d48077011c2b892311cd602d2019c03b006615c48a78e9b2462020c2c74033a48600ec01880651cd615b48588ebb00fe020c1e6901100d6003405b85d90066425c0cf80551a3d02de018807f04d9019600f934702be3e7202acde30402383a018c14b021600c403280b6806302dc018805501fe03acb1e40ff8d4a00c402a814b039603fc2e283b709f903fe01881cb029606a205bc0ff0063015405b8ad5006202de09b825c80ab015412e80b700aa00c613d814b238a00c405ac6a503b5015613d8055124e007408c811d016902de05b827a80ab09ec0cd80550b36167c88e80eb0ee1015613d919d00aa03ac13d405580aa0bac11d405584f6066c2af85490382015211dc14b102d066e13d819b023a046411d892708420e44020856916060e74405814b0616205a11dc19b023204740ebc3db003a075c11d838d181d08ee1d683b31819075e1ed8307003907560ea823b1889066e0cd80ff829603fc13d419b84f615ac0cd81d7033609ec12e82e909264712174c36104f5066e00e827b0ad61fbc1748e991b6636841d88c14833306640cd43079b4630441d78d9c85d700fc02a41d78102075a174c07d03ad0676209949a8337066c0ce850a858b0cb401391bc83eb347c0fa8d3e85130fb4188427b8296042a0d9c30308d60b9a0d4c6a50fed067e01e830708f6009c496835a830b11bc23d827b004e0c420a5c14b030a027400d41858296027401c814b013a147c8e2825c8297314428f814b100e015209bc03f0511034e06682c1064602c2066c1b3004e0dfc1b380cd05d606a41a980d3116a0072069c1b3004e033417581a906a60dfc1b380d32a5a3ec2069c1b3004e03340d4835306fe0d9c162814907b2198c0b584c30db60f0a066c1b3004e0334174813706aa034c089d0290079034e1bf813701a60d52066c0cd07b20dfc1b98517030a0d4c08994c31c9e4c340cd819f0bca0eea089c113007a0334248837f06ce0d542f9846f074d06161bf8367036605ac09b83550be6061209bc0cd07b206cc01382c50cc605248324113819a0dfc1ee83552986393c087811323da349483340cd836a03341bf8367153206ac1a940cd807a0dfc1b385f5003a120406683550f2618542e481ab06fe0d9c0d9802706a63e8409b82e9013a419a066c01d07b20dfc1b381b3004e10c40da803d107a165c03582c50cc60b5c0d580cd06a60cc468043dd86fe034e1b385f3035e034a1ecc3dd007a0dfc0d9836700c219641ec8fc106a50f660d9802707b206ac17543dd8366009c1ec81b505d50f661bf836700c206cc02f850706a654b490f43d78c66419a1bfc1b3004e0dfa1dec2c900d50c66245801c836706cc4fa42d3836a00f20d9c1b3007a069c1a981b5146e0c6400e8635116a0d9a0d9c1b3063218d41b383bd003a12040d583530cc60b647b6879305a50ef618c801d146e54dc3c2879908fe06cc33182d90c6a0d9c169d1650d1d06ce169863506ce06cc01e806106322c3400e41b380c218d41b382d3036a069c51b81b306a50c6631a836705a60c641a98337077a01841eb803d036a28dc273948087af0b4c31a831906a60d9c07d82cf1c8a406c50f835508f6122c6d543bd85a618d41b3831906a6052433183bd007a406c1e1d06506a90ef6331831906a605241698373036a28dc1de8a312b36419450f845f06a90ef60da8a3706320d4c31a836705a617d442a4319835628dc18c80610c6a0d9c54682d2863306ac51b81a7007a052431a836705a6198c832831906a90eee26a90652b8508ee11d8cf2877308cc138427b88f611bc50b42218442467c03542199352009c13d40e1843203821dbc179059d0eae1a9832505710e9615980b08733154c6d6438d9b360ec46d1436182421f1412e435191a6009c098431387ae0072179c2f3004e2892075d18b01d50c2e27985b70a9217b216fc5b900790b0e0bf860b0399061e0bf816d075a075207fc82f03e501be1ec801c80af08e49b381f280a30e6c00e403d807a0c2c07f403d80ae009c028803d123e1ddc0d5903d06a1015e013803d05be015c013890d007a247c189806e815316342c9953d003901be01387cf00a201bc961835080df0b2c16480a900c1015e0d58051861601bc1c686a5061603fc013891f123201441a8877710aa061c48b405182f20e34352830b01fe009c48f89190f9e0514486866305b2401c1a182c30386015c99d87770e1e0cd402883611bb90e36030830b01fe0b2c013891f0cb2246426f86a5066a1eb478d902d122e189c28e81da86173f7c01e830a86c34e6c48b430786c20c3424183068717013c01d827085f30be401389b082fb05f44cf85671f7210cc84f43859456009c18040d3845e0d4a019c03301a50e0e01987c686ff00cc451435f8066) (q (ReplayFast.packedGroup 6 0xbbc431801d18c601fc94480450f5102a604880a705e6141c0648385067202a44a184c52a5a14a2054ce910e561dfc3e683510541028e2ca80a2814f012c7ef80ff0122009c053830101520bbc09a82f1007a43f419e924108b6007408283148153012c01886a505064004006851901320a02053c0a701fe02a41a88605036a017c1bb80f48153012c178803d1eda3f043c9865900c243f44a4845b22c9029e07f852300be024417c8359005e0bc402f809105f214649e7802700be00f42fa832b00620074053806111d21c7c115834b1b41029e32c963509c2164c3cb873f0c4a3eaa02fc1ab00be012c04882f3014e010e021839b117d029e05a8027032602a401881950122017c179804b200e0d0c0bc86a504ce0a1406880ed04f2008c02482ed026a02dc01e809105e6009c186819f014e0414083801d0e1a1c541cd824721f61e7c1b690ff1e7102de018871e816b024402f82f32d9a012a054c04b00be3bfc05b4091809610c405480d5059e035c01380d501520b3c01e9029056e017c218835d01b2064c5b4870b213a00bc1918090815304c405480b500be044a098c5f70862219a054c04b1fbe02a2095c605039904862d3801c82333f7c1224113804e0da2054c0d5004e09140d380a9053d03fe064863b019903f600e84970079035e0a8866b26b21d9c27984fb29dd035606a81b5022501b6006806c81ab10c401380c90262181406b80d501f6036407a40d581aa032421880270262181401e84951c8a384c233801c81af035c075c1af0079035e02580d51c8a00743f5883d00c216342cb81ef00d503560258fdf004e0c540d580a9041d03267ef804a80fb01f401e40b7860a0332054c5f9045d028e054806a81231c7c066405d85c2231a025c02700960ca402e823d0346024410c830f013f2a6412c405d8096017406481af0431017604f8e45007a027c013805d061e40a419e82f48097027c02e8031004e012c130830f036a0cf401e902905e9012e04f8027047a068c10c80b505ea024418788c308ee1e143cc92b7007a5b842c6804b01a24424725404b804e01740d18219047a024418792b7007a230c3c1873f0f023c7c23b887b00960cc426284cb20f202dc0304091804e08f40d18219016a0bd404f805d00621fc4727803d01a2120c048409f80ba007404f821901ae00f406a84810146024411e40a381ae00f4051809f043201740188027063a09840be830f0662251a06bc1b50146027c10c816b003a01740188027047a02d426e901d05ea1dfc3c087830f0a1fc47488f1f0e7e1e6418780d700c202dc2658943031e09bc9d340d7804e055c43193ae8147027c10c801d004e0ca405180c9116a08f2064c02706520ce40b580c9092a123c18782f5032e038c26587aa819343f402e40a3813e086401383290672007402e803d1f42340445a830f05ea08f424390fc813f009c04f405d804e017404fc1ab03450276248801c80bb03340138219013a017401e9311013e0ca400b823c80bb027402e80a30432033401381b5047a02d46eb82f50652197c064877f1d22250c09e906481930c7471588c3275e566c187409d81460864013809d047a035c1a380eb128e0bd4920830e813b01740308219019a009c05a809f09be0bd401e80c90736123403f80d107aa114c727936b20e20c3a02ec0a304320334289801d01fa08f426e847d07c2132c02e80610c623c6202ec219014603f411e801d08fa13741f0813d0192034401380b505ea03346eb8329013a03fc2f894df0cbe007423e84dd019a144c013833f10be549c2c6806b00ba0fea07fc219019a03f411e80a3003a40743c2879908fa13741f0813d013a50d403583fb0256516a07ec01d01fa0276051821902d60334013803d2622035404f8481128e0ca443893c3047a0c3c393809d002e3eec3cc80d70fa60f5c17a40fd804e03ec1a340a38146009c10c83390652005c06b834701d60bd4920830f067e029c23d93f3238503ae2fb8a6c81af0184013858d0b26165400e806b2a7a0bd41a390291c8a0c3a051c02704320ce41948331047a391c05a809f0be20bd401e80d70b1a027c01e8027016a0bd406696e1003a137423e80a281af17c40668027063a08f40b7830f01ae137426b801d2b364eba06bc027047a03340b7830f0a2603240688e4f0272209a064c5070a521e143cc877f1d22027c01e8027019a375c19480b505ea0c7443883311c8e17c42fe80c908b611f423b801d061e01fc1cd92b92dc2527c1ea858d06fa158c1ff8270819317c4051405d80ba2132051c5070a521e143cc802721ca4acc4138615061e16342e480c309125b84214957d1d3208e204fc027019a375c194831f064e141c0b580d5090659f406b924510f6596c025877f0f0a027c0518331224613140a0813f0df21e6437981df1c8e1cbc39985f1104e18540de85b304e50246013887b06720ca4283852b0f061cfc3c08e650096131419890790122018205bc027016a0bd405b80b98b1a164cb70801c816f141c0b594a4816b11ac2fb80e3040502461988fb90cd6199433486570d3e00c41468671001a12a40e9801f0a3a189c32886790cea07e4163835f2cca408c38e408d80620422045c2a90099020e3058d7c80cb03f401dc121007900a60198047229e3a6c2b89231007612ec32081c10062) (ReplayFast.packedGroup 6 0xa414b8ef726ae42d48e98cd303620a2c6e7429785a612047c18e0d02aa097e8d091d283cb06440f041e387ca02420f0d14f03c214540f181e502c212ea0f2c571008e25d40f08ead03c60b840148b0b229e14544ca80f50a61078e0f089ff03c23ab42b8804712ea453c0f18e6b03ca1a4403041e58052033431886711d5a15c4023914f12ea07840f18e6b212e098c6f4831901ea0a5c14c88bf0c09078e28a8243163a12ec0b384d302863b6c3478297070e29020f0cead0ae2011c4ba824303c2018409082e10d2239ac22441e1805203341548029019a18c47568571008e25d412181c104de098409482d5163a39ac1cb81e1043e04c423b8e1483c307840f1855104a2079415a825e85530c5c0584029816e00a207bc68d01ee13520b6cdad02da1acc6d84023ab0e008a04ac24d012a0192063c08f018d01e6006804a8043008403c41b3804206ca150c0211a8d0a5e0108320852700841b5420d80420832146c0210b9500ae010802a844b008411240038042000a124c021060508460108a2283b300845164129804204a20d4c021146506960108982830300841604103804228e2052c0210571022e2b481a8810731c461381031c29007601080b7036e03342a085350106194c85a866103b21674006817b01160a4c2f88583062e0074214824d2afa044c11383030d82181415c801701c60b9c282820a803b076405b8083216a0b8405b81b70186076404190b50b3a05ec2c18585011639dc0708297003a120465a81d9016e020c85a859d02f6160c00e81b7049214d4330853f00ce02944f181a50301020e05b82a10af2020c0db82390422030a041c2a10af215f4857854103b2003429f8573016e084c146808305330084066832105320c5c9f383571c3d0a860bd80b7019a160434480610c6206e470d860f1c39076615480b703b206de0db80cc83b3008429a80b7018603140ec80cd00d608442bc8585011607dc18b848305ca490417342118042084405b80cd02f60a3406a857d062e120485794d50605084605b80cd216a0184318886b1b52054c2be8579062e0a8200ec0b700de0074108811310f10aa62148ead0471020e6bd80831aed0a86010848305ca4ba4173429f814e0364189407b807e49f2039c07b00e50a6e268815900dd0a36161804c80e701cc011428382421bd2140c12f00dd09ee053806e849715ac012824a84e7104c4ba42718af20452137c02105cd09b6192831b05cd09ae0e5842103e5098601082dc84b3023c93e425380420afa11bc0d5046d00ce00e803300dd091e04e853081f70f8c07d41bf8b1a048423f81bf2a6d0916028810508ad053622d91450f021e2c732874b029a041211dc1ef05be00ea11bc0a7003908be028806e845701bc98081388437188413f40fb80a2114a042c0fb0109081e07d8ac4829703ec0a5420381f6127a078c0fb01e1041e07d82ce807b041c01e4105820a00f2040c0810079060e0c1803c8187030c01e4201892a00f20f7c4890079045e08b803c823b047401e410f821e00f208fc11f0079039e073803c81d303a401e40bf817e00f205dc0bb0079069e0d3803c81cb039401e41b5836a109a0efc6ad0435030601880c0812f05e404b41db80620eaa0e9c0310c5901b6018806c804b00c401241cd8a060dd20dec031053506d601884fe835f00c417d41ad80621f9a0d4c0310bcd067e01883a4833700c41594197806217aa0cac0311071063e01887be82df00c42ec416b8062178a0afc0310bbd02161d4808482970ea4250414187520e2209fc3a9071d04f61d485ae803b0f4c00e413987aa007209bc381003904d6242801c82630f2c00e4119879a0072089c379003904261be801c820f124c00e4105891a007207fc3c7003903de1e0801c81eb0efc00e40818102007206cc59f0039035e2d2801c81ab166c00e40d38b420072064c3c5003902e61e7801c816b0f4400e407380e6007203dc07b003902a61cf801c814f0e7400e4091801a11c2013c30f004e27aa03fc315004e288202fc33b0655012e0188280805f0c6c0584021809601fc013802100be02d447a866301520334191809105f20cac053829f02920b64832801d09ba02e41a2802f27aa1baa05cc0cd280a1e047ab83592bfe539a05ac0270042017c05480cd014e0a7c02580611fbe40241ac40a980fe009c010805f06560264025407f8042017c38d80a9006201fa054c0270042017c38d8135014e0a7c8ea80cc80ff01fc013802100be04d4053829f0ef6189c0d6407f804e008402f8135014e0a7c26b850700961dec313863700c23f7c1c183590bea1f94413402f8a964f9a010c027014e012c03f81190042130c26283392dad008602580b50cc61b6403f81490152029c01780210646033441088b1004e0bb409a850d005e0c8c0668021095a12ac31381ad20ca0d3205ac3390db201fc05480610cb22a647cd8fc10f461f2c01e8f230172250c26286750cfa0a64017407f80fe02d43b08060816b01fc02581490152198c45a9065003901fe064807f004e034a03fc04b004e032415e807f05b2018484c80d480ff01fc05a806081ab0bbc04cc0310d4a026205acfb30f02399401380c9057a00c402586a520460bbc04cc09901ee042203fc0a700be0b3c06480310152012c3f88821004e0c5402581490152)))) (q (q (ReplayFast.packedGroup 6 0x16c13885790032014c0e7866d07c60104026823a80b7000402a404d84fa08c2012c03102d600aa002c087000a00ac02d841d048e00943558025010e0014015804d0bc2176c11f837a804b00140268125010e00ac0b580cd06a204ac0128e1280b701340028087005617842ed823f02e60dec02d4065834200ea02dc04d024a015e1a88dba809b0b4c00280870056178402680fb07c6014407380e50306019c037800104d6042420e857905fa0ee2026c005010e0064026808101b60004941826a809b021c002801900d6013400084291a9208dc8208060809b021c0028019047207cc0b5907b019a07dc0568025862e06ca00cc12728c215e40968d4900ae10a2002c031019a021c0128019009a0014092831b001631346d78235054e092c6a9404d810e009400c81951a9206bc2da80fb03e603945744019810e10a411c824d02f61ce43aa8018804b00c406685cf004a10a4554824d1b56013405c80650eaa0d0418d805a804b00c4066855f031e009409280b1005e002c03a8c4c810f030c01880cd010e024c2e7810f016200bc04a80fb0366092400580eb03b6038c63d818f18f1024e0498087018600c4066810f005e025601880cd0b9e36940c794dd0016369a049c087018600c406680bb021e00bc233824929ba17bc0c7802c810f030c0188087084206da043c087030e066c0614087810e10840c181d6810f030c05d817b0bde00b202dc51700b5019e0c1813880b709bc23e8125036500ae015842880af000445d4055820236ca029c579042a0452024c01b035e00e201ac03503aa0eb40ff4047804a0972020c3a301ce114a015c00104710066040803a802315a42b1817a801717dc1244007809204c407a81190002001c0358b29008e467a003c007009203f418c809d026203d408c8001002200ac16a8161001a03f418c809d01ea06ac93f820d02b6002c2b689950c361944326808d00aa1604020400b8a5e3b9c07989950c4209fc00c800b24fa067404d88ba805701840d5821d24fe083401584d30292051c853955900830d4464b402b82ce39ac4668263052a0a8c6404011802e0d4430281ab24fe08341298c8904ca0bfc68a40078056001c02040098cb209d2003c049005604640088391033a001c004805303764c7a029c413002246ac0ce80490232014c07a800100d6051426a800b163a086c1474011809204dc0338413005604c407a81190002015c0e38221022249f4158801107d64e6202bc049026e019c2098569005604c408c800103e608fc98f80571636111c35292f1011a071c2a8858700b5019e20982030055014e02481310232000459480010092046407a813103e21154023c2b1270500ae000811d009200f40238117020a04c408c8239047e07cc0e3907b03a60d4470c8c251a4e325c0158c6e80930004029811d0472019c02282690ad20504023800b04b60a3c024827e80a700041348053040d020e103814b01da4d2a020c00104d20102033c56904e500ae043802a80a7014c22d836d010617242b4816b12ea050402290111dce01843138066811f17d40c04083915e014a020c2390396010412c407195fa0922033c59322ae2d92029c00104d2014c2b4823903960104047927d008d014e4ba804100ad011e08e82390ad2015a011c1ab041a49fc0a7401d81b209ea009c4470405000e30281ea80033ab402381c103c201c40008413082a000c009801d007a01f4033824d20fe454c0a18228803b3ab417084110ae2011c014801d00ce12d40908308803b041c0a281c120fe454c0cc82430c5e052a009cead00060b840f08001082a104c2b886910b3a02bc12689ad04a1000e000845b00e2078401480cd06da0184318800302a60c5c13784df23fe1e043c18e6522ae535c08981a4800700a4029864e800300a4066800100c218c40098dbc8003004c75680010486048414184cf00dd000675682e103c2000400e80130ae2011c014813f0a36000c2a381b10186033424081b8800715c44d680908003004c03881e107de15c40148ead0382095c2ed800100060b842f4868a80070334030863102a6385418b847d04dd000606681f10486008c03086310106309c63880010dfe000a011c5e90505004e2b8804700523ab40e0802304ae0254327813f015e2c24a9482e1048601bc30e8065025e024c009409583c2008c2ed85711d5a014c31f85110121014e25a81e1022600a40309357216a2b9c2c982cd0161008e2b8802902463bdc3278b0f16164d5c0f0801d00a601c402380231dd60194061841f02f2041a011c1c10046030c38390a9020d008e0e08aa9012a008a029c07103c23ab402381c100fa297c0298177020d048e0f0801d1d5a011c2b881c1024604fc033863f20fe1a6a091cead05c2078400e80470052044c12181212a5208bc037861d025e04ec091841f02f639e4126407183c2011c0148ead0a2e01c4170801702aa044c121809d024208bc037829b0502133c09d80f7024654a4ae1861d1d8205ea0aac1e10a2e055429841b1803a078c215415583c215c4023813f00e23ab4209841505c226b47948251049901c60f082d30a2e00a40668571008e018431881e5027e164c0d88415080a01c47c1815504be386a038c571008e00a475681c1161e2c2c27e855100e23bac98f41b185a612042b88047027e) (q (ReplayFast.packedGroup 6 0x189c376801f0079006e02b805500a2041c008800704860c4c2c680030906051401380612ae21e143cc86170be21da43c1873f09be217c2e480d7053e006c16582510cee00dc00184830b1a018426f885f000a173406685031026465419882910589000e00181068013015c00880088007000c11e81510082009c02b803f08f60b641a181e6808308f400182d90cc6054401f847b00d60b246bb80550f4e401a013c2e10242090c8a98011001201bc06d84cf005a03da004c055000e01441894003847a018401f80170006073406680411fbe040c32c92a7066a4b5c339878e800708f40018343020d000e352823d00c20b4435880130062005c133810702f2401c0e1828501a2088c13c80990012076408194b127ce01cc2f88003055601ac00e80431cf1004e0668013000a00fc013805b9fbe014a013c1ab008e052400b901b004e016c03082d921fa01b418c83c903f2006202dc33701463a72009c005019a3f7c02980390132037c01540038006004a02bc003040d0156001820280a7000c03f4033800600ca027c003045501360018382808f000c10740458006065a020c00303d100fe001835a807b000c146403980060d3a01ac003235500be001949a805b000c735402b80062862013c003051100960018260802f000c240847b09060d6c0c281ab041e005c03f802500c2009c0288dc2804b000c13080a305963a0a00bc00308f6120c1ad826108b6005c87e806127fe0332011c1f90c7a0354025401b8006072c03d824c802300c401780cc800b009c001c005008e000c6d5400b890636aa001c003090612040c8826e800b000c00d800b00d6106c01580b7019a00140a58011016a00f49b280408023006c008802b0006002c03580b7000a052c062804500460c4c26884cf2b6a2ca49a6803e804700ac002801b002200d420d81c5018a02f4171810d012d001600d80110006002c03580c5026a018c2cb8023005a00140128c10805b04f460a80258cbe0092011c01b0022002c03585970006018c01580c51b6630541718085005a2bec041400b8072027424380b70006002c00b8523019a116c011831704920d941ca8695217e01260d58252801700e404e8487016e033422d800300c213842c98631009219dc33a82cb098e0924149800b0df5012601c8003013a121c05b80cd0f461d8c0388317004500e600d80b7019a116c001810701620c5c0bc80390d565a0a023c0b705520332022c011000d00fe00d80cd0836010201ec0030022006c01e80cd0836071406280bd182a018c064803f008302c46dc86b31b7900fe34086c1020d00f6001809d00c63052016c01b0836071400880c5083202f40018169009e050c042811b026a03fc07884d502ea5a0c37281ea8037006c00885e1005a074411c402d8022001c0de80cd0036178429b853500d608e42b2856f02da165c2ca813500c21a44b2686890626197c0b185ff00ee0ab41528e868037000c016802b020e051401e806b003604d401a401b8b2e006a01ec0030022001c05881bd019a116c18b8039820e09bc0c9808f234a01840d181bf129100b6001802b020e00b41978233014100b6001802b2dde041a015c487000606ac106927f18fd00963dc8084803736cc00cd1a10229004600c8025007e0974012803f0022006a012c133083600e200cc0190022000c063801a80230044001841b0f8a4c7a008c0110033097420d802c80231f7c060400595120182001c0250032001401e802b0b2e01ac0e8859300c2047411f820103de004408f8117000e073c05b80030bb617a46854003819a08fc126828707320c5c30486b5044e0924137820b0006038c04b80a4805700446d94019800a080401e8011023e009400380ef044207bc0e3907b023a08e40b5802b0b92116c00c402b819a164c2cb828700c201ac16b831702510096002811d0181004600281ef002217242c6820108b600f40b58b250033033430c87930f3a1d8c7a48f7524c609bc179944f101a19541b182090205004600281ef0022030c1268a6b0472001c557803d016e006406e8056803303342b28061027a474c3188f2f042622ac1a88e1e8023163400281ef007a080422d8031019a173c30c87930f3a1d8c7ba926305e609b41ca85f7086a138c3084005804a0064043823f000a00ac2cc801100ae090420e840b008e537402090af01ca000426883a103e60bf41c591d3022a0ee40229152805700640128087047e01243028ec500560004157844f0cda033c69280e1038e16040ae40258032021c0028429004a349402a40258032009402982531b3100d63028056804b021c02681f3085200d42f08019004a0334002805b04ca0bdc032824100ae42bc1d091d3022a0b840588205062e023a032c1490c0a4c8c127405b8032021c0298605049e03a407c40538032015c07494dc809b021c21480350bc2176c00c80050496013402d8d2500a6019410a81151b7615f4857835080a709940ef81492342024201ac087085200d4002404d89ea06d416d403584ba16ec12581ad011600d200cc005010e0304015804d04960064120805300fa0222029c03b0316071a00cc08700560134125823f0bc2176c2a1800500ea01f43778053003101d6138955880a700ec227818b132a085a026c087005617842ed823f000a07cc000817306f6) (ReplayFast.packedGroup 5 0x136400240319bce000a017cced000900b622e80048057298c0014029a922000a013d4670005009686a80048047399c002402180d2001200fd1cb000900767eb800480370dbc00240198a06001200bc2cb000500461998002801f00540078011002e0144066801f0002019c0198563021e3ad41224011802a00140018001003e004405f80cd003201440c180670066013c2b180d50041003e00a801f0002006c02880cd010200c405f8067009e003c00e856300430034046401f803600540118001003e008411c80cd02be07cc2dd8045047e01440c1800f01b2019c09080b1011a00d40178b1d1d8e2654055879b0cdd008e000801f004201ac00d8051030601bc6e5862a8043001401d80190305007e00a801f0052033200bc06b027a005a00fc00100360144033401b800a00662398daa802f001423985971b45005605883170005000600080028017230c00240038016000a009c54504aa1a242e494a8801f090c004400b800a003c137800b013e0292005c1a7000a003c13784770db2023c00a800b20ea0294461878503461e6404c90070c2a06940688e4107f20a74116863700c1003e16980050db20124047800b0a3211ec112810b2a5617243c986148017001436c808f019a002c02495110f921e6485982d28017033413780050bea10940c483b50f25002603780070625001601280090026069c002800105a600fa002c047000a002c015805b2a5a38aa005c039001202640664009800a002402380251fbe0d240294009804a00040d3400380420602000c0010552033428c810b001a000415480cd000605bc00482e100b2003a004c01121fa001c03082cb016236048178161054a0a2c95a80091b7a3a346b740099ee633fa001c009001601ac00180010a32005c0308595158e1d143a3873f0f324f7430c86270b924482005c00100d6004487e80070592003428c801b0016018ca8f8c1703f2056c00c400b8016008c06980d50195002e00583128037003428c816502b2003c46e86430c7a012a005d64d014e190c31e80788007018403585951b66000c004c0cd0a660002001d38f066200040be80488003000c241800b00d6007c00080610b2a006a000c01f02e2007c00581070006120c008800100aa015c0048051004e1a144ca4027803e3602000c06b028a303c0318027006e04e400081f5005a2dbc0f68166806f0514607806b00c6009c016812f0d0e38540bf82a519a900b60b08d76804f01ac06d806f000202a40e4939716de00b43d9401f80160ef200dc8130662007a005c0030036002a00fd5710f0a1e643c1873f09be217c30b867d0cee17242f886570cb2))) (q (ReplayFast.packedGroup 4 0x1e143b187990bee185c004c0250b1a0e4c00440118002069a006c105001d002e0068005002200040c680210016006c035807d003d002e00a803700161dfc3c58a990e960e140138fdf02ae005c5b3401f8022063400f4021802200040c6802b00d601f4014801f85420bcc00f85f700421dac2c6874b0e7a09dc0ee821f058e009a014c011005100ae008818d003600a600c8037001608443c584d70e9600c49cd80268037000415082f3006a17dc010823d03f607f42cb85950306018416c8c16801b067c00a8001000a003c082845b000e0034015806124d6004400d806b0052040c0ec85f5006500a6008845b0051006e00a802b00c249ac008801b0053006426e88b5005200c49cd81a880370054015806124d600440c6810303b22a642fa801b0eda1e4c6c9802f0c2e0bfc313858d0de900ce2cb94350f261e747a487590dc2131c019402b807600ac081400d802a00040078105007a01841b8865f001a17ec2fe805d0a8a0954344815f04e100f6007845b0002041401e879d1eea498411e81490cd64ff49f3403d8b26004430b85f1007a4f9c11e403d802e00a2009c015001e116c1b8865f0be217ec2fe8012800b00041694003800a0534001403b8166000a00ac015019900e600188cf000900de002845f000500d638280048067) (q (ReplayFast.packedGroup 2 0x1e143cc805f0002004c1b882f90be200b2000c015033e00441b18009203a1dfc3b1800106b2007417c800f000e49ac38d8253000500260088363009a00040c1800d05f2002401c8358801300540cf80170002003417c837102ae17c438d91450efe10e43b18008802f067c000800d05f2006403096ab0efe) (ReplayFast.packedGroup 1 0x58005002a00441b1805f0012000403082190132008c38d4001802a00441b18009203a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38316 : (runProg 6 (evenMask 217) (s38316,get4 s38316 0) p38316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h56 h64 h76 h78 h87 h88 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s38316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4150 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R Z5152 u78 78),Z1004,Z1004⟩,⟨Z1967,(R (R Z6792 u64 64) u128 128),Z1967,Z1967⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7817 u64 64) u128 128),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z186,(R Z4492 u27 27),Z186,Z186⟩,⟨(R u26 Z1308 26),Z5272,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2068 56),Z7135,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3080⟩,⟨⟨Z360,Z4726,Z360,Z360⟩,⟨(R u93 Z1509 93),(R Z5451 u27 27),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),Z7434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨(R Z692 u16 16),Z4878,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1772,Z5753,Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R Z5171 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1988,(R (R Z6877 u64 64) u128 128),Z1988,Z1988⟩,(R u113 Z2934 113)⟩,⟨⟨Z256,Z4562,Z256,Z256⟩,⟨(R u26 Z1324 26),Z5291,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2100 u120 120),Z7193,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z402 u88 88),Z4769,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1537 26),Z5485,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R Z2381 u78 78),(R (R Z7482 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3458⟩,⟨⟨(R u80 Z758 80),Z4902,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u107 Z1827 107),Z5772,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2668,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2668,Z2668⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,Z5193,Z1115,Z1115⟩,⟨Z2026,(R (R Z6973 u24 24) u88 88),Z2026,Z2026⟩,Z2978⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z7246,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3189⟩,⟨⟨(R u43 Z530 43),(R Z4801 u27 27),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1605,(R Z5663 u27 27),Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z5806,Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7691,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4330,Z141,Z141⟩,⟨(R Z1145 u88 88),Z5219,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2052 56),(R (R Z7021 u64 64) u128 128),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3033 107)⟩,⟨⟨Z318,Z4676,Z318,Z318⟩,⟨(R u76 Z1459 76),Z5379,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2250 43),Z7405,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4847 u27 27),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u80 Z1663 80),(R Z5686 u27 27),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2550 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩,⟨⟨Z970,(R Z5099 u78 78),Z970,Z970⟩,⟨(R u45 Z1899 45),Z5846,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2779,Z7757,Z2779,Z2779⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4158 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z5157 u78 78),Z1018,Z1018⟩,⟨Z1973,(R (R Z6819 u24 24) u88 88),Z1973,Z1973⟩,⟨(R u56 Z2841 56),(R (R Z7829 u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4496 u27 27),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1312 26),Z5277,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2079,Z7149,Z2079,Z2079⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4752 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1515 93),Z5465,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2334 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3380⟩,⟨⟨Z696,Z4884,Z696,Z696⟩,⟨Z1778,Z5758,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4206 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z5176 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1992,(R (R Z6889 u24 24) u88 88),Z1992,Z1992⟩,Z2949⟩,⟨⟨Z263,Z4570,Z263,Z263⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨(R Z2176 u41 41),(R (R Z7215 u24 24) u88 88),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z455 u105 105),Z4777,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u93 Z1549 93),Z5491,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7488 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5061 u27 27) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨(R Z2675 u120 120),(R (R Z7676 u24 24) u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨Z87,Z4244,Z87,Z87⟩,⟨Z1127,Z5200,Z1127,Z1127⟩,⟨Z2034,(R (R Z6977 u24 24) u88 88),Z2034,Z2034⟩,Z2989⟩,⟨⟨(R Z295 u78 78),Z4628,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1424 26),Z5324,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2223 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3203⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4807,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1617,(R Z5667 u27 27),Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩,⟨⟨Z883,(R Z5082 u78 78),Z883,Z883⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,⟨Z2734,Z7702,Z2734,Z2734⟩,Z3884⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4350,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u23 Z1160 23),(R Z5249 u27 27),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2056,(R (R Z7030 u64 64) u128 128),Z2056,Z2056⟩,(R u107 Z3042 107)⟩,⟨⟨Z335,Z4698,Z335,Z335⟩,⟨(R u93 Z1495 93),Z5406,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z618,Z4861,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5691 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3686⟩,⟨⟨(R Z984 u87 87),(R (R Z5129 u27 27) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1930 109),Z5855,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u120 120),(R (R Z7768 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R Z5162 u78 78),Z1029,Z1029⟩,⟨Z1980,(R (R Z6824 u24 24) u88 88),Z1980,Z1980⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7839 u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4510 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1316 26),Z5282,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,Z7160,Z2086,Z2086⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z383,(R Z4759 u78 78),Z383,Z383⟩,⟨Z1519,Z5470,Z1519,Z1519⟩,⟨(R u45 Z2338 45),Z7451,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3395⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4889,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1782,Z5762,Z1782,Z1782⟩,⟨(R u56 Z2639 56),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R Z5181 u78 78),Z1101,Z1101⟩,⟨Z1996,Z6943,Z1996,Z1996⟩,(R u26 Z2959 26)⟩,⟨⟨Z270,Z4581,Z270,Z270⟩,⟨Z1394,Z5304,Z1394,Z1394⟩,⟨Z2198,(R (R Z7228 u24 24) u88 88),Z2198,Z2198⟩,Z3158⟩,⟨⟨(R u26 Z476 26),Z4782,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1572,Z5497,Z1572,Z1572⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z7506 u24 24) u88 88),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,Z3517⟩,⟨⟨(R u80 Z813 80),(R Z5066 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1853,Z5782,Z1853,Z1853⟩,⟨(R Z2680 u120 120),(R (R Z7680 u24 24) u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5206,Z1131,Z1131⟩,⟨(R Z2043 u111 111),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2996 u90 90)⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨(R u76 Z1445 76),(R Z5358 u27 27),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2239 107),(R (R Z7277 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u107 Z557 107),Z4812,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5674 u27 27),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩,⟨⟨Z922,(R Z5087 u78 78),Z922,Z922⟩,⟨Z1882,Z5827,Z1882,Z1882⟩,⟨(R u56 Z2750 56),(R (R Z7726 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4368,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5253 u27 27),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2060,(R (R Z7036 u64 64) u128 128),Z2060,Z2060⟩,Z3052⟩,⟨⟨Z348,Z4703,Z348,Z348⟩,⟨(R u93 Z1499 93),Z5415,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R (R Z7426 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u45 Z631 45),Z4866,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1746,(R Z5696 u27 27),Z1746,Z1746⟩,⟨(R u113 Z2558 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨Z989,(R (R Z5133 u27 27) u78 78),Z989,Z989⟩,⟨Z1950,Z5862,Z1950,Z1950⟩,⟨Z2787,Z7782,Z2787,Z2787⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),(R Z5166 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1984,(R (R Z6855 u64 64) u128 128),Z1984,Z1984⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7847 u64 64) u128 128),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4557,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1320 26),Z5286,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2096 u120 120),(R (R Z7172 u64 64) u128 128),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 Z390 80),(R Z4763 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1533,Z5478,Z1533,Z1533⟩,⟨(R u109 Z2358 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3452⟩,⟨⟨(R u80 Z751 80),Z4895,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u43 Z1793 43),Z5767,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2648,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2648,Z2648⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4229,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5186 u78 78),Z1105,Z1105⟩,⟨(R Z2020 u47 47),Z6964,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u26 Z2965 26)⟩,⟨⟨Z276,Z4586,Z276,Z276⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨(R (R Z2203 u105 105) u108 108),(R (R Z7236 u24 24) u88 88),(R (R Z2203 u105 105) u108 108),(R (R Z2203 u105 105) u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z500 76),Z4794,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u23 Z1592 23),Z5502,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5071 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1861,Z5789,Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5213,Z1141,Z1141⟩,⟨(R Z2048 u111 111),Z7003,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u23 Z310 23),Z4668,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u76 Z1449 76),Z5374,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2244 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3211⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4842 u27 27),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5681 u27 27),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3658⟩,⟨⟨(R Z933 u90 90),(R Z5094 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1888 u108 108),Z5835,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2769,Z7739,Z2769,Z2769⟩,Z4009⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4476 u27 27),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2064,(R (R Z7114 u24 24) u88 88),Z2064,Z2064⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z352 u87 87),Z4707,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1504 93),(R Z5446 u27 27),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2326 109),(R (R Z7430 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4871,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1768,(R Z5701 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩,⟨⟨Z997,(R Z5148 u78 78),Z997,Z997⟩,⟨Z1962,Z5872,Z1962,Z1962⟩,⟨(R u23 Z2807 23),(R (R Z7795 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4152 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,(R Z5154 u78 78),Z1005,Z1005⟩,⟨Z1969,(R (R Z6794 u24 24) u88 88),Z1969,Z1969⟩,⟨(R (R Z2836 u87 87) u120 120),Z7821,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4493 u27 27),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u26 Z1309 26),Z5274,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u56 Z2069 56),(R (R Z7136 u64 64) u128 128),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3082⟩,⟨⟨Z366,Z4728,Z366,Z366⟩,⟨(R u93 Z1510 93),(R Z5452 u27 27),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2331 45),Z7435,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3372⟩,⟨⟨(R Z693 u16 16),Z4880,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,Z5754,Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5172 u78 78),Z1042,Z1042⟩,⟨Z1989,(R (R Z6880 u64 64) u128 128),Z1989,Z1989⟩,(R u113 Z2937 113)⟩,⟨⟨Z258,Z4564,Z258,Z258⟩,⟨(R u26 Z1325 26),Z5293,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2101 u120 120),Z7200,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z437 65),(R Z4772 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1538 26),Z5486,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨Z2435,Z7483,Z2435,Z2435⟩,Z3460⟩,⟨⟨Z767,Z4903,Z767,Z767⟩,⟨(R u107 Z1828 107),Z5773,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,(R (R Z7673 u24 24) u88 88),Z2669,Z2669⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4241,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),(R Z5196 u27 27),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2028,(R (R Z6974 u24 24) u88 88),Z2028,Z2028⟩,Z2983⟩,⟨⟨Z289,Z4612,Z289,Z289⟩,⟨Z1411,Z5319,Z1411,Z1411⟩,⟨(R u43 Z2213 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3191⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4803,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1610 93),(R Z5664 u27 27),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2513 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z5810,Z1867,Z1867⟩,⟨(R u113 Z2725 113),Z7694,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩⟩,⟨⟨⟨Z160,Z4331,Z160,Z160⟩,⟨Z1146,Z5220,Z1146,Z1146⟩,⟨Z2053,Z7024,Z2053,Z2053⟩,(R u107 Z3035 107)⟩,⟨⟨(R u23 Z320 23),Z4684,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1461 u90 90),Z5380,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2299 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u76 Z605 76),(R Z4848 u27 27),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z5687 u27 27),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z971,(R Z5100 u78 78),Z971,Z971⟩,⟨(R u109 Z1918 109),Z5850,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2780,(R (R Z7758 u64 64) u128 128),Z2780,Z2780⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4160 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z5158 u78 78),Z1019,Z1019⟩,⟨Z1975,(R (R Z6820 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u56 Z2843 56),(R (R Z7832 u64 64) u128 128),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4504 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1313 26),Z5278,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2080,(R (R Z7151 u64 64) u128 128),Z2080,Z2080⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4753 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1516 93),Z5466,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2335 45),Z7444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3392⟩,⟨⟨(R Z697 u16 16),Z4886,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨Z2626,(R (R Z7656 u24 24) u88 88),Z2626,Z2626⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4208 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z5177 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1993,(R (R Z6905 u24 24) u88 88),Z1993,Z1993⟩,(R u26 Z2950 26)⟩,⟨⟨Z267,Z4572,Z267,Z267⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨(R Z2177 u41 41),Z7223,(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z459,Z4778,Z459,Z459⟩,⟨(R u93 Z1554 93),Z5492,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7489 u24 24) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3467⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5063 u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1841,Z5778,Z1841,Z1841⟩,⟨(R Z2676 u120 120),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5202,Z1128,Z1128⟩,⟨Z2035,(R (R Z6978 u24 24) u88 88),Z2035,Z2035⟩,Z2993⟩,⟨⟨(R Z297 u78 78),Z4632,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1426 26),Z5325,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2224 43),Z7263,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3204⟩,⟨⟨(R u107 Z551 107),Z4808,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1623 u87 87),(R Z5669 u27 27),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩,⟨⟨(R u26 Z894 26),(R Z5083 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1875,Z5818,Z1875,Z1875⟩,⟨(R u56 Z2737 56),Z7703,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3885⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4362,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u23 Z1161 23),(R Z5250 u27 27),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2057 56),Z7031,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z341,Z4700,Z341,Z341⟩,⟨(R u93 Z1496 93),Z5409,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),(R (R Z7423 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u45 Z622 45),Z4862,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5692 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩,⟨⟨(R Z985 u87 87),(R (R Z5130 u27 27) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1931 109),Z5856,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2784 u120 120),(R (R Z7775 u64 64) u128 128),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4167 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R Z5163 u78 78),Z1030,Z1030⟩,⟨Z1981,(R (R Z6825 u24 24) u88 88),Z1981,Z1981⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7841 u64 64) u128 128),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4512 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1317 26),Z5283,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2088,(R (R Z7162 u64 64) u128 128),Z2088,Z2088⟩,Z3105⟩,⟨⟨(R u80 Z384 80),(R Z4760 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u26 Z1530 26),Z5471,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2339 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3397⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4891,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1784,Z5763,Z1784,Z1784⟩,⟨(R u56 Z2645 56),(R (R Z7660 u24 24) u88 88),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R Z5182 u78 78),Z1102,Z1102⟩,⟨Z2006,(R (R Z6945 u64 64) u128 128),Z2006,Z2006⟩,Z2960⟩,⟨⟨Z271,Z4582,Z271,Z271⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨Z2200,(R (R Z7229 u24 24) u88 88),Z2200,Z2200⟩,Z3176⟩,⟨⟨Z477,Z4783,Z477,Z477⟩,⟨(R u23 Z1580 23),Z5498,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5067 u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1856,Z5786,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4254,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z5207,Z1138,Z1138⟩,⟨(R Z2044 u111 111),(R (R Z6991 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u23 Z306 23),Z4652,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1446,(R Z5361 u27 27),Z1446,Z1446⟩,⟨(R u107 Z2240 107),Z7278,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z4839 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5675 u27 27),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7575 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨(R Z930 u90 90),(R (R Z5090 u27 27) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1884 u108 108),Z5829,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2754,(R (R Z7729 u64 64) u128 128),Z2754,Z2754⟩,Z3984⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4473 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z5255 u27 27),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u56 Z2061 56),(R (R Z7109 u24 24) u88 88),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3067⟩,⟨⟨(R Z349 u87 87),Z4704,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1500 93),Z5417,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2316 109),(R (R Z7427 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R u45 Z633 45),Z4867,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1749,(R Z5697 u27 27),Z1749,Z1749⟩,⟨Z2575,(R (R Z7644 u24 24) u88 88),Z2575,Z2575⟩,Z3712⟩,⟨⟨Z991,(R (R Z5135 u27 27) u78 78),Z991,Z991⟩,⟨Z1955,Z5866,Z1955,Z1955⟩,⟨(R u56 Z2795 56),(R (R Z7786 u64 64) u128 128),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4125 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4178 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R Z5167 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1985,(R (R Z6862 u64 64) u128 128),Z1985,Z1985⟩,⟨(R u113 Z2921 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4558,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1321 26),Z5287,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2097,(R (R Z7190 u24 24) u88 88),Z2097,Z2097⟩,(R u45 Z3117 45)⟩,⟨⟨Z392,(R Z4765 u78 78),Z392,Z392⟩,⟨Z1534,Z5479,Z1534,Z1534⟩,⟨(R u109 Z2360 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3454⟩,⟨⟨(R u80 Z752 80),Z4896,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u107 Z1815 107),Z5768,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R (R Z7667 u24 24) u88 88),Z2662,Z2662⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4231,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R Z5190 u78 78),Z1112,Z1112⟩,⟨(R Z2021 u47 47),Z6968,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u26 Z2966 26)⟩,⟨⟨Z277,Z4588,Z277,Z277⟩,⟨Z1407,Z5312,Z1407,Z1407⟩,⟨(R (R Z2204 u105 105) u108 108),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R (R Z2204 u105 105) u108 108),(R (R Z2204 u105 105) u108 108)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4796,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1599 93),Z5506,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2509 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4322 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5214,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2049,Z7005,Z2049,Z2049⟩,(R u43 Z3007 43)⟩,⟨⟨(R u23 Z314 23),Z4672,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u76 Z1456 76),Z5375,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2245 43),(R (R Z7291 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4843 u27 27),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5682 u27 27),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩,⟨⟨(R Z934 u90 90),(R Z5095 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1889 u108 108),Z5836,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2770,(R (R Z7740 u64 64) u128 128),Z2770,Z2770⟩,Z4010⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4480 u27 27),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),Z5269,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2065 56),(R (R Z7115 u24 24) u88 88),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3076⟩,⟨⟨Z353,Z4708,Z353,Z353⟩,⟨(R u93 Z1505 93),(R Z5447 u27 27),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2327 109),(R (R Z7431 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4873,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1769,(R Z5705 u27 27),Z1769,Z1769⟩,⟨(R u113 Z2603 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨Z998,(R Z5149 u78 78),Z998,Z998⟩,⟨Z1964,(R (R Z6719 u24 24) u88 88),Z1964,Z1964⟩,⟨Z2827,(R (R Z7796 u64 64) u128 128),Z2827,Z2827⟩,(R (R Z4141 u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4154 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z5155 u78 78),Z1009,Z1009⟩,⟨Z1970,(R (R Z6805 u64 64) u128 128),Z1970,Z1970⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7822 u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z190,(R Z4494 u27 27),Z190,Z190⟩,⟨(R u26 Z1310 26),Z5275,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,Z7142,Z2076,Z2076⟩,Z3087⟩,⟨⟨(R Z375 u16 16),Z4732,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1513 93),(R Z5453 u27 27),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2332 45),Z7441,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R Z694 u16 16),Z4881,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1775,Z5755,Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩,⟨⟨⟨Z35,(R Z4188 u78 78),Z35,Z35⟩,⟨(R Z1067 u29 29),(R Z5173 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1990,(R (R Z6882 u64 64) u128 128),Z1990,Z1990⟩,(R Z2942 u105 105)⟩,⟨⟨Z261,Z4566,Z261,Z261⟩,⟨(R u26 Z1326 26),Z5295,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2155,(R (R Z7201 u64 64) u128 128),Z2155,Z2155⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z440 65),Z4774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1539,Z5487,Z1539,Z1539⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3462⟩,⟨⟨(R Z776 u111 111),(R Z5057 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u107 Z1830 107),Z5774,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2670,(R (R Z7674 u24 24) u88 88),Z2670,Z2670⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4242,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),Z5198,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2029,(R (R Z6975 u24 24) u88 88),Z2029,Z2029⟩,Z2984⟩,⟨⟨Z292,Z4620,Z292,Z292⟩,⟨Z1412,Z5321,Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z7248,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3193⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4804,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1611 93),(R Z5665 u27 27),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2514 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,Z5814,Z1869,Z1869⟩,⟨(R u113 Z2726 113),Z7695,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4332,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2054,(R (R Z7026 u64 64) u128 128),Z2054,Z2054⟩,(R u107 Z3037 107)⟩,⟨⟨Z330,Z4688,Z330,Z330⟩,⟨(R u93 Z1493 93),Z5381,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R Z7411 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3248⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4859,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5688 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3683⟩,⟨⟨Z982,(R Z5101 u78 78),Z982,Z982⟩,⟨(R u109 Z1924 109),Z5851,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2781 u120 120),(R (R Z7762 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4164 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1024,(R Z5159 u78 78),Z1024,Z1024⟩,⟨Z1976,(R (R Z6822 u24 24) u88 88),Z1976,Z1976⟩,⟨(R u56 Z2846 56),Z7835,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4506 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1314 26),Z5279,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2082,Z7158,Z2082,Z2082⟩,(R Z3102 u108 108)⟩,⟨⟨Z380,(R (R Z4756 u27 27) u78 78),Z380,Z380⟩,⟨(R u93 Z1517 93),Z5467,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2336 45),Z7447,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3393⟩,⟨⟨Z724,Z4887,Z724,Z724⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨Z2628,(R (R Z7657 u24 24) u88 88),Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5178 u78 78),Z1095,Z1095⟩,⟨Z1994,(R (R Z6916 u64 64) u128 128),Z1994,Z1994⟩,(R u26 Z2956 26)⟩,⟨⟨Z268,Z4578,Z268,Z268⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R Z2178 u41 41),(R (R Z7226 u64 64) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u26 Z465 26),Z4779,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1560,Z5494,Z1560,Z1560⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7502 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3491⟩,⟨⟨(R u80 Z811 80),(R Z5064 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1849,Z5780,Z1849,Z1849⟩,⟨(R Z2677 u120 120),(R (R Z7678 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4248,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z5203,Z1129,Z1129⟩,⟨Z2038,(R (R Z6979 u24 24) u88 88),Z2038,Z2038⟩,(R Z2994 u90 90)⟩,⟨⟨(R Z298 u78 78),Z4640,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1428 26),Z5326,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7264 u64 64) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u107 Z554 107),Z4810,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1625,(R Z5670 u27 27),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩,⟨⟨Z906,(R Z5085 u78 78),Z906,Z906⟩,⟨Z1876,Z5821,Z1876,Z1876⟩,⟨(R u56 Z2748 56),(R (R Z7704 u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4364,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u23 Z1162 23),(R Z5251 u27 27),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2058,(R (R Z7033 u64 64) u128 128),Z2058,Z2058⟩,(R u107 Z3045 107)⟩,⟨⟨Z344,Z4701,Z344,Z344⟩,⟨(R u93 Z1497 93),Z5410,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2311 45),(R (R Z7424 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u45 Z625 45),Z4863,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,(R Z5693 u27 27),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨Z986,(R (R Z5131 u27 27) u78 78),Z986,Z986⟩,⟨Z1939,Z5860,Z1939,Z1939⟩,⟨Z2785,Z7778,Z2785,Z2785⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5164 u78 78),Z1031,Z1031⟩,⟨Z1982,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1982,Z1982⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7842 u64 64) u128 128),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4554,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1318 26),Z5284,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2090,(R (R Z7166 u64 64) u128 128),Z2090,Z2090⟩,(R u45 Z3108 45)⟩,⟨⟨Z386,(R Z4761 u78 78),Z386,Z386⟩,⟨(R u26 Z1531 26),Z5472,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u109 Z2356 109),Z7458,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4892,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u43 Z1789 43),Z5765,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2646 56),(R (R Z7661 u24 24) u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5184 u78 78),Z1103,Z1103⟩,⟨(R Z2017 u47 47),(R (R Z6947 u24 24) u88 88),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u26 Z2961 26)⟩,⟨⟨Z272,Z4583,Z272,Z272⟩,⟨Z1397,Z5306,Z1397,Z1397⟩,⟨Z2201,(R (R Z7232 u24 24) u88 88),Z2201,Z2201⟩,Z3178⟩,⟨⟨(R u26 Z478 26),Z4784,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u23 Z1581 23),Z5500,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5068 u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1858,Z5787,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4256,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R Z5210 u27 27),Z1139,Z1139⟩,⟨(R Z2046 u111 111),Z6992,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u23 Z308 23),Z4656,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u76 Z1447 76),(R Z5362 u27 27),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R Z7282 u64 64) u128 128),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4840 u27 27),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5678 u27 27),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩,⟨⟨(R Z931 u90 90),(R Z5092 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1885 u108 108),Z5830,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2759,(R (R Z7732 u64 64) u128 128),Z2759,Z2759⟩,(R Z4002 u27 27)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4474 u27 27),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5256 u27 27),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2062,(R (R Z7112 u24 24) u88 88),Z2062,Z2062⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z350 u87 87),Z4705,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1501 93),(R Z5444 u27 27),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2317 109),(R (R Z7428 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3321⟩,⟨⟨(R u109 Z657 109),Z4868,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R Z5699 u27 27),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3713⟩,⟨⟨Z992,(R (R Z5136 u27 27) u78 78),Z992,Z992⟩,⟨Z1956,Z5867,Z1956,Z1956⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7790 u64 64) u128 128),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩,(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4180 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,(R Z5169 u78 78),Z1039,Z1039⟩,⟨Z1986,Z6869,Z1986,Z1986⟩,⟨(R u113 Z2924 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z247,Z4559,Z247,Z247⟩,⟨(R u26 Z1322 26),Z5289,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2098 u120 120),Z7191,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u80 Z394 80),(R Z4766 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1535,Z5480,Z1535,Z1535⟩,⟨(R u109 Z2361 109),Z7474,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3455⟩,⟨⟨(R u80 Z753 80),Z4897,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,(R (R Z7668 u24 24) u88 88),Z2663,Z2663⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R Z5191 u78 78),Z1113,Z1113⟩,⟨(R Z2022 u47 47),(R (R Z6971 u24 24) u88 88),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2973⟩,⟨⟨Z283,Z4592,Z283,Z283⟩,⟨Z1408,(R Z5315 u27 27),Z1408,Z1408⟩,⟨(R (R Z2205 u105 105) u108 108),Z7238,(R (R Z2205 u105 105) u108 108),(R (R Z2205 u105 105) u108 108)⟩,(R Z3182 u64 64)⟩,⟨⟨Z512,Z4797,Z512,Z512⟩,⟨(R u93 Z1601 93),Z5507,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2510 113),Z7552,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4324 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),Z5216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2050,(R (R Z7008 u64 64) u128 128),Z2050,Z2050⟩,(R u107 Z3028 107)⟩,⟨⟨Z315,Z4673,Z315,Z315⟩,⟨Z1457,Z5376,Z1457,Z1457⟩,⟨(R u43 Z2247 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u76 Z599 76),(R Z4844 u27 27),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u80 Z1654 80),(R Z5684 u27 27),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2530 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨Z936,(R Z5096 u78 78),Z936,Z936⟩,⟨Z1890,Z5842,Z1890,Z1890⟩,⟨Z2777,Z7745,Z2777,Z2777⟩,Z4011⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4484 u27 27),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1299 93),Z5270,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2066 56),(R (R Z7116 u24 24) u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3077 u64 64)⟩,⟨⟨Z354,Z4721,Z354,Z354⟩,⟨(R u93 Z1506 93),(R Z5448 u27 27),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7432 u24 24) u88 88),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4875,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z5706 u27 27),Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨Z999,(R Z5150 u78 78),Z999,Z999⟩,⟨Z1965,(R (R Z6736 u24 24) u88 88),Z1965,Z1965⟩,⟨Z2830,(R (R Z7807 u64 64) u128 128),Z2830,Z2830⟩,(R (R Z4142 u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z5156 u78 78),Z1017,Z1017⟩,⟨Z1972,(R (R Z6806 u24 24) u88 88),Z1972,Z1972⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7826 u64 64) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4495 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1311 26),Z5276,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2077,(R (R Z7144 u64 64) u128 128),Z2077,Z2077⟩,Z3093⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4751 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1514 93),Z5464,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2333 45),Z7442,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R Z695 u16 16),Z4882,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1777,Z5756,Z1777,Z1777⟩,⟨(R u113 Z2616 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4192,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z5175 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1991,(R (R Z6883 u64 64) u128 128),Z1991,Z1991⟩,Z2946⟩,⟨⟨Z262,Z4568,Z262,Z262⟩,⟨(R u26 Z1327 26),Z5297,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2175,(R (R Z7214 u64 64) u128 128),Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z446 65),Z4775,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1547 93),Z5489,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7487 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5058 u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1833,Z5776,Z1833,Z1833⟩,⟨Z2674,(R (R Z7675 u24 24) u88 88),Z2674,Z2674⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4243,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z5199,Z1126,Z1126⟩,⟨Z2032,(R (R Z6976 u24 24) u88 88),Z2032,Z2032⟩,Z2986⟩,⟨⟨(R Z294 u78 78),Z4624,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1413,Z5322,Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z7255,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3202⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4805,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1614 93),(R Z5666 u27 27),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2515 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,Z5815,Z1870,Z1870⟩,⟨Z2731,(R (R Z7696 u64 64) u128 128),Z2731,Z2731⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4340,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1159 23),(R Z5248 u27 27),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u56 Z2055 56),Z7027,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3041 107)⟩,⟨⟨Z333,Z4692,Z333,Z333⟩,⟨(R u93 Z1494 93),Z5403,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),Z7420,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4860,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5690 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R Z983 u87 87),(R (R Z5128 u27 27) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1925 109),Z5854,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2782 u120 120),(R (R Z7765 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4165 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨Z1979,(R (R Z6823 u24 24) u88 88),Z1979,Z1979⟩,⟨(R u56 Z2852 56),(R (R Z7836 u64 64) u128 128),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4508 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1315 26),Z5280,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,Z7159,Z2084,Z2084⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u80 Z381 80),(R Z4758 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1518 93),Z5468,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2337 45),Z7450,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3394⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4888,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1781,Z5761,Z1781,Z1781⟩,⟨(R u56 Z2633 56),(R (R Z7658 u24 24) u88 88),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1100,(R Z5180 u78 78),Z1100,Z1100⟩,⟨Z1995,(R (R Z6934 u24 24) u88 88),Z1995,Z1995⟩,Z2958⟩,⟨⟨Z269,Z4580,Z269,Z269⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨(R Z2180 u41 41),(R (R Z7227 u24 24) u88 88),(R Z2180 u41 41),(R Z2180 u41 41)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z466,Z4781,Z466,Z466⟩,⟨(R (R Z1571 u78 78) u90 90),Z5496,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u80 Z2476 80),(R (R Z7503 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3500⟩,⟨⟨(R u80 Z812 80),(R Z5065 u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1850,Z5781,Z1850,Z1850⟩,⟨(R Z2679 u120 120),(R (R Z7679 u24 24) u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,Z5205,Z1130,Z1130⟩,⟨Z2041,(R (R Z6980 u24 24) u88 88),Z2041,Z2041⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z299 u78 78),Z4644,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1431,(R Z5353 u27 27),Z1431,Z1431⟩,⟨(R u107 Z2238 107),(R (R Z7271 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u107 Z556 107),Z4811,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1626,(R Z5671 u27 27),Z1626,Z1626⟩,⟨(R u113 Z2519 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩,⟨⟨Z921,(R Z5086 u78 78),Z921,Z921⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,⟨(R u56 Z2749 56),Z7718,(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z173,Z4366,Z173,Z173⟩,⟨(R u23 Z1168 23),(R Z5252 u27 27),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2059 56),(R (R Z7035 u64 64) u128 128),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3047⟩,⟨⟨(R Z347 u87 87),Z4702,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1498 93),Z5411,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7425 u24 24) u88 88),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 Z627 45),Z4865,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,(R Z5695 u27 27),Z1742,Z1742⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨(R Z988 u87 87),(R (R Z5132 u27 27) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,Z5861,Z1943,Z1943⟩,⟨(R Z2786 u120 120),(R (R Z7781 u64 64) u128 128),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4170 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z5165 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1983,(R (R Z6847 u64 64) u128 128),Z1983,Z1983⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7845 u64 64) u128 128),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1319 26),Z5285,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2093,(R (R Z7171 u64 64) u128 128),Z2093,Z2093⟩,(R u45 Z3111 45)⟩,⟨⟨(R u80 Z388 80),(R Z4762 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u26 Z1532 26),Z5473,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2357 109),Z7459,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3451⟩,⟨⟨(R Z750 u47 47),Z4893,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u43 Z1792 43),Z5766,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2647 56),(R (R Z7663 u24 24) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4228,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R Z5185 u78 78),Z1104,Z1104⟩,⟨(R Z2018 u47 47),(R (R Z6959 u24 24) u88 88),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u26 Z2962 26)⟩,⟨⟨Z273,Z4584,Z273,Z273⟩,⟨Z1401,Z5310,Z1401,Z1401⟩,⟨(R (R Z2202 u105 105) u108 108),(R (R Z7234 u24 24) u88 88),(R (R Z2202 u105 105) u108 108),(R (R Z2202 u105 105) u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z489 76),Z4789,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1582,Z5501,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5070 u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1859,Z5788,Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5212,Z1140,Z1140⟩,⟨(R Z2047 u111 111),(R (R Z7000 u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2999⟩,⟨⟨Z309,Z4664,Z309,Z309⟩,⟨Z1448,Z5373,Z1448,Z1448⟩,⟨(R u43 Z2243 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z594 76),(R Z4841 u27 27),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5679 u27 27),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩,⟨⟨Z932,(R Z5093 u78 78),Z932,Z932⟩,⟨(R Z1887 u108 108),Z5831,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2768,Z7738,Z2768,Z2768⟩,(R Z4004 u27 27)⟩⟩,⟨⟨⟨Z179,(R Z4475 u27 27),Z179,Z179⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5257 u27 27),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u56 Z2063 56),(R (R Z7113 u24 24) u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z351 u87 87),Z4706,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1503 93),(R Z5445 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),(R (R Z7429 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R u109 Z659 109),Z4869,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R Z5700 u27 27),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3715⟩,⟨⟨Z993,(R (R Z5137 u27 27) u78 78),Z993,Z993⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7793 u64 64) u128 128),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4182 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R Z5170 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1987,(R (R Z6873 u64 64) u128 128),Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z249,Z4560,Z249,Z249⟩,⟨(R u26 Z1323 26),Z5290,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2099 u120 120),Z7192,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u80 Z397 80),(R Z4767 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u26 Z1536 26),Z5483,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2363 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3456⟩,⟨⟨(R u80 Z755 80),Z4901,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u107 Z1819 107),Z5771,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R (R Z7669 u24 24) u88 88),Z2664,Z2664⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5192 u78 78),Z1114,Z1114⟩,⟨Z2025,(R (R Z6972 u24 24) u88 88),Z2025,Z2025⟩,Z2975⟩,⟨⟨Z285,Z4596,Z285,Z285⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨(R Z2206 u105 105),Z7239,(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u43 Z525 43),Z4798,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1602 93),Z5508,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5076 u27 27) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1864,Z5801,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z7688,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4329,Z139,Z139⟩,⟨(R Z1144 u88 88),Z5217,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2051,Z7016,Z2051,Z2051⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z317 23),Z4675,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u76 Z1458 76),Z5377,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2248 43),(R (R Z7399 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4846 u27 27),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u80 Z1657 80),(R Z5685 u27 27),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2549 113),Z7627,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨(R Z960 u27 27),(R Z5097 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u45 Z1892 45),Z5845,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2778,(R (R Z7747 u64 64) u128 128),Z2778,Z2778⟩,Z4012⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4488 u27 27),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1304 u90 90),Z5271,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2067,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2067,Z2067⟩,(R Z3078 u64 64)⟩,⟨⟨Z357,Z4724,Z357,Z357⟩,⟨(R u93 Z1507 93),(R Z5449 u27 27),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z2329,Z2329⟩,Z3352⟩,⟨⟨Z688,Z4876,Z688,Z688⟩,⟨Z1771,(R Z5707 u27 27),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨Z1003,(R Z5151 u78 78),Z1003,Z1003⟩,⟨Z1966,(R (R Z6781 u24 24) u88 88),Z1966,Z1966⟩,⟨(R Z2834 u120 120),(R (R Z7816 u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R (R Z4144 u27 27) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38316 ok38316)
