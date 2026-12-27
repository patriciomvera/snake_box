import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s35683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 114361021104176) (lf 57349)) (node (lf 57727649128457) (lf 136352864600136) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 1098994319367241776) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 8781695092272004923406) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454313395251101828) (lf 900827137522073616) (lf 134154378182736) (lf 7379454313395251101828)) (node (lf 4228177935) (lf 1080977167783411740) (lf 4228177935) (lf 4228177935)) (node (lf 62128917192777) (lf 738665109706276872) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341966) (lf 801734202898137130) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417976457) (lf 1008911880586788928) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025331) (lf 9150666023434607001652) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 738678309214519308) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 8560054952304818077732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88521357582479) (lf 9298059812248247402512) (lf 88521357582479) (lf 88521357582479)) (node (lf 532543) (lf 1004407180038225934) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902529118) (lf 936839987327369254) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 138553498501216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695947) (lf 134154579509308) (lf 1695947) (lf 1695947)) (node (lf 132506789159081) (lf 765693304540315668) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 9297969747952281223198) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 8560054936911655288840) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488242360368) (lf 1044931881311469616) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 1080987068958376032) (lf 3422724115) (lf 3422724115)) (node (lf 4228325415) (lf 9298239982621621616704) (lf 4228325415) (lf 4228325415)) (node (lf 1007709) (lf 6567779557548658819084) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 97867541135396) (lf 17114783987) (lf 17114783987))) (node (node (lf 1008911880453079184) (lf 14227767324) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356260921) (lf 14966587452) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892547) (lf 87970460172302) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 96768432144426) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 936856480001851452) (lf 11074117765)) (node (lf 4093992997) (lf 1134993975837704220) (lf 4093992997) (lf 4093992997)) (node (lf 15906513037) (lf 5239505895649074839560) (lf 15906513037) (lf 15906513037)) (node (lf 16040943787) (lf 1062930883168141332) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 17047249022) (lf 113809185431691) (lf 113809185431691)) (node (lf 131954281685136) (lf 7379508369780556333096) (lf 131954281685136) (lf 131954281685136)) (node (lf 102762974726248130400632900) (lf 882780298319200264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 107762877497404) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 116560313360530) (lf 138548129792016) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184565) (lf 9372063005305799114848) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728667) (lf 8560054939110678544396) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 8707718976887310499876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026919682362613922) (lf 139648580960286) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115624272032) (lf 1062965521542905892) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564517) (lf 765690006005432334) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 107763548586026) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 8781587032269226901566) (lf 7305658333200028598407)) (node (lf 11068532865974057385996) (lf 1144013269854748700) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100949364644899552838074382) (lf 78074452492296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1062939682751217700) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 139651063988252) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661834773) (lf 9298275998224501112872) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 130851011411976) (lf 974871) (lf 974871)) (node (lf 112434676557187077582389300) (lf 1071986464424575084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 33537050976269) (lf 7600815242275805528080) (lf 33537050976269) (lf 33537050976269)) (node (lf 137451705614506) (lf 950367282910494732) (lf 137451705614506) (lf 137451705614506)) (node (lf 16980353237) (lf 855760899175579660) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 765703200144965670) (lf 2056427) (lf 2056427))) (node (node (lf 22542605918217) (lf 131953475846196) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295801989) (lf 1062965521945559082) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 96766553096206) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 936845484885508144) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 127555160834096) (lf 1204357)) (node (lf 92919941079177) (lf 123159127523406) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 1062965522482430002) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 134149948997646) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 1335324) (lf 134155988795496) (lf 1138699)) (node (lf 11142328850567661961230) (lf 1080987063388209180) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12396716465226540187664) (lf 8707601867903835865096) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856946257) (lf 882798996190953514) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817677) (lf 1116998271643877440) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973625493) (lf 7600959383852160712768) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 828750301762093068) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513076) (lf 792723698397610020) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191075032088930599054) (lf 9150539902853831098384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 950349691261059092) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 129751768203276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 115457101795695841518534718) (lf 104464745218086) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 1062950674377441336) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772246155) (lf 14966833214) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 8560081965106489327636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946296333) (lf 16107044899) (lf 1946296333) (lf 1946296333)) (node (lf 7583834161) (lf 9298023791147809767454) (lf 7583834161) (lf 7583834161)) (node (lf 16174948497) (lf 792708305234821128) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107185) (lf 11812470832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 1144046259834699888) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544167936022) (lf 9298239987019668127816) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 614427) (lf 7231862344203410636812) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 8707691955289546227748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 16912449564) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 129756533358700) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 6125057700878335901710) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8707691958588081111082) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 1044949469739221052) (lf 13221798021)) (node (lf 7315365931) (lf 900812289282998300) (lf 7315365931) (lf 7315365931)) (node (lf 15906611341) (lf 6493884492663606050824) (lf 15906611341) (lf 15906611341)) (node (lf 1941613) (lf 8707800032884510294036) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 109962102112284) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 7600923341861002149928) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704470204565) (lf 1071931485487333384) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 130852622024764) (lf 16846348531) (lf 16846348531))) (node (node (lf 253975) (lf 900799095143366672) (lf 253975) (lf 253975)) (node (lf 136352328261812) (lf 950356287525617672) (lf 136352328261812) (lf 136352328261812)) (node (lf 9224371956932425629850) (lf 792710504258076684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 8560226089090658467876) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368103) (lf 113260972589096) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 14161313828) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8707628892800135020558) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8707908131370195288106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 130854635290686) (lf 79791760605864921497911300)) (node (lf 7449485355) (lf 1008911876090232860) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297862) (lf 747685508200841224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 765703206855852070) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361882121) (lf 900809546275553310) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 7600959377255090946100) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 6272532573176966791180) (lf 1777863) (lf 1777863)) (node (lf 136905641320661) (lf 6272640672762163413028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020038606860) (lf 7084360451406527102992) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126004372394033306) (lf 1062972117002059788) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 1062926485121630220) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347516) (lf 7010555472807673069606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727649128487) (lf 109964048269376) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 14966669354) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 101164599672846) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 1098975073886765104) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 130853695766576) (lf 1204359)) (node (lf 128104984289447) (lf 139651802185806) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 14161477688) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1062937482922655764) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403029131) (lf 13087604776) (lf 10403029131) (lf 10403029131)) (node (lf 532529) (lf 1144046255204073500) (lf 532529) (lf 532529)) (node (lf 14027448465) (lf 747672308961034248) (lf 14027448465) (lf 14027448465)) (node (lf 62129856716849) (lf 1071950180540858410) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559497) (lf 1144021520621748288) (lf 114910844559497) (lf 114910844559497)) (node (lf 828761849185206420) (lf 8855365002464456196160) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368585) (lf 1044923083876270092) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040562678857908) (lf 8560081973902582349860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 9372026932528314974224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 14161182740) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 6493920524759159963662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148553160883421374) (lf 134151559610406) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 107764488110136) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 756691601501437980) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906463941) (lf 1071972723750453328) (lf 15906463941) (lf 15906463941)) (node (lf 7449976939) (lf 801722101559345172) (lf 7449976939) (lf 7449976939))) (node (node (lf 79174300680324) (lf 16644333688) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 9150512888952648220702) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 8560081958509419560968) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 11946688562) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543145) (lf 9372081009808703979598) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 882795691481989156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 950352990869733412) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 8560027918612425900046) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 936842186350624810) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 1062977062656868412) (lf 9597689991)) (node (lf 7315267621) (lf 1134999473395925020) (lf 7315267621) (lf 7315267621)) (node (lf 1062970472298791052) (lf 8559919828922833928200) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091627) (lf 747687708834709540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927820697673220230) (lf 123156241842204) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308920467) (lf 9298059825442386935848) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 104462731952136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 1062957274937262148) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 122606285062156) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 8707655913298387664908) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 8781695104366632828964) (lf 17114833147) (lf 17114833147))) (node (node (lf 92370185240710) (lf 136350717116456) (lf 92370185240710) (lf 92370185240710)) (node (lf 1613893) (lf 1062965521677123622) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6789194530728616263694) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 134151828045866) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 129755526299716) (lf 92918464454791)) (node (lf 4228259855) (lf 1144019866924613660) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092016033906830) (lf 87970057519112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 855775199403425830) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 8265069185507607035956) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023635) (lf 8707502790911056789516) (lf 2023635) (lf 2023635)) (node (lf 134706483601589) (lf 8560036937906308562980) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 9150395787665754980368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 14161117196) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 8707718963693170966540) (lf 2089183) (lf 2089183)) (node (lf 139105067245805) (lf 8781442903887011250214) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31339370061861) (lf 131954281152576) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 122607358148656) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1062927584633257998) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 104465416306736) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 101167015591986) (lf 1335435)) (node (lf 97318121808009) (lf 138552693194836) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 129756532932668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 6789140490831622602772) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 7600869293167915466782) (lf 3288670225) (lf 3288670225)) (node (lf 132506252353743) (lf 6494019600652427411464) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 96767761154096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638247921714299016) (lf 1144024269602144328) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098977826827436180) (lf 8855446067257749012544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 10738565132) (lf 16711885001) (lf 16711885001)) (node (lf 1040503) (lf 96768029491236) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454609) (lf 12080021532) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 122606956314666) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 738678309348737038) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8560081977201117233194) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 134152767569976) (lf 10000343173)) (node (lf 3288686629) (lf 927828389891653660) (lf 3288686629) (lf 3288686629)) (node (lf 15906513093) (lf 15839420524) (lf 15906513093) (lf 15906513093)) (node (lf 15906726091) (lf 7010591491709087449108) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607889) (lf 9150593953745941037086) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 828737102253850632) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 1062950677867495480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 9372026969911710318676) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 6494019602851450667020) (lf 2056415) (lf 2056415)) (node (lf 136904835801273) (lf 1071946878650122276) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414891845003001860) (lf 123155906297886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691323553) (lf 116009483075620) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 747675607495917582) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 11408998442) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1099008059235991612) (lf 11208351879)) (node (lf 4093943821) (lf 927840484519739420) (lf 4093943821) (lf 4093943821)) (node (lf 100949364644900102929465414) (lf 6051171642093026263048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 828752502127525924) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 136350381572124) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 9371954888128416448552) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 114358336749576) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 13959954512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671579275) (lf 9297870661063897497616) (lf 10671579275) (lf 10671579275)) (node (lf 16845889707) (lf 950356287794053132) (lf 16845889707) (lf 16845889707)) (node (lf 15101305045) (lf 801717703512834060) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 129753378816036) (lf 17114816755) (lf 17114816755))) (node (node (lf 126455045701766) (lf 109963242962996) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295834821) (lf 122606955495466) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 8560081961807954444302) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8560118009296671146032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499205) (lf 89619861569552) (lf 127557308317776) (lf 110510650499205)) (node (lf 2886000655) (lf 1117002666804314140) (lf 2886000655) (lf 2886000655)) (node (lf 44535523123217) (lf 6125057697579801018376) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 1071947981517602854) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316511015049) (lf 1135006073083625524) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325524299813) (lf 8265096207105371308084) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 6493920523659648335884) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 6567806592340562624548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572064459407374) (lf 7600923328666862616592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 950349690858405902) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 8707745985290935238668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105000063196) (lf 8707691956389057855526) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 57728185999397) (lf 113263120072776) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 1044951123838697520) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8707800029585975410702) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 107763951239216) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 138551887888456) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 14161412144) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 8781713106670514438158) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 900812293645844612) (lf 1008913528579162128) (lf 8781713156148537688168) (lf 900812293645844612)) (node (lf 7449600039) (lf 1135020364117164060) (lf 7449600039) (lf 7449600039)) (node (lf 53331750363153) (lf 7010501413119470108680) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 828755800662409258) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316510998665) (lf 1008913531800387648) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 9298276004821570879540) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 747685508469276684) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 8707628904894762926116) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282391) (lf 8855364976076177129488) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592287) (lf 1062965520066510862) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 8707908114877520871436) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902398014) (lf 1044926379994873894) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3514795) (lf 134152364916786) (lf 1089541)) (node (lf 101716705222793) (lf 139653010145376) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925323) (lf 1728572) (lf 1925323) (lf 1925323)) (node (lf 136904835670185) (lf 93468420816916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9371756724247253647390) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 8707628889501600137224) (lf 14027399313) (lf 14027399313)) (node (lf 13577312604388730732592) (lf 1062946279820984368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1117015865977405536) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544570687510) (lf 9298276011418640646208) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761883) (lf 6789140486433576091660) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 828752495416639524) (lf 17114783975) (lf 17114783975))) (node (node (lf 123158188531856) (lf 15033171996) (lf 123158188531856) (lf 123158188531856)) (node (lf 35738356260913) (lf 122608298491966) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892515) (lf 936836692953399310) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 801734196187250730) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 1044942872669356092) (lf 13221601413)) (node (lf 2885984269) (lf 1144001175226662940) (lf 2885984269) (lf 2885984269)) (node (lf 15906611397) (lf 720652915320127496) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 1098959680723976212) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 89620801110044) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 8855247895680004816936) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 102762974726248130400632852) (lf 936823494652952584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 114359947362364) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 139647641436176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614280873) (lf 9372081019704308629600) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 8707628891700623392780) (lf 2056395) (lf 2056395)) (node (lf 1121531562716496056) (lf 104464611000356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1026913085091496068) (lf 98967321215016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115624206496) (lf 1062972118612672548) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 7231889366900686536718) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8560226092389193351210) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3473789) (lf 114361960628286) (lf 1122313)) (node (lf 3288686631) (lf 900825483422728220) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967755) (lf 6493920521460625080328) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 1071946882005975076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898505) (lf 756694358199435294) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299827) (lf 7600923348458071916596) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 134149546344456) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676543674628493180980) (lf 15839002732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478020865789331144716) (lf 8855193839290336739344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 137451705614490) (lf 950373879980359692) (lf 137451705614490) (lf 137451705614490)) (node (lf 2072797) (lf 882782497342455820) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 93469628776486) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 136351522422836) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 1062972119015325738) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8781451897892126474254) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1044931877553012784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8781713125362212110384) (lf 1335429)) (node (lf 128104447402149) (lf 131955220676686) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 116010825252920) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 765699907515662356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 1597468) (lf 130857722298476) (lf 1006739467)) (node (lf 11142328850567661928462) (lf 1135030259721961500) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027448521) (lf 90169080578056) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946225) (lf 936842191719497770) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559501) (lf 1116999922857476160) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025317) (lf 8265042170506912530496) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967257) (lf 87970325954572) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618382004) (lf 7010555471708161441828) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843104918) (lf 8855446040869469945872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 950356288330924052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714698912) (lf 130851279847436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443678942) (lf 8781713119864653971494) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1098979471933276216) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 138555109113976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027415749) (lf 1062965523690389572) (lf 14027415749) (lf 14027415749)) (node (lf 9150666052579047833768) (lf 8707655917696434176020) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887580933094851559428) (lf 16107462768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703057) (lf 9371810767442782191646) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353737) (lf 7010555456314998652936) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 97867272781874) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 1144052856904466556) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 9298276015816687157320) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 7674584201973245181964) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 9002839860469435924516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 417827) (lf 17046683676) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 129757338665068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 6493992582353198022670) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 101166478721066) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1062963868517138492) (lf 1105927)) (node (lf 7315218445) (lf 927833887449874460) (lf 7315218445) (lf 7315218445)) (node (lf 1062970472298791108) (lf 630578718649188360) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 68727060930667) (lf 9002947938064399990804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113810124955783) (lf 109964249595932) (lf 113810124955783) (lf 113810124955783)) (node (lf 12148170899) (lf 8855301938875533361192) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1098953083654209544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 134151156957244) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 1008885487810871312) (lf 10671546515) (lf 10671546515)) (node (lf 136351858458792) (lf 1004380791624548364) (lf 136351858458792) (lf 136351858458792)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8707800041680603316260) (lf 8389615731) (lf 8389615731))) (node (node (lf 335911) (lf 116559507521576) (lf 335911) (lf 335911)) (node (lf 1614019) (lf 14966620196) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8781415869095107444750) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 127554758180906) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 134153170223166) (lf 9740205152082650513412)) (node (lf 4228259879) (lf 1080969471201902620) (lf 4228259879) (lf 4228259879)) (node (lf 8191291231262545068174) (lf 765699906710355976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 792724804620124198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398541) (lf 927831144039825438) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286629) (lf 8265042163909842763828) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023641) (lf 6493893502061884063756) (lf 2023641) (lf 2023641)) (node (lf 136905641320629) (lf 6494001601647080685604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127663780156267462668) (lf 7600869285471334072336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 1071972719187050508) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 1071933684510588940) (lf 778271) (lf 778271)) (node (lf 14020088513050675216444) (lf 7674638259462424887334) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 113262583201856) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 950357389721616432) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 882783596854083598) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 11811651632) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 134152230699056) (lf 1335431)) (node (lf 128105521160359) (lf 123159530176596) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 116011630624828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 1098966279941685268) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 401425) (lf 1135043453861691420) (lf 401425) (lf 401425)) (node (lf 123709085573321) (lf 8560036922513145774088) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 1098971778305130538) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844690577) (lf 954873085252239432) (lf 114910844690577) (lf 114910844690577)) (node (lf 1098979476296319140) (lf 9298086860234290741312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885013) (lf 1062937482385784844) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 106113677910161) (lf 9298275985030361579536) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 116009483894820) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 666610814203101198) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 792726996932493354) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 8707800052675719594040) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 810734797835190300) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13624713357) (lf 1071986467847127148) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 9002812830075578630164) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 106114751733905) (lf 9298086841542593069086) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 8707655911099364409352) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 101165807665208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (node (lf 8120705081) (lf 9298167936022699835476) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 6494001588452941152268) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 936838887815741476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 1004396186398179364) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 8707601871202370748430) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 1044928579018129450) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 1071984262045827132) (lf 10134560903)) (node (lf 4094042125) (lf 1144006672784883740) (lf 4094042125) (lf 4094042125)) (node (lf 1062970471896088716) (lf 8707493781512778776584) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177963) (lf 765702107344224292) (lf 16175177963) (lf 16175177963))) (node (node (lf 927828394321764490) (lf 123158389325852) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089970077883973778) (lf 8855364989270316662824) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 8707745983091911983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 13154648132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080612379) (lf 7084261372214724771856) (lf 2080612379) (lf 2080612379)) (node (lf 12819259547) (lf 950349690724188172) (lf 12819259547) (lf 12819259547)) (node (lf 8389369941) (lf 8781442889593360089100) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 127554355527716) (lf 16980599027) (lf 16980599027))) (node (node (lf 126455112851618) (lf 138549740404776) (lf 126455112851618) (lf 126455112851618)) (node (lf 11953940559313576148996) (lf 1071979318001647654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 792711603769704462) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 828759092486406192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 130855037943876) (lf 110510650499207)) (node (lf 7449600049) (lf 927851479636181020) (lf 7449600049) (lf 7449600049)) (node (lf 1712209) (lf 1044923083607834632) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 936839992696242214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 1135014319085289502) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864357) (lf 8855364995867386429492) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 8781289767206029213708) (lf 1728663) (lf 1728663)) (node (lf 139104933028069) (lf 8707610890496253411364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399830) (lf 9297969740255699828752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 14966423564) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 104463000387596) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 96768163708966) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 950367285326413872) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1098956382189092878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 7674728336952530599984) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1098976173398392882) (lf 1597579)) (node (lf 128104984289445) (lf 139652204838996) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 129757338239036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 738671706776043540) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 13423108168) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 8264952079822667284510) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573265) (lf 765686707470549000) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 855780696961564720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 1008922877850550356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098979476296204436) (lf 9298167925027583557696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454554312) (lf 6125057699778824273932) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130803) (lf 6789203550022498926628) (lf 16712130803) (lf 16712130803))) (node (node (lf 105563922088080) (lf 12885426204) (lf 105563922088080) (lf 105563922088080)) (node (lf 17114325151) (lf 116010289201200) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 747685508603494414) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8707655929791062081578) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 1062953972912341052) (lf 11074084997)) (node (lf 4094042155) (lf 1008893184392282140) (lf 4094042155) (lf 4094042155)) (node (lf 14027366541) (lf 15839518828) (lf 14027366541) (lf 14027366541)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 17046683683) (lf 5301739535) (lf 5301739535)) (node (lf 105564995911824) (lf 9298167906335885885470) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728659) (lf 8560117987306438590472) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 1098979474886524984) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 9298276022413756923988) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 6567806579146423091212) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933528) (lf 1098968476816998436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517145063557) (lf 131951999451166) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288670369) (lf 122606552842276) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 8707610878401625505806) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 104465013653546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 15838576700) (lf 13355835527)) (node (lf 7315365925) (lf 1008905279020367900) (lf 7315365925) (lf 7315365925)) (node (lf 100948774286038799349235726) (lf 6272532570977943535624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517101) (lf 90170691387428) (lf 16980517101) (lf 16980517101))) (node (node (lf 9346855575561) (lf 136352529055772) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 9150666016837537234984) (lf 31339638579221) (lf 31339638579221)) (node (lf 778263) (lf 8707908112678497615880) (lf 778263) (lf 778263)) (node (lf 66528306045013) (lf 1062977066146562152) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1302683) (lf 9371657637358869921808) (lf 1302683) (lf 1302683)) (node (lf 12013887643) (lf 950360685840629772) (lf 12013887643) (lf 12013887643)) (node (lf 1843421) (lf 97865930522636) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1384489) (lf 113261777895476) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 1004407181917274154) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 8707655914397899292686) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 101166881374256) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261177481) (lf 107212047613968) (lf 8781713142954398154832) (lf 110512261177481)) (node (lf 7449436199) (lf 1135017065582231580) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192783) (lf 6272631650169745866760) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 1098969579281874982) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 97317584773263) (lf 1144013272338382900) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325524299797) (lf 9150593965840568942644) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 666609714691473420) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 6789167521225479897124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88521357615255) (lf 8265006115321614434320) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 1004392886386851854) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348696) (lf 107761535320076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 101166210285606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112224777) (lf 116561655005256) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1044957720908464176) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 8781587005880947834894) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 8560226095687728234544) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1106053) (lf 3490127) (lf 8781695110963702595632) (lf 1106053)) (node (lf 97318121824421) (lf 139651399532616) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745161) (lf 14966718512) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205353373736) (lf 129751902421006) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 900812294115631238) (lf 1080971122617221136) (lf 129757942218856) (lf 900812294115631238)) (node (lf 7449403407) (lf 1144027563506122780) (lf 7449403407) (lf 7449403407)) (node (lf 62127843385361) (lf 7231862342004387381256) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 93469226270762) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 1080969474624847936) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 9372062981116543303732) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 765699906978791436) (lf 5973385289) (lf 5973385289)) (node (lf 134705544077493) (lf 93469494558756) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014166282383) (lf 9150512881256066826256) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 1062972117136277518) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 127552744914956) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544365527102) (lf 1071947978161750054) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3539297) (lf 936849882932019256) (lf 872488965)) (node (lf 128105521225897) (lf 136355548954736) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663115) (lf 1826876) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 792714902304587796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559947) (lf 15033720928) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703081) (lf 7600923336363444011038) (lf 7583703081) (lf 7583703081)) (node (lf 16175079633) (lf 93467615510536) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 1071953479075741744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245633052694) (lf 9372081002112122585152) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 680011) (lf 738667308729532428) (lf 680011) (lf 680011)) (node (lf 1144050661371822310) (lf 7674674287159932289060) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 303139) (lf 16107044892) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 116011631378500) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 1071944681774759950) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 97867943788586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 1062957271447273532) (lf 11074183301)) (node (lf 7315218469) (lf 810740295393411100) (lf 7315218469) (lf 7315218469)) (node (lf 14832672909) (lf 6051162634893771505672) (lf 14832672909) (lf 14832672909)) (node (lf 15772246187) (lf 9932603412) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 107212987154460) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564830864) (lf 9150395800859894513704) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 119311307415701) (lf 1044909887320457224) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 127554087092284) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313360516) (lf 756683904920027152) (lf 116560313360516) (lf 116560313360516)) (node (lf 136902151184553) (lf 9298276037806919712880) (lf 136902151184553) (lf 136902151184553)) (node (lf 1663131) (lf 9002776796880513089548) (lf 1663131) (lf 1663131)) (node (lf 1121530463204868280) (lf 7674728330355460833316) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8412526037914533249156) (lf 105564391079976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194036617376) (lf 1071972720797663268) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906709733) (lf 7674611224670521081870) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8707800044979138199594) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 127556100358206) (lf 40134926016521)) (node (lf 4228259883) (lf 927847081589604380) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967751) (lf 81372987424776) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523751535) (lf 1098968479770247204) (lf 8523751535) (lf 8523751535))) (node (node (lf 44533509398543) (lf 810737553727979550) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 720654015100207116) (lf 1777875) (lf 1777875)) (node (lf 112434676557187076642734132) (lf 15973220462) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10478164980977407000588) (lf 9150341744470226436112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 137451705548954) (lf 1004417075508805644) (lf 137451705548954) (lf 137451705548954)) (node (lf 794719) (lf 936825693676208140) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 6789194543922755797030) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31339370061863) (lf 138550545711156) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 1071979318270083114) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 828740400788733966) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 1062946276330930224) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 9003074054247129382960) (lf 1597573)) (node (lf 101716705222823) (lf 136353267253326) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035269) (lf 950363987328352312) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 828750302298963988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885787659) (lf 10940039198) (lf 134156257230956) (lf 2885787659)) (node (lf 1450033) (lf 1144037459110920220) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 6494001586253917896712) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 1044928582776586282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773257) (lf 1135012670153392192) (lf 97317584773257) (lf 97317584773257)) (node (lf 134702591025301) (lf 8855337980866691924032) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901705) (lf 882793497290637324) (lf 8120901705) (lf 8120901705)) (node (lf 9150688575524852891828) (lf 7231916400593078714404) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191210140627843104910) (lf 9298167898639304491024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516127) (lf 116008409333780) (lf 516127) (lf 516127)) (node (lf 1013431976446263456) (lf 134149814779916) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443547838) (lf 129753513033766) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 12348522552) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 139654620758136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906513099) (lf 14161576004) (lf 15906513099) (lf 15906513099)) (node (lf 9150666052578913616040) (lf 96766955749396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731940491) (lf 16107044931) (lf 9731940491) (lf 9731940491)) (node (lf 35737416572945) (lf 9298059819944828796958) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 7231916385199915925512) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 1062947379332612146) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 9663905808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 9372081006510169096264) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 101166076067876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351843) (lf 92369580261406) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1728672) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 738668408241160206) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 855777391849996330) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1071971067906097212) (lf 1006706695)) (node (lf 4094042149) (lf 1008898681950502940) (lf 4094042149) (lf 4094042149)) (node (lf 990906280788394124) (lf 7231754255613330292744) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68727060930661) (lf 130851816718356) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 711647915559436422) (lf 116559171977244) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 9150449844055423057960) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 9127297032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 1310780) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546503) (lf 1080943082922541072) (lf 10671546503) (lf 10671546503)) (node (lf 136352328261800) (lf 950340894631034892) (lf 136352328261800) (lf 136352328261800)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749)) (node (lf 8523833459) (lf 114360215797796) (lf 8523833459) (lf 8523833459))) (node (node (lf 843815) (lf 123156577386536) (lf 843815) (lf 843815)) (node (lf 1630403) (lf 950356289538883622) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9002776797980024717326) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 129753781469226) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 8707800059272789360708) (lf 9740205152083120300038)) (node (lf 3288653839) (lf 1116998268757737500) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125297806) (lf 792721504474628104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 828753601639153702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398537) (lf 1008895937332641822) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286613) (lf 8855337974269622157364) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777815) (lf 639588116927201292) (lf 1777815) (lf 1777815)) (node (lf 139104664576213) (lf 6789149506826970382372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038557708) (lf 8264952072126085890064) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221977629) (lf 1071979316256817164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 1098955282677465100) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 8560081975002093977638) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 116561118134336) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 950360688256548912) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 936826793187835918) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8560145030894435418160) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 828760191998033970) (lf 1597575)) (node (lf 128104447402121) (lf 131955623329876) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 116012436029500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 10738630676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 13087703092) (lf 13624254603) (lf 13624254603)) (node (lf 925745) (lf 1144052852273938460) (lf 925745) (lf 925745)) (node (lf 132505178595529) (lf 8707610875103090622472) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 11409817642) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6493974569610265067656) (lf 1080973874818842696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098979476296319124) (lf 9371873836529263165504) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272265) (lf 1071944681640542220) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 8781442902787499622436) (lf 8523817079) (lf 8523817079))) (node (node (lf 123705863954577) (lf 10603446300) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 122606553661476) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 7010429358823966933006) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 7231916403891613597738) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 127555697705016) (lf 4630814725)) (node (lf 1400875) (lf 864777994168942620) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 1071986468652433516) (lf 15906463885) (lf 15906463885)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235))) (node (node (lf 43431850270727) (lf 16912769148) (lf 43431850270727) (lf 43431850270727)) (node (lf 132504104607913) (lf 8265096195010743402526) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 8781442887394336833544) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 855785095008075832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 109960827043856) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 9371954912317672259668) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 747674507984289804) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 1044925280483246116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 113260301500446) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 950356289404665892) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 6272640660667535507470) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1062942977796046890) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 15570108476) (lf 11208302727)) (node (lf 7315365937) (lf 864790088797028380) (lf 7315365937) (lf 7315365937)) (node (lf 1062970472298741900) (lf 76974940848136) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484331) (lf 792723705108496420) (lf 16980484331) (lf 16980484331))) (node (node (lf 927828394321764486) (lf 131952334995484) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482805) (lf 9298086847040151207976) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 107761266884616) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 1062963872007028816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946378259) (lf 8855148803294062952464) (lf 1946378259) (lf 1946378259)) (node (lf 16845889715) (lf 1004392886252634124) (lf 16845889715) (lf 16845889715)) (node (lf 6241820701) (lf 9002803818478277361676) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 8781713118765142343716) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035920284480454790) (lf 139649252048936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 1098994318696153126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 7231916388498450808846) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 7010591507102250238000) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 8707908152260916215888) (lf 110512261111943)) (node (lf 7449485327) (lf 1008916274136809500) (lf 7449485327) (lf 7449485327)) (node (lf 53331750412361) (lf 1062937482117349384) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 1044926383753330726) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015053) (lf 810740302842593320) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864341) (lf 9150512901047276126260) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827015) (lf 78074720927756) (lf 1827015) (lf 1827015)) (node (lf 139104933028053) (lf 91270471270436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399822) (lf 9371756716550672252944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311901) (lf 116009215311886) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 7674728317161321299980) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 828753594928267302) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 950373882396278832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 9529950222) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 8560172052492199690288) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 11945869362) (lf 1335443)) (node (lf 101716168319113) (lf 131956428636256) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 130856044576828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 9002749779680795328532) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 4362477585) (lf 8855247890182446678046) (lf 4362477585) (lf 4362477585)) (node (lf 132505178595473) (lf 7231889363602151653384) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 882802294725836848) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850312) (lf 1135023667417153620) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228325427) (lf 9371954901322555981888) (lf 4228325427) (lf 4228325427)) (node (lf 761939) (lf 6272631652368769122316) (lf 761939) (lf 761939)) (node (lf 17114800375) (lf 801730897652367396) (lf 17114800375) (lf 17114800375))) (node (node (lf 123156108132496) (lf 13422362652) (lf 123156108132496) (lf 123156108132496)) (node (lf 139650863194270) (lf 122607358967856) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925351) (lf 765699907113009166) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 8781442906086034505770) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1098982770468175932) (lf 13221568645)) (node (lf 3288686605) (lf 1080950779503951900) (lf 3288686605) (lf 3288686605)) (node (lf 15906611409) (lf 15973638254) (lf 15906611409) (lf 15906611409)) (node (lf 16846282987) (lf 101165002326036) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301854223) (lf 17046986878) (lf 5301854223) (lf 5301854223)) (node (lf 131954281685160) (lf 9371954882630858309662) (lf 131954281685160) (lf 131954281685160)) (node (lf 1744981) (lf 8707691939896383438856) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 12349341752) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 98966046916740) (lf 131951059927056) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308769138242388008) (lf 9372026976508780085344) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1728715) (lf 765688906493804556) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933496) (lf 11006345252) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125906229469349) (lf 136350046027806) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 950373881590972452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315693605) (lf 8781397854696597929998) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 7674728333653995716650) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 15972810812) (lf 11208417415)) (node (lf 7315169293) (lf 1116991671687872540) (lf 7315169293) (lf 7315169293)) (node (lf 100949364644900102929465358) (lf 6493893499862860808200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 936838893184614436) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175854093) (lf 138549404860444) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 9298239969427482083368) (lf 64325255864371) (lf 64325255864371)) (node (lf 974919) (lf 127552476479496) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 1099005863165591656) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 7084306408210998558736) (lf 1269907) (lf 1269907)) (node (lf 16845791403) (lf 116007872462860) (lf 16845791403) (lf 16845791403)) (node (lf 16980386013) (lf 8707691942095406694412) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 134151425392676) (lf 2089211) (lf 2089211))) (node (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495621) (lf 950373881993625642) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 8781442890692871716878) (lf 7047274567) (lf 7047274567)) (node (lf 3211577) (lf 855780690384879664) (lf 3211577) (lf 3211577)))) (node (node (node (lf 756683911430455428) (lf 810737552788455440) (lf 129756331606096) (lf 756683911430455428)) (node (lf 7449600043) (lf 1144024264971190300) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412305) (lf 6493992579054663139336) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080995317913796814) (lf 11141382182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114909770817679) (lf 1144021519816441908) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987297813) (lf 9298167918430513791028) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 8707529812508821061644) (lf 2023575) (lf 2023575)) (node (lf 136905641074869) (lf 765702100633337892) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88521357615247) (lf 8855301925681393827856) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107741) (lf 1004393985898496014) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 8560226075896518934540) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104597410012) (lf 855775192826740774) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 31339370061833) (lf 123158724870216) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 1062965522348212272) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 114358739402766) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 8707800048277673082928) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1138821) (lf 3244369) (lf 9003056039848619868208) (lf 1138821)) (node (lf 101716168335525) (lf 116562057658446) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 116010422599730) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 130851414065166) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900812294115631236) (lf 1144021517400522768) (lf 130857453863016) (lf 900812294115631236)) (node (lf 7449600015) (lf 1135023662652096540) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192721) (lf 8560027915313891016712) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 855777398426681386) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773261) (lf 1080971125838446656) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322573461) (lf 9372080995515052818484) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 792721504743063564) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513108) (lf 6789194542823244169252) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014031999119) (lf 9298086833846011674640) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 1071979316391034894) (lf 4362592287) (lf 4362592287)) (node (lf 8302034753247350751392) (lf 9003074034455920082956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884494345342271550) (lf 11140562982) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1044936275599523896) (lf 1409359877)) (node (lf 128104984289417) (lf 138554572243056) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 14161526846) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 7674638249566820237332) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 15944059559941) (lf 15033983072) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362477585) (lf 8265006123018195828766) (lf 4362477585) (lf 4362477585)) (node (lf 15101206673) (lf 6789194527430081380360) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 1098975076840013872) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 1144037463741677664) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544570589206) (lf 9298167929425630068808) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007691) (lf 7010501415318493364236) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 16643981340) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 127557510103144) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 10738581518) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 828755793951522858) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13153894460) (lf 13221666949)) (node (lf 4093992973) (lf 864783491727163420) (lf 4093992973) (lf 4093992973)) (node (lf 15906414733) (lf 6272523563778688778248) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 107762072190996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 107215269134364) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 9297969753449839362088) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1062924286098374664) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 129753110380604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 810727101253779472) (lf 1237015) (lf 1237015)) (node (lf 105565532881064) (lf 116009215262728) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056347) (lf 93467883945996) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 8560172045895129923620) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682161262724) (lf 109962437656616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115221553312) (lf 1071979317867429924) (lf 106115221553312) (lf 106115221553312)) (node (lf 16443580645) (lf 8560054940210190172174) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 114360618450986) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 129755123646526) (lf 9740061023700435124228)) (node (lf 3288686607) (lf 954868679756480540) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967695) (lf 738678308946083848) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 11007164452) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 878307491057238046) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 9298023803242437673012) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 6051171644292049518604) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 16375873652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038606868) (lf 9297915697060171284496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 137450900242586) (lf 1062965519932293132) (lf 137450900242586) (lf 137450900242586)) (node (lf 778319) (lf 1044912086343712780) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 792724797909237798) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663433) (lf 139650057355316) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 14161362986) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 8781478919489890746382) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 1071953475719888944) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 129754184122416) (lf 1138823)) (node (lf 97318121824393) (lf 138552290541646) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 1062965522885083192) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 87970862825492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 13087522846) (lf 134156391448686) (lf 9597722763)) (node (lf 401449) (lf 1117024657037197340) (lf 401449) (lf 401449)) (node (lf 16174948559) (lf 6789149491433807593480) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 1062942981286101034) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817673) (lf 1135014321366990912) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322458773) (lf 8265069192104676802624) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 936836692819181580) (lf 15101272277) (lf 15101272277)) (node (lf 9298262528114529304756) (lf 7674638258362913259556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140627843072142) (lf 9298239956233342550032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1040447) (lf 1062965520469164052) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 6272559595874242691086) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 130853024677926) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 104465953177656) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027415693) (lf 1062965524495695952) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 6789203541226405904404) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 16107724912) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446953) (lf 9371846796239801221150) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178546321) (lf 7674638242969750470664) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 1098976176351641650) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9371954909019137376334) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 855774093315112996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 1826976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 7674584203072756809742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 882798990016872490) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 13959299132) (lf 2617319431)) (node (lf 3288637453) (lf 1080956277062172700) (lf 3288637453) (lf 3288637453)) (node (lf 1062963874826322060) (lf 7674476113383164837896) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389533805) (lf 134150351650836) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600770206283894702214) (lf 116561319460892) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 7822320299542938452008) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002018649834406036) (lf 8560145008904202862600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 12751994942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871553228934) (lf 6198817656675055681552) (lf 86871553228934) (lf 86871553228934)) (node (lf 1116998273120764072) (lf 116009215295500) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389402717) (lf 8560081960708442816524) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 8707908128071660404772) (lf 8523833451) (lf 8523833451))) (node (node (lf 127004935774343) (lf 131952670539816) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 116009617293350) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 6567833601843698991118) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 130853293113386) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300036) (lf 3441023) (lf 8707908145663846449220) (lf 9740205152083120300036)) (node (lf 7449485351) (lf 1135012667535654940) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125265038) (lf 828750301493657608) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 91270203015206) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605750796) (lf 1008913529518686238) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325524332597) (lf 9150485879449511854132) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728711) (lf 7674485122781442850828) (lf 1728711) (lf 1728711)) (node (lf 139104664576181) (lf 747687702123823140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302559) (lf 8855247882485865283600) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 1098994316951322636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 9395732492) (lf 1827023) (lf 1827023)) (node (lf 14020088509751603462204) (lf 8707655927592038826022) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241161) (lf 123158187999296) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 116010288382000) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1044913185855340558) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 8707718983484380266544) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 9002839868166017318962) (lf 1204363)) (node (lf 101716705222821) (lf 136353669906516) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560226109437932765320) (lf 122609505796156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 6567779561946705330196) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (node (lf 4362477609) (lf 9371702681051725103134) (lf 4362477609) (lf 4362477609)) (node (lf 114912858284177) (lf 91268592222216) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 828759099197292592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 1135017070347386952) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 1098966279404814348) (lf 16711950553) (lf 16711950553)) (node (lf 991351) (lf 9002803831672416895012) (lf 991351) (lf 991351))) (node (node (lf 123708011454623) (lf 11274616860) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 116009618112550) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 81373390077966) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7674638261661448142890) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 129754720993336) (lf 9463472261)) (node (lf 128654337392778) (lf 900806791724777500) (lf 128654337392778) (lf 128654337392778)) (node (lf 14832771269) (lf 1099008065611399276) (lf 14832771269) (lf 14832771269)) (node (lf 16846266603) (lf 828743699323617300) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080514063) (lf 16912449603) (lf 2080514063) (lf 2080514063)) (node (lf 132503030800529) (lf 8855392005370522796062) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 96766150443016) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 1044936279357980728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182836931262867980292) (lf 113259361976336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 9298239993616737894484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 1062939679261163556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3557105701) (lf 116558836432926) (lf 3557105701) (lf 3557105701)) (node (lf 106115691389089) (lf 1004399484933111844) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 6494001589552452780046) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 1098971775351881770) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1071986461069115452) (lf 10134610055)) (node (lf 7315267597) (lf 900818886352863260) (lf 7315267597) (lf 7315267597)) (node (lf 61028331806735) (lf 720654014831771656) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 801730904363253796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 131954482479132) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538930286643) (lf 9298167911833444024360) (lf 33538930286643) (lf 33538930286643)) (node (lf 974937) (lf 8707800026287440527368) (lf 974937) (lf 974937)) (node (lf 68727597867093) (lf 1071971071261786192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579283) (lf 9150296708473952649232) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 1004393985764278284) (lf 12819194011) (lf 12819194011)) (node (lf 8389369885) (lf 96766418878476) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 9003074047650059616292) (lf 2072827) (lf 2072827))) (node (node (lf 1035920284480454790) (lf 105565196386356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953940565910645915652) (lf 1004399485335765034) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 7674638246268285353998) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 7674674293757002055728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 8781695128555888640080) (lf 92918464454789)) (node (lf 4228210727) (lf 1080973869248479260) (lf 4228210727) (lf 4228210727)) (node (lf 62127843434569) (lf 10738532360) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 1062940782262845478) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992841) (lf 1116991674574110772) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661720085) (lf 9298086853637220974644) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023647) (lf 720657313635139596) (lf 2023647) (lf 2023647)) (node (lf 139104933028021) (lf 6494019616045590200356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960982613777367054) (lf 7379562399781945344016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074909) (lf 122606285078542) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 8560172032700990390284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105000128732) (lf 8560118003799113007142) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1004417077924724784) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8781505941087655018510) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 8707746005082144538672) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 8781713126461723738162) (lf 1597587)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 130856849883196) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 90169885884436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 9150395795362336374814) (lf 7583834161) (lf 7583834161)) (node (lf 15101206729) (lf 7674611221371986198536) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510795824) (lf 936845490254381104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252833928) (lf 1144030866671910996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825623079) (lf 9150666030031676768320) (lf 3825623079) (lf 3825623079)) (node (lf 761931) (lf 6493992581253686394892) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 9002812838871671652388) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531870) (lf 13825064988) (lf 123158188531870) (lf 123158188531870)) (node (lf 1581121) (lf 14161281084) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 792721504877281294) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 9002803834970951778346) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 12751192124) (lf 10000375941)) (node (lf 7315267627) (lf 1116979577059786780) (lf 7315267627) (lf 7315267627)) (node (lf 14832771213) (lf 16376291444) (lf 14832771213) (lf 14832771213)) (node (lf 16040943819) (lf 855765297222090772) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 17046683715) (lf 87420906365067) (lf 87420906365067)) (node (lf 131953274978448) (lf 9372026940224896368670) (lf 131953274978448) (lf 131953274978448)) (node (lf 64327135043605) (lf 101164197019656) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 104464342564924) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 116558232961156) (lf 136349106503696) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288703145) (lf 9298276029010826690656) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056403) (lf 7674611223571009454092) (lf 2056403) (lf 2056403)) (node (lf 1121531563521802424) (lf 8560145024297365651492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810740302977712260) (lf 138549069316126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115624272048) (lf 1004417077119418404) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564549) (lf 6494019603950962294798) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 8560172049193664806954) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 16375513148) (lf 13356032135)) (node (lf 7315365901) (lf 1135006070465789980) (lf 7315365901) (lf 7315365901)) (node (lf 100949364644900102929432590) (lf 639585917903945736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1044925284241702948) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361898509) (lf 138551552344092) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834789) (lf 9372026945722454507560) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 129751499767816) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 15570567272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 7379454313390888255504) (lf 1269899) (lf 1269899)) (node (lf 104465551409306) (lf 122604942229516) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810645) (lf 101164465455116) (lf 1810645) (lf 1810645)) (node (lf 2056435) (lf 6494019617145101828134) (lf 2056435) (lf 2056435))) (node (node (lf 31338833174565) (lf 123157382692916) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369674949) (lf 1004417077522071594) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 9002803819577788989454) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 882802288551755824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 878307490117713936) (lf 130855843250256) (lf 900799099506311300)) (node (lf 7449436175) (lf 1008919572671741980) (lf 7449436175) (lf 7449436175)) (node (lf 62127843434513) (lf 6789140484234552836104) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374734) (lf 792727003643379754) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114910844559503) (lf 954870336271843392) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740197) (lf 9371954894725486215220) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002143725928598) (lf 81373255860236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461525) (lf 7674611236765148987428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282395) (lf 9371810759746200797200) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 116008006680590) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 8707800028486463782924) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 882796790993616934) (lf 2089087) (lf 2089087))) (node (node (lf 57728186064937) (lf 131954818023496) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 1062972119417978928) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8707908115977032499214) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 8781587024572645507120) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p35683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac1c891aea40b15442bd881910d61efc901c38d212548061cb83c2a3ff142c2a8857aa2e315b48b851fd8f0646542bd51fb8962162a8fcc573073642728fbc50d0bee1cca8fac569072645f22bbc509090215da8f9c0c7216547c625c8548a3df179c31451ed893a11ba8f5c56323a147862b4871923c147a62769188a3b3172c0e051898ae646228d7c74923b2424a8c4c3952139133e2b084ce90d321ac434918890431f843f4886b10461efc41091af02e5479e1c585690cca0a7c1d787e110d61efc434817309c21e1a8f2c6650d41448e25a91228f931fb43e451e38ab6129c2c351e1871e1e0a8efc2f91e41477642787d8a3b71c7c38d85aea3b30d848c25149a29205ca8ebc85f10ba1db28eac74906ea45fa8e9c55d23a31d5c3bb51cf8fc21fa443588230f7e20840b985230af545fe1c2917f231145168a28868a39b15c41cc818b0a8e1e328d1d1a30f7d472e233867c8eb31d6c3ac85aea39312e43ac86cea337171431447c78f8e466c1d751c78ae21d741cd8792a38b031c23551c3896a157c26751c1896a133a265c3d9099546fe2488421089946f63f4915502e946ee2e2865e9d6b3ad41d38e9aa37312d426551b790462082043c555227902160428005010d46d62ae8776a3670a741d7515b8c26456a3a2c5e10b8a1d128d8c56b016e05da8d7c4d90af546b62528584a3571bac37d85aea3530a7c1d85161896645828d3c66b0cde16ba8d2c565212e206443587bf212545ae2b4916aa34721ac40c516b8af6206443587bf10d245aa8c1c56d230546860ac80bf0311467e84b83ad233b20848cdc8230fd1466628c861d0e85465e2b6851722e1465640c919390d621a28c8c749212e206443588692309463e3ab918d8ac6196c3bc518b8e9246262b48719070a1e0a8c3c15b0ae642741b1814b05a546162b4871907221e0a8c1c5130ab216228c0c78322ff21a443587e1075945f63328784a2f71c641c2916ca2f31c648b651638ada458a8bbc29f075d45d61f4841a900b20143b5517390be2172430c861101e130a8b8c55b0b11203e427880ea2df12cc28184c30c0a425a8b6c5690e9245043c1885d10be21b28b5c17309c21e0a8b4c7bf10d620642bd51678eba1c748b2c571072e1e328b1c51722a54586261880f109e1ee40b3515f8bc21e2a8aec76b0af62016402885ca2b71c742b886070b5e1d6c335878aa2b314ac3b551578da21daa379c6e70de616ba8aac8230f8d1ede42f87b6a2a715742c4515189fa1cfa8a7c72f229b20844118852a2970e0c84f9149875a451e3df914590d61f828a1c5710e3a1e328a0c7490ed544fe14f8ea8a27b054c84f816722771efc43587b48853057c2148548a1b315b486c51398dfa44de289873ea26b157c1ec84cca267024c86d45f18be217bc27f51318c8219ea88ed11d0d8e007c2d741d7835e17c40eb512f8b8a189a896c0f5016144162f3910488ab17b4320845503b144ae35885c50bce084431351298ba61c22893c5e7042243b2867c4e909d6433a892c5e10cf51f763e588590fb9448e2ac84cea24314643118740a23f026411b511d83660c0436382d28fef205c3fb511b886a11242a4511987d6106a88bc03f027944562ef8600a22711142a45111876a0b0a887c3ed004144361e484bf07a9442e2e386288e8b1a9431441d780be075a39ec73d09d61d12884c6350cbd441e0af815d0041441602c81d88f4f21643d351038ac61dda880c5a50cf51e563ca8002a1ff016411b859d03b143f62e8865e830f061c06650fb8c86152287cc84110b220ba1ebc3c90b7e12fc1eb50f7888610c42a447d590ae1f5287ac54308a11dd63ba85330ef943ce2f08628a1e3178431348438fea20d641a8842a1df06b402081bea1db01640ea482b835a01242eb81c48f3716443cd882aa1d718dc31c8548a1d306b42ea86c7038e002416950e1840a06b487381c30b26165487050e7800a001c0ea859d046d439631d8236a1c70f2c02485d707c543860ea8455801e08da227c4550a62113a86fc42508a1211e3d487f3908e1fca86ec1ad0092175c0e150db8c8208da86cc5590a1e161a06ac86b0f7d034e069800f01a9264e36383050e1926264b889890dbe264a86bd089211a1a1c84750d5813e1522869c5ed0c6a1a0a868c3b1109a213c3f250cf8ada160c3c5854308d11ff641e87fc8c5b15b428a84ad0b0d18ae31685930c5543362b684b50a1e13fa865c1e903ba321a864c56d0a2e1622863c56d091a108423550b18ade42c2862c0930161430e320867ca183190c11b50bf86ce42f63b0875f0b5d42ee852819121730564010441d87d60fb40ec4417883a13a420b480d816e203285bc63f0c7a1522406c0bb1369181640d860390be20322c7c6050b1e180a85ac7b7100b217c40d479d8f3a201226dc4e109b61e0a859c56f07d21084245846aa1630fa423750af8eba1e3a856c56d093e156c2c250ab8eae1dea854c42108951a066468ca703da32c233fc6810b3a19fa853c78306c31f1c411887286bf0d842a3835ea14b052c0ab8190a147171c31250a18caa19742d7509f8ad6054c84d509d82b6062a84dc38321254266346868920a1425e2b285030a9a15ea84ac9f3065a278a849c14902e5424604880950a91313609382d2805b424401680291899424669480251909) (ReplayFast.packedGroup 6 0x19941c78786a23b156c2c250ff8c46105a873c74923e9432e1f48412a17715642c4485f87be46e242cc61d07b2105a42bc555250d15962b291ce90431594410484f8ae642ea426c71924cd21062a6916e907b0ccc929483383664472414c2fb2585209e2b791ec904715948ff4789836243fa22ac1b108a915fe0f390ca8acf06c487341758ad605d2164c5650afd06ae0d582c887a70f241e943d587920f5222dc56708b5130e25984c2898312cc260457d8aca15f23c1c5690f0505e62b5817882e315ac0b841778ad605da3c2c5690f091e062b4878088c315a43c4445f8ace118222ec56708bd11662b384588373159c22e41a5834a06e23ddc8230f75205e42c88408fe321643f847b390b21eca3e5c8590f951ebe41e87ae89c7213c2714815909e21323e8c85f0fa11f7e3ef88328ff31f7c3fc4809902e20223d1c8170f45164642b85908f2b215c3ca4591904e16423ccc8290b21138e40a84e280071e6400145778aca15da96cc14902e715ac0b945798aca15e2094c3010d8e04a416944cb8a22157c26547878ad21e1a84dc56b2135457e2b8915ea3c715b48f152d7833248828a9c57122a50f5e01983d6a20b06bc882511f8362447a876c1af21d944ce0d89132932717544c950e9860a43a220ec1af08394b562f690c2a18306c486050af8ae242ba0e3c1ad038d07160d681c487c70f2c1f146cf89721b3a096c4bb025907060d681c0838706b40e141bf835a06fa0ecc1af03b1162e2b6858a8b1315b42c445878ada161a2c2c56d0b0907560d781d483a706bc0e941d1835e0742269c4b509a5133625a84cc89a312d4268446b8ade11aa2c6c56d0b190fd61e683f4846f06c411b446d8ade11b2234c56f08d111be2b7846e88e315bc23847938ae21e4a3c5c5710f151e3e2b8878e85a706cc1694c4d836631320c7c573031d06262b98188a13b15cc84e418b8ae6062a0c6c57303191e362b8878c8f2315c43c852bd8a2a4af2969c7512285472639091c8a24f06bc89350ad8a2a42b2852c573214906462b98190a5a30fac27f52cf87d2125c20d52cd88421142965c61d0e75486e90d872ea593043c042522f8a9e1d2438a922ea2bf1c8c8af52c78dfe1bb48d346518ca248623bec6570e021df2962c56f07d213fa961c2f505fa3c8a8d0c57323414b0620f80a308a14afe25f8c0090c31b7c43052bd8ada156c24f8586a56b1b7c95a48618966155c1bd876b026a218295dc1cb1f0d487e90f8730a57317e493952b7817e030c01051ad8ab646b295ac55706f64a1a2bdc5650af54ace0a99202a45f142c91752b1866a4abe38b872ea55b1084955c55b091a112a954c153235d4a9e38a87490aae0dec36c922fa45e1daa952c84b0e554a8e1c791fca543129c0cd51d9835a476294fc12f23814a768a283aa8ff71f841d747558eaa1d4c2d747ed909e1fea3dec7ed0f794a6e2ae91faa533157490852978ada454a921c33124854a568a68732a2fb15a48be516ba2d6136426b90a6a3f715b40ca91faa38b15cc1f4849723894a4e0578020a52315b42c48585244f12c40cd51ad8ada46b2435c56b244d1efe2b583b10fc21f94435884f0f7e21340b984e10e654a3e3db87e28fb31f0c42787d924814a3631a9218a51704bc267c513099d45862aa9160855f0cc415783b0a51306b41895287826a45828b4c55102a645a2942c71d0e7d45a62b5916921354a0e09a8166a4eb0c4c93a83148f2f000c40b8796a5030cc41d8527f903221ac3df909ea1b706c486d527d8b8a16ba93dc15f084a1522849c56b0722424a93cc203191549de259812f098549d602281c2a4e71c5c19a8732a4e32064937c86b0f7e480e2b59202a49f1ccc331924f10a1204641188108f631fb43d847ff90d61ffa936c7570dee1dda935c03900f949a601b80b0a4cb15a438a9264a1cb06c48725267871e4902932c6650d421e1c931d193106d4986295852102cd133e25a84cea4bf136426b8326a4bb12cc28381350dba155426144cb896a132a89ac4b52269496e2fe850d00ca0f9c23c8408a4b3010c0585257904a49563f583b2a4a70e141d6525187020ea2927c6a1107720f441d515189da4542926c5630cb61dca7b8c71f0c0e1cea7afc4ff0e7618741fa4db79ebe36dc13f8f70a497158c3b952178aca485a924c5630a91133e37a84cea48f1f841d846819eda080c34052458ac61de2921c297076549060e58326892b12548585217a42e47fa91fc8710fa720f43e951498ad64522917c72f10bb48bc42e51bd8ad60a7405b91bd075d429e2b490a6a47b487c39751818ad246028aec74922b948ee09d8139004145761bd86d922b948e62b0877aa46f10842a4514f8a16425c36e914ea46b0cdc919c36d075947f62b2854f0e9247f2918c1350aaa1b748b0522f90be212a916c7bb10462192853d0a702e5482e2b8920aa45714cc29a8362a45312cc36b84c2a44f05cc8a383b0a44b119c0695223a28a0eba910c56d23f5487e301884aa43b0ae41e3516d8e2a45b28aec5650a16153c8ae47d790d61f5a90dd1931091204e435881309c5486639087230b5d485e8ce83b0a42b14ac8c252138da21cba908c56d095614542c247eb8fda1faa907c871100720f4401520d8da24742905c7510f19482638185610eed481e1c083aca40b054c2b59204a35f)) (q (ReplayFast.packedGroup 6 0xcaca2d89ab0e5e212442587d7232645cc9ac8995231213b494b89a90aa650d48a0874905c21e043c1828306494d661c892dc950f474c54351cda6b2162427584ed23994d6629a853307324d64a31c3990f19517e3858e12a0474d94811545d873213ac3c653658ab64d92811d45d068a0cfc811870b28be2792a30c4ad00f6145420d458d8a2a12b42c6545f8dae3b9a811c55d28560d1419f9022a43f141c90f84c2a047474481189e113b217dc76f545d867e2772a2dc3970eba1e342759170a8b3408c76f5457894e162aa2ac33f0281514e3858ee6a89b188425784169a3f09c4139826b1b79347668e944d1a3e3e4c12c8d38a89b08e4127824d1a79347e12082431a91347668e8f091a3e091c77b4d1da89a34741298efca8a308e4128824d1f69513e12082451fc9513611e823b1a49408e81186250b3e1c327cfcfe91aaa091c7cf544b808a51262ea81c6a4cb17dc93254438a16510aa23c5210af546563c391950af151160a489bca887141c50954058a9a130a8efc5030a0a27f2811c5c728093aae120824d1f4139967328eab23be4072755c2e305ce3cf2732cf5d2046417a72bce651d560b8c72b4eaf8ba2071a732cecb1cca3abaa20c717247950fe36e8972a87b1b6490dc74924361e0aa1dc72f287345342bc5437a47a50d436e89e4a86b1b5c91e543386c643041af542f800e08da732c2df1cc9395e17c8e569d5750bc75554318932162aa17c2e71cb550b62918521214d408e16f9022a85714542c454298dba1b6450c4c5799ca315c0738d9ea84f121c2be5425870605242b283aca8471e343c787210ca2469ca10c7010ee94cfe94c855d094a196c99f918ca83f05249e95419a832202aa0ec751231905162b1865b089505060a280090281506e1ca83bea83303549d7536fa6de1172a0bc6d70e5d505628c861d0825456e8ad873ca827179c0ec482d857206721fcc59107f220b42ff528d8ea20e5c94691d0a823001c03f540fa75e455443983910e324b72a06c0410161479615091e4a8170264010540980ea00823c4c0990f11501e37b873ca80b17143ba54038da247aaa00c74910c14ffe2c887eea7fb0acc1df53fb8946105a9fcc63b21f94fde28b91aca7eb1b1c38653f3812608da9f8d32910314fbe247846ca7db0f3c2a453eb8baa1c1a9f4c33f04614f9e15a83bea7cb46dc84b53e3a29a425a8d8c39323614f8636286c706c54f7e1f380bb08b94f762a68578a7b719cc23453d9a346425a9ebc3610f0d4a8e38c92a2a7ab17843ac51e18e9247829e9c38d23614f463ac878a813f191404f8236a79f1f6c8ee9155242b21bc90a53cd8ba24f2e02081c6a7931c5439753c78c22186c2d7528d8ef21734905928d0f1d4f162e6870ca787173431a85ae8f331e643fb83d2a783186c1ed8412a77f1d741b1536781724d9c0dc53bd8c461d0a9ddc16f03394ee605c8170a76f070c00281d4a76b07cc7ed47cf8ff21f3a9d9cff9097e38b29d8c6770cea16ba9d7c15321254eb60a98172a75704d472253a986f6390a9b6d36d02e14e9e2ae926ca74b02dc0ba53a38b3e1c229d0c37f21394e7e3e48854a16b4e4485a857aa73b46dc2bd539b8d8a1c229ccc08f01614e5e40a872ea72b13e420d539387d211a2957c32f255d4bae3db917325d54e460a98166a71f46dc2be46518cae19429c6c71b0d9d4e2e2a28450a713010c9c3c5d307c54e160628020a5eb4bd4261538387c6173c228538180b207629bfc5fd24e54df632d90aaa6f7196c3ba50a9891e42a29bcd1a30af14dde3a893758e3a1e2a9b9c71925dd4dc630c85ae8e230f9c388514f8e2e453a9b7c803103d4db626f845aa6d7052497d53698cc611740dc84df26cf14a40b85365894a162a85dc50f217512ae28a84ab0b194d8e1e886d123714d862879296a6bf187c39e535d8bc219f291ed23d09854d6e22c920f0f014d6627e818aa6af187c1a1873ca6ab150c22953438e921c549a1535387364d329a8c01102794d3e37e83430e7d4d363ae878ca697200c3e253498eaa15229a3c7570a9149de3689276a68b1d243c053438cc61e029a0c03d006e113a99fc54308a24cf6225804307c54cee225808f24b14ce62ae8584a66f00fc0585335884616ba997c7ff23264cba999d25d0dba48f2998d0a10846112a997c459265b149c3c0532b8a561e0a994c0d52326485690a9092a64f156c90853258e924c8e38a8780a6430d742a4531fa3260e3c3c1531d802e04f298dc59f0e0d4c6604c90daa62f1c543c153158cd21e1a94fc6d1253d4c4e1f4846aa6233dc43aa8776a61f1094226530d8e2a47f2985c3e708b54c262e6865ea60f108c2a45305a2aa05da981c5170b094c062748584a5ff056c0c852fd8a9a1b5c84b860509814bee2a8857b02a64be640c80d502e14bde32d86c0a59f01ec28c8623259d4bd6301881b0af51e7622c869b0f3a20fa979c14b00414bc638a92ef8e921e0a976c15b03114bae930876aa3ff146431191ff08314ba62108468a5cf15742c547118cce1172385c7110b2e1c2a972c5170b194b8e294845a825b052c09652e1a16e19f296fc7510f1d1e5e3cb8798a5bb19943c352db8a2a1612961c5590a1e161289ac51122694a1e02485d7038d499e3a8878aa4a74b1c3c551ff89f21d028f6c4f90e85473e210846aa2df) (q (ReplayFast.packedGroup 6 0x324010549d8da2132aa4dc1af035a08b2a4cc04509a5525e0228049099952462d085a70cf9520e2ca867ca7e3076439185ed0f254a3619f93d328d24a342a794910a1615ec40c80d52906480a8b2c893112a45944ed847508fa276449883d9278945962479164a51b0cfc4f2928d27e150b60a487170a160e44a1692c6a7e30a242b0814929221c5c9e994690a160cfc19589e70722484ca16857aa4271c5c90952c7a7e215ea929d2c724a61af2946c2890ac20cfc4498895251952563bc92530eed4bde25092f6a42720748e888152425524e1be8168a9230cfc1a289e2a91f0d7c1b1948d82be08daa45c54f0af14f4e1a2833f27a6278aa44c1b303620d7aa43c5590a1e1334a42c43b258552063e288030f8615aca4253d38512520419f8197135e4b0c0cc893102921c5c9e987c510061f0c2b58473215a12344ec89db0a1a521605c83e709c6149422d548382a62662a40d0bb051151fe2938458a8fb464c3c054738a1e1564a3886c7189a51caa3dd2a9135d51e636385cd0e1151de287855928df46e4a3791c0a8eb056c0ce54738e12174c2665471a38246e4093946f808e04f29ebc5330a6a0d929d7c39127ae4ebaa36c4af28d7188420d5469867e277a427d0a528ce0644427854507e211aaa33c4fb029a11aca32c4270041517e11b86410c761af2a2cc59d0c49515e01f804309994f8e2fb9086a1734e5c85c52538ea2194492952b78b8a08b285cd2b7031f4e5c0c7818d029a42e203bc07700e200829e8c08f01a1459633984210d7e11a4305861709f24f42398c75d22c912ae03d811c85130cfc1a2873109560a2419589e313be27744f294430e2e1b5c9f1872ea8a715dc243847b13b2514c498545582a649c484b4731867e0d1425589e30512277c4ee9443067e0d144f1832b0e61514e8f989da8e631c5c3989096a7b305240a9839127b205caa26c19320c551062a1844aa86f0e540ad8362a667056c0c6514f81aa4aca062c3f1018a11aa831c395078512ae83184ab26660cac8a754038b4a1c329e2c07b289912ae25589a0a7530e3481f51fd8e3247f2999c4ab26654e5e0ab814b03154cce1a289a690831b7c42052f58a9a4bd2953c7cf07a504b60ab812ca4df0e540c6523d82964622831c4ab0512268a255d23d20c612ac144815314264974937880aa47b12ac2a8828920c6510c0a9921fa4e215ea255c4ab20c70d14a2a93a906ee3912255c32b051212aca218717072a26e44db85510dba418a8b0c5ff00d2392e3d188309027055c2a444ab8956204c1dd8377136e064c49c82931fd52a1e1698362895712ac1449455068a0cfc19594430dba155409a923d1c9e1c4c905870a909704d470a44ab85120cfc255481386ee3b32255c71728860cac255884b14324a9c50d44ab8e2e510c19584ab142615442bd8731903a2054a01872e89571c5ca21832b26650a26a2a8345067e0cac25583bb076e065c4098289150e1cc438b906b136d1cc64098731278a1c2ca148e4b14320dec82f4e4b8e2e392a835c5072665418e09a923c8e63204c83187630db20dec3858731026a390a831c71702a6418c1c893af0f821f0c3e48603102a21d492e8a190aba487c3ab87790cb628543c394370e59418e50d85070dba04d41bb9160950f0a24195833f068a515425583b71026065c8318995150e1d8c36c870b13560e448354a878e2e2a1c4d489a113561574283939723a12a1e36886dd150d4e5e3ab87790b9a1c34363836302a2424c9cb87c2a0c70a2419f834528aa12ac1db8813032e4f1438589a9132a1b641c6906a85130cfc4cc832b067e0d14a2a84ab07760edc4098199032e27744d789310966141c38b906328822784a0f87c30f8a47743e990af029219841c680b705420c8c14482c7046a0d7aa20c14927a615ac3e184e307ca51044ed83e7215a2762a20c4990ce611a42a1878ea0c705242b587170a0e12cc4f38391275e1f0c3e4881523ba138c43a8323058e5104283922b242227641f389db09321ccc1fd9062a883279c4f087330f0e50de3478ff0a833198c3c353c58aba4f1271fc15d05a5204e4f181972752204c2ae93c5134e26f4516839106ee38fa9e2d20b0ea21c843bb93c50ef1204e9d4870b134e204c50b53a9934e04d450b52f38d9a0b4a81ec14d25e512ae19f834528aa12ac81e53598ab6515a81eca1713c640f436886df23a628aa81ec9a713c6285c09a8555116222cc81e855d252e4a342768501145a46242619419137940f64d389e3142e04d4a2f481394561b7c9d444ab8956204c811c9b7231213b48b84e4b8a0e212e2aa8135286d1cc650d8a1907220dec81e44ab89564d648118345067e0cac90f8813142a1c5c725943513f617dc398884b22e62854a20855d28b24742a20ca190aae0dec327876e9c97145494b945290274d6481181350aaa141c90f832b288112ae9ac902328aa0d1419f832b056a12aca1a8e4b2402204aa1ac5070a1a27ea725d21f254e392a90fc6d123a650a2725c16f1c9615743ab858b25ae50c43bc86a701a6487c49c8a07017219a46d2521fa8324972725c70b143204d470948138e2e12ac2b58a1b140a052425985070dba155409a925d243e202c40983e707f62844a1884990aba1c2c7255359a6ca4d640a38149231226529acc9a50e2e408c4d086dd0a0e) (ReplayFast.packedGroup 6 0x543caa84b4b97ca307c13c8247048209245e98b6d178e30d4102954e8f9b179c10285cb276d13d65b68259178d0a1e1438c2516d2543c31d8539291e0b3411b8007003613d4049954516e513d62e884f50436070a143cc2518761f34614825f04b60a1a3e6cb692a4e15bc2b98099223e034c06b950d0b2a4ff400281c30f990a1e1438b7b169643848998b7d05062e1a143c287050255948998b56aacb2f1c8708bd298532da461444f58c7606c427a84f721c217442f985ae96d315c42b98baf07720e725aac0b701762aca3e6c7cd16be2d5412d8b68aa1b15bc2b9950caac730ec612825b17952e565d08bab04b62e52ab0c1b303620d9a60dc09321c92f8e5f18bd9048a306a5f1c24104b62f8aaafc39f2a4d557608182baaab7167411b5559876245143c355578aca0ec2aaac2391775554e60d8bf104a22eeaaa8cc2517d2092461d554f808252e2aa6c5950385552e2e595498082070a0d5c6c30355551e0078236aa8b09645e555438b960884aa0c03b038554fe10a952a8f9b54fc12e82591835019e3e687a300cd1ece3d987a0aa7f2eec12f8bc2aa7b1ac4162553b8bda074aa9cc3b9173154de17f8362aa6b0b3436755338bce074aa98c05903a154be02a81d4aa5b01540e8552b80aa54a62f381d4952f0e3c1c68a96aa4f2ebca92c56d0ae6067aa91c6c30dc154862a88509258d547e3a4916aaa3b083ca8dc0552a3317b40ea55038e2a4cba5abd50316ad545e2b785710cfd545634795138bb617faa88c5710ae60e72a87c56f0ae21aa433f550d81ea034aa85c08f019d540e2b785710c82540aa84c1530aa20592a83c37f06c954163a1873f0c0e46aa9eec50327b9540e2f68682aa0317b48764f3f8bf20a6c19a8fd8999f0bb41788f3a9907320c0fc81f7199d320e79f8203190553fe18984c90621211e01783d3108e02aaa7ec05f00b211aaa7dc63b223d472e31a85ed0d4e472aa7cc06929ef1fe43d24e2fa9ee38bc17b8f1aa9ef0b8416f8e18a9eb19a43c254f38cce11ec0dc54f18d8e0b4a724ce491e960bc481954ef8a26158437a91b8a9db19c41f78468a9d7157c210848f0cb20f7c22553498ac64d22a74c4110b9200f41f154e78b8a173439d54e58a1211d42bc54e384ea0a147b5548b8a12522aa70c50905914cbe28483e708ea19a4164932f1031537e26589e8a9bb01649f854db9a923c2412e8fe4a9b318643a054d791ae17dc46554bb8202043c22648338ac620ca7d1c289077d34866908f271de207ac6434d219a42077c0fb8c929a4332ec0f08f76906752247d185a7003608dc3a88777106643a41af48338ea252247d1920b0eee00342d3801b0b321c8c69094bb10660f02a5dc0b1020e0efc419c83306bd34863a8918d0ae252247d183cf241613c42a487770796169c2cc94bb0e461e3c2268d211a3a20cc1e0811328ea123433e54d59076207aa69c3f70c4953460058019016152ae2e785d30ee9292653b85f914912b0e52785f714912b0656185f71581514ea2981f503d2080463c5453a8a607ec0f18c8c9f471d4469d94aa9df33be47d18feaa8a7514c63e4fa39e3209646ab4ef99df23cf41278d6e9df309341298d309ab335647d98f3504723f8a6accd59047609347804d599e2209047cc4d2d9a5a3cd46b3824f1fc534b66ac8d4f049a34b26acc25904a63c4269dc5630cba1de2690cd211ab23e8c12c8d3a9ab309041218d589a433be478e82471a4152d6a5a8f051a8e09647dc54b5a96a091c1208d30a96b52d479e54cfa99e3ccc1218d64a99f091c1208d2aa99b3ec469f82591dfd532668c82591ccd52ae90587510f1e532490c4d25a99a52ac69e82451a4952ae12594aaa99b35a479b82431f6934be697824704b23c0a697cd43048234baa65c24b2095532631a864127ae1de2a63d3d70eed53162e88774a98703d4085846aa983001c00b813ea97f41547e582411ea5025e0be809701994ff619f93fca9770b1c3a894bb297b48ac3bc54bb8ea21e3c31a82c7291d484e009801524313fbe2e8921303853c2e7858fef1e8209547974fef849a094481d4f0b9e163fbc12d8fdca97317440e147b18f62209294ac335252952de2468584a96b35bca59c2431f7152c62ea81c0a95f34141208d00a95b3ccc6b2824f1fc152ae12e8efca9530a241a554a7a1224cdaa51cf191a62095c7ac54699a323b8c1258e94a8bb3eec7f88239047e08f47a19067279a35caa1cd4390e65514e0f78eeaa52b142c2fc92950af54f7e0e58e6ca7a708640df5381802e050a98fd09128ae02c2918c50724614a362e881c0a427002c006921882db17b49c0416382c6148c0b651658512157c946833f135e4c7c4f3839927a651a490989e50a9e0d144f187170a16225444982890656514c4f082b52946185c8b28579103220743ff88150e5e1b449ef85cf23721d74a2e53df8d721b04330867313b612a4250893127be2762a29c54f0a16514c40e88150e5e47dc36884cb13b14c7e19f834513c6484c4f287170e92529c98f8818a94f0cfc90989e527a651a42a7834513c6142c2bd5453a8a615e2909c2890ac24f4ca34833f068a278c285832b13321544909857a8dff158432b86ff0ee5528ea5194a58f1e1e443918758a94719ac33792190eb2518aa50c4ed2371527e1cc90b88a4b149427140cb8196)))) (q (q (ReplayFast.packedGroup 6 0x1b5c38b833307060a7c8685623815205a2b10c2a90765587e3278768ac3b01ec08f50cf852e293a3e3c7c702e512668678673093214c429984692c3713e43c55619870e02f414f9526ac2f0a7414f893cac2b142cb01561389de1522b08c3d90a22583e3d38073082958364109176aadb156c246956d25d1582e28595f72c05555e14f955692df0a7c14e896eac1312342c3560587be53323edc2e306471c5c0a483230fb646dc8aa9604ac0f578c424885301aa46dcb02d09b0a4615ea9cdc70b0a8614cc9cd83df0b9a112ab01c54f0af550ee285943aac030e1c14f886aa4ab495442a55ffabfe11fc24289f8abff24d423b8936abfb27fc5058479127957ee23284fea253133489491c0abb720643eb80d52bb5218e41d8862abf33aa463b81f31ccd101e2fb850d102a101c26e91f6a37b054c8de55f79032209406a87d70fd6576e19995daabeb0dd4aa855db8e2e0e0c0a495daabdb0ce4af64acf8bee2b3aaf9cd57196e036c6f055f18d521e2a380c7010dde16baaf7c4992585124e28a84930b0957b62fc872ca1a3434439754cf85620ecaa18d0bd0a9137a61a48de8a6c71b5ca6751238a1e448a887cc211802095461b47a7879a443a39ac7a70f41101e40a87ed0e6a4d8c20350cf8ce61264a1890cf0b0957ae8d3878aabd3126c06255e78c421aeaaf2c2391e79578e38b83330e5d57862e28624abbf0c6c2e692b4abbb1b5c3b555db82ee0c9c13683b0abb301ec20d53a38b264e8aaebd02b05ee3caa717ce2f1e4640541728e36abab16642d58708aba717b411855d18be20752392c5a10b561c9456155cf8b32168431254538b420f342d383cf28a557362cd85a30c4d572e4e58065127157262ca859d0c4d571e02281c4ab8b01ec11855c3808a3abaae0c08f019956fe0e881d300ba17c2aded059201a09347ab55bb909256e68c9916eab6f09347ac557d872e55f42c44acf8bf22b3aadac6850bf22b02ad9c5d1038956c619a89caab5f0fb403a8418ab5b02e422d55ab80a201f2a67c749299d56a62ca95a78b4a1c1aad2c5071429568e2ea9548aaf308acabc8232a99f533c97855a189ce1522abdc6c72af5567e1f6841aa87b0cbca1e538581824e121e2c2b9078956762ea81c4a87b1c54a1e559b893a11b2accc0d5283d565e2e68706a42b1f0c90a55959f723e841268f04ab270e347f85591876e3b32ac7c7510ef156361cb90ae836f06dc79e558b87d617caac4c533072e1e3c89993d6ab0f0e5c1e05585816e0a4c0775583a09e3f1c124907cab0308ec74a43bd867e0ef2abfc397077d55f6275934caaf7175438450d58ae21d7486a8364aaf301540ec54038b2a500aabbc1ad062155d62ea877aaae714ac0ba55718bee17e44af5559853e1c5433283892ab150260028007019945d628a849322e94c4e28a849307d2104c20d803d2811217642e8766a49f024c01050319e26513c7cd4dc99be236cc1208dc895870f3425b84fe949329242fe8ac29aab355425f8cf89c4b3f7c7f484bf1c4923ce81c8e3d097e40c2467c051006e0202037c8cd119e0082036c715249d0006036800100dd1cb639684d70e6923c647888f30041125e24b9312aadf1c84169556d89d2161a255c4af095555ae24d858709d213b423595698a8a0622ab3c5f90bee271a94ac717252946f61c391bc9a5f0d14697516f8e3245ba667c2f5199d513e11c944eaacb510c50b52fd8a064bf29a7c513269d4e462a893909787174c5e154b78ab652da9e9c03b27a51e4e28b92848d971b2c2d2859f0cfa1b343c94bc78a1e2f1a8e6c1972399512e187944aaaab157498155538eae48228e4c2cd23915546199914aaa8b141c92455398cc651fc3c24eb5826a3ad28b5c749071645aaa93c7c702e95196237846d07e25192a92c5770902547e40f883b0d45544639187210eb2469c3c7550f88ea0f9c22c52b586360c443638706a4934ad42958860a16b056c2b9875724913ad62a6850321690e8e75a83a107463a5aa86c6f70ee9541e7e28ffd0476412aa67c86d22e61d9a955c3cb079e4aaaa66c50f0ab246e2a47c3cb079e156c253844aa0ef41d47fd868b20ed514e33d847097cb08640e1457fa8a62f942bf8ef103e6324aa0ad4cf29994ede3c1937189c205ca697c2b50c3e08c2692c00d003602c40a2c4a9028930ee15a83c6836b06d4692825b1a5d30d61ab854890af141442b4c298eae1de20a2c3cb079e05125f4c49d17d12fc61e583cf0ac6196c2294be9879e0f349ed4be5a8a632c478881e11ed92f7e1e583cd28292f6e10d927497af086caa54bd38a261332043c36d026a021a213c0c1084e11aa5e3c55909992f0e26483e2976f183c9b8476f85562eca3b4c7690a421dba5d9c64f0d3d2eae2a892c69747054ca8f4b998afa468c0ba4b8787c6112a5c0cb81170e2f641268bb2970f08ecaaa4b8197e22edc1208bd696ef0a1c5bb4b7daaa62df4126825b17fd2df65db825517852dde5e58c25049a30125b6d525050e2e745d08b6d047609545cc8c1b17552db65ce8ba104a62d425b4cc0517d208ec6124b4b97be090460b42878a7614e4143950716952d5e002800701ad2d2e1438b6916962d5ca8883b916da54345bb4b6d96a2091c5d04b578ade15cc5c080d301f62e8a5a5c28716ae2d2c13f8b6997b654e4a884b57850e) (ReplayFast.packedGroup 6 0x3541c984db2361468e38f8742983f507c8d1857c89eb13d460f56c3808a071a1efd44907be071ab60c75f0ec22edc85e871f0e815afe1e783cb08a55af63a4876c99df33bc0738dd6a60b0e4c98256bb897612e4169517786e645daa9cc78709ba54e2b5cc71d250a1cec30f8346a9eb02f457a53058e9253d4982887309b246dcb015305a9ea21cc05e9304ad6f0fbc2355331a16e19ea1a7d331069e2c32998c4812661429e38c90a6ad6b193c3b656b38a26470a9c7d38f10e550162819404ad63174c22556af872653d2b56c01500360f34066846aa5c71ffc06a80b902ee05d426f92e2ad570d041df56138ade1084247961325d15aa619789d6aaaf0cdc4f347db872627da191c7db2aae0c8ab53c4b5226a152421089f8ad4b109405053ed896e4fb2b51c2471f414fae9f58310a80b1b44a025607ac0e25dc2438b0c97bb30541208bdcad433c147ac824b1a61581e241848112f9576e32d84a1089555de25c870ca1f306ccabb473389221476210846c87f71b7495743238a16581c199838306461b0c0a485650762582c38b856b2bb615ec84b82c90a46147484d87c3102a47742718733064e0fec2d985dd03d243e2b4fc64f20b55a7605e8936a7df10849f75431896a15bc210848f29da50c2b4dca11246f15bc91b569987c21332b4bd02d206e09247d556958ade108424794ed2152196432991f0ad2745949f34987817a261a9b4c0b926d15a46827876520f95a3e2fb872aad1b10bc2a4568ba1661892b44c4f900c15a1e2ff83d32d0b1fc4417536781724d9c26f845cad070aac35156818dae1caab3fc42109164e4ab3ec4210cee47c2a75c56f29da47c2a18d4eb286147c62d790bd23e14db605c936ca7b7108424793daacef042408386c0acb70fbc41355ed890249c60a9855124e215e21a7c481069d50d62fb9524a66311ec584524d87de13fa914c36102f1487e38b833524810ce69ac9229074a487c4eb967702a627bc28585510af6206c40e87b70c06205492e89ed067227c499885f70e2e4932998c897113227a4a6f93310da257b44e24339874a487c4eb967713de142c2a8857b1036180c92e89ed2452225c44c83392cb54936399872b05de0bd40b34339a49a0ce290fd3592cee0e94a1a89ed0aaa141c0a9921f13dd59ee005801d027954462858baa8dff1d4437f951086731c9c19c56798da24f22b3bc3a513354cc62b184a300f6132c1ec86ed082e184499893c6aa2354443c6567587c2134ab39c421018949363a882b724990d3e23a8b1086730d3c75e89c50672275aaa8c2451d09509673381dd1cf9488636895e2a27f4604b3583aca147049c0228142874b0e941b895509787457caf090a30ee51efe0238bc2874b48841d2913f051a0e1c19983b10fca20543df94250e2e47da3dfc50d0f7e17dc4d2566990420eba89fd221227e2692a12d3591511494e24082c8a49b12a4929924ca44348a491089a3284a507491447bf8f7e59a41d8539da73a1fa2b38c045037d59be850877aacdb31dc73381e11cf958c628587e10fd2464c8db9630acd71f8c3db9260acd31fa4291939caccf0cccaac52218aba48821d2d3590749597e1a48ebca5ef1c0c89149fda2a613ac90543a593fa0e944d18153070e0a441b892f6abef0a7c43552f7aa4e02cc05e90b314110e964fe83a5070e0ccc28592290e4e4bdcafb81490ac957de1d6965f134a0db44f043a593fa48a4afb966687430e841d25425a85a26aa1d2c3a51d311f6e19b850b070650943ed960689570adc25556679046425cb3389a09d7f0e8c75f52f79d7a0d3c15b862125ed599e38184caac430dc4b1052398e0648e2b32c36b2c41597e1c391a893fb27f4b19899ca86b554c914537f8e2e597c9bf5229a86a48a44fa564b8cfe3b92b07c1611a3148a69ac94351336054cb3289f12c1e141c36b855313de580c40d87b70c0645ccb2592291a320584b0f5665ac1e50d44cd936502a612a428386d70aa627bcb0192fd10360f443db91732c96113c324837d0ed1597e42483352cbd598e0629106ac1f50d44f69637286a266c0a989ef2c1e27a42869656acc30e4c0ba560f8abe50d444b8899094644d41ec862d0a2204bc4f7899b0a16153c0a9960310361edcb2593912c7e0dec21289d7027204ecb07923aa4e70cd42fc871724e62124b2fc7d72481291e19a8a46acbb1e2c8e491a6a48305241c69240acb72eac4fb47d982920e343ec9202acb3142cb2bd2712c05595636c92aeaca700fc09f56518b9e197ab27c4f909d61884aec564da26a0c3426551cf8922473ab25c0a3292559262fb85fd1595453e2859603229e2062b22c59d0cbd214eb228852ac8f20543955645a36e5852b21c5a90cbd59061f0844cac7f128c1ec844cac7b014401054178a0e505a9bfc50d26fd58ee254811eac730ebc9478168ac6b00a40d25631a88e4c5a9c1d3830899263e14e829f131d50d619996352c62054ca1a886b870605244355435a86a4d9414f8a26ac6f129c86c5635ac6a50d4510554d8082024caa68236a1f31b8c87c85feac6b58c4b19d27f104558c6a1a89a8ac5f1244213562d8952113aa1ad5f5286a582c4d143df87be134ab15c42109221142aabc50b06660e0c0a49556ac53156c2528586ac4f141cb12c6d72bc550d69b295f521764af4a1a89a51342)) (q (ReplayFast.packedGroup 6 0x48ec8e0574d8ac215228b5c15322d55d2e26b857aae9302dcb30574786be0d940ae94f0ac7f1ec42be54938152524a9d2c38727495846ba285450a6a128c89a963f024a5b74056961124755d162a2853509460f74057844cab8f146420d482b88ce19fa384c5d52b8e0d7c9eb83050d8e20ac3845743871e294a9c7c5b5271d5d060ad875d07360d92b9fc2250c515cf66709087080241ca7dec7150f0d327e7de8401193d3d162008f44805b00ac016573ba0ba3ee4b9cc27b1f0d5cde2a986d722d95cd63a4837324464c5a292c7c510061f0c2b583e7017a149422f5733a1ba46e2b22c7032586533421c877480db11fc036486b82a621aaa40c33322fd45668ac8168a4a30cb49284369836606c41b44179a90205e204dc09b01a158d668380db18d958c62008846abaf164cb22543fab524c224c4c989287e24e2a27c5c12c6950fe36b943ea3031d241ba9180a13358c41d75015a02a426482486872095405682690530d26415a79bc10701ea0622784cf0928a2513c7c94f099e123cdc11f8efc9e3b05640c44f1b8ac6424270cd05f0e524152414c1f703d63bba17cce191052575a173c2f91e350b8e1718f2a85bb0b9c16e82f31e390b9e79182e720295cc610d91d8ae5f53ec3ba5421872e20ca32bc65728415bc61b6832d22954a0e2aa9282a6cf11fc9b343d5804e16cc20084bf07aa5a1430055ebabd63d2c2dd8f44abd7170c2de906ca4df065c937477d8cc65bc49a146518ea21574b7087790efa1bbc32895eaae5b0cd43ec56098ab65822b5ac55706fa5ad2ad8c56324d93aeead897008bc7145c1a0855d2a1a1bdc75d85e2a2fb1d248be572b876a40fa919c32d24655ca61cd92d2a61b142c98657278a124e769ce83aeae4b0e1c3e3c15306ea1f1ab91c375240f0ccc9035721a35a13ac9a9571fa60e16bab58c3332351572e246851ca4cb0a7c932533f8e320e1489f51478e3a4d4a1d4c3810752451cb89532b8e3a5b5226dc7e109b620848c984d72655178e3bb873d0e7e178c3aa501ba0b63cf478fc2451f711fee252865b0aba1de43ba933f0a865ac22b2c38b0aca1fea75fc6590b5d3aee37d87998b8a1cf21d1c3c90f310e8675f83a307423aca709c71d0f210bd67098e0f1d960bd47594e139d7638341778e129d770bb417d8eba891316fc2444e33ab9627ea421c3ff07a5122625f910d10861b9217ec68908ae122217bc59d0c5101760eb81d500ba13fa172c6b1225d0206007800701010b8617082e505ee0be416f8e3285c30bf41708f3b05d23c72170c2e105f63c7a17ece171c360b8c70e42f785ca38c41738e4285cb0bf417b82e520355c7606f8d06ae373aa46d380dd1a315c66007800700f900c62e082fd00620692b8bc5b703495c560ef81a4ae2702f40a48176ae2312b496d4399873220cab87c157031155ae24d956aa0331ac43154e359c6a0bc417290189c6b38f416c8e34826f048409b570dae1a5c3c70f82e11e415c3e17b82df1c695c3679e8e4505ca4072b85cccd0802411ab84c30718995c1e008801701a15c16347869521154be60a992f90af95c0e0a991a4ae031c5c3ec54398a1650e2a84c5512a121edc40d857ca5f7142c97d4b9982a62e62b7fc1950c591ec63d880eea2af455c89156fd8736056c9a690af09fa4c640c856fb8b6a100400096f9a9ee0f4ab7bc50b0bee15dc8a6872aa0cb072c7c44cd19fe23e240f481e703ba41946688f432b6b00ec0e2c5cb03892bb625d84b502852b06ada8ac10bfa2bb2b7ad0090e52404ab79d6f320121a3480056f38d221a3c83c56f1a41e1172ae3c30f2b8d5bbe026802501b601a2a6ec5b10bbe100c34985fea9b7001c06853f1a9b6528a815c15b0eba471c98c8364a02f4fc4a6e814d03213cae7958f1f20360bac80b4f2b9e563cec16c902a9e570b5c16f8f2aaddb1ffc8c984dc8517072c14556eb88d211b41f880ccadd3436c00781d48e131c3c5e98708adcf0c2cace56e380aa08240414f079e0e3c9c0f48eeca9b75b8ca6d96e5849a093c6b454dbadc6354412c94daadc7096c12e82511a915b863a891b4adbf0e7c1999094864f1c64193536d8ffe03549b650cb8916432ab6ec12502795b6e25a84b90e1d5b661c492dcadaf0e7c19c51a9870246a226ec45d03721374996556b818e55ac0ca85310a6a11ac270c4fb031105d60bb817509be1384294852b08be483c23056d58eba1e2ab69c0250b624e3e20083d29c774e3c8b74e3781b2581c58584851631386671b8e3b05f23862b68c5610dea4742b67c3852446462ab66c3830292054c3e352578562495ca1353eba7d60c52b65c5510af54d9e3ff80d526cd4b8e2a7857c89ab4b8c40c84d490bf1be4289885ea95352a41a4556b832a55aab27c4af2c9d233e07888ce9ebf3dc47af531f896a4c7a8b5c54f22d5520623c9480a8cf052ca335187a912461ab28d65108995b2635f84390d715b1e2118646acfb1bd426555ad860a55ce363870ea3630e4c8d851ed89d247b2a23c5712cf94dc62f69130a14f052485351b181aa511c8d844d5817211f49b882c90a46147c26a8175269656b2a23c0b72ae54dc623e857d25c62062306c60d07d6104a2b2c0d523261e143c3852b26e1136e1c587e10fd215948c991b7288e136a1b7c74906de5b16196917eaa4b17eca9251b1a326) (q (ReplayFast.packedGroup 6 0x874b7357c7af023442b40c5050bee5a02621c0dd1885536e00294daaf8b4c441e594eea5df580c26b92eeaf87198c77253118a264c42a62c30b298a070a93ad28924e95f061a083c6a82750cc11b85a505a51b2e36582d2a57307c47b94233ab764ae2114c229282608ca1dec2b307795efe2b192368253056c3ab9189072a06341e0836302520d929b7d4e507ce4dbabdec29f0f095eee15b861f0d815dbe3ab976ea48f0ac41c29539248d5ee61608d56af6f47dc42491932db12f0e3a88bc2af6b106c20b83dd0f4d51fe0a08e3ca6470f9c23b866328fe4c8abd9c1df1fb15ec638a83372f611196232867ea4cb0e2493257b186da44fabd7c54508955eb60cb90baaf5705249dc5257865a495abd4c38124655e9e199886aa79f40ac97f432782924f3c19357a58a2e52da8b8c517032e45c2a9cd1930ffe198c23f9538af470e7c0cd514982a60db48a457a18e925202bcfc38302921f1a3c2d2230f095e763329324af37050470a51e9a3d24a5abc7c51723c54e46a4b9448a277054c9c8913b02e5204e25d8812add7154cb7557098d8e5c22bc3c71f0c0e1d0a9e1c71f0e361b049e186beaf07329c64781dd18fd2f6e5ed83128ea71d4c8815779aa5a39b2194d1dd0651571615995c49587005400f814f15855cbe2898742ae273ddc0fa8f64add71414261555190523242a91c38d2e2552ae26c8578a7ab128c2284e138e3a384c9ea878ca93315c4a9d95bf0a7e4dd2a18c55f28614c46a7786f50ac252ac988412982525cba2f7c1d32a7617bc3c8549583a654c40e885a1000a063a913c3b7106547fea589499037d44b625292c2a22b42ec91392c29d0315843a894949cd31ba48d3484585120edc85d48178b8a1a9432f47f58c6a1aa49844795add6034a371c02700d51b8698e80b08c03165c62643d587aa092476643d5aaa2192472987f507ee180474483d51d0651a4742804104aa39fc10b86e3037e0c2470543d58c92554472987f507ee180474485bb07aa1e5474994691d0a0104aa582ef0eca070c0df8e8d0b261ca43718e0b06063a0436186e1108a1fdc18f8e6907a600aca978c6a8dc7552c74680330dc51e562ea81c3008251a21ead5511ca6192474282551cfe081473483d5102e1e521ead5511ca63a1412a8e7f04363a341028e690bbe1804744821918d61fd40ed832b0c923a4c8ff82ef07aa1d943948775160544362ef97828fbf00cc8864601aaa2394c2eb860118d62f94bbc46018fbe3a0caa88e530092175c0e390dd0c023a4c1828e851d02095473f82052f0d1f7eaa88e5321ba085cbbc4601aaa2394c86e86011cd20814bbc46018b72554472990dd03b61fd41fb804f0c02382c013806b0f4a1f7c74282551cfe086c746872922291806aa88e530092175c30081c68feb55447298649225a31acbbc87f50436081410b8e8d1cd23a0ca918e890bae01240e3978f0c030c0c300578f8092175c0e388171d261ca41f196b31402100c745843b28d1548ebbc95511ca61fd410d8e8d040a39a42ef912d18d6085c74181db1d0a5e3c1ea8e93102f0c14300c31f1d010f5616a84010b621ca43b283d50c02382c4178303102e548c740578f8c925544729912d2ef21fd410b821b1d1a3a1463584011d061e5474982ef0e521cf457757838c0220d641787f1271d1fd6aa88e530c921fd4746954b28d11fd68968c6b2aa2394c86e8e890c9210043fa8045289606fc74983091d0a3a0c3b282030eea2b423fad12d18d6554472990dd1d12100401586491c161b8ca3446e58abe5262371d0dd1d1216ec02095a3037e3a4c16a84bf221a1fd441a8e850eca1b9437187290d863a0c17f8e80a71f00ac9c7512da25a5de673f82551d0944b6aa88e530076192410c9469020644b2bbbc22305755b4e03f91ef801e02c2896c08101613ab610891ee8357042c1604121824206aa708c08f22591e56a58944b0baa51249e581db0046012401d97772ef25e3cb9882052da63a3c7088ed12f0639dc0d4808d0792013c035879f0f2a04848748eacada7092c7448e8d1cd21004b699799809e5e5e3fc87a500d55dde0ed97771a2634346219731040a16ec6888d0308025e5602796f900d55e4e7298e610492396abc8d7912aa3096caa857919d1e0904763578f98ea092c6354be580762f92bc6c73b0e360b4abc5d78b1ca60964742578b848e090c72d57898b4a1c3abc3c31f1cd15e1610b873caf073b6c2008ed0af033a341238ec4aeff3b9c76f87291d795df668c8ea9047a3a52bbdd6850b1d5de6bbc8257049639fabbcce8f047a3a8abbbcd071a2608fc68242ad855a4a02bbac0a91abd4e960a993a4acd3054c1ba85512cd15d2686e84d0a1a30a7486844dd8f9221d43e288030172198c26e51f5ae920d848fa57739cd639540f08c6ca9330124a4c573587165cd20bcc1490e320e440bc445d87ce11e422e5771a3ba497a90dc6d70e2a486a5f5cbed17d60c7c5e6532da9ca19a440c87ff23264cb4a87521786660e0414e9216aedf158425a86f52edb53bc87b8772aed7067c19c52f58dae4bd2bb4c71d26995d9e0cc90c8aecb066485d576382b61522bb0c34125095d7e0979758aebb0d6c990575b87b2104abacc6fd2d6545660549158aeaf0e5497f57558ab6123422655c78c46571aba9c71d22415d460cb9296ae9f) (ReplayFast.packedGroup 6 0x5f5448f4f9199fe5d9c1e14cff8592051444f855f27da1d7444e8717265e230243bd1b9061e1332288c303060a134a1e1c3950036005499980d1072a4ccc09483cb079e169c00d8599078603d415c82370cbe4f5c22942c9859205141e784b7293a228c36b90b511710c1e25f8cfe8593051416487272e46144443b839502b6006c7c89135060e50ca7c8c3cb0b4e006c8dc823727ad21de1e5800d003e04f4aea84d08593051439383cb079e16ac25b83cd0b42166400a888b114642d438388b92ece462427682c910ee128c0ec841500f622440e58f9085930514285889f08fa0b24924881d112a2054b305767879e12dc85a88b90b56051439385990e0e222c006801b032621dc05880a906fa35b2b30c395028a142c00d801526664ac4bfe8890ac4b064c90e5347911e22649a388c12c4a5984b91c5612fb159860a28715113e5c8cb3088deae470514b13c389261958969a381450e4e227c00685a70b56007c00d85a10b32005498287071182589cb9188df2c4a01bab91c7152cc3208c40c91931d69589e44f8145268e4c1446085ab0e4e166438385a70b4223fc48796258dae1a0c334908e922f12fc7264913922e244aa77c1a32665523e40c8578a68f53bc3ae93ed0a960514285857b268e207440a9305001a007c00d8015118e237cb13806ea68f4d1c3ae93ed0a960514285857b104a1fac982948f29df1d742af93eca91f2474b9188fea68f22643ae93ed0a960514285857b103a2054982962511714c161e784b7216945ee33493249bf70e24b9b4df78b4e168433e958c82f3156c96b8de6828b05140bc888e9b97197ca4748fd86ea45ea0bcc8b32cc2145c2b688fd02f2372cbed89109b9722cc8b388c102f359842ad81789b2b02f46fd41799166598428b8585094e05e444f88fd10fe02e400a81450036033cb3088b327ee1dfc44f85a70b42241c33c86631c0d05e645996612fbe228c4459661116605e4bb3887682f3227c05c81532cc242b444e850502f124ae2b683cf096e15749a348fd913e02f41cf88b32cc2169c2d088fd12561c74b6a93f70cf924ae00a85a10036051406b889f0b4e1a0c1ce980311c123f644f80bd0036051400a80d707060e7cb3088b30b4e168484f87c910ea23f48c5892b0d060e746fb86672fd524ae45996610a2e15b4bed48fd9166598428b856d028a23f4bed801b002a035c44f85a70b421a0c1ce9803125523f600a85a10036051406b96611166227c1e5800d0b4e007ca77855d24da050c6e58683073a600c6ca97e5026a23f26e5d66111664fdc6e54145828a4c14453578f870a0dd48c588750fd646caa9cc3d51d454c16459930527ee22ba982c8b32fbe5e3c982889f0b4e168434291470cf2230443b8663001a007c09f847f0562393444583852a721f843d583af01760584077578fa60a598444c801b002a0344c025661828a229a98ac19523c54c160a288b3260a06544535305af1e229a5efc55b032a432226ac38709a905164598bdf028a21da75ac38526292f7e45981450aea0f3c25b97d71146140c5ef90b511723ad40d1916725f34a8c4604eb5879e12dc85a88b90a06051400d801501a2056c0c6914706fe47f44604bdf913e11f4beb88a327ba206406a888b111e054cbd54929817a59820a2c88b17be15d4bf08145113e24a497c892b2fca158c93688fd06ee3ad297cd32910325fa2494cbdf0aea5f840a2889f260a24a40a480bd25f12f7e5ef888eafaf0f2c006801f0a26157c8dc97dd17a7157c5e941458b42169c3ae93750cfa2f7c0a2976906fe459c44588b9111e2264830c2912cd12f7e44f85a70b42451c34197d711821c642ba97e1071e19a49968899113a0e545ef84a320c15f5e2ba97e1079e12dc85a88b92fd25f5c4605807a022044c83f57f78cfa5fdac02c15b24dd600e334838f1bed60060cc9358afff17e482a57fd877a034248dc6d712355fee05e8e06afe315841e5800d003e5fc42664d9b9b36367413d8da4923f247c36b892a922f1b5c48b57f99f623e5c1268efeafef199c6d243b186660ec2bfac47d08f62212bf8d7f123715fce1e5800d003e2f1ca6697f18e0604f2a48d491252d5fbe0ca9358afdb3ee47f5823f20b55246275949124cd5f8e0ca9636a77b2f1ca2594cca54b1dac8b992a49bcf00341e7801b0ab646b485684a50a1e02c49c14de38a320d149de492988ea11ec48c97e71251372ea4893769b7b37dc6e58de31b7a0ed41318ddc9bc7378c6f3831f1b795a8623a9270836b06d4b5042e79e565f8c17382dcafc73cac17782dca6f34de49d657e19a4a234c2ab85552fc534962a797e097e334945f857eba7ee24a2bf4d4e50afa22745efc47308f62f7c45757e18aa21534bf057e7895e2f7abf2c3cb123e53bc49557e387962494a77891aafc30f2c006801f0036005403794ef11bd5f7e1e5800d003e2f1ca6697dd8dfa04f2bedc71d2fa95f663ab93ecafaf20648c9918aafab4d4c5615793870a47f29f6c57302b64fb297ac50b25e956d60cb858884430884ada5791af225e4a094c19302512e8e1c98ba2afa714fc29c84feafa302bc03c811e8f631ec42bc54bd8eae52f258ac66716295f3ea2b9398af9b15848dc544fa1d646ea3efc2f3289d16ce2d984010fbd5f2e28b873a9c8f411c72381611af556b62ea95acaf93))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c79055d58c564152ae7c13513d94c76003931cab430f340678be905e619cc23848538a161b6442992aeaa071424af6549f833e3b32894c50f225152462f583f4a53f155c3a385330f6e45cc0b3929f0ed551b6b88819aa56f174495b53ab8ba21734171533d891a108499e92cc986705049d54c31830a03f40d04c2f985e1a2c34b8c30985f30cc3488c2e9857095c60c4b8f971e30dc25f8c2aa6f3082c9bc527da1ba113225bc1b1097212dc93e5453836212e425b863b0ba216ba93ec63b24f9511e103953aa7c70c141b153bf841254ba9d9c53d08a54de618f8bd0a6d75a142ff536989de139420c843b08354d1e2db81e30bbe17fa8fac6a91fcb18d433e4f9b806e13bc272808300fa04142094f93809a03840344be1806e12dc25d808f2c792ec65f08bc104922ec25f0c25b04822f82795c4b50976594a721c4e52b41019e0f0802905e2019cb8a480781c6201a6b4c23b1ad134e67218f2b1a7209246a44f2b84be092c7c94e439aa23e6c1238fe4999f054c3a491f485f3164c2ca867a85e7005400d80cc85c70be470e8ccf1c360bcc72142dd85c60b7479542e78e4a0682171c2e305cd387617c8ccf05d60bbc70e532f830a03ec1dc819a986b0d6461a480790860ffc3f9880705f94aae093813e9aab35546a5526f82b64efa4c3c0b7130d335e2008cd697330aac5cc44db8716136a244c033091140ae1cd902aa4cf064ca4f525380565bea924c4a32fa1210e2dd88428fbf07dc3ef51e9832e47a2174c71d2f9504861748120902f18d440b402d80c600b2910c03b2dc5084e10995329eef0f3c7bb521ba8a6033a907c03b2f91217e2af885e97d32fa4067517da556033a8abd0ed0b3a447a7afc0cf1ebd455633a9446a277157cb5350d58eba597284dc47f26d10f7e2af83dea11357fcafe4fd982be43521fdc50707f53e2e2b195da9eef5ab40674f6f8a12494a7b6c07b28d91e063c0920f08b93c9e2c9859f0e3e183cb97870e9e0f15449bc4ef1825e455a776c15329253bae1b896229c07052489d4df7806e4e626e5c037012604140584dbb843e5b9a699c045061206fa67fcf2703de3bb25f8d77319fe2fc47284cff83ce0794bc14cbb8abe5a62649d3b320252fc60f88e6c8d032fc465d868103fe07f46494cbb97e2323c7b282011eed2fc65f88cff03ce07a465d4cff97e2329c0f78fd897e307940f681eb19612e1e5f88b871e0e07940f68f1097e32fc4b8981f103f23db25f8ceed1dd607fc7784b8783ba078cbd94a458ae61524279818a92571654bc44921a002360412b907c9237360483e825d1e99245648a8f8b04ea36ea48ac26f04da380a489cd331aa60a1467549079ede402c1428dda915f072c522489f9dca3b643448ee2913b58dc2ad92bd170d221e8fc84fd238d22161ca8881818e4cca430c38922f90b26153817986e20eba0a2c50310c1033e06788b902f222640a282c92bea222a0bcc89f028a0b244458179114e1df60a4891289bf246c4924179819e051439385ab0b32227438397650b56033c2cc81450e4e227438385590a1e1b440bc8df70b0a222c1648153019e051444f8473093e137c4408885110e14342fb83c30e2a591a26fc8c1115e22e405c877d09ba137c9dc489da15a033c0a2889d0796533448389151145247e2d385991b95245636b88b8920f05e439395cf115e17dc844488385225cd2067cbf1019d1c962ae84d58336162a1d2c92906c23ad2067c2c9028a227c48a891f125650840678921120e0e9444297f509a9033e4959421123e24541648145113e0ce40678903118e21fc28580b926d5033e4959421123e0b240b78915028a169c19c80150036033c44f85a10e4a02e4bfb47258592227c441872510f524ae48a85a70b4224aa48fc9150b4e168448f892b8cf222bc44f97c31181247e48a9490923313ac9334915828a0b2448f891919fe486c924892b02a2426c3e1881522aa245428692212dc14926199892b02a257da90dc92111a646060a981490666580248cc919115d455685689209233227c0a282c919fe247c2d385a10cf2246433188c09233455449390ad0e4e573c9f18918a2ab1c541c5941910e6455405e8174923f247c44c4cff8592051448f8cff120e58cc46b4cff923e0b240a2850b113e11ec1919271118d2e6605480ee923f169c2d094210cf222bc460889f0cc64174164816f00360054bfd80cf01f603cc80882531b15244e05e92fa8e4b11ec2a880bd070e2e62164c7250592229a392c88f02b6006c00a872519fe247c44c4725828a223c392891320e713b48f14cff81a249ba48fc145111e33fc0ad892b123d245e847891720e53e465e3830d299933fe447872519c313f49a9491389fa056c495818312264d3448fc8b911821c5c4458333070a4602392c88f00360054392839b23f24bfc0ca80d08e4b223c392891323122262489c19711311c960a28727111e15cc392850f0a2a247c0ca8583001a005403f888f02b624ac0a288c10b561c9c2cc8707113e0f2c2d385a10d0619a4670908f20fe41cc1ff8912923f0514393888f0ae61c94287850102b624ac84e88b906fe2304199921b114520063a4837529010f0e400886f26450b264479347059205142ba85730e4e227c00d8015072a0f0c0c98cff0a36034497f8f91113a13f4a819305028a) (ReplayFast.packedGroup 6 0x26842a88a191c76286c8b39741142e08d494a89cb077a24e4150837d0c9e02a413043bd83260ef2c07c48708f624e44428a06acaf268450c8575136e054cc078a1b22ce510cb2b4ebb85aa15d475d89b7302e510c95196fd1435605e8b38a1b06fa603275dc1532552286c8b383972d26285c75d89cab0230aa44d08a1913ba60444f696f1136e214c1b78a17302b451c50d581193ba2864c088a1b22ce214c50b5813ab72216ac08c37b255226dcc06c395291f0e3c81f42a9a91e15d44d089ed0aa2463c50a82a9143660344db97292886285c2bd9621866620943f59620b01b1544a0cc38302a620840bc42a993da463c50a8719070a50640bcc2a902f150663f087e9232646dc3c394191ede1984c06580f8e322eac9d785090cc2198cc06c9fb2cfe281a817c381205d523ec06980f30060e543ab815b0ac615d49369443231e268450a8551291e064c49c96ed890e38eaa47c18d148a02cc2108a070cc611ecb76948eb01f6034c01856324da603ac06d803301a0e543ab815b06c65aec85a842306ca158c8e894f1223e4292c07d80f142d60368c7980d1429603ea1689b6b01b2684a0789b6adfb5bf4ba0580b8152058ac01d42114355fd68c78a14aec702a41bb8168acb719949d74e79871a39e2670cce123f156ce3278ee295c319a43c04ad195a22b82647c1e3191d407e332866716610b7e7aa905705be407aa33c55b246d13862b982d32d761b34bb141c5893a031c6b484e1038a519c15b95b32fea601435280c71ad201dc15b965b04595fd615b81b12fea040468e57f5856e526c35293eeacb7596c24e967303b156ce0d693cd00ee0462a33c0c7038a13840c9849d28ce0d1cc0198050d4a54ecad9928d2fea270ac02c0c727dd5fd61a382e32fea53c47175803827a00e401f8118acb719c4b2d55b3970e1a0401d95b2a8cf031c35493ee838b13840639467300a071435593ee838b602c063849d0232600c02081c4b0170434c055805a8ce138415b98053017040411093f0b01306b40d88ef6b00b0adc063849d0232519c30b93cb056e031c24e811930073bdc04f97fda26611b2bfdc9e506ea2662b3bd7f51385573eae7899aa8cf138424e96770d6e436ca3357f9999a3cf40fd9054afcb35bc82d956984963ee2a33c1b5250e113a270c0c7093a1384a3397f90d52436cbc897f927a6010408b5467818e35a424e94672ad213ecbf285430a8a5582bfcc11d006e046abfbcd69056e01dc08e57f5865a27120eec1dd170d55a606392ec89c3031c24e846d104e15142705467818e0084a339569018922160c988849e131d5c13591d09e075fe478482411e053c267848f32adeb3abca248774ad47553c19f93cc9f2b09047ca5161809e177c8b055e59952090464c55959cce3b7c0fa8ea8aa7f13a427585f2a8a35bd47ed53b58eae0d9a95cc2651fd65a8c6ab4d69879e35a2818cf991a9e091c7f14d43847a094c7d9426b8a6a0d9a132cd431f72094c6a341f183e23e241328f6283e3098c1358fba83bb40c40f8953f25723f6c0ee8f7aa573077c95c50319e5a3c640fe81e5191654fc77a4f1383e23cb478c81fd191507c67898cbf03e232da789c1f727693c26bfc823b1e1d3c0e7d882391fc13aaeaca8eab2bca3faa755ceab04763c62234c3cd079e11a40674ef79e1240c477b823b04aa3c0a77bcf1304923bda818cf0928a2096c81857eb843e552aa03c6410d053ed61a094069f3f50bc0e14d69879a5f940674d459f3e35146b6823d1f6d3516129823b1a89350e11e823b1add34e669c97eb1a8608f46b44d43afd63ed41298d42afd7095412b823f1a795fa62c985950d055d3625a974ca84b509475457e5893a11aa747c3d51d1d566e063959aa9db1084a7657cd8076550ca24873ca723158494393912f99576e2b084d2a37304d450d5125a72246e271ac6350d4a449270fce352bb6387abf0c017001202c29c0c007270100e601c813cafbb17549e557db84164762beac03b037d5b9614680ed01c233baa51c28d29460944b7255bb9db63b441fe8ed4a637164c98d50f1855625ca748c30b2961189e8b383970c4e43c439187909cf30e5c767491992324a5a6d2c55b0b15366e6d282851b3536967488e7904f2369256ec15b06c92b4656e85f715a10feeadd83faa203167c88052f386be4bcc1b257d190ca1eec0b157cb8eba457a986c55f0a2646e2914c38f2619130e09a84c288c311a42358661016648a4230563b857258eaa55c19522c505c63d587af01aa207ca558170a92f525c0df57c9875e1f843f492efa32646dc97757c3853a0e2491192f0af671a243488ea2af5705049558312af1308dc04f815f0a915e0e1989714a597146438e92caaee713c485b91daaecf0e541e05735868a2edc39e52eb8aae4baa937c39b24dd5676182959c805f16ec01783d2ae5f02640685715938a0ccc4e857138ba22f9421c90e321ba086c20d56fb89fe03ec5d656e78dce1b3ab71c56308a14f4607a93d0adc31cec3a183432db55ab628983e2ad4f157c91b56998a2613fab30c55f2599061e2e5821b0c51015e02b8186acbb172c10d8626ac8f158c226563d8a321052ab2c20b2a01510eab294430a06287ab19d3090cbe174416e56238a1e51bab00d399000a4f42affcfeb1bea57f61368f86a6a300149a855db9e5a)) (q (ReplayFast.packedGroup 6 0x41820c5c39f03461e4427e818b0a8e1e3a707ce0f1d8212fc76556a1873e47225f8c39f17e247260d18ce09e0f3c1c8e34bf197e2467e1cd90ae97e32fc48adc0c720c34d4c783c39b09fa4bfa5f8c5e113bb430cba0484b9cd63a840f78c6c8caf10bc21f8548862f27749fb83168753068c75e431793ba0c5c32b8371073e05bc0cf84bd0282212c5f8832b2ed20dfc1d44bf18eba4dd4339871d2332477c04389df13b65a844ec4657862e12f40a0871d073e4d4c0cf8e15026a26ba1d4d19f13bd0c5e4ee8bf1062e1bdc0b7871d26564d34335866f2b420dfc8d588a520c222d218bd2cb23be05bc38e84bd26564d3432b91c90ce656841bf831706560d0c1d48375029228845018a0f08ea3c1a1d4d19f139a282414b83a8862f0c5c8ad4bf197e22772ad0c3cf2b415c9633980ce900b2014b0143178366002c00e81ad027e0c5a5f8c71d26a6195c5f8968386ea26fa5f8c71d26a64d341bf8bf106565a0a32bd32b0ce6033c3ae871d0dee49b432b85352ac24352b7fc50313715a0e8cf89b897e34cac33980cf0e3a0e7c9a9819f0cde19ac5f8873d111a46aa5f8c71d23324cac33980cf0cde19ac9a986130c3e1aaca9d8bf1235643525f8c013001606b4471808317e1373e18f8dceabef1654adc53c18b3e4f02adcd4b70cf94a463ac93749fa715ec41287eb25213d9e7e98fdd06423d9aa87c53503114e969168768908304d442049dd873e27749d291470336465a9d2c9dd228e1554a8785030af6206441280d50fd6549c9d289bb06e24b82969d2d3137d543e4dc950f2b624b02a93d09f125d543e49d89b9143a2884158979ea9e702eca79546d88ea27fa9e0c5a50cf94b4e1ba92e08e67031c39949dda28e27728e7c0c7239d482e201916093bb482c8fb92d306fe4f044ee89baa7834b4c1bf81532b624694960520ba3ee155490589bf137626e41ba85030af64c5e41287eb25c30a7c948c381075d482e0a9920b25214b06b7889dea52328741c191a4a417482c8b4c50322d1482e4508a20a3ef145c8d8c4a7223946a6333950e942f0db41ba8aa0940f0db41ba8afc8ee715749bb87510dee1e4c174877306861d124eec5551372140c2bd882511471fac0bc48a1853e5e7a400c36d2ff5159650b88012b261f9c2b28a1b136e609445188a12bea5bc450c865113b915964db84dd255228642b2819f14265b5c8d888228acb26dc1c3815309ba157494884e906e20a448de85652a4e24e433086690166209c5034801942e564c3f3982510025c8450d48018712200450c929b12720dc405482c90fc21f8c8c987b7262e14ac2908168a303199c22ec0bb08b941ce1cd94ee8fcf1f9c50a4eeba8da50aa3f3c7e7304a564c50b8333230226dc4fd9559143530360a995f693f7056c2ae856d0736482c85784eb09e21c8ca5b92e08fcf1f9c50b49cb832a41cc8fc47e7ab26137450a982514320dd43f397a114351f9e50c95f5136e0e6c3ae815b06661c5c45188a10ab646a414f83810fc21f943f387ff102a1ebc41d91f713f6145424f96ff127203bc503967f07d2519c8aa8c0d27820d320dcc55713963baa077c66708fe02ec34f81b901de19249604b1784c22c5aac9c4dd13d921868c98860ab0b5d1488353e7853e5c920b8d585016e05c2964c3972b2548766ab8cf501ca36028f0d5b9106d424e14493e6a0472064719d19323c1333e2a1854506c530ee29885430eed2ce61448c3a966f0d0490e4acf8e7a1c6c38744dd959e13748119824959f609426e855b159e1d5c9ac92e70ef224e42208d1901522682567c9a1304a13742ad957d166d2ade2ab837b0db24a9226ec26130362684c1284dd094a44742758731231e2cda26ec261156e606cbfa89a1159e609455b90ad033224e40a98a17300627ecbd29093090a13745034acf956e6094130981b2fea156c3ab87790c9242b40cc8939300627ec99485f7090a20dcb414ab793420984c0d8ab71432285c8b38ace956f2adc4d04b3794322b3e0a991af14352adec128197159e333c55b8b3725522ce2667c261303660945678a19304a066449c8ccf14352b3e0cc83970eba1e343c790ad09d61c8c88e94b714322b3c3938289077e19f486191f50b2a56a4b4b837d0c4a3862567c727259238cc3158cdd159e2852c13c5e10e8560961308a12b047198c43158218d1a3f8a431d6b510c61dbac0fcfeb077240fa3c0c6630f0160762ab96b5245a524ac0dca13032e26da60fc487183d6066075857cb02f1544a13581181520a9cb1c574b8a66150c226525f8fae497a388c0bd0e213afe3298ebea5bb0db414f8389075e1f843f49193236e5d2c96e580f8712603a156c38103960cc415687e10fd21f5c8db925f0af5603e1ba97c8a7bf0cc49ef509986e20a4484c57bb83423b32b34cef92caf306c75555e78942579a9e1d3c30e7954de1c3829f2cd146c640c91b112712e8e25497ba855315445d1426185520984c085293815a4a4a75dc2312a6e08b271dd493139714acb5a47d1a49242e2130c9a1143209844f687d107020dd414897c9075e286c3f49147236e208c50b47d1934227b41ba85510aea067c4db909f0706054cb34914b0f82035414683310f6e20644e581692d964b8c051850908e603ac4fd961d1271098650c89a11d762854b2b980f25c6206c3e8980f072a) (q (ReplayFast.packedGroup 6 0x15cc43497d7248644d451188bd28621942921d7d710be144cb3d94311446194426583d90c1a1ba485e910a8ca315445028a1113ce1944a724869afae056c2b986fd0996288c45e924310d20dd451748698aa228144ea8509070221a2921c6fd0abe217c28984b50c3e0d0cb6087410a92108c8ed51e78aa215ec2848a04a217157c42f97d70a2612d489a83d90c1a59ec2d79611260d3f4e14f85091fa51836251860c99f3021c0ad9147059212d42af8cf90cfe288c5148a11053e11ec33398071dc933e62b980c70922473c28e85eb26612cd6875865e8f0b098459942c984c22cd2115d243251e0b22043c22b010e155414e931684570dc43c280870456054c8f38a2519f212f4885838b02a61d24853510b8ff628aa3c2c08719f208ac88589bd127e0e24ab5929b141a28ac334874905221e12885c22b127e021c67c822b144a26f41c4829f2ad6442c5065169ae1e07127ead277062533e61b88fd5010e140c2aa838519f13f561158a1e810f021c1158a2c90d30a5c9ce4711a3b65412115c711231e021c388822b10d13c1e19889ac90d321a48b493f7144521a6388822b27ee021c7838fd4875f0e14b1c8869075d46ce1c491b2a4470a741c2910b8e32163e9118eb48003163c725800095b3072c56c4eeb926224d428294009c9b0dd43a48eea84571c449fb8711231e08aa6cbd0e3089d08ae6cb80870aaa08ac1c28e4d1282288414e965a9c9b0dd48c596cf10e646dc84b829d127508ae2aa8a2f144608ac4a14d97810e1c446cb8719070a38e451090971032464c75a8787141e1984c024d978aaa28bc1ba8a230a060e0467cc29127392fc619889d48e23021c38892e117e233e4aaa839f22c6066c24d867f022603f425e93a70282508c6cb4e2d850a36da6cbce2d1b2e09d47264cf997e21c4497093af284612f40a094ab0aba55541cf875702b6585c67c893c97e31c44970808717e255548b1839f0336126c089867f274e442c14f86652021442e25e814122160a7c7164bf18e224b8404394ab275e0a7ca3f829f0aaa2fc498b8930a8ff442c25e8141295651fa67cc56d058202a45c5968d19f151fe1cf82c11c594ebe97093a70e214b869d7808725c228a428183890aaa0a44a3f53afa5c2287299fc719275d42ae99f86f70ac642ac32e90a10caa476c3078740a5c3021cb358371228b45bc8a292e0acd71554511829f0702596e281947f86e24e72a13c09f2169508e09a89e0a67f1d5c38d82cd2dcd46fe2b191bea2d345a44e05335889e11441ed9334a67b156c99e5277a4ee0c42993c48d25d1469614e96ce8e23469451391a50e22021c2aa8a2f12820ac498bc38506e20ebcc0888698fc214ac434524386e2602a8d2c711010e0dd48d29243145146961ba87c723494c5605497d12d694a061ba9243ac2e5b3a8d2c711010e0e041ba894305621a041d7510b826a279a7eac385137e054c8d28a209e0f4aa4b7f8ada8373250c51194270372206a775c33122fd3ab639f910b0e8527ee14f838913f659ac1d74e0d8b8a3ab25f8c13511470db45f84711810e38345178a270e32021c38888a32cb626fa451c719070a55ac80f8787114621d2706c7111c72383275dc74906ea27ea71cc37512df0e148c588750fd625ba706c0871c1a0dd404396cd053e28a2706c517262a2702388c0870e220dd45178a21212e20648c983850e321e1c3328a2697e30cb499f4b87945254dc5174adb93722704bc989be8f8f19941c487492f791c463e38381144e1c4450e47c795b62e1c3e34adb95b62e1e98b909695b7288c4fdc66507125ef23e3ca210e92288a388c50323fa28a233bc3812365194641287eb2f5108ae2818375045512c6198914a88bf0e0414b9280862f5c9496f422b87020a749ce4087862e021c4f18135073e0d24b6f84bd28fd021e0438317116622c433b822b0ca228aa115c39f062e021c33b822b137a0dd4258909f01aa1f843e288030f821edc0a98499141a02f4921845f13a112c60cd936488bf15540b480a3097a0adc2588499141a15c42ad9327235a280427284eb07ce5b549a6866108be107c61a93830376347233bc317144a22c44598087073e1d744fd89bd288a0e0c84f87c510060a7c3e38a2b0aba474c77587790dde280485087232daa19dc50684770e2127ee51289fb1456272c49f837525c21a063f181b98f6e45cc0dc422bae42021a0c5c55b091a4b32043c4bd0316050418b839f2dbe0d244f18135010e26f41c0839b1c71062e18b822b07360c5c1c084bd2886155450f857b104a1fac0c5875d0d0225be14883ae8d0322c44598375284628aa0c5c18b062e08ae1c08a1f2e0626f20c5c39f0f22062a0f8c10d01f24cca0c5c15b07361d745f88317073e062cb6f8349202e25bc0f888870d023c1a0f8c31703165b7c1cf834912de08ac18b839b03e2062e0ad839b0eba2fc418b839f202e062c5c38adb110e3c1c0d1868181ee08c434089d0970f0d3410e8eba845741849a980c70e46430a0c5c39b02b61d741cf831717e2405c115834d1d762b6c0c5888701ee3c1a56dc39b2e825a8456d90c30e464d3256dc0c725fe13ec8e7422b873e2e1c115971515b60a7c1c08fd483e3056c3ae9017073e0d24b6f81f11fb525be25e8141073e068c74b8e0d026a25ba765d0a505a51e4667081a301f6) (ReplayFast.packedGroup 6 0x48cc449436f86de24ea255c5130ae21c7499596b915860cc21b7ca0723790556c128133073e06841cf892f06de144c2b8871d26565ae456181550ce61ba406991a71b4e02ec475433182aa39a2099c80102660cc4255852b8aa2054c84f87c10f6e05a406a881930325b32255d6f112610cc69608133937224bc2a889bb24ae26ba02ec00301ae021c099805d06ea0cc4b418153071605240b980d50f92206443a88590dfa4c5c2a8857b0a12132c501433180ba0dd41988a2f0dfa144c1ba955f0e3a2b0c0aa88b521a90cc61ba878480bb01743bf8331304a1bf425584cb0a5512ae3bf8346866301744db86fd136e1dfc4dc84cb0955017602e982506621544baf913c8663288c37e85132abe1c745618155114a435202ec39f034226dc4e086fd0a2612d4aaf871d25962b0c0aa934f1ee2021402e833121a9109eb788afe82ab144c37c86130e75035e0018427014e055406b836f08b74b0422d916b2de2279222dd6f113cd0dbe4e089bf06de26ba213c0a70006055406b842708b615442ec8375145e136c5d58509140616e493b45d98a5616e42ec84b113a517668b58bf1229516e6b27934e8a5714ac5179521140514ae8b5927f23cd116e4df852b01ae3c1c22d452b81ae4d3cb2784ab9366142456d445ba3aa2702213c003014e055406b89b9068f28840a991af1445035e1cf8427265619bc3398be90e3a15c428984b5033e5ae437486f9234e004c00c801d01ae053c27f83f5233212ac1a3442797d21c742b88513096a1bf439d861321aa004c00e814f1ebe0e16339932a866306b4b3688e2852f0d7c71f836484571a6c3ce88390a4e475a0aac133000605541158551052e054c1988801070a289a198d16b170d0a5e4df8a17052d08ae96089b882ab000c09980a702aa08ac1988a2702a615444008385870e5832198d5372de22782115c1551376285c2a8875d0ae20cc4374829f07024e74885822a8663285c2a8829f07024e74265822b8a1226ca0aaca2102aa26e2099c1330aa2000c1158331084e28bc513838502f3136c0bc442782a615448b58a29070620848bb4331937e0dd414bc9bb0f8e2702115c0030266029c11581530aa21bf414b8a270706427c41080d5055e20644e98f6f06865d4c50142978dfa0dd4a9b909f2296035419583311032273cb6597530a1227fa115c39f033e26fc37e955f0a2612d41ba822b068656fc4d681cb1cdd08ae289871d0e8208aca9993df135908ae1ba85512ea626ec7e989b2826704cc510815591422872099c003137104c61308ab52de22be2053c087304902961ba92ea807346ac9ab4003810e00e40019243228e4fdc50d8371228a2852001c087052e00e40528003014e4fdc0988a2710024512098c6fd224604bc1c4822b1281029e9fb80a682475c1c85240b587de431a053d281000502969fb8a1900063aec50a4003b02a21a48a38681145e200400193f71451000e2ab914713ce22f445d88bf0ab25f7c25a815b0a2e15cc15890ad140a121492887e10fc6029c3ff87b722e6107c09781310266448c36886e90ed21dac298864d0c9614ac3a3874b0bb205a4a33879b014a284400180b52615029ebef88bd0aae42b45028485096a156442f842713ce22ec45f85170fc21f8c3ff87b722e64bac20f816324c2059c3b686d10b721b5405380a502aa192c89196230022048c27f83ad07ca0fd4508845b0bb202d43cb4681a7ee1bf443485592fbe12d40ad91470a2e15cc51788bd10be109c340832b11fa2fc2340d14706ea28a434094ce91fb1d04b60860f2a6a14c2434d14712850ab628986fd2e9d00e604380392486609201cc297010e00e447e886902b615cc4b78941148a22d445c82ac948b20041c287190aa2279414e88a32d8a4e742c7812f0e8e142489d42ad8aa2056c2b982ad13a64d3c38f871b0a6125be71c803891fb4c5c49d91a5144121a613089392f1e2cca42cd18b14310b26356904e8073021c16492430071194637a937a8a6312d442f855f013742f4b8f4039810e0a5c01c809a8373128442c4039859206e41cf81a3228e056cbeb8531117a21a4a1897070ca2128489a803910b114c6beb91470a26056c97684fb117a21a4a1886510c3a1284bad44278e3e476c85e93068373451c511409b810e0a5c164809b0371107e25a8529083e4a7c2a443ada46e1d8485e91db249906e65118a290aa206e4517409b873e41cc0d1839b213a05340ad875d06d21c748e397d710be157c522915501350b268a382c8852f2f7c67c8087304a490c1b883ad084e15441c288fd0a6227944e9832d052e48ca47ec3850e32154447e89e524661f843f49193236e3ad42bd8a0f0a124b3c50148fd870a15448ea88fd06de47f419586d10a1245144ec89e12c9e4482298c39f23aa3934b3b43ad884e0e2437e85510a260eb4198853113a64a8c28484cb138d14c61c4934f12de4514513964f14060a44b9343ad8e3215441d691d5227e1f843f4812f232646dc8e08eb50f0e15f42988a0f0cc211cc063846c884f109c98bc3751441109e4b78a20838b109c0e252e18dfa056c25a85730eae1584bb6525f8092105a14bc1cb052e1f8492f939ca53709e47dc528f88d6033a93bc45f13a533e65ef8cf8a48715cc0ad976e99f3021c67c92430cb6451c16486f50ee9490e8a382c902b6)))) (q (q (ReplayFast.packedGroup 6 0x1ffc8c9932280b70cdcaa9805a86db0a7c8044337a15a1f8c02d850f00020e7c3f2845b06da0cdc29595571262054c38a88932fe61d5c22e83a513b50db61cf850f00b61f9422d87e3225a00041b689e12ab2279a1b6c39f0a1e016c22d87e9073e143c02d845b080e0004aac839f0a1e016c22d84072fe6270445e836d14221d5c22e436d82a60db4b0c4407a25a26ec2038a288fd324bc20389428fcb1f8c00097e30fca0cdc49847e5800600042ac805b225a1f8cbf1839f127a24d42fb87e512862f0c1a490348fcb1c54bdb47e381b20e7c3f1819b26c2016a3f1c003073e0d2400083330a1e15642c2805b096a42d421797748f9301944ea47c7a98a06fa3e0c46928c90dbe056836e8f3b0e7cbc1479b8056201a3cbc0f327311e1690b80008ed307bca6e474b8ebe54d2382c0f11bed1bfe182957a8df300ac42146f589ba299a370c8230001000e39380028dab19bc3358673019e16ba34dc0ff24491a06253889c8ca3076c668464d835e5252325d7a7000117662ab8eec80b7016c85d45b998ae58d40708c428a570cdc4d7432780020ccc1c5832689b31edca4944d782be10948f8405ba25a016a24dc0dd18c1107e6fa826d1fd5101e1c58001066e5ec491a9149025e1f9426c9123102a59e21d9d5e310aa0e0e3f59206814b0c041af405b814a016c1c18a270706000485692c308e628bc9328a02870700041ba83832f8628a21c1c3750002143ca5b90ad258611cc19982b10ab2143c1d987e5080e27e49238a04814b0e7c02d84ab0336250449e8001215a143ca5b837502b64b0c23985590ada24dc4a189350cc61c543a4934307ce4d6c20f886c810f4a1c9de405b873e021c0cd80a50736056c3ae8559096a016c91b8122814b0e7c04380010e4e066c1cd875d02b615b42ac84b50a9248dc21181232c464e8c33e919e810f06540008333010e289c60689be810f247c00083330eba57d44dd888d08ba26d496987e30fca021c4d99135099604bc36880a4810f15642878477080d00060008087000615921b4c0b701762ac2000c369093600043ab80d90ab2143c2b6839f235a4c7c15380a92f710da60018383000628ac0018001093603642dc836902b617642958de709ae22c4a1844d78936000c506922314590da60ad8559096a1d741cd92370246016ca39926e80b715b42ac84b502b61d742a48423084a0e6c1b493ed0a1e135c81e802125fe016c86692130e0a58122ecc49b00060ac4b678a2c8b73126c00080d9073e066c85d449b800624fc24d97e30001126e001893f000600041cf9115144a0e7c00180010b7226f4b78849b213e1f2443a916f1459126e287875122a64b0c904849b01fa53d484a8de88b7300041cf91150b710c9e193886b04de4cfa2dcc5d9000614ac2dc944527cd176600189bc8b73000c515452b8006289226bc13b197512c6a2b86e1290d12ae28791b088bb129c2ac84b50842519caf4815d25265904883445b80ba454a213c66908b90dbe25490de865b056c3ae839b06d25c8c37f41798a12580a0aac2671f710006001800102aa287c4de8a2d22d628ac0bc96f113c505e604380032aa615920aac32d000605e450f8001145a056c0aa89e306da0e242a88003116622c4043856505224e7426b858f066350c45064155810e000c2b2856102a90cb60018001145a0e2450f8a2b06ea0a44be441558e064df2000c15502f20e7c000819f2b420cc41b78003065a0adc4de84b113a10cc604380030aca0db41ba8a2b2aa60cc2000c179073e0e0400082af83461d741cd815b29de221c8fc82af202e19cc0a68e712e5e098c743400182f22fa41c081550aa2021c0018565073e1d741cd879102b6405c1b486ff05223da4000939d07070dd4515400181b21a142848a010396274403d8621195600047f6432d865a0dbe00189bd0a5624fa198c8f71d010cb62a88003137a12c40a9909f13a21f0406a87b7103205a42bd857d0a12028c239961d14010abe1cd87911d3505e60aa855102f2000c4de9419144905e6001839f02f2068c15790952cbd0abe19681550006021c3f39553055d0cb61cf91c902f305540bc832d0aa2000c5168a2525ba278a196c39f000605e41a49095073640ba0bcc08700061f9caa98178855f000c5168a2b144a0a7cc074179800605e45168a2b1d7628920bcd35320c2467c39180c713b905560018a1e8267123457b4131a20e14c2053d0bb25424b0a02ed1b10335000e02e851700060e7c2ad91b10336162202ec05d026219440534131800601740438133026205e40aa8551099e04bc1b8913c82ab133c0978155055e228c54e42af86e2133c09789fa82ab05545518abf065a59943f491b71ede59f4557417982aa133c097817902aa109c1c184cf025e0dc40a9913d0a42429a0bcca9b11462af20aac6f50ac21d443bb4131826204ce099833102aa0dbc22d8551055e136c0bc845f139d05e61c5855102f10abe0a98551070620844ea82af1451116e267812f1382116c38c8f0706e244fa22dc38913810dbe1b783430a265fc422d940f115642aa22dc343117a42aa1b7c3430a265fc444690aa86631d44904815584c204ce0998a231372503c50e41338ea2482450940d78e3a4cac19892ca80bb021c00180d700ba04ccc12815506de15440a9839f08b65da4255837f1042) (q (ReplayFast.packedGroup 6 0x1e4205cc4910842598c91b405da92e06da02dc16b00ba016c0a880b90aba054cc0090ad126227640548d6f078613743fd855513c205a424287b5209e03543ff848d2136276a05cc4090dc242b4c00855d0a1e021c8d694b71e7a02e41e18d6f0152093c49f8935066e24da1e1c50f096102e649e8a0b015202e46b797cf1be9054602d8151255227920a8c1510a2e4fdc85697a5236242241e192a912821cbc50743c38a2e46c49fb87b9127905460a889e513c61d2443581530a1e5d948d68931303a27820a8c15302a2201c26e41518a1e5d948d683c3215a4b0ca5b84730a1a1cbc50781511419143649f8941126a1c543a488008787289c49e8a2502a31b643d6405b82a2016c28b97510a19016e02d858f135d016e0a883c30dc242b4c00850f25865d44a5b8473125e0aac02d43c38dc2143cba891ad137505460a884dd0786145c856919727ee46c40cb87ab135e26fc4dd81350e924c521e1c4dd0a5615541e192bd0fca27944f189e113b21d2438a86d70a0e17dc95247e589ba1c2c0a081350dba393a3d5ceeb12811b7636f9429145514ae0cb89af137e55144de43c3a35a4d942808197135e50044df41518ab25d940a891832606065c239848d27ee26fc49789bb136a1d24c114151aeca143c8d6815113ca278c4d7893113c21d240cb92bd2c1227641e189da80b726f44d9805b1369054628785592b6a26fc3f289bc80bb05ac0a8852b0dba458c28b816f00b91b7629587ab02a61b743f38153000227cc91889d68f5712ac287816f02a614ac36e87aa8f73054c99488a10f6a1484bb147ab800227cc4f8819b12660aac3d546dd80024a648d689e90a1e27cc4eb89ed0dba215a295c8870a551eb643485d88a5700044f9885913ad05460b5852b000226c44eb81510282573c72241518ab2490c8648195000224cc4fa8749000227d42ac84b50ada4fdc42f89f10c9e60740a88b3520b514ae0b58001136227cc4eb87150a56192c4f6452b8a5600044f987ad26c11eae95e96090f5627a23d6c50f2722065496180010a1e12d42ae856d02b61d5c1578549235a42b4a5b842d13e227a44f594a3066d1eae19b89ea8a5700044eb89f313ea155c3a4852b0db21dac1bf88650f76204492e89ed2176156400089f50aae065449980a92926058c0a8812f22464f84894416b914a05ac511472f82a602e45cc87ab0f5a4db43db851f2ec505ae43a89e7115605ac2048a2e82d721d445585171042279c0a985570e5e13748dc86df02d61ee440796eb215a2812410c0a910411cbe43a88ab0a2e279c2ac872f0da25334a3892871cc922ae4f3887511561b842ae850f2eca250c05484b11add22ae51689e710ea28bc36c872f0e1646e40a08e4e8e5f5d9489689430e5e28a2452c9e7144621d445291711381229643a88a509ba223451648a590ea5eb44e048a3a05a564481f48a18722429a44ed01f144d21ae26e86d7072619da403c86b100d20864108942911b1c5c3254887a7ee0004954940f164121d600089f690d71b7c9418869a45a1fa242cc9f5072214aa42ac2671be9210e3328669162120f6816883987763b32410c19923c51fb6332866915e51e0614d828a8a1b26bc204d6d10dc10f0e2fb850d090a1c543c083c307ce016c3f680e10811201e9188a2a900314342fb8ab68fd3155c8a047e58aae1b648a0885b10ca464c408932522f6497433289b509ba57bc4dd47e3944660344dc4791800227ba3c2c85b23265e72370cc3309b919de2ab916c8c970cbc835458f832e3b32295c5570db245e2292c5570db20e3c8bc445d8086112a22dc4f309e24f3a1d7d0dd2c590eae28685248707033c0638d6924350dc611c823d1cb64f3468542af8abe4c7a0b9c00708b9000e254865b0d750006000800306e20e0a001c00300020e7c157819f02e60ce44dc43a58e925ad2157c001055e0e2484c8371055e0e24000871502e6000c19983a5052228741d587e123263ef475a8661300a2822157c00100060dc41c1839f14461e441cd829107023f720b9c2af000205cc1d796210dc10ebe1d78003127626e41b891bc875f116c001839f03463384511417382e60abe15786e1104a1fac000837110790abe000800312760dc405482a7066645fc29083ae82e70abc0b982af0dc2206406a87852a4d05ce001817313710abe157845b80060e7c0d18ce10dc220943f5894306e219da157c003073e288c50e8381055d101e09d855f2ce90e0e411838310490ece1488fea86eb0be499e433788ee016a193c8150785016e2fb833680070a4400084070a0e000c3ab855d0eee0dc4368852a80070ecc193800300b65fbc4df405b80060ecc02d80012cce289a02dc371000625044df800107661c541c4829d2366163c3f0948102b6464c3a38a0f1f7a19842ad961280070ecc1ba800100b6000c6fd856487670ecc0b9c38702a605240b980d50fc200041b8920687670ecc22d8a2f1282272c4df43b386ea0eca22dc29d0c96116a397c64f274a176222ec4252705116e22e845b137e0364b90898f06e20e6cb9080d9073e0e041608fdc88b7116c20346a19d7e112a295c717066614aa1d9c40707660002295d2550e5d0ece36b8507076511762038a2f08b7000428386d70e2e0ccc1c090d0880f000c02d8564874b0a7cb6c838925390cde33186a1106e) (ReplayFast.packedGroup 6 0xe8e82e83a30bfe3e1c3c4c2851bea53ecb9d46c38bb633342208447209e411cb85868d0b6a4dac9c745ff92de415402a83a30bfe281c66682052a9e43746b790472e1602342da884713ba036482786b3057d17fe1d1905d1e7a25bc82a85ff1f0e1e246fa94fb1f72090c6b78441088e1b0c82790470fee1a341fe8831268d1e262ff88208d8716dc2208447209e411c01a89cc8bff41744b790550bb63cf42db83a300aa1b0c7dc82431ade1104223904f208e1a3401a83fd07a61fdc418827f0bfe37d446797f88d8725bc1d1805529f637d460d8d6f142a1a8682a8ccd2ff2036c3f984032e1610e48274631aa6237d21d1d05d00aa416c1d186311f72091479e821917ca164ca97973a8c6318c45f290e10b2a3e1c88f885687af07b48168d3305fe0f5c7224631a0b63cf412e89b71add0e8e82e905b0c62015466686a10f123ee40d4824b1ade01045eb90550b62176c45290472e16291401583a303b6080cad181bf205a417c17f86c32039229686e82052e711e26666905b00aa43847c3878920aa16c434381ef148a2ac46b78abf013e229255fc02503de157c21b90e3209e0fdc0749160914b01548708f871846309461a88a48f1301548708f8717ae086c86e844f0d6a215c07f82be8d43333482e905b00aa3cf42de825d1ade1e247c381e10d42415455bca4515632ad442b46a1a0ba0784027905b048a3ee412e8d6f10ae06c402a80f5223e027c2ce85a50b4e2ad44718225057e0aec35a86a1076a5624ba1903e91c730946118ab501ea024c4718ab0956b010c7084ab1a09e416c82386f907fe1fe499b87a50dc63912471d11f0b4e16942ce8595013e03d40d880930d6a10fc1608c3501360f040588005012d1e2682d8f3d048a3ee412e8d6f0b7a41743a290552ff21a1c3c48df5148a10ec827851d0d6e238a522cccd156a411a467c20f00a24f44b3f88ce942b083ca9643d7a03a0f5c36193fe936f040c4c7c037218925be82e896f0e8a3e1a4b7c05510b30a141418df510b240fa3a2c05504c70844a9940559fd6263c4b780550e8a26dc2e8803b2632098a4dbca151f71263eb34805492df01543a28feb20ba59a401d85d11489215e1428df484c7070c6fa82092bf901567f5905b155e3fac548874504c601523d4c7051be9015682d905d00aa25bc3608feb20aa1a543a28a910f5203c442b803b041256aa02ad05b0e8a2a4402a8d6f04ae3faa02ac0551fd6098e4db8f8704c644cc7dc40559fd6417442b810500760154104807c92df2a44aa1874490d70c7c80e47a9a0ba413c6fa851d11c51d167f58ccd10d60bf43a2904f01da16fc6b782650c761ea482a8201080625bc3f9c02501165bbc39a80aa8f5333347f5886b05fa1d1482785bf04ca1ea47c387cf84de417498c87ce8f5318ec2e8820b1f3d16fe07684472a9e411c0ed83ff0b7e494c82a45bf8056076cbf5820b205a3e1c02780690f421fc41e985bf20be0c7c874901c8e8b10e422090471ade099401580e7131e417498c8df5011602ac3d487f3271e41543a295fc931f11046b78439208e10f44c790550d5e215c31d91bb0bce082cbed926d225d1d1635285e10c6a55941058745216619f217ecfeb20b60bf4557c2571add28f610595329013511c81642fda0b621ac7f597ed2266333451e904f01da417455890dd03b62abc82a85b10806285c418880904de0bf47c387891be928f621d8a3d1563411c2dd8ccd156241541008ab5ae164e3cb428a169563552c557c20b10ad2a8e1318fb890d73334548886b1df12a7661a903e90d73fac79e81f300521104223904f208e170c1ff83d31d561fe43d28f9310d52a467f58a679e7a094482d45b38b663ee2522c1c30412215a244c7630436061cb98965d038643741fb82d50e4e1bdc022904720be12247224a3f81f63b323e7c26d1be916ce1318f86806300c43e785b2947b44cc82e4a378d26413a50dc59303a9285e3439512942b099c1318df51f0e0824a804a13adde392c2ff4a078ba22f924fdc08b01be254a4eec0e9108d27361fe83d2936f0824a8d498f840209a47dc863b080216d4a8a88310f465bbc4b7d11f1be9254e1fe85b5108d23f62d89630811b0234045886b1f7123de0798ecc91d709d482e48e388ae2a0245fc27f20b922ee0898ecc8a4b14947dc48ab84f237d2452c283207d221e10c821b100d21d606987ab1be921aea7d8df490d3119c8614859a65e3b3242bc26f1f0d20867c38811850a4172403d70b20a920062ae958e8ddb199437647e58cca199c59747e38cd241723dcc339134d1eae3d580b7017a25e23d5c95301762a923c8d05d1bea09fc7dc476d947a28fc2fb8a368e5f4cbc6fa46ed9522199c542464b848635ba2c7ca6d0dae1bd2295c19d1d991496134905c8a1b33dc68684bf1a2d10262cb85a50cbd0f0e1ea8ec682d7093c72d4169806e5b4a02ec74900b905462af946e80bb604cb5a405b80b6277c0b483c302a2016c0b586e10a265b445108557081214344e6855f00b910263a484090ed91436324864f174628720b4c3c302a2016c0b5850d143e1c64325832f09ba05a44dc8391114505a62b0819302d114360b5805b143e149451044b1b03e3b32204ce3310b50f0e02d89df127605ac3dc805b0fc605420b4c757072a48f48c4918709da1bb4a37415180b6))) (q (ReplayFast.packedGroup 6 0x5dec9c7486b9f62532c6b2440587720e541cb88471586262c4a6916112aa11cc2029270908f342c06d8da08fe320c44238af307fe1be4a7b86e28b7b2534000897c805f00bc5488feb20b65fb412b954d1add0f26137905c875f14d4bd7402f8b7a416c6b7802f04ba3cf486e88bb089d00be01792bb0b7a35bc82d805512c632e2017c5bd1ade416c017825d075e3cf2017c02f2576015400085bd1ade416c12e8f3d18c20f244ae8c4318250f260548054805f4aec02a80010b7a35bc7c3905b10d632e45cc83c9159600bc6668c33022228dc82a43c99f0e0a3476683bb0792607a017c0d900aa0004566896507a61e843f8802f21ba411a5cccd6f20b601544b1d0dd0152258c3278b99248a259a65cc5bd195735bc82d8c2184ba3cf21e9c04f07a5259602a800107ee5924aea486b8b7a35bc82d825d1e7a0ebc82d85bd1ade4aec12e8f3d00aa25946308c33184200ec7c3902d1c3256744354c618d0a35bc7c3905b00aa33340128c6120aa16c486e80a92e164582630c6b518c20124227496581522592630c5cb0385315e1dd82c298870d04bea4c338b962f92610cecd0776068a609cbe52a86175439e4c0d9c1e1372603cb990ef12b0e04f867f22624c645614bf1838206fc2ca942e97bf144c28c90e2978714cc87a4b998a664d525c3c001134922ae29a938a8b7b16f445591331f0e41745c382be91572e647c38fb901ea22aa544cb1900022a225ccc5bd057d2e360d18ecc9667068c0c645bd966644cc7c3905d0b7a2e1e07a88568b7b44cc82e905b012650340588f3d008600dc2de9047199a07840278a4520aa1ad4827879b1bea0a0c471972b05752a1e1da8341150d2cceb9d86ab20b6048482a4b2f8866444a57cd1332b192bde18f8c0695e7388470d82451c812b6e7d39029048a3c8a561c5eb08d520a641495511ee920a656181e110523c8a561cc8103be32e255fc42129f927368f695c690d321a44e6902703be3cd2423c84720892ac6558904308063302558c3fd07fe3312467c8cf20a12a766408cc7048a326a50ac2d905e238c24e6c9cd10d120c6418904a93bb277479a8c8104063c8a4eec9dd03ee07e466249dda04e07ec65c49cd83da078c79149b783a607442c98005038525be6f88ced04ba36b24a9c25d1ac123f60e881d3001e556a467cf35048a3eca443c4b52d3121a67c18eef03f23dd2423cf31048a3eba418cfb1048a3cca417c64126b920860e58a509013038c6e947efa19e29aa3eac5e12261020e007800701051ea6b3090e28d431ba489b43a38d420e8a2c7c58f14dd1d16aa581bf03860d0437d873c8e6b3c9c39e46c98bd21a0a350c0ed01ce3592319c6c92fa5022e0458cc301ca317a244d32709d252da215c0410092114a1e9c02500d10e8e62580eb19b10b266108c13097e2e32055c25120a102362e1803507a65a149a3408b81da03846f64089836242f202ac0550746022c35486350112281c2e88ccd0cbe122482a808d03b607bc0e18f87000a5462046c0550746022c35480890ba218d432f848920aa281c666842b1ade023401282c91f0e013c3198439209e03a420180ab0e6a01a2319c0550746022c0448a07199a1aa42e886350cbe122482a82c91f0e10ac6b7808d184a308c2b185df1f720a34823970b0b6a211c13b80d909620b02244c5e1091110ae5038ccd088e2f5caa7904720aa0814443802b271e5e647c340899e7a0e8c02a842b199a18cc82780891f721ea4325408981160e8c02a8c23184a53ec60d90e50bbe37d46b780890ac6110c06f8817208e254c82a463381160e8c02a8c23184a110421e8d6f2966177e31a86a92f121d5c3ae82f90cbd10ae02a806308563e1c2ef8fb90bff09e42ff8df48bbf022c1d18c23184a06c4a7d8c1b21ca027c6fa8d6f0036027435085c50bc24d2440b442b80c60e8c04580550bda47d4210842b29fa0762215c05501160e8c2f691f50d5211048e5848b1ade37d470686a081170e8c02a905b0e8a415409085df0116076c3d183a300aa18cc666808b03b610aa319c08b0bbe0e8c3a2905503de080c4048f868117177c02a83a320b61d1482a81210116333410c86330f4743742274633843210ae08886ad057d022e02a83a320b61d1482a81211ade16c401286331f0e022c827869301d2482a045c74520aa18cc7c380550746416c0908d6f184630943d18df50116036c47e9047085610dc13c8281153a3ee23d1c0550746416c3a29055024235bc98c95688c6701541d185df040a54ea2efcf3d00aa0e8c82d874520aa04841ebc25d1add0f26190902c83531ab434d8869105617a49a941218b6244cc7dc81a90c66208479e80410f46076cad181bf21ba417c82383c902423334a8e8f870bbe0f5a090c1db21ba411c101938f205a1fbc69982ff0faa3914090901c8f4744cc7dc87a3199a1ea6a8e8f8704f21ea23d1c8211e7a01041648f8722663ee413c8e111be91da60278769080620bc41887f10f464e3c371831f208e391480e8303250d0b2603185ed040a54040ea90dd1bea012c823970b271e00ac3fc87a500d2036407182c9057d20868998f1e8e8b01541d187451f0e1fcc6b7905b10423cf42e5821b2ad222963208f9e904301541d187451f0e1fcc3fbcd6f04ba416a3f9d1331f7222ac8998fb90bff3b349978277207d) (q (ReplayFast.packedGroup 6 0x37d4070816d00aa0004017841f1f0e06a4827815525aa306c08c897b2166581a0d4c02f1fd6308c0aa937125aa118c138903f087a21d20b6cccd005e09bc133816d05721aa435982b50d6241748279055080609f40d494fb12f23ee479e824304ed06a682e8df501c6115c0d4427d84ce00bc0b686b1056a09bc4db97f88353257c24a896082db099c1378c25184600bc0b682691f7206a44bc8f3d057e03d432541a9805e308c612826f02da09a40d48fb884d318ec141865f0ac61fc20d4cdf5117e05b4a9d826e82db099c146826f005e06a4a7d8fb902da417413e8ecc835333340178df50352038c06d8268835337d4666826f04ce081479e80290422415415981db08ce417413f8fb9013e56342df904f08da1a340d445bf999a37d4026802f0872411cb8588f688cf099c13782051e7a00bc31a85ed0cfa11547dc83c9157e07621e4c02f0882192a134cd6f0882413a133c3c920ba099c7f58269005d0f26133816d04dd099e7f5826f1bea23ac13384551f71099e6fa82671fd509de3618d6e84d309a4a7d8fb884df00bc7c3826f04ee1aa42ff42779f0e3fac1e48f8704de3fac13b802f04da16fc6fa4277805e1a941e4426f9f0e00bc137846704ee17fe3c4905c84ef0a3401785ff29f609dc7dc45ff851a00bc6fa898304f20a047dc981f1836045c15f44679f0e3fac1e48f8704de107c7f5802f08ce16fe98c8eab0c620992233c02f0b8a189c71a426f931609bc01794fb0bfe3ee2137c98b199a3e1c7f58467209e09bc82e8feb005e4c6475585bf04c9119e01792b71fd6262c7c38991293608c419583c9005e18d423380cf105648643ae878d06fe228a4c8cfeb005e0f2431a846726b9262e7c38df5131626441408279207e3ee41cb8ac2932320446fa498b9bea3e1c4088f872bfe37d44c1cc25184600bc4bfc43d0bbe4a6a4bec5c50bc25a2c8fa4979840a26da404cab11011259631d85d11f3d258e6e082431b591e663cc8c4a91a313a427c94e690ab21544684901963e000454748f7a9f24e3a471d0f9235521d62b88c3490134124661840120811e6664d824319011d4e3cc87531011215e11e8d6490ab0004480484782965c3a41ec3cd079e4a3a3ccc79919d920266e980df1fc11fc631d86e68f3335240728d648ed3003ca08475381d603746f6472f97722fbc1278b5c8dcf1d5cbc44631a79a4fa4aa7452599f6358c25f8d6c87470e8c6548d4901d23f82237c6e70ea50f5e2e6879884273cbc7d682431ac1017ebc58d0a80b30504606402f805e416c292805f21c23fac02c9133155d016682d805f005e084c29290e11fd6081c82e83d7078e0efc13a8df500b22aba1ebc05f005e084c105905520b6149487086b91fd61a541eb8df500aa0004149825712fa23dc6b74213805e54ec017805f0a4a4174109863087af4174109d0e104ea3faa02fca911e7a017c82d8525042644cc1eb4213805e084482a81db0a4a416c10982b308dd084e017821120aa416c0ed852504260f5c82e868700aa00043b4809f01ea042c6fa904f08da115c588421383b60adc237405f805e54ec01785251e7a416c82e805f0fe2202410990550d0e1cbc56f866915a60f5c3b49157013e042c236472f857211be3b483d6842754cc017405fa0ba00bc79e905b042620f482d805500022b2c02f86b704ba0aec0858d6e80bf417402a8001224e54a435a8df500be413c23784571591084e0178f3d0e5e40b4109952d2ff120f6343953320a9202679e8809005d0166079805884fb09f4c0f4809907a1cbe0fb81f910111496017852520360814bf645259f7200bc3978feb0a4a540442a45258e5e14947f54809a0aa54ac666472f805e54ec7dc905d1d9a09f413f872f207d1fc6a9d958c80b301640c295c08f9f022c4048ca88b7b211c63845b38bda5ba2141c5930b2a551c0ea41a9930619a44c84121800a47ba017cf87005e3fac090826d1bea25947f54121805e16cc7f5402f82423e1c82d802f051a16f482a85ff1f720a0c343869320ba413c0d48df5050212c2202c56318510a0e0ed82b30ed235bc2d882b5051a097479e8219080a4c6482e8283096110166b78ccd004a37d4142828120ba101481f47698b6244cc862905d008600dc52245ff9f0e0a3413bc277096116f60178f8720b6076c10d8227044a3cf466685ff1f720f5c027913320ba238c42b412182423fac7c387cf12c5048682d802f024235bc2de8219184116f60908d6f1f0e1fc482a905b005e262c2de905520b61a4c827868511760b022dec217205a333402a800103b602a43b4904f0b7a0adc24786ad12f221d482e8669233e25fa2dec8bb0b79262e65581218fe2415482d802f1316040c01b90c502425cea4c5d0551f0e16c40ed8121156e41720aac1551fd5259698c83c88fe3416c3f88feb155e1fc47f58f8704da37d4548896311ee25724b1caa31fd51fc682d802f04363cf43f883d68fe740fc6188ecc8fe33e1c3f886850fe603d416047f392c637d23f8c0a31f0e00bc1138ccd009e0a3402a800112ca37d407a87f1151216f42a887f32c7e38dc23e967f16211fc604780f5044e3334112821b20b6076c35a9399266e238c02187f092cb3e1c4b1c7f310210f7e27e9688827b0104bf0813d07bd2576049940c92ab1e2cb639218901320247f0494d8802) (ReplayFast.packedGroup 6 0xbc2a88897113227dc4fa8719071e0df49b9886d10e645cc8a086d127ca27b4a1894df265a27aa145c28f0515051e0a385212e82027c85a839b08b51486017955309b5051eb7e802f028e00044f889f313ea14844fb4147828e5ca4970802f09b71544000897913e1051e0ad814706860004017855113e2225c44c89f5052a0df445f864f12661f744fb839b0eba49bcba0871d2056471c80b82cd25fe19047b384ed176e07c434e822f0dfa56b20a3c147005e154400089f109b64b84b94897993da27dc281916f071e1c643328873232a46dc2408578828f00bc15e8001005e15444fa89f1138a0df445f864f054a24cca9289e9094625e47f0402f805e051c15a833f28352ac61a09624828f2adc0a3802f2dfa2ac255bc02f231e2ada55fc3bb1df12ade0a383951546274c0e5838f1f112ac68c78a2e909b11f456a47d79b0a357c3948d8c842738648164147872a056c0178573028e0a3415a8aa32dfa084c3eb89d5066a072c1be88391ee91f5e2b9802f02b60e540a382b515465bf49148213856a084c4ea81cb06fa3e1a109c2b50572522410992a30a02140c26e87d713a20e3c0e5837d1ef91f5e1a097870d4214c2109c5990036169c0068237038602c41c7837d0425051eb7e81468f074534a0b4147872a051c19f83be864b02ec23e855101520a4cb1f41478f06142c1ca855115461c5c97c884d13aa072c0a3894305323dca0a3c33503960e54a44815b0326221485c91891422001c504814710321f5c19282c7286521369148783805e0e54b5585510aea28b43a4884d077a24fc38c838f25461e0c2808509288621cc50091b70c4215f423e83d921962832426ca2d072a2a8c4e8871903960e3c3c18f6910de0a648ee893f03262ac48c4832b028e2132558c193078120e641c8fea805f5bf42ba802e88af1a1422b4745866627ba39ac0410e891b763078734897b12f436e4aa989e22aa2427c83d109d17feb6f85fe942b0bac50a4a178b62285a306c5190c191c6e2ba93ba8d431c6c35043ad8ade0eb2077c2a101dd135e00c84d6955f5afc99a4aab83de4582554c4e52dc11ec627b977280cf013c033474b8aae524a34ec74b176e1d02017c69d145200bc1c787b0954f2a8c83247b1872a056c3ab8c27284e0d9234ec02f155e1a742858aa9154e250c3d8839502b61d5c1b284f3284d2aa628587150aa20e540ad875706ca5bb455447b18f6202ccbab469d955e00bc34e8a2d154e250c7da950d090e605c2fa86492a3d1a765558fb52a1a19242fa8665052a478434e4aaf825200ba555c5512dda24fa554c665071e4654239847b09022b0c49b967f12692a9e15089428f0348fc3c04aa3aa6207440a692fe805f00bc14a8aa303260a4c49e4aa3805e0a348314a8386fa3b32017ca83154e2a8c7f58ecd057e0eec0174aa795062a241be8feb057e3b3419f802e95470df451349cd8c462732017c02f205a607c10783211f0d2a461c78a288f63154405484870f612a262a889412dda28ba541c193110a0e54a26867f03e201541be889d1dc92916210848b21664cec966492988421244b1580c52525136e14a89f3057a0d344e28f3f03960cd4494438b8716136a481c8d30002240a51dca4300022aaa2f6c5ed0d7d28de25486bd0d7e181c75f4a09a9ca4924502478590b64bbc4324523954e000451d45218f0a0e9226dc7e109b603548c985230a424eda4c8cb2500022a524c5cb8713e1260e28192a28af315e44f447ddb0265af219ece2b1fee12fc80641a5834a1f7419e497f817a2822402c54f100925ee9ee94d5176525e6240847b12f227a22bcd8170af224cc23d8979a3e627aa4bbcce112c300044d8495f82de5daa494d5331ec922fe2ab88be89b3155cb0a84d9103523de0ff81e51ce9101e36886d7080e1372475c3d51dc522fec0b881b0f6e45cc71d48a384461d0a431d2c309b904de0138136908704bc26795ce8937126c62a442782a6109c9a5892890572a4c0008b2290232a0c0008b128fe72aa40008a408fbf1d2443147cba35a1e8627587308f1300044d346f580022682361c001135118c695381a4883f25dc000894887930f24331841e8c4f4a4c22745ffad5242522dfc9b1067227ca24aca5f065e2a4a233c59528b1115e4218b1488ab31b475081fb1ca910f61c88aa8883f4d9c41b43c98cc611fc3b742f1872250f20b3cef102cd09f66368e9d08023a8213bc0e501d63102138c0e919d509be19a971484cf159437a420d8aa657720d4c9ab2e6e26820aac93f00ca280202ac02f02aa05b415e402f805e03640b68b8c805f00bc0aa816d147e0b02017c15502da333402a80011bea00bc7c3821120aa06a482e820d209e1a342018457161a42c4588420d82aa00bc7c3821120aa081479e8ccd0052076c2df41a982aa00bc7c3821120aa081479e8ccd005208348168df5009a076c22a8fb90792413c20180690f421f2cb8b87df05e20b6482f8e452e124072017cdf5102237d40aa816d005e09e47dc913315860b0408b9061033d00be6fa8155005e3094611828512fe41720aac155005e53ec0d48267209e3fac82a869902da01540008ccd08062c3420b802f088e09920d4c155220a06a2133c155005e06a48e5905d1fd605b413987f2835305547f5802f1f0e53ec55141559bea3fac4758feb199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac017895712b608348c789588ed71d1c293876a8f031f644e8476b8c0a463c15c84dd0a0615443b5957f0e620cac38986cb0af61e0c3c0420d8e9208323b5d18f09ba140c01783c50d950cd619a94168e8f13743a39455005e24ba3a3c5270e8e1374a2a802f137613743b58503005e15443c08717138250844df86d725fa15ecb7b83d1103a26cc40a807b0e5617d49fd476b8f0200bc2a8876a8f0300bc4de47478e8e4f6426e476ba52a26b23a3c4dd0a0615442bd8819232600bc370d16f13751b2e01789be8ca30dfc328469da33218749e14651ae0600bc4e0802f137e140c2a8857b1032464c9b9452789ba51542934605a8aa1372301c6f7065915e60d981ad1fa9149e293802f2b6226fa293c4dd0a06459c01783c5a54627021d6c141033a38521d4c5a10b4e19ec23443998f0245ba198c7172d010cb60d99288864b3af4758831f1cf907163438ffe8373583c70a418d98aa357c1018d84828b1c7c968402f805e06340a283490bfe01e42ba83a8831b451c0c681b90aea01e40a281a3005e17fc1a483771d6506360c681b90aea01e40008145034600bc4fb81c513ea210c921979a838b051400081b902b601e44998899112e15d40d1802f10820dec4f68513038a157ca1889eb08fa4b8c40c881b23264bac9b986d106fe4e5ca3741c5828a00040dc8079108227b4499812f038a408c97141c5890644d44f4418d80f200040a2893313ee06344f841b9828a000401789d6828f4d7c30f82b52af217540e397cd000a07646974145805e0e540a283990eba01e40a381c5037249bcba0832528c61e3c830956f0ce60044b97432590a6289a0dcc1c5005e01e40a283952ed2051c0dc839902b628ac5128841066213720e2c02f00f205141ca9769028e06e43ae89e10f1e19cc19289da83730e640dc414782b600bc0a2875d072a5da41cc80790d0a0714243832d028e49bc1d684b52d4d0eb609186ca865b07140178145073222fc4f241c5872a00bc0a29769073201e40dcc9411262214c49f414582b600bc2b981c5028a1d5c0dc89e7145a2234285882309ba2074ba68815255e1b4461d41b9837207140a2802f031a0cb428588231032206c40e91930c0620541d6925d09ba158490692ae875b0e540ad875706ca15cc04f974d07590cb68c78a24837307141ca815b028a1d5c1b28079005e15cc498893f111a137404f974c828b07140dc8145145e214c5164145837207140ad8719028a28ac1968a27111a137451588231032464c45c88b5071e1e1c334943110e505161bd8749028a13748ae838f25461e1428487e9293a2802198c8b111660c94198420d9046206c8b9837d0419071601781c52da20f14261c3770dc10f160e296d109ba00bc4f390971032464c1d6c395071e45bc4f09093154e270a0e2c1b9038a28bc1bb980c865b01e454441c583720dec0e2884109ba0eb41e2815b065a22f4460832528622842196c84109ba0dec1ca874902b601e401780a92fae0cb436887e9100a219428491b70f764b8c0b1847d025e44d444d943113f10cb6289855f065a0074a3743c594522a4495187850a121fa4a4e89fe875b605c40d91731032464c3ff84b5072a056c03c802f0aa245bc45e855f065a1b443b585270e8e53ccb4d432d8a2612d40ad855f10be5f5ca37814b075a048a0e2c1b906f60e5403c948f128506e60ad8079005e24c44f389e5037207144f09023112a224c971847d2862276a0e2c02f00f2063449841b9930613720c6c5512dd901e603c915b00f2063400081c5037227cc44689ed078a262c196885313e90f160c6800113d607140dc89f3111a27b438b802f0bfe15442bc847b13d25274a1d41c5805e06340e241b9a28e01e20a8c15108f651b20a8ca0b090227e20a3c4dd098618149ee407980f2056c3ab84db00f2054400089f7005e275c0a389eb00021c642a88669071e4cb43c3886d10de180c40a81b913e6142c44692af0d3a27b20dcc65b0eae000444c88972622210c925940513d901e61e2815102b6051c0008897113227dc4fa8749028a27b48ae89f300f250c44f5407982a200041e289f513ee1d240a289ed1132225c0a385730ca227a40dc84cb07b201cc03c86e90c1a04c2328c00102a227dc38c855126590f160178151038b00044eb41518fba00bc0a38193038a0ae48c7855107060e540a88a2f117a284485c83c5145a142cb2a914d14110f160c9918909e613b41ca82b90ae60f141a289d52b7e072c1478f7282a3064c8c484ed247a0e5401781c50572463c2a886510e320e3c4398669265a1e1c436860322e6130c0a888b50fa2280a0a8c37b22821b440a84873941e457450646518326462427984ed072a4ccc01781c5057215cc1e283452b7e1944334838f20d24c64a2e465193920e3c32841c5893a21cc27d814b038921ce06391a122d1130e2a8857509ba510c25e84c28fbb00bc44989e7112a051c15c81930aa21c641ca88852172276c996924913b1136e2b191cf09de48da0a3c001031a27c44fb802f13ae154426d916f10da21cc8b991b7028e15dc28589e913e61f74b3e89f48fbb00041bd91410d3b1b44a6f4579890217dca1c418d832600bc0ad8395247a063405f8521a8264bca20ec62300f6571c20e95c488b70d0c18d41478aee15e2017d6fd028e463c0ad81470002) (ReplayFast.packedGroup 6 0x11a48b3867a893b0e0c03e80cf09221274aaa891e893b2264481807d019e12441c1883d079a473c1e5800111ae0a7c24e80fb01f23b64b1e8481119512760cf8ea888c32444463890f005e0aa44734383a7ee01f45f488c1079a033c03e8be9070612741e7850911de0e4c8c78927124a234c0a4874902a61182284c50911162264beb820c8a1301f4bf380011196000403e8be911c200041cf807d17d20e0c48185091a4a2e6203ec07d10ff2264000888a8a4f21ec000887e85e7096c78c407dafae459c03e86512436003400f8599027e0bcc0e381c3068222442938fb5030a086c1df48918b3201f42d3865f0b4e006c11b800d0162459c03e86512d7e0e549eb42f380fa169c2cc88910cbe0bca448d16700fa4c1432842f3801a006c0588b2a80fb003400d80b1019e0f3c2d383cd046e01f40eacf7705e63034238407d8b4e006c11b800d016216641ca807d1a720ad40e18b2a80fb01f435986a908d101f68b3800d0b421664b5581c700fa0d140a3407d801a168400a807d03aa30843578890984300542d081d5001a01f42348e35112315fc4484c0d8d4e1ab469c4ac995920f0a5d9c20d00b52e6696388c497035afc226848f0cbd2cae2d3801b046e06d2591c0cf07960f3cbaa4b15962a5fb47d08249201d249e38c89268563231c43d82b111ad2c7e220911c86e30f547638e8506e23a6245cc1cb11710d86b57817586c205d256fc28d15be2bba58ad7ed047609547e64b13a0362c4c7ac82491e092c4e120825b1f9924166f28def0e5237ca46ac90500022352586c47f08f22c32580c0ad084a5b8a57fd6f32022421c34c907e95e70d445c041c5838a3fec8018689200907160e286930d1a402a0e2c1c51ff92bbe83b86910d2e420a56fc68f0d3241ea56acc551a6207ec6c24ad394e20e4c51a4acf959e339c12f8db2959f096c12c8cf0959b2b3412d82591a252b36680825f1cc12b2e1238faa959354e411d8e8e958b3fd471484bf200d2b06560824d04b63a8a560ce5504aa398255bc25f201d2a9e6838d0b049a340236fc6d70dbe2972549ce97040231ba548c099013e43042a44a89a50e12a4b1686c10c2e4f2a520c35b013e390a519d3f1218a3bda098c305026121de86e8876942b4a1c892405faf1652bc02f4a0b8c9e0aaca1a4a099cce3b8c12e8d188f0b29445208a9326fe29ea1bdc37b15191d9e2a787490f0a1d9a501d42d132907760ee952d1e2518361ec860c93ff156c22849f9944228bca8889be93b738bc50a82ed05ae385a4eac71f304d273ea5b8a0a8ff744b43fd49ad841a251a439c38f10e525e650f897913791d1e3a38a2292f300bc4d3495b943a00bc4d2494f86fe0f0245ec5fb1655126eaf9849b01c2039c67a48b99ef6325c0fb8ef4916b1a4c7f148b18c1e468a3f6c7ed13cd226e5678742912b30fc61684bf1721224e1768e4e911b333c302835e910b01d4acf4873871a256a432ca61258e28ca42fc31b024e0c4a0a2c519028921767a9903503ee3372421c66523ca498c9a24841925e4aa44a0482da55226ea119c1cb22de0e3c119977110dd0e661c7866507312076958939f25b1201638b972c8fd31d74883836488ab07b473541f388aa07cc63382011cbd1f76235846d07de44c23ecd52d2bf11f460dc805a8f77338c66a84bf18c91eb690c934c8f07165c169478183a607442cf801105a51dae6c487651b190dee1bd805a8e8f00bc4d547138e2a1d2436b885d282d0dee5a1837b15fd1b863a491850e3221bc8ee924083eb07a463441f388aa07d40f98c728d973b7c1dd900885e326544d1850b13560bc44d4465185e6486a2bbc2d305b910765608ac5160217ec577432986fa1eb2163c31b02620c5209dc37d2c3d03f60a980fd06560cfc1a0813b072e4d34389914f0f0104ee0a982a913aa5c0451640fd81fa00bc2ba813b2afe20b4ac3413b8aea00bc09d837d057214aa09dc153055222f490188c101aa2064b0a92e32c0628b423985090d3a281207ec575005e03f40ce8e790aa20aa44a18c1f145103f607e8341067e08341be88392c9a0a3c09d40fd82a603f416383970552596451642c78aea0efc1e0810d06fa05b209dc9d1138e273c28595ec82630c0c8e140fda2ce03f40a985510552480c51480d5103215dc9718a0508e6107207ec0fd041a1bf4098831322721cf438f85cb099618a2098c37f22ce083416391390e26054c154920313aa1f0c0e58149065103f610686fd0a261b2c1df820d0a2612d414395bf0dfa0cb48b382cd0ca20c6c09d91390782454427c871f01fa043407d8061026103f690d80fd07511b2e91597330625194618197488c0b112c60d844c841b04d48c7820d09ba140c2a8857b10320354a0f84dd0aa200bc2818135284215ec40c91930dc22702293c6f71f6a0d0418d97c104360afa19ace7d1b4e0a147724135805e1374293813505aa083406c83348a4f181401789af09ba083429386cb0a0615442bd881b22e61edc01789bd0dae0df48ac452789ba15d4017820d01b206748b383410ca20f02261c971285a25d21d6c5632cdd0cd62ba83ac841b1374a2a820d066a08342614335805e26ba106c76b0e8e149c16a84dd0a0600bc2a8820d072e5084b4987310e2615ec40c881d01aa2054959895712b20cd44a7420d89ba515426e85270e8e)) (q (ReplayFast.packedGroup 6 0x4e12462c00d2c211c0600687009183003481e45e3801a178a45ec00d24cd22ce0069694914f00348f84899801a53aa448c00d2861223e00690d4911700349894889801a2eda43fc00d220d21f600690b8831f00340c7486f801a4f1a3acc00d27611d5600687548de700348d546d9801a1bca2d7c00d2475142e0069218880f00343ac43c5801a42f21c7c00d217d0cbe00690a085e300342d74021801a0082119c2f1046600bc4d48747005e266436c832f06f248ba119c00d05e2064c3a3839507820cac1de864d005e142c119838f25e221bc40a93c9080e522485c438f871e1d1a119ca5110420e3c1478233134a0ae47b442f18a161d1cc0082f110fa21fc4fc80fd078921fe501874685e30bc48ae89f890fb26bc5d589988e8f28bc3a3980114451d1ec0089ab0e8e270407e885313cd21ee661868d1989217642e8b450bfa2ca242ec5f9117920f62a9936280b70df402d47f78b36590a39fcc7b1dd207ac77d452783c2149c01f87e903ef097c7948ef303d632220f0c25b03c232f40ef8c9483c307dc0f08f788a4f003441e873f03d63ca429382490fee3bea39fc00d1de6097c124873f0fee3ba241ec00d1912097c124873f18f61fde0d8924e8fd31cfc12d8c5303ee357239fcc451a3607ac69146d58daa3d3c1208fc88dab096c1248f008ca3306c650464b86fa2c9a313c00d0fd1189642e862503f207ec65f4625a4f23cb2055c6251e6a02ac7f146258c4a093412d90028c4b3d3c12a8f108b63076c5248a8f0bf629e22d6c23b18f516ae8018fe304be353a2d3c00d0c4d16861be8bb28b333cec7ab82551e2d07760ed81dc80370b5400d456186f20dac537452784b6097c6914509a1b606d227bc3f70c510d3e1a78b0b161e11dc58c44df97e64afc5c544939f423f1c3488fce88d32f2c5b9824f180908f66498461047a0c1e6c683071af511867e88e23097e3f021e7cc03047a2dc21e6cd851ea6090c7e543cb89ce13dc39f43a9880616c45554383840a55221b6c00d2bae197c2d4863525210c5e18b82410c950c5e79e82471a6109861308f3d1a62097c7ac42618fee096c13042d99d9a0ac673382411d29098612c8d8883ab2ef45df8548835f0f5476a4013835e004c44b41af8002222209ac00111b103c60ad93b4802b06b40d88d1c8027522400981b1035a06cc09a83b501e2005417582d71e4104d60d881ad1d5503c60d881ad03663cf480e8eab05b20ed48164013a912004c1cb88fa80271dfc00980f113c216a40d881ad035e168c75582b3076a19ec47a80150cca3d6c0ef8f8e8027004c1ca9488802703c443e80190026239406680b7291204d407889e10b5206c40d6859b11f2197c3278dc8826b0dfc4f085a9036206bc2d181b3284223ec33d86651b7903c60d881ad01e20ae475540f1803206cc009887d052652241ca88e5019a02dc07881cb11ea459415a8dcf1ba103c60d881ad035e36d46dc82411b51033e2c9948280fb14cca20406f801a06c4a05401fa51a06fc0208d38802b3cb481682411f550036037800d0ac2007c00a801f10fe003409a88d328422384a16807c803f003443f9421003e033c460401f803e00bc44740cf803e544403e401f801a04d4453401b86ee016a00ad7d91189003643f801500de003400d81d501620e0cbb289251506234a00ac07d0a16003400f801b002a033c46f802f240a23c2067c88b0aea033c006801b06fa07540588491107a03c40b641d580de033c1e583cf0b4e16642af8b8080fb01f44594135afe601be09a806f16464d941c18de6826b01bc2cc81d50b4e197c8be406f826a11a4067806f079a4f6c18b813503aa118400088df2c4e2382037c31700fa075409a85ab0b321c1c234806f118e243c47f802f04c23b9c97a81a10706417c0b08d8c80df04d4234859903aa0db4324807d062e0ea42d58707019e0f34000806f11be0ac48e7960b11890ac646b8469019e149c1588487286a420424588ca88d301f446d800112150ea60ea854d0a9e24721b6c36d00de098618b813503aa01f40008261121e1b5c485406f83aa01f4006801f0036005446f88db0dae01ba1b6c07d03aa16ac2cc8707211a01f40ea85ab0b321c1c2d3801b20be092411b8fd0862f240c09ac13511a604d418b836d0752193c46b43a988d2169c2cc81d506da197c06783cf0b4e0f3400d83a9298608dc58a44698b4e16640ea836d0cbe0c5c09a800d003602c42a7807d019e0f2c227848b11b6235c43d8a0b11950ea62d3801b1b12416c12382371f990db618b81350b5616642d6836d0daa56321b6c4dd1306238218bc13503aa237a09ac1d5026a24941be807d1246137c2d585990e0e417a0ead305062e07548c783a90922033a0eac00d0b4e006c05881d50ca10c5e284942108d20db41cd8317003e0054006801b00de234c84b88250fd6231c03e849311b514261b6846911a6007c00a800d003601bca1088c7212e20943f5807d11b65684249d6b111ad0db62cc85a1019e126403e84930c4a5084234800d079a235c46d88c729ae2c8c8638e1106d911a6a108001019e00341e688ff0ac61424591848d218e11a49cc45098002240c017945511cd124e2ae849283ab08dc0ea449d872a2b720eac0cf079e0f340ea44698b160e0e08480f3107901f624e838300fa033c2d385a10922) (q (ReplayFast.packedGroup 6 0x3d435e9319159104b6000802f1635030e09680c3001252e425490dd0386113c2e580f50d81030e09680c7017e030c25481ad0042236c1408045009200ec38c8423089e439432d826d02ae0ae435880fb23f60b3e1678fef0f150b3e20b82cf00020c2453d8a7314fa0dcc3f1430980025cf44038373102219a454a42cf882e0b3c5328a6314e219a4b9e42cf805e06e47238ec516160ff48274157895206b406188db017e00840248157089d09b635492b882af02fc3f2412d817e030c25481ad04da04b401080490b4d04b613682b7095204b435d85cb02ae00240e34157818602fc13681bb035a00840ab857309762a4415b8d3901e62b22096c63304da0adc06380bf018612a40d6830f0c7e06f40dd9319004234e418487050e961a0c178850b080e5074167812d0d9d1d2e30595d28c7f09b415b8a888c6709b45d145af8952146e943844a861f02fc061863f0c7a0faa136c2b7017e030c0d6865b04da0c3c289861f0a3606ec1a180210b5e1cf228dc0bf21ca134a187c0bf21ca0adc18784d3a79a4ae2187c65b017e030c0d681bb004204b4136830f088e03cc9e2863309a64d9428d4633827218ca187c0bf21ca17c2096c30f0dfe04b2319d1fb0a3517c615b92b88b5f0c3cad6812c84db030c13680bf0ca608dc25482b70b5e0fac21a92b88b5f02fc3298237056e0fd622492b887d715cc4098281835a008446d863284db0adc32985d1035a150c13691c5278a18847b683eb080e1a0cb64426d89521c642a182b7035a09b435295430c16566c1fa88c1015a02fc08c426d89521c6415b81ad0b5e230405680bf0232046c91081832bfe09b47f88de105023dca136c25319ea09b469b45af8ba2151c2a185330ca606b42b988a709521c642a385430a7e14cc15b85730be216bc05680bf014230d40c847198a8614cc0208633809211322d7c5470a8614cc0d681c700420c2411885af21c64e0ca5d8705031116be0d685af026204b2184c30905fe04b21fac8d907ea18ca2eececd2b023aa22b4c5b507fa176cb4344d9833e046a260c4d913761304514898b239a256a2aac4f32f1113664c584d9127a60044d28555144e13045148a1d01fa27848b38853144913660a484c11452136450e898b0aaa289c4d281530e961ed406a8731277213ac4e744d98aaa289c2608a29134a262c8b3815309b228922aac4c114522e1ca1089f089831dfc1c8c9a513160fe4017839113750b1e28986fd058d0e464c583f907220df41068a29285a289cb688a248723262c1fc820d098228a41c892a9285a380c513928b144913064c583f9005e26ea1fcc9a5143a006c41689e1144e4e9cb2291e923a6159436884b30aaa22b44548a291376289438c856902a622840a48391242a56943a7874d103a205440784e309821cac2ee85b507f120b650e8a29105a065c5414301a3a20c041df44d189a21d1a1d8c121016221fc049836487030e041d848fb9e3a0082476c8d70e8122065f38881047608e45dc488197de09045da47c7820649a234ec2551b050c7647682530476311a125c8fb11021f1c2ea94b12a92550438186f713261a74125816d1206091c74a8fab1f4a0ee418e8fba920734646af8d5b07720c746b9424b8f8e1754aa488fb2962220438186f71326092c68c83b906bd092e34e87c728961754a5886f72a82552444088fb11fe240c7668fb90332092c15f865b20b5240e481825f048e3f3435888f49207091c7d58e231f96080c0b0899691ff3334652824718a923ee3e385d50386001c47d855d21ca30a247dc7c729621c0c37b89930baa55040b688810386001caa490e5297a0ee447ccd1904be3b8a476c8ed189123d6856862a91db091c64c4881880a1f1c2ea81c3000e55243f2d0e525711f1e3e390dd0eea17440e180452bb6001caa784dd21ca08f20aac15513a11f1e86e87750ba2070c02295db2a9e1d5c26e87c70a1a0ee4a6347c792ca1dd2326c7c70c9a400a3e3c23b04aa3f223a3c33d09b9149638a947c867b149419e825304aa35e46c384bf19f91a76748869d251a1dd234ec7c71d22001c3ba90e505fe3a44784450d9c1e14341238e891c1612fc749433d867a097c6aa449d8eae1272326c2491f311496712852504ae390482284bf20b1007e5f8801e877b412c79982511fc10eb65608ec71cb6094474c43a5933227944f3802f28f50dee32082f081ef6004511805d300223e4510837b10b603da1bdd19321ce287207bca21074a287202ec8f9300201745a08b43157a0dec1be819315622cf41ca83bd110219fc3f2864d15b23e1202ec01b3002017425480f7075a2cfc5588afc875b064cc00805b166e287a07bc2b915722a6c55d88ed06821a7459b837d1fd605b408080f71df237d491095fc80bb6004510805d143908ce119980111ea26e41d688f925521d1a47cd801134523d61d6819330022a0c4d143adb0022882006c00d0759032e00680ca8f5b00343d6469d801a1a72478c00d125123be0068a3691c7003447148e7801a2552472c00d2949022600680888173003405c48e1801a4a42388c00d0e2100e600680388137003404d44d7801a135a06bc00d01ad0ab600682ac8a63003429848df801a561246dc00d252523660068ebe91af00348ed48d3801a5cd23d8c00d0f6101de00680769197003470948c7801a) (ReplayFast.packedGroup 6 0x10c459463f8842156c25292cd089a43941ee90e31a3a1aa424444278842156c2529399215a4e0a194c19726c905d606c855b094a05d421090ad235a4b0c27490c728124e649c141758ff60ca45aa80d901a605d419d855b094a1fec59892111bfa11e459641758ff60ca45aa93f7084e05d438a8a2a884f0ca43fd89be82eb1fec50783930cd205d43c3432986764fdc8568329145a283450089a7084e26f2194c0d9094a42b4069833b0c7e203439688630dae37f43c28479133a281419489b28f0b267c508832913691cb64fb89eb13d21d2438a8ae08c7f4d9406c97a289ab24bc069969d06e637d219dc33b235a13ac2ad84a50f964d4c26a43b380c200821d5c3032b850cee2ad92d70676266c1d991ad0676156c90891fb25ae13ac4f489b1093227acb6a934d0e2e0524330837f07564eb21d9d3f70676156c96b89f286770cec15b83b30ff61b0a19dc00127ee269c25292c30ab6484424c80010ff626a44d08997133a267c36b833b0bfa1cb442887fd24b624b431f855b242200041cf93f70ff60d34416878490a74244a06482d86e640b2032c08513ca0df44f189311386276436b80651995209617182dd0282049ca3b45ed8bce17b240ec3fd080632741208c8490272b6c4098efb04b63ea2409c24104923ca2407c6d713c51fae3f18bb50fcb2f0412a8bb88fc71f8c126825b17f91f8e60c825117dd09165d88be7183209145dc47e197a22f543b28bce8f6b156c252809f0c0a1ed404992588f73024c252855b013e496430247b5813e156c252845121ca46b428a850f02e51d3e6668ce30eca337a06ec0dd0e9e33940758d9e8e9f0394b8e46cf81e23364367874e8f1713a48d6474f87d631721c4c7b913290e1e1cf8387071228ea045c24d18b100c604580e301c2404c7138f0f1ff600c47f9408b811636446ea8ddf1b5600c46ec408b81da022c1268dae84e31d3c7fe40f181e209c23a5c78b0f6a1d2c63e47b584a20954640478b996632241268cc68e9f096c787474d8842196444c474b84b632a20b5c74b154e094c0b5474b954e3a6412c8e548e670264a1947198e323fcc2238d4c8e33110421c8d4a8dd300ac2b446dd90fe0d9a367c2772dca3362331c09f0a9118365fc8bfb0a9114c668c8ee304ae3aa213bd6e504ed0dee2f0837a84db183413688c50a6118fe1cd9147134e272c4d18663133618fc96f89a92c2a20943f58373240d198e0c98ce08c7f418498c974088b71bdc22d463d813e1142319d4fb023117c67618d0f04b2397226dc571216e4dd21facf7304f640421f5c0e501be3122078c0e301e109c667780ed04e10ebe0008b16861f15bcafd40dd9d3e343c06e8da285030d3c000811e84db1ba426541c5817a0a2a0bdd28708a5051e8b286dd028d0566000899882531a9441740f1adca33bc06d8d4c818b01545f28fea80f3000c03c80f10922031c21091cf018a471427d83ef0fba19ec0ac86350c7a0fac29a855f0312438c2278107162903c603c80030cfd01e603c97ef00060e440948001005e2c740bd80f106fa41720bdc6610cc61ccc587412980060e4409486610e661bb2096c5d1221104a6078800307225fbc03c8129151a29c40968491018e147421091cf238a17ac53e867b090218d4327907c825b0e4414f867f150a404423d907f02263b92094c079133603c4001839110c21f841c4917681e35fbc03c80f1025a26a2078d7ef01e204a400080032dea00ec02a836b133104a603c817b14d203c400d8ae481e304a42b187570eee0c14078417b805e01e44cd41578686222439e414b98462dc41298c028253158c001809f0eae056c85a84db0cfe1ddc3bc8c232896306c1c88c3d17222dc40b086ec80f304a40a5800302de017403c867f03260e443768ee4829b113c22685d10846197a0a5c193000612440638421239e03143ee884702b20a0427d950e80bb08cc02e411f823e29fc23b8a74823f120423d8a728187071456f869515dd014e46b88868007030c25480530cb6052c00181192c5a2f0c94390dd2472047a001c0530eae014c00192870952196c061814b04da053421981ad160223040ab81012472438c31093692169000e25480530cb6030c0a5826d029a06b458088c102ae04042b1844b00fa108c3bd814b035a5f7418587010c161d2c001414d8ac643740e1807d2ae9052e2b1865b09520adc86e844f00fa568c3bd40538952014c15b90dd0296053479b954f075d053602982b901860adc86e84a92c5a281c3588117032a0c3c0a683f506e6266a0a6cdf5209e415482389fb1add052e02982b721ba030c25481ad029a052c2d388db297225945038719022e05ec0c1836480a7030c25481ad0be2064c423811b023a014c0ab45f1afde0c3c2f841578952030c13681ad02ae062486e94b9075d17c62f889a882b302b40ac96a480a7014c46d45f193360ece1b983b287eb0b3c537430f80020c2601789ee859f0dcc4d441578952046c056815684db010401d811882af211cbfb411f80f6438a061c0bf02ae4394061811f01f60fd208fc0bf02ae439406184490be2030c0ab84430892194c2e885630ab614cc06384a929725504022811f2c761ac435482ce82af030c2af815701e603ecb168d3921ba438c98c95e682af030c2af84a902ae111486e90e3056e58720abc4a9089e)))) (q (q (ReplayFast.packedGroup 6 0x1ed63da8eb88f973acc12f8d088f733ae473b81eb18e91ed673b81ed1db51e567a4825b20e90ece27984ef09760eca3c8c4e909da01823c5d0252066096c792473f902620a40f087850e7e07ac1248ef28f0f20c43c3824904b63bfa3c3cfc504823d2a3c2cc7b049232223c1cd7f048e3f1238cc9630e311e061208b928efb174402281c28eb7272419b89c68e9b5e047468d110482553c72f4317862e3eaa396cc1916ce09645e0471999d2339c1208cec8e2742bc3c690db09e23f62376c09f18691b5636a88ce85b7143c2ac8087067e0b6a374c30b1d22021c14446c98aba390c99c46c38476353a334c2491b1118062ae8c288ac3056452a41c9b0020afa00fc031003d06fe567896e817702dc05d8a98803f007c300405b9592016c129824d0476394c9e68d0480b739fc12382411a0e4f3472a401f8ac2016c0a3801f01b20ad4334835f0f0200240df86cd06ca15140af86c32f221acc3548795039239f2361c5610cd20d7c0df86cd06ca007c06c9474837f016c00f80d9033a06fa33bc0d9016106fe2b0866906be0b4c0a382b50012007c06c97e100bd00260df81c100121e0a334c147056a15841dc8669251a43bca344669828e0ee42b082d88c031584269c4d31d55177630096c28b1f43940038eae8ac3016c00f80d9033a15822bcc5f3078915a67f58ab71aad07de3f481e103ed15862b08c1b012608dc2ca93cb09fd15860a3801f052603642b090e5000e0264757816b056a1aa447e971902da15a46818ce5050a34522b4c01f015209644578e508ac328245f882b51d32341c12f8ea2874b31ac1208c6680b75bf48c783a500b50aa635a86af27e1051e0ac89d6803f05644eb82a90ac20ae48c78579003e4594abf81470ad1134e2698b148af30ae4b34857880b7016c52d457985723bdc9f881090126517a2b0c5610551016e02d8afc8ad308cc4f1456185720f1c8b2801f098705ac1d68c1b0bb90aa601882a912a225b40178946855305644b482a912e650842b082a912e605644b4801309865f144d645659d564f2c95c42a985521586018896c855305644b482a912ea56348b3867312e2251c3be896a85530aa44a344ff9d9a3b8c12d8e66870358548ce838089b70e6c99944d7a6ee4a144ea86750db112968d0884700ed07260e48d9a87d71d6c26d437b8d1a15a21b4c20711d90d861ae8a4086770e1c569432d90ba2b4213bc47304ed0ca607183ea863b0ddc2b042db90ee2852167c579002509be2a98712826f0b6c09b426b83620dea103c32d002506a687c8012830b06cc36382f082eb1aa44be4167865a2f6a098c6ed0721038605e866906c1022e3aa877880ff0da44c280bd12ad00ce299826a8063022c03f800106764fdc3fd803113520dcc07081952fc658a401984ed2741038600089a91356269c44189948063022c03f8001006224b2045c03106761fecc008329128621044964085a55224ba03fc0310ab601fc19d93f70ff626c44fb89f513e61d244cd81530aae0df404292f10cee21b436b87b722e6059c133408593620cec3ed407fa3f624ca018c03126c900ce00081a9134d00c60ba87fb065200c436189f4806300c40c28033215a05d49fb833b065203643da807f06e61e4203fc9f313d602ec39640318ab612949618185006200cc856833b0d5201fc211855b0b0a4b0c212854309ca15b4bc480851b2e1422042c42501b25034589407f8d52114422580432fd20f8a019c78b218d00c606c87b5026212943fd817506524fdc0c290ad0f0e056c018865904de036418e807f002200cc96183e2806734742ad844d277a150c09f83671326351411e8565059d00c609886530cb212949fb817506521fec19d8185215a1e1c04281db02b609bc06c855b0d0a15b409094d1183605a405884470e9a135c30580e104523c0c11683491f22434ca60931b0062022c072803281c312949fb817506521fec19d8185215a1e1c04281310ca6156c2b6865901b209bc05884d70c16056ca68874d088e05a460d80a303b61a149de94c1263613fc0708cd90b1e00ce6318cad196a32c4019856881c3076c07086e901c61e1438c8ffb2026081c4a687290d911ba66ee8dd91bae1ba46ea478581c6538c7ff44ffa1a613fc0708de101c63e5c13c8f6a81c30384076823b1b8913fe66c84ff0b1f08ec0728c5a89ff317464c8279191904c625293f702ea0ca419d8185215a02140ad826f01b2156c2b687851466114422581ad21c6257409085d7250e12d428782af026222441e2876106be182c0c186b9292213fa137c0d90ab61294003826f0f0a163c3dc845084df129406c93f70ff605d419490ad04de06143c3808503b6056c00580070ab615b432c865321ca0c7401f8041008610d45e38f03114e182c98d8031011603943ced5e518f90c76078831c84df001c0b493410076439468e408581b20a4c1a680850d9209bc3ce89f28117022c62e478781b21d4c0b487ce847f2f9c11f823b04922ff211fcbef047e30623c2c425013e163a364cdd1194e038c7eb44ff8d9213fa213c1b10b3a169431d8aae830b03640ba8427273205f40c2912d0ab612942c290ad2706150c6678a4106c9109e0ba817d084e0364a6d458f9a72503477b42cf859e163a31fc00106fa0ddc5734427894a4b0c0ba80c901b2156c213800b0c7e) (q (ReplayFast.packedGroup 6 0x4cbc0508107163e068a0a1c143004d02862a0853d0141050e27895c306061df4102821b2896150429f84ef0a5e0d9ca2985f30d521ddc9fc4027896a12ec0c88143004d028605083b2804f064425a800d21c6009c1828894804f069c25a800d21c6009cbee93cb0592165412493f317cd073625f8b6e834f064425a800d21c612e425d81a7171e0c1416941a7896a12ec0a1c0450606050a0c8c53d0a5e12d400690e308a601040d685410a7e12ec27784f306ce064487080930b2a00845f28e1100c101be037821721de0bfc02081c30b2a06462a0853f27e60d9a037c21700de4a34013406f842e150429f82ff004e25941b340278a5e12d400690e3276500360068027042e01ba006c00d00df4374162400d89de13940068027043608644ad841b09420b02035c0930041009e4a582c5088e052a006c00d0ec612d416284b909e24a1c013806f00d606449fc919927d60d441df4191858a01bc035800d0092175c0d684b909761394493843b0126008444281910c4209ac887894d0eca2ff461784c080df0b140068763096a175c25c84ef09e21394b898be504360ad49b490ad1bc60154383806e804f0b14943800d096a175c27784e528960c0c013971302ce2f9415a9369215a0154037c06f0eca30e2037cb6f04be30da013c2c500de01240d684bb00d6009c11880750042024c0a54027858a4a1c3a0806f0606512c0068027221e1f840d3876515ed069e3f78bfc80df0b1427784e5040a082c1049369083610e4493400d801a01bc0c8c2c50322175c25c928721ba009c1828621043601ac135894d034e24a45fe41a784aa1fba037c1cd047e13bc272841b058a01242eb81ad0a7a12e425d84f10a5e43745f2895b00ea0824035806f12ba109c859845105e2196c2f9911d12a2069a11fc4e5001a064416284b50bae12e4278823e839b00340c884b5058a175c25c84f109ca073411fc7430e0d073616284390a7e49120d3c1a3083d064616280490bae14fc27784e5241e0c2c6dd841b2db610e4922400d858a00340c8821f21b9064616280490bae003445684ef09ca437410e895b26d2106c49e841e804f13bc25a84e5058a5c4c86e806b0c22514a006c9552d760c0c16284b5032253a420684b90bae0fdc0d6853f09e243740ed9121041618844378611043618bc0068741004e01aca29835104d6253461783bf074e2c82035cbe7047e111c1e74027896a2e2c6008bcd1692069c027802700d628ac45b8a190f3e1b6c36981cd0b211d064a48bec8323255427884e50e8206444ab8c109293302c12a8949088e303a4adc4ef09ca128caec4959833651840cf4191835a0b1425a804921ba13cc25d84b90a8214fc27784f10a5e13943bd832f26f65c4c2238439079e106c4428be7041201ec1a8806f0be6064456194210336107a4abc4b51352255c415820d215a2cfa4abc4b5066627d410690ad144125561629287062a012425a84bb027d2526605825316b51fbe16290dd051a01240d684bb09ca303c604823f0fde2d9c21d809300424de44424929858a43743248049035a12ec272823f0fde2d6421d8093004222141058bea82cf172c0b349278fde2d745b3825516b11fbe3f78c2b17dd1fbe129825f17f9122e182836685370a6c3f742c5924e127c250848b094614f427784f10a5e13944a484530ba20b1420c8a072a820f3c1048be728a64fe42f9892912a3508433f42c592a2086c16287fd12462f9c1238b7092a317441e78be728a618ec3088f9e9293249c25184411292552c10d895d047d253660c8bef183a1a2c2604949924e110402084a3035a12ec27784e50832253411f8093129200824a6c21902423e6a4a5cc39184609546014949ab5e553249ec49f034524a60d18781083d249e27784e5082a550c20946f589ba1bd44f6492584361d0a20fc4b509de13945a78b9f04be091c1298ba917ce2e6c2e8971317ca53ec5a38b7501b6107c10d953c883f2d1c5d284ef09ca2e9c20c8401083d1e063c0804112ba249c9cc8be70ba22dd45cf823b17360e0c13c8b968f0324a44928781173d24a63ed892792ba0f545d4492598362f9a485c90b0e5d248e0b68a0729691b0e6a086c31acd247e1dd92b8923b3be41dd890292232dc43f8490f97922f2c2a4490b96b209345a9490384261f5c12c8f2d1eba1ca47a948cf957e0f5a462c8c504a61a64347c68f20992316459868d1fce096478a48b39fc20964787485f9112217c09382dd003d22be1268d2890af3ec442b8fe0915b071c19f81c291530e5c1af48a1990e090465045ad8f3a09342d6431986320b8400f45ad8b5a31f228dceaf0a351ee62ce85930f7122661198a1f041a269a444c31b05c6007a1b8c3532235016e02d8370910f25fc4dc474d8e9a3b12441c75707611f6e5d48b9304b62e7a1bac48d2ada43641ba464b8fb6121c242864b14e91f6e3ed8481131a0df44a5487790fe1522436cf411ae2096481d486396aa261c4ac486188060ffc6bb485188024e3c01597969083336c6628249194120c67598e83048e3422416c4bb024a43da0bdc09f0b1e05ea3dcc51306d11ed614387f083bf3ae473b87b50f72077caa18e609027204c23b848115e1204e575847b15d11ff612593f88ff73a2c76182411cb91fa672f8d1104b23b123edc98106fa25223e5c7cb1d71) (ReplayFast.packedGroup 6 0x25c0cd91650ace347a139cf0b1dee027c9f89133077a03cc331827504a209cc79c42d5876e0b7a13ac66305aa09d46f8466384aa093416a82751b650b7e77b93f101260d5c5be90c10cc6195c16f46638fc61f9216fcef716fa1bb42ad819f24de09c477b93f107221a5c348913305ab415c1268f5481573bdc9f8809316fa0b54b869337021209c433183910d2e1a6434880ab0faa0b7a331c1410abe00fcb6e8aed0eba198a369c55f14291ae6200910c8d37068c475467dab1a227c1c8445da22e521a1ded3f108ba28ca138c3bd04e209541268f4a8c5f22cc6a64619961a2c442428b08872742bc3c686350a1503861c980e08c071d5419787788bd700ec92f459b8b3628122f1cdf31bd612fc6c945a99c3e0c4400f45a3953a1e1412d82411945166e3e4801a8b23361469881e31a6d15de7a682591b01107e4158373083d14061248fd11f961ca4280443d887a2c922a9c85f0aee007a292cc231792096c61c4505803e53c470f450184921d942308b3a89ab3d0c81f825b20cd13460d082d889632b2c3eb4499a06e097c6af44638a321cecac586f2861b1d0c186873a884f18eca5a441f90560df4536440d90da103412f825b1a4d10364a98f2e880f024c99b888887d709645b843cf8626007a1d3c00703850db67a98ef503de322a196cf5b1f9e090c6c5432783da080c63c41ab833206ac2ad81990142162a0ccc32703310b6e8568031015e00dc01f874b290e0a2431581550156559c2604297808222b20ccd0ad0ab60a5c0cc832d27e234e416d90e3013e114a196c55b065a0662193c55b03320c9c196c3bb2af90c9e1938297065a129c1a2c95d16290cb614b8af91ded0a5e0cc803128b60eec14b85d1061e0c9e3d0911c861f110477c4297a44e0edc3fb910911c9066639884eb0e46066401894b71fca56320ccc19900321d741cb9421052e2be4389922b0dfe098214bc39729120c3c589419983321cc439084f10ae20c9c3ae83972b1a0cb40da93d7052e529c18d432d8eba1c4c86d85592456005ca60831b05a50c9e2ad82070eba0e5c389830f872e0efcac6875d03321cc439084f909fa13ac8e6829727ae1614356869b057e081410c81bb00c2189a0ccc1992b0d0c2e3a7832d10810ba66ff8def0492371a167c213046209247e542c5901a006a135c2471d2908c6b4b8183a11a1ca48424019a2ce00620bfc2171249006600c91f700620b02029c227114500662ad826b0a2e161416280191dee4fc42b89769085e30d200cd32b0a2e1c7416285852192459c8fb801903060c3a00cc2310a2e1c7416787430616175416290c904d620048b391f7003200c42b8817f1a7219049e0867d0e1e17ac0298183aed2060c0cd417f8a2e161486491f70ae210bcbb4875d02fd0b3e11885d5058a432428b858504d6459c8fb8019006215c446582cf0c1e238420382e91a7210bc0bfc17f0a910ba6417846310e90b3e16794b104610b3e11880190baa1bac8fb916721920b1416797cb05e10b3e46583eb02ff05fc0cd42c5a2ce47dc29f91430736066c864426b8a2e1c74a738231006215c41b6855d0dee2c7c95c87f10b1e08fe485872f04a609645da42318a2e46c43c982e9003208c411f821f0c1e1864470826b0523190431a8ef684d70064174823f0c1e186447080310a2e56e211fd0ad05d200c428b875d26ea457cafb90f284631e4c1748031044a08c42998c57219108c68889142803342b40d881ad0a2e006400a8b1f1ded00668a380130ee600c428b8019112e145c00088c32362000446480130ee6145c0188019010a1c7443c82c30002004c9a78343119a154c28282cf2b32202a042c8dd0002243200cc0130b5206c40d680190b46166c38e83412ec20db475688e3036a0acc99b401b84d608fc042893b0036250411889430e9224b401883f90cca5ad48cb885b0a4a24fa11fc0851276006c4a082311286065c496892f06fa0e4c258829500620fe2042c2311286006c0424231852208fc49991cd046224ea148c92f058a0a34148829512661304018893b0e364802162c2c500362504193837d12590c9e1938933125e0e5c9d44327803625041cf83732f760e7c160801b1282126426a42c5925e08fc9648932803709ac00d94211285006e00d892d000224cc162893f22c65b44106893a858b0b144978327285a24ea193c7150eae006c496800112661dfc2ba855d0b161624a1591b50062140449a86d107f217dc246872b064e24da00dc77f125a000449982c5033a15d400d8931034e24fc01883f92c8a24e428387150aba24bc8e886d1215a4ca449a88492d1d0b164968001005e24cc8f4893a84d724cc11fc001125902164968941005e0212118c02f1259073628b834507764fc437490dd1a6613420d3c5e30682180a0c8c6410d71009e01384b50de9050e10d82bc8143041c160406f82260b02013cbad004e06b429f80a10d5201bc020810707620ee4160406f804e174425c81ad014218d417886a92bae12d400690e30a8214fc29e852f00de1134089858f05820ee49f191d08143009c050800700824394037c143004e174403784b5001a438c2a0853f097213c42728be706ce0644182870d2e621d0a0c8c2c9048e2d840e68b4c8143009c50385d1035a150429f84ef09e213940e1821b040a17cca2983650772))) (q (ReplayFast.packedGroup 6 0x1a5480840cd9fc260847f340ab89d64e52045c25b1e9901be3008517011646c4037408b88825552037c06f2aaa458c018842d0b1e015c04382c1047d021e85a819a80df55548b1803100ae01bc269406d81261482032c1911a7101662e6812a80af021c8cb805705be021c0cc80590aba4b9ca15848d01560a340328a5914ba298419b8a5680cb021c02c8065039a42ec0a081990aea1f42032c08b0ee9016604390bb09ba015c16f819930020b8428380590b4243c4583897300ca0f041958289158e17e42ad806d0266162a032c2df072a503c550405985be297c530864f04de20f4195894e80af01641a5805680b3021c85d828900af016402b8087217601940a0882527ea276a02cc05706ee021c85d8065033215d40e08b3909ba0fe44d383fb1355015e04390bb00ca600405583c900b2071c0e08be5000a001c14483c1003616f40668057231101661e48087217601942b680590e160ef4045855d0fe252d202cc087084e156c2c5843921760162213c08714120f260438065279607341e48b128117021c85d806500261c2c386859f01150f269f9808721760734300870b00ca4f2c2d283c905ba313417143c9810e42eca5442db80620afa0e6c4411b4902ae04390bb29520f1a043c0ab0ab2143c01883c926720b6c21c84cd263a073404390e529690f26055808700ca07341e482da8847005c04f90c102ba152220ec37914a10b6e055808704c2073605598012fc2117205dd4b51df2098415a812a8157065c0328199300213740a080ab250e071c0189409039a0b6c05d89172b96109a16dd1d3039b019405581c1039a15941dc973127960a2494382db0aba301c3b8974685b71c2c28b889a839b01940e3800721ca08dc2ad8422831722c436c40bb833201949e59109031619fa055c1993002019426e814101560eec05d888905b610740e690c52266010c2448917084f22742d08130839b6004032819709ba050405583bb0176222441282db083a156c0908b13221211042238489122e4c0c230950b039a09fc704441d84c20f26213865e85b7474c05dc0ab0772019405d855b215a4e2416d844126061c34363888c85b702ac300855b077201942b6892b0e1e55ccb6d86c52f120d7a045c55d011502ee032855b01761c2c1de940318521dc42ad856d03935e24a5a40bb8062156c05583bb077205040cb8065033260042b685172f4a0b6c0e4860f0792387c05d835f096e43943f8809d289d02ee069840d037e02ec43943c980ca004c3639573065e18020e4c031039202aa16dc01311361d0c237871f0c0502ae77c9657015660045198ef7000e156c6148251925608da055c14109ba065cc0083c914664fc41288775000a00dc021855b255a542c05593031312073416d8e1d0f9d02aec0093f10062156c51980431dee1fac26e856d085e1074321854906b60d5c1df80ab192510769f893f31ded0f2603280310ab63aac31d91d10cbd04ae31d865e80cb019404384dd033215d401883f9025617542e887750b964a1c2ca8593255a19e486b84bd039b203c4f2412b80ca17542e885cb250e021c2cb85950026145c469873d0e6a13740049671067a07341da922b0b1101962b687d50b9a17142ad8065083a0f2428b83d72f1a4c0cb5d8b1f025610b4990891e87931f542e696050026164c2cb88d90cba10740a087e1275613740cb81990aea0fe42ca98010cf612244f283c90dae1fb484747e1883a1f542e7855b07760c3c755809f0c0910763ea85cd2c0a465c20e94a9104901963ea85cd00ca395c20ec1990026164c2cb87d511b2156c2e685c52c0a19742c58441232e42b4c0082e11206459420e82bf1a590b8658185a114b901963ea85cd0026164c2cb88d90b8a581432e81990aea0fe4c00819702820b840328441091a247446783c993ca2c144b88af507922a7a032c7d50b9a58142e7814105c2165403283b906be156c2cc823680cb1f542ad85cd0026164c2cb88d90b8a173cb02865d0b0a1394981814109ba42b40cc857507f260042b68eab00ca1bb47d147d58b2a09849f98b128f93421482a825b1ea50db612c836c80cb10740328ac50556251a2b4c439258509d613a856885f740e417d8e3c8f0721ac3c1825f049234fa3d0c21b2f0910ae7a28cd88847108c215475988d623443ac479f8caa11bc37b81568f275a8c1df4785843a55023bfc915120d1de61298c528ee7095412f8c488ec73e5c1248fe08e9f08ec651464d8e96193412a82490d263e5a3a5c74b0d2e22d23a5d0490d2a3f823a0cf97048e3532361c6c31a8640c239dcbd3261a1bf488b4731872a0d7a0c7d399031d1cbe5a78b9b04a62e7a390ca1b2a911c6e18190a28bc74af487144df917a01e2164cbe7059208ec26f44bf8e3612fc11d85e2897f377c6ea84bf1b211c6e6e18dcd097e363a38ac253173903f64de89a7143e03f4515471394a200bc56b47078abe1442374c47d14951b6e4ef820d13311ae640982de8b33024c9874251ab7a166412d82511fd116d601d8eae864f16d435c41f99a4207e41934663804e214a31fc6bb07210c26184899a8acf041c47543bd896a55da18ed31d046d0b7e00f89e084eb09d416ac25704a6416a13acd8904aa35ba139c63f063a1582055c0ab1dee4fc4049913305aa3c2ca19922b02b609cc0848a330242) (q (ReplayFast.packedGroup 6 0x110421a8447056202bc08181072236069c85a935910fe0fcc2b0912b22be154c1c88415050115860d394bf082e0d3c140800112020ce43b644d1877a0b047554497820e5e42050c3bd1dee06d40509790877b196c589434988425ada158c0af298613bc05c406f877a0ac41a4806f162652d4755865b021603d40838435034e0e449ac862906d60ddc534848108f6298c24b8a64877b3aac1a48b130cb60b02173d2b908823bda158c56323a20d242b18757248a34ec15883bd296a3aac22084350b1642d408382e685630d2400f856109a252d47558629020e0ac21a4cb1323d61dc475583492e8d11be2b28be680df01bc4198eab06930ee416c406f9d565074160806f0c5e5e44a0e801300be040c08580f5086a111c3fd862906924ddc23782bd0eb243fc1a7836b0d710d262ff83491d06090472c46298c520152317d41d058206ae08394b480df507403781ab0bfe0d2418b46298206043402f45618ac205640178ae486eb4af40188374826b04d4484445da96a0d741ac875d0a7214fc299863b057e0164b288269046639940888113078211741a0966d13a11176b3689c2865752d4872809d013e158c3ab890f04b22dcc4884327909a2b5a18fc613063e438422e431f849600ac69983bb03720c7c52795b314a10c7e0c6825f1b0a31540f78d36831b337c84281ef1f1900ae24c802b031a097c1958cde805700ac12f8f8d064e52c4182831f2041184e0ed821b040a085c30984990056097c7c68327063e43a4810402b9af636246c28c551a6e16ec200802b2f29184e2e886130256158c300461391fe3f047b186030c1f013c42846079af6091c7e046039f96091c6c24601804e174409587b502f517662de85d907fe329411d8cb68bb716f42ec83fd201208ec7e545d99ff208ec7e045bda00208ec7e345b784ea44cc58a407f81a601fc6fa45b1813e4e4a2d0c3f70f7d16662db85db0d1a07ec2018a128b270ffcb7c96ee841300ec9df82090b26070a0b8c03127f104ee2b881710b3205bc0cd813b0aba1c9494b891913fa563c27286ed0d4e0b04220977c827705c42ad859902e20064000875d0ae21684272850f04ce27d40b7801b0152066c1be85d91a161ef4a5390910162219c01880431c1e1304368813a8b4316640b7819b0b1205c22ccc9772dfa066a0b8c1a319c22584000801b0b3227bc0b88487283a13020b8c00113de15440a9801b015205c22ccc00103462a0c4fa424d849a52b220fc35f0062107c25480030d7e136698c84d8883f166c2cc81a12efe107c766459986be53eca7744c78992131c2cc459ba896166c77c424d8c5e09341298d2a8b37512cb2b459796fe30741428bce8acb2f241208c22877b01bc1de455381ea040c3c845218c7218ec31b81d517ba2d2c87541e19d161fec11d821b1d3d069e7a6904f04823f1a0aacb1322660982031c1a703c206642ba8031215a0fe403181550c565ffa031c063034e078402b8735068220a4090952913b9069e0f0819900ae00c41c8852102aa069c28b89d3163e5a7a290d0ad00621c9c31590552ae20aac15f8fea83c3066402b857503c2156c01890ad07f2166c090899706fa274c0d38c2923d2055458f84e90a425704863452180360aac3ad41e1833215d4031803107f20a940f0954f163e145c0aa88f50bf21b2c31241e18ab630a40cc90ad0aea00c41fc80630aa60484bf0852103c20df4327862b0b6242122a9c1990aea00c41fc82a5215a145c0aa862b0bf20afc8044521a15a00c4290851710ba18ac842825b04923d4c4ae8fca8a435f8409081990aea00c41fc82a5215a018c0f0885d02aa18ac3e486cb2b46257416741e1a23a10ec856803100ae15b439a83410e76594c18d83110df607843a181f909fa13c4ae841e18c52179c39f81e106ba2f241ad865682ab42b40aa442f86322c4a203c1a107590c661308093266e0c641a88031080e027c860835b085e10fc247960129de06843c08b950a9110be1309133080e10bc15d86bc885f098489986bd04c2024c99b91331112089435b4407880e09821e7c72d04b6097c5a942dd85ba0f3a203c40714662c4c0498407007e0c645be87eb06ba0d6c32b945e880f2c4c217840686f30ddc1bc8a8a885f0eec27f42afa2661aea035c06b0e790aa608384fe85230de41bb89a880d70aa430f954b111200fc42f82070c0e184c1e59151085e144c89b86a109f2235c1e282af05221aac708810303a65b1c030806a85230a44477442f8c3e0aa4aa5885f2ca62222154c2a9040e148430386130c3e15942cb83c5085e06d41a885528b2f1484309861f1a72165c9f842a98a42184c30f86b5055234e42cbc1c323b201141a883148acb165c2b24553a4ea4e342a945978c26187c3558d39114a4fc22b2c5210c3e1af41dc844f21ba2822290c61f0a420efc35a87a304c1156669b825f1f1914861308275085f187c21744bd871e0d7c0ad839c896f10b422ecfcd04be351a217d0dd2c5a0aea216c2470cd1063e43e818e884f5c6493441f983f234842138c8f18fd109e0fd8cfe87f710047e5432799be41c48428f8d03060c9a1e4c8c125d90cde08988ea8657080c84242e19d2a399c11c8ea885130e44099c133210e4214345900884a3001c128426f8ac605ea0e0c19f00f2068a0c8c6410f5904ceb82900f0d0e) (ReplayFast.packedGroup 6 0x2d605a805b2a921754aa587352a9e048c4db813c82bf08c4b4b818f082904f60ef977f13a1048e02d90ef076a0bfc1af40b580b601feaa78ac880b705a40af807f078e0cfc14b859527e6016a03fc07f027a057c0b4804100fe0e5c2b68057108a06f41e3819712ba4e64a0680950122048c2ad90ad0062530426e83e303722c7c05a84e5091204cc16284be837305a40af8344831f1ca4167415f82be015c0de807f077205a40e6856d040a0ad410d8397035a156c1ba85890cc619fc27484eb0af1057e03f83b902d225740af844911d5057e03f816912ba50340af818f06ce43a404a83b9042e198c72182870da61b6c2ee82f4831f01fc0b4940d02be063c4ae83b9056a1d8487e88ea831f009c02085632dea30a43ab8287223505a603f818f02d208640b6804b03330ee468c825f048e3b8c2168e94831f01fc0b483b92176086c10c85e3046a3b320b4c07f02d215b42ad92b9013e052c61a416f82e24ae20b4c009067e0f1c03f813d872a067209bd2b9013e12d42af854903722dcc1298c24826715243b88b34824752149de407f80fe0ad484983bf067e04f41ea407f80fe048c00481bd067e0efc14680c5040a012c0f5835f27f20b1c1bc4123824601040d683b10eba0e42091c1370266048a09bc041035a0ec4441876121f904ce5eb97eb077d048e4ae8123162a04cc09b4157833a0f02099d3d7148a5f840209399035a0ec43b0854306be1b34441807f02de213c270816921d210ec19f830302ae05b438383f312f1048e0d6804112ba0ec43ae854327ae0d7c0cc818f0246138433f8797037a04cc97f8383078a13ec27e85f2833301040d683b10eba19fc0998137842e0f040ce807f835a15b402b8199067e06f40dd83c1077e065c013821b00fe1e5c4ae940d06be4f5c441815f215a0c0c8748b35290e1374871933d0cfe0ba448b407f80ae0cfc1df821904360f040cb81bb00fe034c8ba831e80ff015c19f83bf0432086c1e08197033204dc2ad90ad016a1224300835f060643a43d0912321c608d403f413780ae0cfc1df80270782065c0dd81bd033215d41fc856d035a0c842c18581076e027c211813708ca44c486d86410bd2003cbc4814f2fa504de614813708e20fbc1f883c510ed04de09b864f20b6422c1be813086430edc04f89fe863f156ca5b848d0842143c9c140b5835a04b433f9101016a0cba174c391058a0ba43438e04826f218c80f8e068097012c3ab9421026e196c32a856307224ae414a81b998063014bc4413784ea012e202824b043205b4004821b2aa60ad40dd833f03b607ac3ab81ad0ac64744300944b06be1b7447f83b9009608d40dc938707ee3ac470a8137106107ae004830523d607aa163c371064215620f5c1eb063e0b1a1bcc49920590c7e4d4802f14410b1e00482ff058e0edc1a883c104ea067415981130f450b1e0f5800905fe0c0c18f8287140e10b40b6837907824f5c163437982da0ee40dc89a8863f0bfc18f41eb83d60de20f6c75d072507ae0f5800905fe0c1418f90e1085a07b410c849483db002417f8305063e10b487081eb029a1254aa18461205a084c82a8f8703da274224ac16d08c30dc424c876b04be0c847c6442d8ba24fe431d82b51f3d0de600482ff03d60f0418f828727ae0edc49182c7858e15141bc8a07089a044c35982bf043608d21bcc2ff078243749fe9474858f17449eb802706ca2cd42a182b50d6649f20f5c00905fe0c1418f8027050e0c0c1dc835106a60d541db90f70e0e143426e414d80120c1417f83030e7a172caa182c702da0de486e81c3000a54a418f806b09ba23cc3dd814d03720f044cb835103d611841238d36829b0afc86e8009059606b41dc81130b4e1ff49eb814c80d71cf4358806a86f3002418282ff0f420c7e1df83512571002618f837900110c7e18f83d527a605b4b989287046a47fc5f8803286f30f549e9816d2e624a1c11a431f87aa4f4c0b69731250e0c7c1258235840a0ad40ed8613046a091c47f86070c06183c69b431f89ba0f549e9816d250e0de4106831f2b5a428c00487a1056a085c30988f3048e125436f8d8c863f13741ea93d302da0de42a68503041a0c7cae1928d056a085c2c790fd06be1cc4454892b07720bd4432431f87aa4f4c0b69731250e12dc1db842d21c20c7c15a802a896f0f541da821717e20d7a1bcc37915fa0df452d43d584ea3abc00390e509a5077e1ea81de893b12743a78cb2893b092412a8c9888df1dcc6594137826e1ecc371441584923f421f9c2310a025a5a1dec73d00ff084c03f42f384aa0bca1dbc4b72fc90dc6833825f1ae50c067e382471b01069e43795c4814b376c1248dbe812f158c3aa80970dde1dda04bc755065e4912037c7291fa1002e16c94b5001601bc2b191d1012e0edc05240978016158c0378b1323a21d5c5bb82b1012e22041b88300812f2c4c005849d0eae110432d83b9020e0d94090819d215a2c7c27480972112069a04bc097218d0ac6188835f0772166a09ac3bb05b1002e03795b1001502868248fc304823d2200ec19f00bd002e75584d101420ef415888d5026a002ca5a8441088e040c083841726b221540d38339090223a401788c880170ac41de801d001601bcae68225040e06a4381813e856313440508655077a01bc5bb85630eae1ddc38094b508de))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac37640638046018a02dc59505ed008e015805b0046015c0188095010218ec02c812b046e0c6cb0294c0812b008c015805b0ab615b4035c1410015008e02d802b00d60f04011800b0ac60cac6118c250dd9008e03583c7012a1ac435482b50d660f04002805b005652d4872835106b20d5c47e814d0b520b745bb84c72b2e12e487b8022812b01ac1e083c7000a016c01582bf296a02ec31d835100b21714b19831302ad01ae02d802b012a048c0af806b0c76059caeb805923760c6c18982bf005608dc007800703b208bc95584cb0ed1059e02d8095024601aca7d863b00561acc15a86a90d624fbc11b971902da18942bb816706fa25143748a4c82cf0c9c4b3415f80b600aca5a8005012a057ca3c802b0c76059c18e888882cf016c04a812329f6057c1dc84091d9606720afc05b012a048c1dc800500560d7c31d814d23764c24b19815792060b7c52e8afb160622fc4b8414d8c7616a416e86b3046e131c9c0412380563be204ac7570246158c8e8802b001602545bb805b02831fc41958c22827b09647a940958056002c36382d3002e4392035c08100b704f40158c1b00b602541af405b827a01ac02d843508925f84270819c827b00ac60d82d880d700ac60d82d900b6306c0158b77000a002c2238435089201ac0d4831b0622577c2e686f1096a1334a3a84e909d6390c59a809b06aa0efc3fa82b50d6217cc09081d080d7016c60d844708924cdc047806a812b0ee4755406b833a53041ca873125fe5c24a50405b8056306c00584410892015c98192c32bbe5f84b294035806a299c17995b6806b3fac179900e80473b6476f8e7d1da63b9473381e3006a0dea002c0230056016c00282b500d60f5c09595d70fee0f1404a94b5088e112439e8aa9007e5f84090873b12562ddc84881d924d208ba04ac06b0046001402d82b507ae04ac01594b500b60014113816d00460ad4035803f07ae04ac8b3802b0892110431183910c961484a3a81e0810300aca5a40238056008c77b93f10126001409092690451008e0158023010202542b9815b013e098429293f3087e43ea04ac081013e008c01582612ac6149421f8c3502ad008e0028095056a01ac8b3802b00462c4c1308093072249a44e6864a812b00ac0b68b13131e0982011d04f000a076c393802b12361e1c049878b073e431499b8023008657ac0458e49034a3d2a040c02b162501ae002802b0eae491432a800b0ac606c48e8818b09ca139c3f8400580b6001415f403f87ae197a002c02b000a0efc01f8af306a20d4c1aa88811dee446c95c403f8b520b742cd93f1007e28ca02dc3bf072a06741e34005805601ac02d83d70ca61ac432d80050026007c46b87430a2655cc0a08e1e80cb06c4a5a400580d61bac02d86b10d52194c1eb802b00ca1c44178953f11fa0744002800f016252d2032c05b00d600ac0d981b105620b62031c02b04c1016e8c7802b04c200ac02d839500c62a8c8b3842709aa22e4389837d2e85018e015816d084e098202dc02b04c2016c01587c701262c4a02dc06b22ce00ac0b6805b02425f840e880630dfa22e426e8065041a0df456b406594a2294c51891911499018e282801f0a4e0ddc20e405b82da459c0da88fd03ee2a5c56683b9081900ae02d824b21ba00ac031808100ca0ee439a8095029a10b4667922b08a502d639e87430e3e1bca04ac05b05b6019602d80650b96070c040800721ca552c13a40658102018c02d8095016a259403240b58ffa057c1a083bf0e7a0e5c2ea81c3000e02d4320828880cb057c1a080650e7a02d42ea83a6812b020402d954c81030204018806300b61cd4015824b029a1cc40ce408180b6018c12587350056020409e809481030204031805b0496575c39a815f068200ac856919b0e7a1c241dc816e812b05341af408180c6016c39a83b680c7016c86e824b010205a40b3954f2a92552c4ae940d084e175404a855b0896127c031830a82cf05a402d90dd277a1374040824b02e2059c86e8d390efa50fc11e417182d2016c86e93bd0102092c0b882bf09ba43740c6833d008a53040e185950169063612585d52b52070c00380b482d30204015816903d6063402d87fd057e09d20c6c13d06bd05a602d954f12ba2c540b3c05b01020afa0afc05721de0022040c0310056016c86e80810ba24a34aa7877d297255040f5816d02be49d437283bb09ba324c129830682bf016c040954f0056092c4b28709027b0ee495c40818056016c12580810baa552409e8d3907721c2209ec05b010217540e180070062092c37f802b2182048ea1b819c8103020458a895d04e90206018802b00b6437412581ad07760ee409e90ef0082552c4ae940d02420ec4390835f024601f4181870713a21284040816d2d2e14040c6413d80560ee41dd805b21ba00240f59275062a059c1af859521c208dc007926b02bd02d611b8d38805700ac05a805b21ba092cbbe94690efa04f40f58033057e1acc226974b0a8a0d9a09ed469277a00c48cb84dd287e1432015c05b12ca016c05a90dd089e04f41e083c721c22fc415f976706a200c424784a10d6a05a493a83bd0b2a08dc040802a82d302d402d90dd0baa55040afc02b02d904f686e8d331d2204f40f582ff00ad04f604f84530abe1d1c1da922a816b016caa4859527e602d2091c15f0425) (ReplayFast.packedGroup 6 0x399c1758146808b0014766804505da051a022c0051d9a004c70a9351263a011401081271d620b5c0a3418b882e05420c2d2b904ea4fe477c417b9dbe3b641fe8ed2816b0d0c05a417388ea4dba0b6c78902d905c695e815082df127c0a8416d800a27ca0b4c421272605420acc36b02b1059e002833882cb00144cd4163800a2cca0b0c0310981057e002829b028105460a8800513d1029e00280a682bb0a741c04157800a0b020a8c0011339053600281a28283265c0028001138904fe3ab86dc826f1abc08f41359fc232a41ff8fde825f00140cf816a824b0014532847f14d5048e0c2838e81cf3fac0738d6e823f411c66683ff209d03f617d82ef112503de0028b8c81c30014a4f40c5800a27ba051c00513e901b6965866f0cd61bca031c005057901860838b9480b30164a6c812a80bb0014139404b800a0d3c140800114ee2a0423a8a1c807300e477c403f800a067cbbe4039800a00e45b685d5257209d4095863b0ac61dc40a597888073134c01c855f02f500e6269826f04a25122015c161169d00268cf839b03225d02002c063007e00ac0f580050a86151404f8366800b0184031803f0056012c03685d1000a4fe413292b903320312002c06d0c9201841cb8063007e00ac025800503d600240d682b90952194c051833f25720d5c1ac90e529f604dc08c84dd298201ec8ef831502e61b442a580f700720d2407e805d068e2a2c5468a7f0e92038207ec06300c20e541cb837f007e00ac025820d0af626a440c876701aa290ca918a8481ef01841cb8063007e00ac025800504660e5407e8008814701b4031803f005607ac86e896500661132036c02b04ea01841cb8063007e00ac025800504660a3415982b921ba0e44036844f08a611cc248855f09ba0834098897b13510186031803f005607ac667835f2456012c004800501464fe425480610899028e031803f005607ac9158005199e00242298061a7fa4372015c03f00820014030954d2266306c04982b3046e165414b93cb078e042401591670146030c31f40a3807e018404982370b2a4f2c60d80412a9a44cc14b800505660f1c08480f30056543403191670e4e027c23681ad09be028c30f8623072201b407b8131023e26a4327907a81ef083437e96b3025e154407b812302a215f2091c5511032206c3ff87b702c605941be8529156646a455640f782a25422036c0f7000900ae2028005007e06b426f80632b1a00ac07e4061800a01842b38b1500c3018401f81ad00c60014aa796a3089210d49e6844708820acc1e394bb00da05b4091926d024a1bac09a812d07222bfc249820b04760fd209ac0050566194c47780391a5e19c48694125807e4f34224926d2a9e5a8c22385d100824c3418a9357079604fc79581251669048e0318005007e018403693cd00f2048c78481348247018c002803f00c24f3403c81232aa604d611980fc8247018c002803f2a9e0accb5183c7086a112422394bb00c201b40b680f3279a01e422085d1008206b4091918f0eae195404b86ef07221b742de81cf0692069c33f811f0926083411d88871bc1048e0028063113101b6002803f2a9e0acc22393cd086a11241d583050a221e4c26e835306aa0b245b4854880c300fc0d6839700c217440f640618eba0e5c1b28545007e4f5c454800500c20ae42d782ff2afd01861cb803f008206b4313875d06ca150400293d7017200444548397000a4d34857956f019e4ff4aa4403f800a008c159803f072e1d74a10934d215e17bca4484fd09f21c8c0368af9020603d41b2806102ba236a036c005057201b40da836527ae18d48fa854509225942036c0050572436cb1790c2807f00fc03681218016158c60d806a817f2d3412c8b8880db001401182b907220984083810b2f2244cc44f403f800a008c01f839503264ccc07a80bf00be4394504403f800a008c0368121007e13fc04ac10704c100fe0028023013e0ae41598409012a18ec60d90e5007e117400b809d150d048600281ab05b10256002823300460ae4aeb82b305ca27444f181d306960a44434406d800a008c15c82b300da0254083810d04c208cca5a863b025600fc8dd828303f2274204ac00500460ae404a9791141244cc085867c812b0f04002802305720b641a88059062501b65bb800500460ae4159828d06820ed41dd883909fe399c5d68ecf05b22a5caeb825904d2306c172859080c76004002402b800a10141194023acd200d2002c00500c60eec0158ef9000a018c1dd802b006a306c011406380c602540368023000a00ac0b58a09057e43942048059067e459400b82d31cad018e04a802b00c60ad40b540638046018c87294fb012a00ac0b586b30d521ac42f887e92e3202ee68c8e671b4e3b942cc8c7680c7018c04ac0230056306c27f406d8046015c015806d0103158c035c06b06563092036c02300ae018e0158a0880af1d5c60d9244804700ac00281351d55001601580231626001402b80230056067427f400580c6015c0028023005615cc1ca815b0a4a098404997e1266e430404f93f30a9216542af92b500d9018e011840480af008c0158b1300ae15b4011802b0ab6018c0499133013e08dc86084890b3a020404a83c1032e4cdc0909601062207641ad85490b2e0b145c1825b16f102562b683b90dda13942c44081877e)) (q (ReplayFast.packedGroup 6 0x17c42fb809f009605b423587dd0e3a13a426b8058846b43642f1423388020542118d2b908d208fc3f8422f817a37e2116c3e902a108a68c784c0843f14540a84213a5b605420c7c18f000228e2036c61d25961c7428c949900da1bec231859d11c1001600284bc841b0014aae401d800a0072105c005080d070600281c083f3001421e4143800a050a043c005010d07de00283ae83e3001452341ed800a0c220f5c0050c3107860028958828f00140a34085800a02120efc00513210766002838883a7001429141d1800a21520e7c005067507360028810839300144af41b9800a1fca0dbc0050b7d06d6002845683670014ae741a7800a2db20d2c0050575068e00282c2833f00140cf419b800a066a0d0c005112d06760028a64833300145714191800a27aa0c7c0051549060e0028b0e82ff00144fb4163800a29a20a7c00514dd04f60028a708277001453540f7800a2b92069c00513ad02ee0028a34816b00144d840ab800a0d32044c005073901d6980846a80cb1e742d68c810472326a029c57f045a050200bc63b046e53ec00380170f810096b489080801f00943298447003e003c2a3853b0a8214d4bc492b8804b007c13a843b003e16dc35e401f801e00940218091003e014c86e401f804a010c00f82a900e9009600f800f006222ac254800502b6068447c852a803f007c00785470a76150429a8031088e194cbc4802521ba0adc00281c101ee01861358d18804b14ec2a085470a6a072200fc005003e00940d681b1011206d40308064811300940d881ad088e52d2012c01f001e151c01285cf0ca6142caf84025803e003c2a3853b0a8214d401288ab0d5a1e3c37681b50bae239a032c4970575018600780910086014c00f4025801e0244021801f004a014e15b80b0804b001400f82bb020e4374bc88043003e003c2a3853b0a8214d486286ed156a040c15b887f0f1a23f41ef4015b012111c00a401f800a007c329866b001e151c2a2864726ea14ec2a085350062056c61a8025033e14c421d895d0d765fac1d085be804b00140cf83ac803f003ca4692b9088e2c52007c025001e007c0029287031a2db487b401f804a003c03080d2801f0094221865b0ca6173c21c800f00c200c404480ab2cd2007c0328005056e235c1e280530346017c05a805d01ed02d61a180b506c20c42029c047032e014c0c8401f811201840328005004a018421c85cf011259a400782b70a7214fc221865b006252d4a7d86ed06ba0f1400f813b2eee058c05d413b85ba53fc98d40bb804a10e40448061015659a4a5a94fb0d52003c15b80310175007e00f939b1cc902ee00280f7034215dc05d87e881571ac40c74089804a173c21c800f00c200c405582b7000604ecb64860b01124ae209dc005056e136495c40ab804a173c21c800f00c202ac871862102761afc95c9319003648741498de101be400209dc1ad0c4208145f286a902760f12037c7d70426091c258806f0c0504eea9f911881574a1c01284430862173c21c800f00c200c41ec81510276086c5f28005015504ee002803102a204ec0d685390a7e04f418286f111b217b495c94fb0dda058c0d08324827b06b409e860b078904f600280310cb6054409d935f0a7214fc95c835d062a30d420f413b800a1e1410f80ab83463b7c63b84031db10096002813d250e00940188061001e12a421b818d16da09d43568205034651a45488334804b01840078025056e09d2012c13d001e0094943861f17be4d5c1a186c102fe1bf460980ab21c50096030813d0bae003c3428275040a086c5f2813b1ade3e1c666905520b6413c01280e9075104ee002800f027a01845e1918d04ea086c35b85d717ca085c0b6928716da06341e88499029e0edc86d93190c8249ec2af90e3263602ac859813b0d05053e3eb825f030504ee002918d16da06b4018813b111e00140b686ff24de0d9c1b181a1013e30d43e5855f13521d1419992fd04cd04f60308260801f001403090dd001e12a421c82bb27e1034e0698b731796096461240d388620512007c005001e463486e806101a6027c0a0813d16da0516130844321ee243c1f58c22827b007c02e81b681a70184a5a400fa1ba0184a5a800500c22f0c06982bb0d521ac432d85cf0a7e14e429990eb21ba06c487286ed0846003c00383c50ebe0d740a2813d11fa54fa09ec0051786173c1e286b10cb6437409e931b069a0b7209ec3d902a214e429f90dd028205b4adf85910bfa04f482a414591ae065c7b88199028a5d64b86801e828b065c7b89387223205140f8814e83330c34264870e832f1464b5641919ee244643df418facd22f0a069d0dd00450186222844700c2034c1b7818f21ba064408390c12f21064e2d1878708061b520c7c0d3088e10ec15b818f0bae17241578ef68323430477b418f888e034c030843b056e1b0430580891629034e223803101a62574002869a81a7111c0218075a18a2c4a030c005088e10cc21d8043088a390c03084ef097612d40c687eb048a034c0d88093085e0aec010938900ea51aa069c06101a6063625a800d21c5034e22387eb020e1f6a030c005088e10cc22292370a922db49438b7d00c200145b69287003e15cc069818d06d61eac5c2825b16f506360028b6d250e010c5dd90c517c5049e15b8318808b001475e8ecd008a) (q (ReplayFast.packedGroup 6 0xb40328047030e0aa2023c065005a041c07a810b008e0844139804d00ca00b40858107008e306c10880f50086015402c8deb050a3dfa02cd05b020e03d40858ec30f36368202ac06500aa00b2026c02d00ca406c0c3804d02ae01560838ec8809b406c0c38065009a055a014c0290b860ffc318404d805a019407a810704d1011e02c8054805b03fc034802d1b5a011c77e804d04f23bba026c043009a092c1318064809b00b407f8047009a33340348dad01b6006c0ba8064808f0134666806901fe00b46d680db0036071c03280a9008e18ec07f802d17722eec02181c70496019c8dd402d838e01940318283038e010c032802d0152092a016c02d008e019414190e5013e18ec03481c7008646ec108813b0eae46fcb2381290226165c5d0927a805b071c0328239009a333403480ff0e32036c00d824300863ebc2e1802d00ca164ca0a817582265e2a034c04700ca53ec02681c701fe055c07d978a809b01940268ced038e055c07d8d0a809b071c032804d00b703640ab404f80164422026c06500360a0466680431ac6011c0e38065049635941ff81510166018c13186231a6a05d41428d6a808f071c666804301fe00b4032905b04de016c125891b0df20ffc3fc87a504ba013c02381bf009a08e4034404fa24e018c0ab8d3503b60364027806884bb416c37c87f90f4a0ffc12e80e9052e06fc89380631dde076c1e942978b7608e42c9405b81fe071c032805b02ad0a0e0e3829a8503044c685426f9ac6097479841c781fe09840c3c043038e019207fc04300ca061c07f81c78d661ac412540ff9ade019466681c70286010c032824b05020a6c07f826e850305440f7c4a302ad071e666804301b6006c0e3824b03de095e251815083df019400d804303de092a0e3c14300c9061e0c381c700a908e60ed8062838f061c02181c70496019411c8151095a055a11cc187038e01940ab8043049601940f7c1130505061e02181c704960194356905b030e33340f78281208e415482e8835142d071e1db818700ca172c10d81a5114a3e1c82e8285147e37d20c3c065040a43840d28187038e044c1e141c780ca010c3e6824a830f0194102804300c61f34359824a82731ac40a140a982260a5a033c13b0fe1011e07180e919d9010e15a8065003e011c03284c100ce010c085810700aa08d405485c908661a02054d05b202a44cc3c386930da9019e023826100aa42b425590e280b7044c50440478152016c15a8239008e111c2e7806508720f641f0800b0caa05440e181c7042e086c38184c100ce131409c836902da17dc82481872672095a0c3c1ad022e08d4463804a80cf054426792f702da095c2fb8ec480b70ad411c80470152111c2e780652bae10c43fb91090cbe10e41ec83e10c6e054403387bf057a016c15881870572505441682bb0ad2012a15dc8c708d90ac603282bd0576081410b805505624134201905285631304b1b80fb2b960ac40b68019026304c400081b4856317dc1588904857b0af40324067808e02a41f084390b9e442411c844700ca019c15ec7991992070c10d887b0981019e02380a907b205441f084430872173c32f91090862575c15a8239088e019402d82bd030e019a15ec0650576071c102975900aa58dc260816d01f617dc8298f83050a37ba02dc15121ba016c15dd41508060f3211cc0470b9e02a41ec8431087204ac09d94fb096a1fc42b685710fe21f740258c16808f02a422385cf0472438c1f18007008e10e4221843121ca019e0a88065282a002c3cc84032bae594488483cd2e7e119c1968e0d062e0aec0338f61048634d2033c27b1a7a3884074801b00ce17047db87372362015215dcefd04f63bba11cc43904710ae65af8bd904862eea11cc0a9088608e215ac0a905350ace01087912f690ac61428f828537055c032429389de12e4437841a84734b6c02a40a9803e019605482fd088e019209bc41902a1019609b806500a9039e0c1800114fd019609b82b305fa02a407382b10496171411c812b08920194b8881508473039c17e80a9026b306c00540e785fa02a422080a905fa553c09b84c1049608e430885e102a2039c09a4239849604dc17e82390a2a145caf04239a3620aca032c13500ca3c0c14983ff04723cc209bc2b305fa02a409b8151095e0a6c01142b385fa02a400d82b10f9e023ca06966885630bf422080a8855f14dc0d3851a853b07b405a429b84964f14aa54297a6b20152149cfaf07fe3ec2054c0a904e90a4698c85b084af0704b7e819e8277157402a40a9a57202a43198257027602a212bc25701520a4408c93190d7d095e05494fb02321abc09dc4a700a9039e827869120b902a600d80e7074632a46258257054e0aac054905b02760a4621c86af050d0a262508150850f1284403815084a309447f3869520a50a0e6388ec508023b0212bcca904ae312a0f7d055199a07bc7c34281803e201a139cc9119920a1462f426f9bde10046f5426b9f0e1aac42c905c81bb046c06e801a822b04542dc801a80ff01fc17042699b4209fc74242679d863b041fe8ec484cb3f847f183fd1fbd04de09b880684a31a2c3438fe28497105c4048150848b12bc0a8423f908e23ea11ec19d08ee11ec0a892bd02c50166972858d0c5500762608151020603e4088810d0446089c3f4801d1412) (ReplayFast.packedGroup 6 0x550203cc0110ac6052c035c7f1257101a600881a70b6a00b438a8b5080c300440b54057882e02040a8404580d200b200fc02d0142105c0a88c9f048210aa00ed08519be10048384011a31e055c00f801d002201140a98782808b007c00e833680571e0c5eb8786803f00740058143003e055c00e800b140e00442518417088e02e200fc151008a00740058a07005a066400884c10056007c3cf816d0bee180c220907880975bf403c401f8056130400f8151003a002c0a0954f0bf65f1a015c01d00c1007e00e800b140e195432e81990ac6055c2608113020e007c10d90dd20325d2c0158776803f0544008804b010217dc02490dd01ee05b410b801e808b00740058a0700225cc49e6928700d605440408057003a002c9468217008901ae00e800b2e623abc0f785ea80af044c0ab4055833e3a2c1238d0e80571bdca58401d80ae158c20286010ac61d5c202801d005a027c872809d000e18eca7d81570982018c035810b00220154089813f2f125d3427992ed01a65304015845b02da5b5c0c7866716d609645e2402ba98202fc22d816d0056059c05d40d3805a2bb40ac80bf0366034a09fc571034e13d40ac81b480ab439404e8757013e158c0ea805504b22d943f8401d813e439404e8e430c7653ec031815703620444086821900f6161c00e85730aaa1292035c0110ac644cc32095170eae5e240ab802700d6246c1e788ba80d7545c2b187570c825e24013913300d5042e0ab849102ae04fc085875700c600442b1819701f603e4a7d8291005a246c3d4821b029e097c76a4197813e15bc3ee846b08da19d427797888217027c07a810b2ff904fe03181570ac604fc07a810b03321084057800b0692146c0de8096827f055c24880630022505410c80b9860200b2040c02d0096053c1238c9e809741246be82471f85007e0cb88ec8023012c008803102ad004600881510096006c23c84850906158c50e865b003e42a4073406f805a01bc04083ff1e8e09047df4081914200b2037c81d0059012e025840480c3050c005404b8eae00442398563220601842a0853b0a8a012c9ac92c3020e4e0cb23804900dd012e0cc80030022158c04080af0172012a040c01108e6591c04080f7a1c61c0c9434061a206066423980610ade5efcb3984210976009c46d81ab2c8d01860018011220611cc02595550d924b0c2128061013e264c1b3406f8fe2002a030d0e50015004623981af00061304031807b005a03dc0dc801100c2002c10d84170862111c2eb80270ac604cc0374061835e000c031807b08e606e4005821b082e00442238205005a066446f88850f2203ec03040118372002c0d7800300c601ec239821b082e4a1c2b18b0100222f0c455848b0ef500460dc800b035e000c031807b08e6086c20b92870bd608140cc80f505660044165813e837306bc00184c100c601ec01680f7033211cc2b1809f0c0a0f740dc84e509e613c4277895b05265bec108863b16020eca0dcc4730ac6027c30283dd035e000c260806300f600b407b819908461fc44788b0127aa42d43d381072b8e18b40b68167031e11ec0e940f78ada15bc0d380f6833306b40d8800a81ef05640ce8377033211ec07b419d833a11ec0b141af88e6055c0d2865b003e18847c5844f082e109493441ab8ee205120c3c5ab05aa1a746b3417788de1dcc3bc4175822208640d2406f842e01ba0a9c107035d01be3d0806f02d9053e6ba8c4f1afa105c119413d8ec6541a09dc0310721028e4d48001014504a62fa81e081ff120476c40db80ba00b2054c25304b23c3204ac21d2a9d02267548ed90d323b7a042ced51dae1a2c74f408382b6082a036cded209a0a147c04069882e05443ca806904b610aa034ccd720d9017e02f840307fa321412d8cd280bf017c12d8f471ea2321c3cd8db080bf336c1ff906e80b35324766405596c609640ea400380aa0adc0a0800300d2017c02c875d00ce01b40a4838d010605dc1c687c30f8a47743e9921f051605b4330932a810702cc05e819d0ce6586c413406d86fa054c9018805071a1f140b687d326560e1433081c50399019e0dc837d0175017e02c800300d20adc033805f0112050409e814f0176072c7c486e1136e54b4a998c8280d300c415b8141000600040348089070e40fc1b981df03722a2c1c5845e80d300c415b800300b2000402e837303722a2c0428821064605b4995838500da1ab4a9d81cd033e054423a8e7280cf073c1be81f880cb059402fc37d01450166016810d1d99015632d800f095201f492240038006016404a805480b30adc02a8141020e0434358805912ca23f4016836d15a901663588055021a00b415b81070226016486e841702a2180c180840311fd01660d58055856e000c02c86a90d62015402f820d01ea00b40a083a500ca07ec3a640659b32398c13f8e5280bf0154001805e80ab0164359800329f6306c02a405980060aa45044055822e03e408186b30d620adc97684ed09f652d48728083001e104a027c25120b501367f984011ff5011e08c8043a9f64ae2016c04300ca00b40238bd70099011e032802d008e44cc02a86ab009e0f0c0838065008e1aac0ab404f8b8a013a02ac065005a011c021824b02161ab40ab404780ca00b40218047009b092c085828702ad011e0328047034a08441358156808f)))) (q (q (ReplayFast.packedGroup 6 0x7a47624091832a3a8404b884b1cd6078c72a81db00fe25949078ea71d323a8c3b28090812f06540ed952d03e6075c10490dd04fa04dc04b80aa832b076c0cc81951d423a5c101952d18d906660cc88f71d6e07a473641999d42115474b419583b606540ff8a9303d25de20caceb703fa0794639952d1ce9030e06186bb0981035e06b84c0831f173c09f418d82de084a0c2c21f02de161a06cc42101b105e60bc818a8303174c09040d9845a11aa068c0d901a105fe06c81a2829b03640a6411781b2069200dc1170035046e08d801a823b047400d417d84ae006a0bcc245003501ee03d801a80e701cc00d40af815e006a0bbc4a90035059e253801a82b3124400d41098212006a089c1130035041e083801a81e703cc00d40f581ea006a07dc0fb00350436086801a8223044400d41038206006a082c1050035055e0ca801a80e301c400d40c7818e006a056c0ad00350406080801a8183030400d40f981f2006a001c0030035005e0d8801682a7002c0c241518c9219320a7c7610851052e29682ae80cf002c03340658016019203fc07f2ef9052624e802c80c314bc030412b801604aa096c00b0259050e00590fc827f002c884413b801646ea09ac00b0cbd036e00580da80bb002c02e413380161fda098c00b2bad04a6005881682430fdc1f1411987ee18aa087c41b02a1042e209815081ef0f640a840ef881e0542076c40b02a10386310815081af18740a8407b80f6054206ac60902a1034e1ed8150816f18540a840b18c360542053c41102a101ce0398150814b0fb40a840978a320542000c1910002267a04ac00b1669021e1b9802c80670b2c01940838072592a017c62302a1004e00984c1005e000401881ec805f004c0178083003204ea041c02f0026000411480a309820a7406281a1071a4aa4959970302fe035437a881901ae05e40a8402f80261304018802f0036021c05b816d0002052497d80c4805f05b4000802f03920a72017c16100270004342802f012a020c0b687e70e2e12cc28380130016028c36b80b5036e15ac0a492b324e61f0c0a0881509c60cc439583e502520542009c0950d0a020c3f3802f0026066c048816d000202d495987c3102a4af41988150810700bc00080b50026006404140958026029c017c02f0123002c051402f805e006c0098685000202440b680190a2e02540a8855b257a127c0bf81a122de21c440187af107603bc0c890b32cfe0324059818102fa0be41cc87b102824b1431184bb11150256017801b002602440b68485003200040bf86650fbd0246017801b00021c5c04881512dfa12142fb884302fd02468568012805f5fbc009c013005e0292009c087071a024400981f72e060292009c09502da002c05185570ae2025c37e8013014a307ca81801b04da0542052c0010189025e00084cb02a2540c062409580024acc06a881910460312048c083010f000405a4083a81e00040bf40798e96416a035c6cf008f046400d403982620e42005c405007204842da81a7001601e2008c8570e82094c11d8d3e8017306c01c8037008e006c00885630332196c005865d0882111c21a95430b6a553c04a82af001a02c40488f1b0f3e04cc3a8816d07220aaca28400daa8613bc0068be717c211ac0a8806b054e08ec0f58c1480d7150429f8bf317ea0ff430640398ac630a401c806b008e158c2208435163e162c2728086807301ac01c81350eae00e402380110ac61fac77b8b7d012e19140418548812f00e40088ef716fa1fac2b186e680d700e4008806a80ef01dc09e80e3014901de12a80ed2a0d018629e818d089500e6023806112ba463c008803880c3004495c80612a9e0104b7a81ad002206f458a8441088e195404b80a10b3e054403b8416817f53ecbbe4047880a196c023404b809221fc87b40478022011c01cc56300724742023c405008e111c0a8804b0202042400880bb983602862ec802c808f101402380a10c22553c09a40a1880a011c2e281990142025c9e640a1826a1012023c405008e111c05040b9993e0ff42018c9c81533f0c7df83ff194102860258047020200b40088109009a08ec20b8151080a028405480b907fe306c7e140b998363efa054c101005a08ec32840a1820200b411d8109082e054405083fd0806306c64e40a18202042460d8c9e809b105c0a880a10152013465740a987fa100c65640a1882e02840a84081810202a44578d4a8103358c798824f1fbd011e008804700d7158c1188404808f10142e8806b010201ac25184050022011a035c4050cb601ac05d84c1094e05440089555258605b487185f7017101ae05d856d080a00440258563021e1614272806a81771014025819f0ae601e205cc02d0172094c050cffb014232c205cc14f10c23142050c3ff1fe902760bb802c80ef172c43781c280c3004458a404b80ee0044030803500961dd437b80a080c3018400880af00ee1dd4a2483ac80ef018405690e500c2111c056809d0e0a04140cc80110016553caa1807700f6211c0a893590bb6038204ec0611836018404e844702a200b400884410bb102860ec8001036d0276030844700c2306c05085c500c202740d6954f279a184404b40a180c2110420b409d80220b82034cf031ab20ff41328f951e190186008853100c200442b180692efa1cbc3f8408180f6) (q (ReplayFast.packedGroup 6 0x130423b81910a3a436c0948b148057002c05180870062003c0ca93ef21b60282010c013002a008408e95430985008600580a30e0a007e016808700c9004e00a800b014602b4057800301ea041c08184c1005a021c0d083c900ce007c00980d9084211ac24084e92c12031200fc01f0a3a06440828d94803f436c094802a802b002c05180ad015e016403984c1002a03d4083810300c6036c0438021003e06f476c84810026031428e813f2559007e016801f2266306c02f8044804300b400580a3010e06841e480670982193c22284470042064c86081970322004c1174021805a002c051823501fe025a00ac07309820a5400580a30c9e016405680af006600842228015088e02ac07290031ffa43742eb85f7080604840b6814900e20ab2010c0ad006601cc260829500b20994010804c8067306c86d80c28043002c05180730982193c02c805d06e6068414a806900420504aa785fb200500860d380ad015e01c40de802110fe12ec165803306ce0254a2040738006003c056807f0122040402c80730bb60672048c02d009a08ec054407f9836436c35d407380060504039828f009901ce001809080b30164001800f02f2040406540598016028c05684c100b201ec01680870316111407b82952b2601cc07a810701b20614009810512f6025a039c18b088e069202cc0af00c6057c0a081ab02661124223804d00b204043828073047e061403f41ab80c602b40d2c0c321b62c520d1c24d01a600420cfc55b03310676133807a83371ce488e40d1af5603420ccc0c5090205a40b24091820202420c1c47709020a7c0c1412d84ea04b477c4081849a02041fe8d2c81ab0354260417f8d7e05fa0a3c07b008d0416333819081e315cc61a92fe81a30b8c18d814681331bf40c04051813201440684053a3020642027c68527e23bdc027810525aa014a066c0f1019a1a643489052832b031423a819080ff067c03f4029833e00a205cc0930ced02a60c580b9015105fe57f84c082f705a40c84013802608f20b2c01303390496009812482c7004c0f8415f8026057a09ac01302c904562e7813481e30334347904881d7087c287812081cb028c02e969e81c7028c012806f88f201ba06fc14d0051032e03d80908163032c06c402f80b61304150802f01be038c0588cb50d1232cc60d827f1931037e26082a1005e037c6ee8dd30d12376c60d8dbf04f636dc51e82411b55037e26080df0d221a3402d8dd881bf1304700869902f502c607280b100b64042058c0e5005e11cc26086890d1a02c460d80df00b603ac10a8e2c81d7306c07540df983605fc06f80eb84fe3e6206fcc1b2a5638b2058c0b102fe030ca95877e8163016c06182150efd00be260848501e2045407580e501be058c344868d0162360c0178d50816302c40bf8d4f2a66244a058c05b0162353a0b1c0df01ca016c6a940eb82c633cc075817b80b637720b1c4c10d123814260868d0d2212140b1817f1bc1058e02d8dd9016302c409bc12b257103c6239805b01e1045608a805b0651045613b805b18b901be24180e6803f007c037818a82171a1402d40ef808219da076c10700b6041c018814c81a717440954089959244cc29840858d5a00a202cc4ed09f6042a017c22702fd00a676c802925ca3b34044800b010a028c04b8059022e121c01780d309810166766800b01460dcc1be808501123b6400184c1047a193c1168ee301b24ba407a812d00b1022601492e51d9a3b6404484c10902002c04b80a281bb13dc2f285e125d1025e1be837302c5022606e80888053025c01484c101bb021400186b1022e086c27f40978052130404b808501a7003c0c58003022e086408a84ff1836016204bc02909820226007817a8053002c05195b3014605b406e8089012e3b640148085810a3aa2014c68501da034c76980292b9204ea014cecd03b6086c11382251cce31dc75e82eb005103b6342813129a5034e22380ed01de03dcb89805881132ebc5d686851db2022476f86930bf21a342fb8ee302823b942ef811501a604fa08ac18b04320b6206ec16d1db203740448edf0d2617e42fb8ee302821124221818b0432016206ec6851db20374772889f0d223aa422481310d0a597402c40dd825256cc05140979d9a17142e3809681573bdc22392b8810b02ac048808501ba5df408a807b0e0a04dc11d8ec301ca368209bce8b01ca367208ad5810059037660d94fb01b9021605580910a622b2404990db010a030c05fc0e1098102ae0558ec304aa08ec1298ed51d16306c68740ab898602ac2988ac9012602fc00784c121b6021205fc0bf04aa099caa1802c817f56ec768954307fe31d2055c0ab017e0372055c4c3088e02ac133823b022a306c744411587fa306c74640abaa8631dc1ff8ed2812301fc0a04085810a5ecc75286971dc101fe03f8c77012239f40f38ea880ff01fc048942480ff550c03f40979dc61d94773409180fe025c03f85e703b643b403f81150122076caa540978bce076ca97409183b61f6203fd595032a076c04b80912a9e174403f91570f0a0452048c0970122076c15182a500fe16cc26081770185025e0ca8091033202ac9078137012e068c0f4819b1ced068e76d819b8eca1dd40514199815617443c241379cf607a476e40ab815608040fa40ab9cea079c63940979cde) (ReplayFast.packedGroup 6 0x3bdc03090b6800f0044003802f00ae024c021800101de00d2017c007008600042428003089e03dca74810b00020aac001809d00d603a498c8d510d12354a003c00700ae4ae2016c21b022d001e0008003005e001c77b80412a8600b40a48077011e19da003c1170436001a017c0030002121409481690016028c02380870e0a00ba008c00300020aac02b8bf717ea0164781813d00220104224803f029e19da02cc0570006010c02c892080871714021405981260004001805701de09c202bc10b00010156150900080a71a140d1400d8d0a0032028d4ed098100be342802e809f1a1408c404b816e1302024c0850981003e00784c0808f1a140924045824e1302021c685025500fe3428142807b1a14099403b91b2130201cc891098100ce9f784c08063194c260402b8d561302013c6a50981008633684c0803f187c260401d8c16130200dc6bd0981006630b84c0802b1ac4260400781da5e42001c0010006016c359800704c203b427f40078002000c02d800f05121ad4359811702ea00b400e824904be001c00a81bb01b5005600080150032100405c8d7a8033000405c8c54802b000405c8d84800f3f041fd8ca48007001c00a804125720054020800304e900561878034800f00540018001017209d2001c00300021104a7d849a8007008c01d80070005005695c84411629001e00080232a86001c0a64013813e15cc376975d02b61ccc078400380060b9c6e5816a800700040098003091e5df4028971a8027000433b80930025001e00580a308e60004018816f091a1304155864f002a00640b685f7000e1104801401589820aac00580a3007219fc3b78fe7106e0dcc3ff805280271104564400180160002001c53101a65df2000c013000205dc0ac80830146004c001800102ee13040ac817d02ce006c00a801f009e1104670812e803f028c1b9800102ce05f40ac81770982028c0098191018a04142a78173016602f426d80b4802b11cc1468111005a021c3278015012d006e05180010036044400f401b8146004c00081770982059c14a864f1d4611040698ce1007d0056a70881f1076041434f4013800204240bb811302a5001e36180d3030d000e2fa800102ee13040ac817d02ce11cc00580a3052a193c3518837107e1ffc8db948b01ce025c1f3866708b2147c1154001826a001c01080030982005400080130016028c00380210006018c098808706e647d407c820f00d9004e00a80210006001c00d8013089e009c031400188ee0002013c0030982002c07280a30c9e416c1b98105032211dc83a907b12361e0c2fb90c3019e012410b816d024202643dc401b800e008400184c1002a004c00d821b044e002c48d80a308ee021c0c8401b8042000c03140078042000c00a8013000e006c11380dd0b8a1724227401b800e0054009801b089e59842e481210092098200dc0070016028c01080030982004c09c85c5010e04a4095851d282a03ecab68198800f108400580a30042000c260828d002a004c0138007089e11342af801b0496021c04b95930902015c4bd8661002d006e0098421000e113429a80270042043407c846b09f606240144007800e008400d80f90a3a00f400180150026018c111802b031e5982015c18101a1006e10c90dc800f004c003801b018e009c0144007884215bc009802b178622ac00385d70289001e009802b2cc2008407d851d002a048400380490a1100ae01080fb0a3a000c0c74027884200842ad8da501f601d2010c0130056010c019855b004e173c09f8043002600cc2ad80270b9e011c88e92c3091205fc07594e9004100ce0228033005101160158013025900ce0158033002a0114063851c808b130401c9011030641fa021c013089e0114015c03300260054018800f089e00ac04081c10086046a015c013001e113cb3492b92a8600aa019d6fd0065011e0ab8da4808b4ae40228014806700cc0098152808b18ec069813b022a0202019c031005100aea7d8046804f18f469c402196ae011a00ac0130016028c00a828d0006018c260807b005a021c010844f01ee564c1db809f08a2156c04b80270cc225ec0b2931901b1009e00580a302d20664082897a8043002c05180870342036c0d3802d0982008431a86370c7605a4082832d0272009c0c590f70096056c052810f043e059402a4021827604540c5401580260054007844f2cd20054009800f089e194c32c92b929f6051c7cf40158016028c00984c1052a0054010802b019a05a41b981051aa6401412388c501a63e72015c013002a00840988fe50c6a036495c80c1046d0086009844f27e234e406190dd2632051a00ac4c1052a002c051864f002a113c4558d391242249c82d8bff014e01ac98c8a9106e6067a00ac5c5026d004e00580a3002a004c0108045098200cc3278295020203cc0168087005603640b28191020a055c03380bd1bba04a46ed404581c202dcaa480228067008400980150016028c260864f052a01147fe812902d200ca022c013004205c42608045002a06640948088808b002c05180cb010d00ce14a800b01463f847ff8373020900860108ed90042004c00a800b014602b408080f3010e00ac260800f01761af486d95828057002c051864f052a3ff4094851d020a3ffa010c013002a002c05180ad0042040407980870056))) (q (ReplayFast.packedGroup 4 0xc06f8000800b00140038161000600a2002c00700060014004802b25d200cc27d84ef0192004400a800b0002045c5898013046e007c00c80450abe569a008c02d000100260038005000600240088027001e05a400b95430141004600380030036056c0028009035a001c00180510b960f1403080390ae60084178827500822cbc899836702461c6c16682d105be088405880fd023d0026b348155000e59a4008400582b6001c0018005001206b40d482072ac2168403e802f2cd100260128009000a056c2b98007000600d4007801b004600c4aa180a10076112421a954f003a229a01dc00329f601aa01ac00f005f0584000806f000600542278bd7209e022c83e4025800a001c0b0800b000600042e385c501c50046001801a8013001c01580050012172c00c81dd0281002601580270bc20584c04800902b615cc00580030002501c341838f1dee1694030809b014601bc2af95ad00490016003800101ae02fc008816d0282001401582991fb60ccc0b1400582b614ccab08007017e012c06a8005000100460038011000e012c06b80d502c2002c000802f078a028c0b681a102ba0742017c007017e012c06a815b00025584002c1170006006c004966900764a344b282cd0009004602580d502b615cc001802b004e602400494070d06) (q (ReplayFast.packedGroup 3 0x396c133808d1d89002600380010216058400580030146025c0a683731db20124241847d02f5001e0048003000a003400082ab000e05448074007801a000c00280c32266001a006c00718363aac003800300020aac0028447009a00dc21a8449007a00fc0a5800d0c6e424433b4007800a002c00180010146001c03c80c3124234e41b984852632036402340078016028c001800100a6121400892b926320364003875280230004242800b0146001400180cd02d2001e1b98046800b000c00080df0012001c00280030ab6066c027818c8013000c000816101bd001e00280070ab608940c68161000600042428054800f) (ReplayFast.packedGroup 1 0x1000e045c00280030216003c004824b0432083c0b08005000600040a68e6f1d82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35683 : (runProg 6 (evenMask 217) (s35683,get4 s35683 0) p35683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h27 h64 h76 h78 h87 h93 h94 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R (R Z7677 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1008,(R (R Z5026 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1853,Z6486,Z1853,Z1853⟩,⟨Z2652,Z7164,Z2652,Z2652⟩⟩,⟨⟨Z190,Z4016,(R (R Z7842 u64 64) u128 128),Z190⟩,⟨(R u23 Z1165 23),(R Z5174 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2066,(R Z6784 u94 94),Z2066,Z2066⟩,⟨(R Z2838 u87 87),(R Z7321 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z390,Z4570,Z390,Z390⟩,⟨Z1337,Z5647,Z1337,Z1337⟩,⟨Z2242,(R Z6917 u16 16),Z2242,Z2242⟩,⟨Z2990,Z7418,Z2990,Z2990⟩⟩,⟨⟨Z755,Z4874,Z755,Z755⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6140,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨Z2476,(R (R Z7026 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3232 u64 64),(R Z7533 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7729 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1031,(R (R Z5049 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6594 u94 94),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2673,(R Z7218 u94 94),Z2673,Z2673⟩⟩,⟨⟨Z244,(R (R Z4098 u12 12) u76 76),Z244,Z244⟩,⟨(R u23 Z1211 23),Z5245,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u102 Z2087 102),Z6813,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2865 u64 64),(R Z7338 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4696,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1365 27),Z5784,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2300 45),Z6935,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z827 u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1626,(R (R Z6260 u16 16) u94 94),Z1626,Z1626⟩,⟨(R u113 Z2513 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R Z7577 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R Z7776 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1100 22),(R Z5071 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u102 Z1985 102),Z6713,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2720 113),(R Z7261 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,(R (R Z4120 u12 12) u76 76),Z330,Z330⟩,⟨(R (R Z1251 u86 86) u87 87),Z5343,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2176,(R Z6849 u94 94),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(R (R Z7363 u16 16) u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4749 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1452,Z5867,Z1452,Z1452⟩,⟨(R u109 Z2324 109),Z6966,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3102,Z7464,Z3102,Z3102⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4936 u12 12) u76 76),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6334,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R Z7098 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R (R Z7617 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3876,Z7805,Z139⟩,⟨(R u22 Z1119 22),(R Z5126 u78 78),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2022,(R (R Z6747 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2787,(R Z7303 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z359,(R Z4188 u78 78),Z359,Z359⟩,⟨Z1313,Z5415,Z1313,Z1313⟩,⟨(R u43 Z2224 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2968,(R Z7392 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z688,Z4792,Z688,Z688⟩,⟨(R (R u93 Z1514 93) u94 94),Z6074,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2361 109),(R Z7001 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7492 u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z992,(R (R Z4987 u12 12) u76 76),Z992,Z992⟩,⟨(R u102 Z1775 102),Z6434,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2602 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,(R Z7654 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R Z7681 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z5037 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1862,Z6518,Z1862,Z1862⟩,⟨Z2660,(R (R Z7172 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z194,(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z7848 u64 64) u128 128),Z194⟩,⟨(R u23 Z1172 23),(R Z5183 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z2072 u38 38),Z6789,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2843,(R Z7325 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z394,Z4578,Z394,Z394⟩,⟨Z1347,Z5754,Z1347,Z1347⟩,⟨(R u43 Z2247 43),(R Z6922 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2994,(R Z7425 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z772,Z4891,Z772,Z772⟩,⟨(R u23 Z1581 23),Z6174,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2484 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3237,(R (R Z7545 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7737 u94 94),(R u1 Z38 1)⟩,⟨Z1036,(R (R Z5053 u12 12) u76 76),Z1036,Z1036⟩,⟨(R u109 Z1936 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,Z7233,Z2677,Z2677⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4105 u12 12) u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1216 22),Z5275,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u102 Z2091 102),(R Z6820 u94 94),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2870,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1386 27),Z5812,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2310 45),Z6939,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z7449,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1646 u16 16),(R Z6278 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2517 113),Z7068,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7593,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7782 u94 94),(R u65 Z71 65)⟩,⟨(R u22 Z1104 22),(R Z5079 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u102 Z1989 102),Z6719,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2734,Z7279,Z2734,Z2734⟩⟩,⟨⟨Z341,(R Z4154 u78 78),Z341,Z341⟩,⟨(R Z1279 u29 29),Z5375,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2201,(R Z6853 u94 94),Z2201,Z2201⟩,⟨(R u113 Z2930 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4759 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5982,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2328 109),(R Z6973 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),Z7474,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z936,(R (R Z4945 u12 12) u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6346 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z7103,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z7623,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R (R Z7816 u64 64) u128 128),Z164⟩,⟨(R u23 Z1152 23),(R Z5152 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2043,(R Z6765 u16 16),Z2043,Z2043⟩,⟨(R u23 Z2807 23),(R Z7307 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z366,Z4218,Z366,Z366⟩,⟨Z1317,Z5618,Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z6888,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2975,Z7398,Z2975,Z2975⟩⟩,⟨⟨(R Z695 u16 16),Z4828,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1518 93),Z6088,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7005 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3180 u64 64),Z7504,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z996,(R (R Z5012 u12 12) u76 76),Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3618,(R Z7658 u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7686 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1022,(R (R Z5041 u12 12) u76 76),Z1022,Z1022⟩,⟨Z1879,(R (R Z6566 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2664,(R Z7184 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4060 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z5189 u78 78),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u102 Z2079 102),(R Z6797 u94 94),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2850,(R Z7329 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z398,Z4588,Z398,Z398⟩,⟨(R Z1354 u94 94),Z5770,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6927 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2998,Z7429,Z2998,Z2998⟩⟩,⟨⟨Z776,Z4900,Z776,Z776⟩,⟨(R u27 Z1591 27),(R (R Z6230 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),Z7041,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3262 u128 128),(R (R Z7566 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R (R Z7753 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1040,(R Z5057 u78 78),Z1040,Z1040⟩,⟨(R u102 Z1975 102),Z6662,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2682 49),(R Z7239 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4110 u12 12) u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1221,Z5295,Z1221,Z1221⟩,⟨Z2095,Z6824,Z2095,Z2095⟩,⟨Z2879,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z465,(R (R Z4738 u12 12) u76 76),Z465,Z465⟩,⟨(R u27 Z1418 27),Z5852,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2315 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,(R Z7454 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6298,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7077,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R Z7599 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R Z7787 u94 94),(R u65 Z115 65)⟩,⟨(R u22 Z1108 22),(R Z5086 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u102 Z1993 102),Z6726,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2762,(R Z7293 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R Z349 u87 87),(R Z4170 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1299 93),Z5388,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R (R Z6862 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2946,(R Z7379 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4771,Z618,Z618⟩,⟨(R u93 Z1503 93),(R Z6040 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),Z6978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),Z7480,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z4949 u12 12) u76 76),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1731,Z6386,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z7108,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3528,(R (R Z7632 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3884,(R (R Z7829 u64 64) u128 128),Z173⟩,⟨(R u23 Z1156 23),(R Z5156 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2048,(R (R Z6770 u16 16) u94 94),Z2048,Z2048⟩,⟨Z2819,(R Z7312 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z380,Z4246,Z380,Z380⟩,⟨Z1321,Z5633,Z1321,Z1321⟩,⟨(R u107 Z2233 107),Z6897,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2982,Z7406,Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),Z4835,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u22 Z1533 22),(R (R Z6098 u64 64) u128 128),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7012,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3189,Z7509,Z3189,Z3189⟩⟩,⟨⟨Z1000,(R (R Z5017 u12 12) u76 76),Z1000,Z1000⟩,⟨(R u107 Z1828 107),(R Z6460 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7141 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,(R (R Z7666 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7696 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1027,(R (R Z5045 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1887,(R Z6586 u94 94),Z1887,Z1887⟩,⟨Z2669,Z7192,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1207 23),Z5240,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2083,Z6806,Z2083,Z2083⟩,⟨Z2859,(R (R Z7334 u16 16) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z402,Z4620,Z402,Z402⟩,⟨(R Z1358 u94 94),Z5779,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2276 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7433 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z823,(R (R (R Z4908 u12 12) u76 76) u78 78),Z823,Z823⟩,⟨Z1608,(R Z6244 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2509 113),(R Z7053 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z7573,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R (R Z7768 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u22 Z1096 22),(R Z5066 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1981 102),(R (R Z6698 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2713 113),Z7249,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,(R (R Z4116 u12 12) u76 76),Z309,Z309⟩,⟨Z1247,Z5304,Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6839 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7358 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z495,(R (R Z4745 u12 12) u76 76),Z495,Z495⟩,⟨Z1428,Z5859,Z1428,Z1428⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3098,(R Z7458 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z907,(R (R Z4932 u12 12) u76 76),Z907,Z907⟩,⟨Z1659,(R Z6314 u94 94),Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R Z7086 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7792 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1112 22),(R Z5120 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2017,Z6733,Z2017,Z2017⟩,⟨(R u102 Z2772 102),(R Z7297 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z353,(R Z4178 u78 78),Z353,Z353⟩,⟨Z1309,Z5411,Z1309,Z1309⟩,⟨(R u43 Z2214 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u109 Z659 109),Z4782,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1507 93),Z6054,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2356 109),(R Z6983 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R (R Z7485 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z4982 u12 12) u76 76),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1768 102),(R Z6416 u94 94),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2575,Z7113,Z2575,Z2575⟩,⟨Z3575,Z7647,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z180,(R Z3978 u78 78),(R (R Z7836 u64 64) u128 128),Z180⟩,⟨(R u23 Z1160 23),(R Z5162 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2056,Z6779,Z2056,Z2056⟩,⟨Z2834,(R Z7317 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z385,Z4462,Z385,Z385⟩,⟨Z1325,Z5638,Z1325,Z1325⟩,⟨(R u107 Z2238 107),Z6905,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,Z7412,Z2986,Z2986⟩⟩,⟨⟨Z750,Z4861,Z750,Z750⟩,⟨(R u22 Z1537 22),Z6110,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R Z2457 u16 16),Z7018,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7527,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z1004,(R (R Z5022 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1840,Z6474,Z1840,Z1840⟩,⟨Z2646,Z7159,Z2646,Z2646⟩,⟨Z3641,(R (R Z7672 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7678,(R u1 Z18 1)⟩,⟨Z1009,(R (R Z5027 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1856,(R (R Z6490 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2653,Z7167,Z2653,Z2653⟩⟩,⟨⟨(R Z191 u76 76),Z4032,Z7843,(R Z191 u76 76)⟩,⟨(R u23 Z1166 23),(R Z5176 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2067,Z6785,Z2067,Z2067⟩,⟨(R Z2839 u87 87),(R Z7322 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z391,Z4572,Z391,Z391⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R Z6918 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2991,Z7419,Z2991,Z2991⟩⟩,⟨⟨Z756,Z4885,Z756,Z756⟩,⟨(R u27 Z1578 27),Z6154,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2479,Z7027,Z2479,Z2479⟩,⟨(R Z3234 u64 64),(R Z7534 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7732 u64 64) u128 128),Z35⟩,⟨Z1032,(R (R Z5050 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2674,(R (R Z7226 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z247,(R (R Z4100 u12 12) u76 76),Z247,Z247⟩,⟨(R u22 Z1213 22),Z5246,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u102 Z2088 102),Z6814,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2866 u64 64),(R Z7339 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4700,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1383 27),Z5786,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2301 45),Z6936,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R Z7444 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z4916 u12 12) u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1627,(R Z6264 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2514 113),(R Z7062 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,(R Z7579 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7777 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1101 22),(R Z5072 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z1986 102),(R Z6715 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2725 113),(R Z7263 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,(R Z4122 u78 78),Z331,Z331⟩,⟨(R Z1252 u87 87),Z5348,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2178,(R Z6850 u94 94),Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4750 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1454,Z5868,Z1454,Z1454⟩,⟨(R u109 Z2325 109),Z6967,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4939 u12 12) u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6336,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),Z7100,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z7618,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R (R Z7807 u64 64) u128 128),Z141⟩,⟨(R u23 Z1149 23),(R Z5148 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2025,Z6752,Z2025,Z2025⟩,⟨Z2795,(R Z7304 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z360,Z4190,Z360,Z360⟩,⟨Z1314,Z5610,Z1314,Z1314⟩,⟨(R u43 Z2225 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z692 u16 16),Z4795,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1515 93) u94 94),Z6078,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7002 u94 94),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3158,(R (R Z7500 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z993,(R (R Z4988 u12 12) u76 76),Z993,Z993⟩,⟨Z1781,Z6436,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7125,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,(R Z7655 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7682,(R u65 Z22 65)⟩,⟨Z1019,(R (R Z5038 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1866,(R Z6534 u94 94),Z1866,Z1866⟩,⟨Z2661,(R Z7175 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4052 u12 12) u76 76) u78 78),(R (R Z7850 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u23 Z1173 23),(R Z5185 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u102 Z2076 102),(R (R Z6792 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2844,(R Z7326 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z395,Z4580,Z395,Z395⟩,⟨Z1348,Z5756,Z1348,Z1348⟩,⟨(R u43 Z2248 43),(R (R Z6923 u16 16) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2995,Z7426,Z2995,Z2995⟩⟩,⟨⟨Z773,Z4894,Z773,Z773⟩,⟨Z1582,Z6186,Z1582,Z1582⟩,⟨(R Z2485 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3258 u128 128),Z7561,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7739 u94 94),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z5054 u12 12) u76 76),Z1037,Z1037⟩,⟨(R u102 Z1970 102),Z6638,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2679,Z7234,Z2679,Z2679⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4106 u12 12) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1217 22),Z5276,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2092,Z6821,Z2092,Z2092⟩,⟨Z2873,(R (R Z7344 u16 16) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z449 65),Z4732,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5814,Z1413,Z1413⟩,⟨(R u45 Z2311 45),Z6940,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),Z7451,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1647 u64 64),(R Z6280 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),Z7070,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R (R Z7596 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7783 u94 94),Z88⟩,⟨(R u22 Z1105 22),(R Z5081 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u102 Z1990 102),(R Z6722 u94 94),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2736,Z7281,Z2736,Z2736⟩⟩,⟨⟨Z344,(R Z4156 u78 78),Z344,Z344⟩,⟨(R u93 Z1286 93),Z5378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2202,(R Z6854 u94 94),Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4763 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1463 u76 76) u91 91),Z6032,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨Z2329,Z6975,Z2329,Z2329⟩,⟨(R u45 Z3111 45),Z7475,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z4946 u12 12) u76 76),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6348 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7104,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R (R Z7626 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R (R Z7817 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u23 Z1153 23),(R Z5153 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2044,(R Z6766 u16 16),Z2044,Z2044⟩,⟨Z2815,(R Z7308 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z369,Z4226,Z369,Z369⟩,⟨Z1318,Z5620,Z1318,Z1318⟩,⟨(R u107 Z2229 107),Z6889,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2976,Z7399,Z2976,Z2976⟩⟩,⟨⟨Z696,Z4831,Z696,Z696⟩,⟨(R u22 Z1530 22),Z6090,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7006 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3181 u64 64),Z7506,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,(R (R Z5014 u12 12) u76 76),Z997,Z997⟩,⟨(R u107 Z1818 107),Z6450,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z7138 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7687 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1024,(R (R Z5042 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1884,(R Z6574 u94 94),Z1884,Z1884⟩,⟨Z2665,(R Z7186 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4070 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 (R u22 Z1204 22) 23),(R Z5190 u78 78),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨Z2080,Z6801,Z2080,Z2080⟩,⟨Z2852,(R Z7330 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z399,Z4600,Z399,Z399⟩,⟨(R Z1355 u94 94),Z5772,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2271 107),(R Z6928 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨Z811,Z4901,Z811,Z811⟩,⟨(R u23 Z1592 23),(R Z6234 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),(R Z7044 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7569 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7755,(R u1 Z44 1)⟩,⟨Z1041,(R Z5060 u78 78),Z1041,Z1041⟩,⟨(R u102 Z1976 102),Z6690,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2688 49),Z7246,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,(R (R Z4112 u12 12) u76 76),Z300,Z300⟩,⟨Z1244,Z5296,Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6825,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R Z7353 u16 16) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z476,(R (R Z4741 u12 12) u76 76),Z476,Z476⟩,⟨(R u27 Z1420 27),Z5855,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R Z7455 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6300,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R Z7600 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R Z7788 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1109 22),(R Z5087 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u102 Z1994 102),Z6727,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2763 102),(R Z7294 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4172 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1304 u91 91),Z5399,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2206,Z6865,Z2206,Z2206⟩,⟨Z2949,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z622 45),Z4774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1504 93),Z6042,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2335 45),Z6979,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z7482 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z4950 u12 12) u76 76),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1754 u38 38),Z6392,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2556 113),(R Z7109 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R Z7643 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,Z3885,(R (R Z7831 u64 64) u128 128),Z174⟩,⟨(R u23 Z1157 23),(R Z5158 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2049,(R Z6774 u16 16),Z2049,Z2049⟩,⟨Z2821,(R Z7314 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z381,Z4248,Z381,Z381⟩,⟨Z1322,Z5634,Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z6898,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2983,Z7407,Z2983,Z2983⟩⟩,⟨⟨(R Z747 u16 16),Z4836,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u22 Z1534 22),(R (R Z6100 u64 64) u128 128),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3205 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1001,(R (R Z5018 u12 12) u76 76),Z1001,Z1001⟩,⟨(R u107 Z1830 107),Z6466,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z7143 u94 94),Z2626,Z2626⟩,⟨Z3635,Z7667,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7703 u94 94),(R u65 Z30 65)⟩,⟨Z1028,(R (R Z5046 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1888,(R Z6588 u94 94),Z1888,Z1888⟩,⟨Z2670,(R Z7193 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4086 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1208 23),Z5242,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2084,(R Z6809 u94 94),Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R Z7335 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z403,Z4676,Z403,Z403⟩,⟨(R Z1359 u94 94),Z5781,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2294 u76 76),Z6932,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3028 107),Z7434,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z4911 u12 12) u76 76) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u93 Z1614 93),(R Z6246 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2510 113),(R Z7054 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z7574,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7772 u94 94),(R u65 Z64 65)⟩,⟨(R u22 Z1097 22),(R Z5068 u78 78),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u102 Z1982 102),(R (R Z6700 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2714 113),Z7255,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4117 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1248 u86 86) u87 87),Z5305,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6843,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R Z7360 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z505,(R (R Z4746 u12 12) u76 76),Z505,Z505⟩,⟨Z1431,Z5860,Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u128 128),(R Z7459 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z923,(R (R Z4933 u12 12) u76 76),Z923,Z923⟩,⟨Z1668,(R Z6316 u94 94),Z1668,Z1668⟩,⟨(R u49 Z2528 49),Z7091,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R (R Z7611 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u65 Z127 65)⟩,⟨(R u22 Z1113 22),(R Z5122 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2018,Z6735,Z2018,Z2018⟩,⟨(R u102 Z2774 102),(R (R Z7298 u16 16) u94 94),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z354,(R Z4180 u78 78),Z354,Z354⟩,⟨Z1310,Z5412,Z1310,Z1310⟩,⟨(R u43 Z2221 43),Z6874,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2960,(R Z7388 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4783,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),Z6062,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7487 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z989,(R (R Z4984 u12 12) u76 76),Z989,Z989⟩,⟨(R u102 Z1769 102),Z6420,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2576 49),Z7114,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R (R Z7651 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z186,(R Z3980 u78 78),Z7837,Z186⟩,⟨(R u23 Z1161 23),(R Z5163 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2057,Z6780,Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R Z7318 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z387,Z4466,Z387,Z387⟩,⟨Z1326,Z5644,Z1326,Z1326⟩,⟨(R u107 Z2239 107),(R Z6908 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,Z7413,Z2987,Z2987⟩⟩,⟨⟨Z751,Z4863,Z751,Z751⟩,⟨Z1538,Z6112,Z1538,Z1538⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3209 u94 94),(R (R Z7530 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1005,(R (R Z5023 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1843,Z6476,Z1843,Z1843⟩,⟨Z2647,Z7160,Z2647,Z2647⟩,⟨Z3654,Z7673,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7679,(R u65 Z19 65)⟩,⟨Z1016,(R (R Z5028 u12 12) u76 76),Z1016,Z1016⟩,⟨Z1857,(R (R Z6492 u64 64) u128 128),Z1857,Z1857⟩,⟨Z2654,(R (R Z7169 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R Z192 u76 76),Z4036,(R (R Z7845 u64 64) u128 128),(R Z192 u76 76)⟩,⟨(R u23 Z1167 23),(R Z5177 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2068,Z6786,Z2068,Z2068⟩,⟨Z2840,(R (R Z7323 u16 16) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z392,Z4574,Z392,Z392⟩,⟨Z1342,Z5651,Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R Z6919 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2992,(R (R Z7422 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z758,Z4886,Z758,Z758⟩,⟨(R u27 Z1579 27),Z6156,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2482 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3235 u64 64),(R Z7536 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7735 u94 94),(R u1 Z36 1)⟩,⟨Z1033,(R (R Z5051 u12 12) u76 76),Z1033,Z1033⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2675,(R Z7229 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z249,(R (R Z4102 u12 12) u76 76),Z249,Z249⟩,⟨(R u22 Z1214 22),Z5270,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u102 Z2089 102),(R (R Z6817 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2867,(R Z7340 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1384 27),Z5788,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2306 45),(R Z6937 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u91 91),Z7447,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,(R Z6266 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R Z7065 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,(R (R Z7587 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7778 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1102 22),(R Z5075 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z1987 102),Z6716,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2726 113),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,(R Z4124 u78 78),Z333,Z333⟩,⟨(R Z1253 u86 86),Z5349,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2196,(R Z6851 u94 94),Z2196,Z2196⟩,⟨(R u113 Z2924 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4752 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1457,Z5869,Z1457,Z1457⟩,⟨(R u109 Z2326 109),Z6969,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u128 128),Z7468,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z933,(R (R Z4942 u12 12) u76 76),Z933,Z933⟩,⟨(R Z1676 u128 128),Z6338,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z7619,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3878,(R (R Z7811 u64 64) u128 128),Z160⟩,⟨(R u23 Z1150 23),(R Z5150 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2028,(R (R Z6763 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u23 Z2796 23),(R Z7305 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z363,Z4202,Z363,Z363⟩,⟨Z1315,Z5612,Z1315,Z1315⟩,⟨(R u107 Z2226 107),(R Z6885 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2972,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R Z693 u16 16),Z4796,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u93 Z1516 93) u94 94),Z6080,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7003 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3176,Z7502,Z3176,Z3176⟩⟩,⟨⟨Z994,(R (R Z4989 u12 12) u76 76),Z994,Z994⟩,⟨Z1784,Z6440,Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z7128 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,(R Z7656 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7683,(R u65 Z23 65)⟩,⟨Z1020,(R (R Z5039 u12 12) u76 76),Z1020,Z1020⟩,⟨Z1875,Z6538,Z1875,Z1875⟩,⟨Z2662,(R Z7178 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4054 u12 12) u76 76),(R (R Z7851 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1201,(R Z5186 u78 78),Z1201,Z1201⟩,⟨(R u102 Z2077 102),Z6794,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2846,(R Z7327 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z396,Z4582,Z396,Z396⟩,⟨Z1349,Z5757,Z1349,Z1349⟩,⟨(R u43 Z2250 43),(R Z6925 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2996,Z7427,Z2996,Z2996⟩⟩,⟨⟨Z774,Z4896,Z774,Z774⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z6198 u94 94),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R Z2486 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5055 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u102 Z1972 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2680,(R (R Z7237 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4107 u12 12) u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1218,Z5283,Z1218,Z1218⟩,⟨Z2093,Z6822,Z2093,Z2093⟩,⟨Z2876,(R Z7349 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z455,(R (R (R Z4733 u12 12) u76 76) u78 78),Z455,Z455⟩,⟨(R u27 Z1414 27),Z5816,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2313 109),Z6941,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4921 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7073 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R Z7597 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R Z7784 u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1106 22),(R Z5083 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u102 Z1991 102),Z6724,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2745,(R (R Z7291 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R Z347 u87 87),(R Z4166 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1287 93),Z5379,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2203,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2203,Z2203⟩,⟨(R u113 Z2937 113),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4764 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1464 u76 76) u91 91),Z6034,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3117 45),(R (R Z7478 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z4947 u12 12) u76 76),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6354,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7105,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R (R Z7629 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3882,Z7819,(R Z166 u12 12)⟩,⟨(R u23 Z1154 23),(R Z5154 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2046,(R Z6767 u16 16),Z2046,Z2046⟩,⟨Z2816,(R Z7310 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z372,Z4234,Z372,Z372⟩,⟨Z1319,Z5621,Z1319,Z1319⟩,⟨(R u107 Z2230 107),(R Z6892 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2978,Z7401,Z2978,Z2978⟩⟩,⟨⟨(R Z697 u16 16),Z4833,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1531,Z6092,Z1531,Z1531⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7007 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3182 u64 64),Z7507,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,(R (R Z5015 u12 12) u76 76),Z998,Z998⟩,⟨(R u107 Z1819 107),Z6454,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z7139 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7662,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7688 u94 94),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z5043 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1885,(R Z6578 u94 94),Z1885,Z1885⟩,⟨Z2666,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4072 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z5192 u78 78),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨Z2081,Z6802,Z2081,Z2081⟩,⟨Z2853,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z400,Z4608,Z400,Z400⟩,⟨(R Z1356 u94 94),Z5773,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6929 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),Z7431,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z812,(R (R (R Z4904 u12 12) u76 76) u78 78),Z812,Z812⟩,⟨(R u93 Z1601 93),(R Z6236 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2507 113),Z7045,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7571,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R (R Z7762 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1042,(R Z5063 u78 78),Z1042,Z1042⟩,⟨(R u102 Z1979 102),Z6692,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2708 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z307,(R (R Z4114 u12 12) u76 76),Z307,Z307⟩,⟨Z1245,Z5298,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6826,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R Z7354 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z478,(R (R Z4742 u12 12) u76 76),Z478,Z478⟩,⟨(R u27 Z1422 27),Z5856,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2317 109),(R Z6950 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R Z7456 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4930 u12 12) u76 76),Z883,Z883⟩,⟨Z1656,Z6302,Z1656,Z1656⟩,⟨(R u49 Z2525 49),Z7082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R Z7601 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z117 65)⟩,⟨(R u22 Z1110 22),(R Z5117 u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u102 Z1995 102),(R (R Z6730 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2768 102),(R Z7295 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4174 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,(R Z7384 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z625 45),Z4780,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1505 93),Z6044,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2336 45),Z6980,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3139 109),Z7483,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4951 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7111,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3553,Z7644,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z177,Z3886,Z7833,Z177⟩,⟨(R u23 Z1158 23),(R Z5160 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2054,(R Z6775 u16 16),Z2054,Z2054⟩,⟨Z2827,(R Z7315 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z382,Z4262,Z382,Z382⟩,⟨Z1323,Z5635,Z1323,Z1323⟩,⟨(R u107 Z2235 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2984,(R (R Z7410 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z748 u16 16),Z4837,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1535,(R Z6106 u16 16),Z1535,Z1535⟩,⟨Z2435,Z7016,Z2435,Z2435⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7522 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z1002,(R (R Z5019 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1833,Z6470,Z1833,Z1833⟩,⟨Z2628,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2628,Z2628⟩,⟨Z3637,Z7668,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨Z1029,(R (R Z5047 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1889,(R Z6590 u94 94),Z1889,Z1889⟩,⟨Z2671,Z7200,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4088 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1209 23),Z5243,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2085,Z6811,Z2085,Z2085⟩,⟨(R Z2862 u64 64),(R Z7336 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z404,Z4688,Z404,Z404⟩,⟨(R u27 Z1361 27),Z5782,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2298 45),Z6933,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3031 107),(R Z7435 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z4912 u12 12) u76 76) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6248 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2511 113),(R Z7055 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z7575,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7774 u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),(R Z5069 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u102 Z1983 102),(R (R Z6706 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2718 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4118 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5306,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2155,Z6844,Z2155,Z2155⟩,⟨(R Z2890 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4747 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1439 u12 12),Z5865,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2322 109),(R Z6962 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z7460 u64 64) u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z924,(R (R Z4934 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1672 u94 94),Z6326,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2529 49),Z7092,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R (R (R Z7795 u64 64) u94 94) u128 128),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),(R Z5124 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2020,Z6736,Z2020,Z2020⟩,⟨(R u102 Z2777 102),(R Z7301 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z356,(R Z4182 u78 78),Z356,Z356⟩,⟨Z1311,Z5413,Z1311,Z1311⟩,⟨(R u43 Z2222 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,(R Z7390 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4789,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1510 93),(R Z6066 u94 94),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2358 109),Z6997,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z990,(R (R Z4985 u12 12) u76 76),Z990,Z990⟩,⟨(R u102 Z1770 102),Z6426,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2578 49),Z7115,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3582,(R Z7652 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3998,(R (R Z7839 u64 64) u128 128),(R Z188 u76 76)⟩,⟨(R u23 Z1163 23),(R Z5164 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2058,Z6781,Z2058,Z2058⟩,⟨(R Z2836 u87 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z388,Z4468,Z388,Z388⟩,⟨Z1327,Z5645,Z1327,Z1327⟩,⟨(R u107 Z2240 107),Z6913,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2988,(R Z7414 u94 94),Z2988,Z2988⟩⟩,⟨⟨Z752,Z4864,Z752,Z752⟩,⟨(R u22 Z1539 22),Z6116,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7022,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7531 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z1006,(R (R Z5024 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1849,Z6478,Z1849,Z1849⟩,⟨Z2648,(R (R Z7162 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3656,Z7674,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7680,(R u65 Z20 65)⟩,⟨Z1017,(R (R Z5036 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1858,(R Z6498 u94 94),Z1858,Z1858⟩,⟨Z2659,(R (R Z7171 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z193 u76 76),Z4048,(R (R Z7847 u64 64) u128 128),(R Z193 u76 76)⟩,⟨(R u23 Z1168 23),(R Z5181 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2069,Z6788,Z2069,Z2069⟩,⟨Z2841,(R Z7324 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z393,Z4576,Z393,Z393⟩,⟨Z1343,Z5652,Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R Z6920 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2993,Z7424,Z2993,Z2993⟩⟩,⟨⟨Z767,Z4887,Z767,Z767⟩,⟨(R u23 Z1580 23),Z6160,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2483,Z7032,Z2483,Z2483⟩,⟨(R Z3236 u64 64),(R (R (R Z7538 u64 64) u94 94) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R Z7736 u94 94),(R u1 Z37 1)⟩,⟨Z1034,(R (R Z5052 u12 12) u76 76),Z1034,Z1034⟩,⟨(R u109 Z1931 109),(R (R Z6626 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z7232,Z2676,Z2676⟩⟩,⟨⟨Z258,(R (R Z4104 u12 12) u76 76),Z258,Z258⟩,⟨(R u22 Z1215 22),Z5272,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u102 Z2090 102),Z6819,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2869,(R Z7341 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1385 27),Z5809,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2309 45),Z6938,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,Z7448,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,(R Z6274 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R Z7588 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u65 Z70 65)⟩,⟨(R u22 Z1103 22),(R Z5078 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u102 Z1988 102),Z6718,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2731,(R (R Z7277 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z335,(R Z4152 u78 78),Z335,Z335⟩,⟨Z1254,Z5350,Z1254,Z1254⟩,⟨Z2200,(R Z6852 u94 94),Z2200,Z2200⟩,⟨(R u113 Z2928 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R Z4755 u78 78),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5966 u16 16),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2327 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z7469,Z3105,Z3105⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4943 u12 12) u76 76),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6340,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2550 113),Z7102,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,(R (R Z7622 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3879,(R (R Z7814 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R u23 Z1151 23),(R Z5151 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2032,(R Z6764 u16 16),Z2032,Z2032⟩,⟨(R u23 Z2797 23),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z365,Z4216,Z365,Z365⟩,⟨Z1316,Z5615,Z1316,Z1316⟩,⟨(R u107 Z2227 107),Z6886,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z694 u16 16),Z4797,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u93 Z1517 93) u94 94),Z6086,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7004 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7503 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z995,(R (R Z4990 u12 12) u76 76),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z6446 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z7134,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,(R Z7657 u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7684 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1021,(R (R Z5040 u12 12) u76 76),Z1021,Z1021⟩,⟨Z1877,Z6554,Z1877,Z1877⟩,⟨Z2663,(R (R Z7179 u16 16) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4056 u12 12) u76 76),(R (R Z7852 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u23 (R u22 Z1202 22) 23),(R Z5187 u78 78),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u102 Z2078 102),Z6796,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2847,(R Z7328 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z397,Z4584,Z397,Z397⟩,⟨Z1353,Z5769,Z1353,Z1353⟩,⟨(R u107 Z2269 107),(R Z6926 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2997,Z7428,Z2997,Z2997⟩⟩,⟨⟨Z775,Z4899,Z775,Z775⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6218,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2490 49),Z7040,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R (R Z7747 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1039,(R (R Z5056 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u102 Z1973 102),Z6658,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2681,Z7238,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4108 u12 12) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1219,Z5284,Z1219,Z1219⟩,⟨Z2094,Z6823,Z2094,Z2094⟩,⟨Z2878,(R Z7351 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R Z4734 u12 12) u76 76),Z459,Z459⟩,⟨(R u27 Z1417 27),Z5846,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R Z7453 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7076,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z7598 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R (R (R Z7786 u64 64) u94 94) u128 128),(R u1 Z91 1)⟩,⟨(R u22 Z1107 22),(R Z5084 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u102 Z1992 102),Z6725,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u22 Z2749 22),(R (R Z7292 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z348,(R Z4168 u78 78),Z348,Z348⟩,⟨Z1290,Z5384,Z1290,Z1290⟩,⟨Z2204,Z6858,Z2204,Z2204⟩,⟨Z2942,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4768,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1465 u76 76),(R Z6038 u16 16),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2332 45),Z6977,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),Z7479,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z972,(R (R Z4948 u12 12) u76 76),Z972,Z972⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6366 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7107,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R (R Z7631 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3883,Z7823,(R Z167 u12 12)⟩,⟨(R u23 Z1155 23),(R Z5155 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2047,(R Z6769 u16 16),Z2047,Z2047⟩,⟨Z2818,(R (R Z7311 u16 16) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z377 u16 16),Z4236,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1320,Z5622,Z1320,Z1320⟩,⟨(R u107 Z2232 107),Z6895,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2979,(R Z7402 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z724,Z4834,Z724,Z724⟩,⟨Z1532,Z6094,Z1532,Z1532⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3184 u64 64),Z7508,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z999,(R (R Z5016 u12 12) u76 76),Z999,Z999⟩,⟨(R u107 Z1827 107),(R Z6458 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7140 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,Z7663,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7695,(R u65 Z28 65)⟩,⟨Z1026,(R (R Z5044 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1886,(R Z6580 u94 94),Z1886,Z1886⟩,⟨Z2667,Z7191,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4082 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1206 23),Z5207,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2082,(R (R Z6805 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2856,(R Z7333 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z401,Z4616,Z401,Z401⟩,⟨Z1357,Z5774,Z1357,Z1357⟩,⟨(R u107 Z2274 107),(R Z6930 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7432,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z813,(R (R (R Z4905 u12 12) u76 76) u78 78),Z813,Z813⟩,⟨(R u93 Z1602 93),(R Z6238 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2508 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7572,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R (R Z7765 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5064 u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u102 Z1980 102),Z6694,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u113 Z2712 113),(R Z7248 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4115 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1246,Z5299,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),(R Z7357 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4744 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1426,Z5858,Z1426,Z1426⟩,⟨(R u109 Z2319 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,(R Z7457 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4931 u12 12) u76 76),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1657,Z6304,Z1657,Z1657⟩,⟨(R u49 Z2526 49),Z7083,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R Z7603 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7791 u94 94),(R u65 Z125 65)⟩,⟨(R u22 Z1111 22),(R Z5118 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2006,(R Z6732 u16 16),Z2006,Z2006⟩,⟨Z2771,(R Z7296 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u87 87),(R Z4176 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1308,Z5410,Z1308,Z1308⟩,⟨(R u43 Z2213 43),Z6870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2958,(R Z7385 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z657 109),Z4781,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1506 93),Z6048,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2339 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7484,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z986 u91 91),(R (R Z4981 u12 12) u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1756 u38 38),Z6404,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2558 113),Z7112,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,Z7646,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z179,(R (R Z3976 u12 12) u76 76),Z7834,Z179⟩,⟨(R u23 Z1159 23),(R Z5161 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2055,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2055,Z2055⟩,⟨Z2830,(R Z7316 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z384,Z4458,Z384,Z384⟩,⟨Z1324,Z5636,Z1324,Z1324⟩,⟨(R u107 Z2236 107),(R Z6901 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2985,Z7411,Z2985,Z2985⟩⟩,⟨⟨(R Z749 u16 16),Z4859,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u22 Z1536 22),(R Z6108 u16 16),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R Z2456 u64 64),Z7017,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7526,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z1003,(R (R Z5020 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1837,Z6472,Z1837,Z1837⟩,⟨Z2645,Z7149,Z2645,Z2645⟩,⟨Z3639,Z7669,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,Z7727,(R u65 Z32 65)⟩,⟨Z1030,(R (R Z5048 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1890,(R Z6592 u94 94),Z1890,Z1890⟩,⟨Z2672,(R (R Z7201 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4096 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1210 23),Z5244,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u102 Z2086 102),Z6812,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2864 u64 64),(R Z7337 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z405,Z4692,Z405,Z405⟩,⟨(R u27 Z1362 27),Z5783,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2299 45),Z6934,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),Z7442,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1625,(R (R Z6258 u16 16) u94 94),Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R Z7056 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,Z7576,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u65 Z66 65)⟩,⟨(R u22 Z1099 22),(R Z5070 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z1984 102),(R (R Z6710 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2719 113),(R Z7257 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,(R (R Z4119 u12 12) u76 76),Z328,Z328⟩,⟨(R (R Z1250 u86 86) u87 87),Z5309,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2175,(R (R Z6847 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2891 u128 128),(R (R Z7362 u16 16) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4748 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,Z5866,Z1450,Z1450⟩,⟨(R u109 Z2323 109),Z6965,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u128 128),Z7463,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4935 u12 12) u76 76),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6328,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2530 49),Z7095,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z7613,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R (R (R Z7796 u64 64) u94 94) u128 128),(R u65 Z130 65)⟩,⟨(R u22 Z1115 22),(R Z5125 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2021,(R Z6739 u94 94),Z2021,Z2021⟩,⟨(R Z2782 u86 86),(R Z7302 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z357,(R Z4184 u78 78),Z357,Z357⟩,⟨Z1312,Z5414,Z1312,Z1312⟩,⟨(R u43 Z2223 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4790,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z6068 u94 94),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7489,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z991,(R (R Z4986 u12 12) u76 76),Z991,Z991⟩,⟨(R u102 Z1774 102),Z6428,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2579 49),Z7116,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7653 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4012,(R (R Z7841 u64 64) u128 128),(R Z189 u76 76)⟩,⟨(R u23 Z1164 23),(R Z5173 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2059,Z6783,Z2059,Z2059⟩,⟨(R Z2837 u87 87),(R Z7320 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z389,Z4568,Z389,Z389⟩,⟨Z1335,Z5646,Z1335,Z1335⟩,⟨(R u107 Z2241 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2989,Z7417,Z2989,Z2989⟩⟩,⟨⟨Z753,Z4867,Z753,Z753⟩,⟨Z1572,(R Z6134 u94 94),Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),Z7023,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R Z7532 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1007,(R (R Z5025 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1850,Z6480,Z1850,Z1850⟩,⟨Z2651,Z7163,Z2651,Z2651⟩,⟨Z3680,Z7675,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35683 ok35683)
