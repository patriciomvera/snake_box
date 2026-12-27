import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s21769 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371756720948718764056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 140748628820006) (lf 127554490237064) (lf 127554490237064)) (lf 8855446076609906966728) (lf 17248919773)) (node (node (lf 13624270987) (lf 113260301500446) (lf 13624270987) (lf 13624270987)) (lf 134702591025317) (lf 1007691) (lf 3211559)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 4362592313) (lf 8929278100447367282850) (lf 3178869)) (node (node (lf 837756402512576650) (lf 936836692819181580) (lf 837756402512576650) (lf 837756402512576650)) (lf 100344827939109294114897932) (lf 140203907735759) (lf 13691805772))) (node (node (node (lf 872488965) (lf 9371900836136794882072) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 140751447654448) (lf 95119165653132) (lf 95119165653132)) (lf 134704470204565) (lf 141304358953199)) (node (node (lf 918813498284261508) (lf 12081004596) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362543129) (lf 1810525) (lf 3440961)) (node (node (lf 99516071190661) (lf 116561118134336) (lf 99516071190661) (lf 99516071190661)) (lf 1630403) (lf 15638257831) (lf 10939924496)) (node (node (lf 106113677910169) (lf 8781587005880947834894) (lf 106113677910169) (lf 106113677910169)) (lf 113813078204559) (lf 13577312605488510992464) (lf 711647907975233552))) (node (node (node (lf 1006706695) (lf 864790088797028380) (lf 1006706695) (lf 1006706695)) (lf 130853293572238) (lf 1777875) (lf 141303419248833)) (node (node (lf 13892706443) (lf 1080977171810222158) (lf 13892706443) (lf 13892706443)) (lf 1126004372998078618) (lf 778271) (lf 3457359)) (node (node (lf 10671546515) (lf 123159127523406) (lf 10671546515) (lf 10671546515)) (lf 6912811079) (lf 7449960523) (lf 954870333990141982)) (node (node (lf 352291) (lf 7674728321559367811092) (lf 352291) (lf 352291)) (lf 53331750412305) (lf 16846315699) (lf 8855301925681393827856))) (node (node (node (lf 84122371432581) (lf 837764099294576670) (lf 84122371432581) (lf 84122371432581)) (lf 3825639475) (lf 5973385241) (lf 3490073)) (node (node (lf 10035389090457605750796) (lf 112162266251316) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4228341791) (lf 9445746397716005191840) (lf 3375457)) (node (node (lf 7969822186296669536392) (lf 140752455090226) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8560262142083443753096) (lf 16175177957) (lf 13087703092)) (node (node (lf 1368103) (lf 1071964474192019524) (lf 1368103) (lf 1368103)) (lf 123709085573321) (lf 2056315) (lf 6862900447727854010392)))) (node (node (node (node (lf 1335429) (lf 7822257240352062128152) (lf 1335429) (lf 1335429)) (node (lf 1342130966965346338) (lf 936842186350526506) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 8855446076609772716176) (lf 140754267570396)) (node (node (lf 1155085) (lf 9371900839435329765406) (lf 1155085) (lf 1155085)) (lf 1098979476296319124) (lf 1810635) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 7822320312737077985344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691389089) (lf 15906709733) (lf 3187075)) (node (node (lf 10551960965571011592206) (lf 140746883989516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8707854109071898132676) (lf 17114718443) (lf 14228414548))) (node (node (node (lf 4630814725) (lf 900806791724777500) (lf 4630814725) (lf 4630814725)) (node (lf 12819194023) (lf 1153055656971763762) (lf 12819194023) (lf 12819194023)) (lf 9003002017000365523092) (lf 9445881521099197104318)) (node (node (lf 1171471) (lf 927843789363068986) (lf 1171471) (lf 1171471)) (lf 12416622745) (lf 6241820749) (lf 3260741)) (node (node (lf 810731505810817156) (lf 139650862661696) (lf 810731505810817156) (lf 810731505810817156)) (lf 97926681079912863791333380) (lf 16577781927) (lf 107213927677976)) (node (node (lf 123708011454623) (lf 1071944682177413140) (lf 123708011454623) (lf 123708011454623)) (lf 8781650092566125297806) (lf 132507192107217) (lf 6862900443329807499280))) (node (node (node (lf 1122313) (lf 12885426204) (lf 1122313) (lf 1122313)) (lf 167130062790672) (lf 1777815) (lf 3547567)) (node (node (lf 13892837519) (lf 1080980470345105492) (lf 13892837519) (lf 13892837519)) (lf 4362559541) (lf 1826975) (lf 3424597)) (node (node (lf 31337759285257) (lf 123159530176596) (lf 31337759285257) (lf 31337759285257)) (lf 15503843527) (lf 16846282987) (lf 1144021518340046878)) (node (node (lf 1400995) (lf 101165807632432) (lf 1400995) (lf 1400995)) (lf 44535388905489) (lf 16443662549) (lf 113259361976336))) (node (node (node (lf 13490004101) (lf 6862999530218191224862) (lf 13490004101) (lf 13490004101)) (lf 3825639461) (lf 15101272277) (lf 3440925)) (node (node (lf 88520417992845) (lf 9371900851529957670964) (lf 88520417992845) (lf 88520417992845)) (lf 12953575611) (lf 876645) (lf 3490145)) (node (node (lf 2080612379) (lf 1152998479547695112) (lf 2080612379) (lf 2080612379)) (lf 15772262603) (lf 15906676941) (lf 13087752250)) (node (node (lf 15503515783) (lf 1153012775078117412) (lf 15503515783) (lf 15503515783)) (lf 123709085573265) (lf 2089211) (lf 837764098891923480)))) (node (node (node (node (lf 1597575) (lf 7822284261949826400280) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 140749836845104) (lf 15772000427) (lf 15772000427)) (lf 1990867) (lf 2089087)) (node (node (lf 95117487743115) (lf 139648580960286) (lf 95117487743115) (lf 95117487743115)) (lf 11437512784544570687526) (lf 2056415) (lf 3359031)) (node (node (lf 46731190542357) (lf 8265060184905422045248) (lf 46731190542357) (lf 46731190542357)) (lf 106115624272032) (lf 15906676933) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 1071944681774759950) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8707854109071898083468) (lf 17114718415) (lf 16107462768))) (node (node (node (lf 13221568645) (lf 10603446300) (lf 13221568645) (lf 13221568645)) (node (lf 16040583339) (lf 1153035866567475262) (lf 16040583339) (lf 16040583339)) (lf 974937) (lf 17249067233)) (node (node (lf 9731956875) (lf 1144016571477246010) (lf 9731956875) (lf 9731956875)) (lf 3959840795) (lf 15101305037) (lf 3375437)) (node (node (lf 954862087250813060) (lf 131954818023496) (lf 954862087250813060) (lf 954862087250813060)) (lf 117111478853765) (lf 132506789404873) (lf 11544059932)) (node (node (lf 123708011454609) (lf 9002749779680795328532) (lf 123708011454609) (lf 123708011454609)) (lf 44535523156041) (lf 1153054011731837136) (lf 11543904272))) (node (node (node (lf 9739988966106397196292) (lf 13825064988) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 92487031319405306755432466) (lf 1826967) (lf 3195149)) (node (node (lf 26939175854093) (lf 16107536496) (lf 26939175854093) (lf 26939175854093)) (lf 173727132631092) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 84628054252196339615170568) (lf 139652204838996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 57729259970569) (lf 15772246187) (lf 112163273670732)) (node (node (lf 1315106069256880132) (lf 130852622024752) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 62128917192777) (lf 16443416757) (lf 131951059927056))) (node (node (node (lf 13490135177) (lf 8264979101420431556638) (lf 13490135177) (lf 13490135177)) (lf 7852171301) (lf 15101272217) (lf 3440927)) (node (node (lf 114909770817677) (lf 105565599039546) (lf 114909770817677) (lf 114909770817677)) (lf 17114341567) (lf 1876163) (lf 3195235)) (node (node (lf 2080595987) (lf 936836692550746120) (lf 2080595987) (lf 2080595987)) (lf 8634004080183119200394) (lf 1957999) (lf 13087801408)) (node (node (lf 15637880999) (lf 936838887815643172) (lf 15637880999) (lf 15637880999)) (lf 114912724066449) (lf 17114816755) (lf 11543969816)))) (node (node (node (node (lf 1335443) (lf 113259898847256) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 140750239547440) (lf 95119232770189) (lf 95119232770189)) (lf 102762089264516544363790356) (lf 14093884494345342271550)) (node (node (lf 112709673787525) (lf 927840490828185652) (lf 112709673787525) (lf 112709673787525)) (lf 11437512784544167936022) (lf 2056395) (lf 3277117)) (node (node (lf 83418980840616371454885892) (lf 8265069192104676802624) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 140750441873568) (lf 15369543845) (lf 3506559)) (node (node (lf 8191210140627843104910) (lf 1153022669206519822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100948774286038799349235726) (lf 62129856946257) (lf 5829855753602429288464))) (node (node (node (lf 11074183301) (lf 113261241024540) (lf 11074183301) (lf 11074183301)) (lf 16040386703) (lf 974919) (lf 141304358772929)) (node (node (lf 113810124972175) (lf 13423181896) (lf 113810124972175) (lf 113810124972175)) (lf 105015911211163) (lf 1810637) (lf 3539277)) (node (node (lf 253975) (lf 123158993305676) (lf 253975) (lf 253975)) (lf 8412670170696942895236) (lf 15638241481) (lf 1597468)) (node (node (lf 1008911880453079184) (lf 7010564470111323176980) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 53331750412361) (lf 7852679219) (lf 7379562399781945344016))) (node (node (node (lf 9731907719) (lf 15033171996) (lf 9731907719) (lf 9731907719)) (lf 1089973376486105250) (lf 9076798002143725928598) (lf 3277077)) (node (node (lf 44533509398543) (lf 102266661453876) (lf 44533509398543) (lf 44533509398543)) (lf 69823350956091) (lf 123709890896033) (lf 3391835)) (node (node (lf 101715631349909) (lf 140746884276236) (lf 101715631349909) (lf 101715631349909)) (lf 7969930299079227113608) (lf 62129722662989) (lf 1597612)) (node (node (lf 12148056197) (lf 855785095008075832) (lf 12148056197) (lf 12148056197)) (lf 114912858317001) (lf 1040503) (lf 810731499300290584))) (node (node (node (lf 9597722763) (lf 7822284265248361283614) (lf 9597722763) (lf 9597722763)) (lf 134702591025331) (lf 1007709) (lf 3178789)) (node (node (lf 936836693155233932) (lf 8265096210403906191418) (lf 936836693155233932) (lf 936836693155233932)) (lf 140200551866527) (lf 1892515) (lf 3408241)) (node (node (lf 10671579275) (lf 7674485122781442850828) (lf 10671579275) (lf 10671579275)) (lf 100344827939109294114947140) (lf 16175194347) (lf 13423108168)) (node (node (lf 15637717129) (lf 9002839860469435924516) (lf 15637717129) (lf 15637717129)) (lf 132506252353737) (lf 16846250171) (lf 7527082313574408159256))))) (node (node (node (node (node (lf 1106053) (lf 7084387477402337886232) (lf 1106053) (lf 1106053)) (node (lf 1044936279761125512) (lf 1153022670817132582) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8855378520966094717072) (lf 16443613405)) (node (node (lf 11476885643) (lf 8265096195010743402526) (lf 11476885643) (lf 11476885643)) (lf 134702591025301) (lf 614427) (lf 3162411)) (node (node (lf 10403094675) (lf 9371954898024021098554) (lf 10403094675) (lf 10403094675)) (lf 4362592305) (lf 7852564549) (lf 3277173)) (node (node (lf 1946329101) (lf 140748226920460) (lf 1946329101) (lf 1946329101)) (lf 130305886871749) (lf 17114734831) (lf 13826023502))) (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303844) (lf 140753863868464) (lf 129753983303844) (lf 129753983303844)) (lf 9003002018649834406084) (lf 141304358887615)) (node (node (lf 918828891648401546) (lf 1144013272942362676) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737953542169) (lf 6510321749) (lf 3473729)) (node (node (lf 117108257235077) (lf 8855446067257749012544) (lf 117108257235077) (lf 117108257235077)) (lf 1663171) (lf 16577847527) (lf 13087408144)) (node (node (lf 123705863954585) (lf 8781695092272004923406) (lf 123705863954585) (lf 123705863954585)) (lf 131405532717199) (lf 13577312605488510795824) (lf 9663905808))) (node (node (node (lf 2617319431) (lf 12080021532) (lf 2617319431) (lf 2617319431)) (lf 130854635782286) (lf 1827033) (lf 1157564758318907584)) (node (node (lf 10671480967) (lf 13825835086) (lf 10671480967) (lf 10671480967)) (lf 1126004372998013082) (lf 1843423) (lf 3539279)) (node (node (lf 10671546503) (lf 131955220676686) (lf 10671546503) (lf 10671546503)) (lf 13893181639) (lf 7449960491) (lf 10940039198)) (node (node (lf 417827) (lf 1153035863748902932) (lf 417827) (lf 417827)) (lf 62127843434513) (lf 9224480056519836713138) (lf 105562780467216))) (node (node (node (lf 9731907717) (lf 954857689606422558) (lf 9731907717) (lf 9731907717)) (lf 3557187621) (lf 6510288969) (lf 3522841)) (node (node (lf 10035389090457605750792) (lf 113261777895476) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8523341883) (lf 9445746397716005126304) (lf 3408225)) (node (node (lf 7969822190145161576584) (lf 936853181668393022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1663051) (lf 16175177933) (lf 12482723875)) (node (node (lf 1324114368157466630) (lf 140750643003460) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 132505178595529) (lf 8523833459) (lf 7822131139562495524888)))) (node (node (node (node (lf 1597573) (lf 8264979098121896673304) (lf 1597573) (lf 1597573)) (node (lf 1342130965958639626) (lf 140748897255466) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 696403) (lf 140754267504860)) (node (node (lf 15944059559941) (lf 123155906297886) (lf 15944059559941) (lf 15944059559941)) (lf 1098977826827436180) (lf 2056413) (lf 3309873)) (node (node (lf 1220629) (lf 8265042170506912530496) (lf 1220629) (lf 1220629)) (lf 141300197744825) (lf 16443580645) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 1153025967607234572) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8117504253868195217548) (lf 140203773452495) (lf 14228676692))) (node (node (node (lf 9463472261) (lf 918821190502694940) (lf 9463472261) (lf 9463472261)) (node (lf 11476983951) (lf 1153025970560024632) (lf 11476983951) (lf 11476983951)) (lf 729171) (lf 9445881518900173848766)) (node (node (lf 17043571204103) (lf 954865387127341114) (lf 17043571204103) (lf 17043571204103)) (lf 12953526425) (lf 6241820701) (lf 3342661)) (node (node (lf 954846693886673028) (lf 112163608428616) (lf 954846693886673028) (lf 954846693886673028)) (lf 117111747322053) (lf 15503777959) (lf 837759151089598488)) (node (node (lf 106113677861009) (lf 140748226986004) (lf 106113677861009) (lf 106113677861009)) (lf 8781650092566125265038) (lf 132507057856721) (lf 8264852992934283558928))) (node (node (node (lf 13745036271623) (lf 13422362652) (lf 13745036271623) (lf 13745036271623)) (lf 1369155863667154960) (lf 1728711) (lf 3178761)) (node (node (lf 7600770206283894702214) (lf 14228488276) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4362559517) (lf 1843297) (lf 3473749)) (node (node (lf 10330428896601853558792) (lf 9371954912317672259668) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 13893165191) (lf 16040943819) (lf 98967590559796)) (node (node (lf 1466531) (lf 104464342564912) (lf 1466531) (lf 1466531)) (lf 62128917192781) (lf 16443662517) (lf 116557896908816))) (node (node (node (lf 10268844169) (lf 7822230222052832739358) (lf 10268844169) (lf 10268844169)) (lf 3825639445) (lf 14564368585) (lf 3522845)) (node (node (lf 88520417992841) (lf 123157382692916) (lf 88520417992841) (lf 88520417992841)) (lf 106115691405471) (lf 876647) (lf 3514795)) (node (node (lf 1946378259) (lf 720654014831771656) (lf 1946378259) (lf 1946378259)) (lf 13758980235) (lf 15906676909) (lf 954868685058244672)) (node (node (lf 12416508069) (lf 1153014974101405732) (lf 12416508069) (lf 12416508069)) (lf 132505178595473) (lf 2056435) (lf 927836091439497240)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 936853181466918960) (lf 12550758539) (lf 12550758539)) (lf 1728659) (lf 14093884496544902529118)) (node (node (lf 112709673787531) (lf 837768498280611892) (lf 112709673787531) (lf 112709673787531)) (lf 11437512784544570687510) (lf 1826971) (lf 3424567)) (node (node (lf 46732801155093) (lf 8855355995265201438784) (lf 46732801155093) (lf 46732801155093)) (lf 140750441922744) (lf 15906676901) (lf 3408255)) (node (node (lf 105014032031895) (lf 140748226936846) (lf 105014032031895) (lf 105014032031895)) (lf 1695823) (lf 9372026984762366017742) (lf 16107724912))) (node (node (node (lf 10000375941) (lf 98967589650460) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 1153049060707205182) (lf 16040419471) (lf 16040419471)) (lf 729111) (lf 17249067201)) (node (node (lf 87420906365063) (lf 12886310976) (lf 87420906365063) (lf 87420906365063)) (lf 8254873651) (lf 1843421) (lf 3391821)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 117111747289221) (lf 16175145191) (lf 13087637532)) (node (node (lf 864779649745617040) (lf 1153011674492731412) (lf 864779649745617040) (lf 864779649745617040)) (lf 53331750412365) (lf 1153054011731804368) (lf 1144008873016803344))) (node (node (node (lf 9740205138888510980100) (lf 1080980466318344220) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 102816485367955) (lf 2023623) (lf 3375377)) (node (node (lf 44531361898509) (lf 1144046258291196016) (lf 44531361898509) (lf 44531361898509)) (lf 1564735) (lf 1585320401457348696) (lf 3490135)) (node (node (lf 10330573028832560988168) (lf 131956428636256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 99135754527527676485877828) (lf 9224444023324234301610) (lf 123158389948512)) (node (node (lf 10773348927598900822020) (lf 134151156957232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 53331750363153) (lf 1103514964915290292) (lf 139647641436176))) (node (node (node (lf 7379382255801213173892) (lf 102265185058846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7852171285) (lf 14564270233) (lf 3473695)) (node (node (lf 114909770817673) (lf 109963645616186) (lf 114909770817673) (lf 114909770817673)) (lf 140200686117023) (lf 1876131) (lf 3342691)) (node (node (lf 2080595979) (lf 1071944681372106760) (lf 2080595979) (lf 2080595979)) (lf 1679437) (lf 69826572574823) (lf 918844288233209928)) (node (node (lf 15637733513) (lf 140748494602276) (lf 15637733513) (lf 15637733513)) (lf 132506252353741) (lf 17114816747) (lf 6862999526919656341528)))) (node (node (node (node (lf 1597587) (lf 8265096191712208519192) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 140750642249776) (lf 130303739125925) (lf 130303739125925)) (lf 102762974726248130400632852) (lf 115457101795695841518534718)) (node (node (lf 112711552868493) (lf 954862088592457780) (lf 112711552868493) (lf 112711552868493)) (lf 1515577) (lf 1663131) (lf 3350935)) (node (node (lf 99516071190675) (lf 8855365002464456196160) (lf 99516071190675) (lf 99516071190675)) (lf 565315) (lf 7449927719) (lf 3539327)) (node (node (lf 8191210140627843072142) (lf 7674701296663068655630) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100949364644900102929465358) (lf 62129856946225) (lf 6641512492847125954576))) (node (node (node (lf 13221666949) (lf 123156845821980) (lf 13221666949) (lf 13221666949)) (lf 16040583311) (lf 581655) (lf 17248952545)) (node (node (lf 13892722831) (lf 1144024268058640456) (lf 13892722831) (lf 13892722831)) (lf 138001528610987) (lf 794719) (lf 3359055)) (node (node (lf 10268893331) (lf 131955086458956) (lf 10268893331) (lf 10268893331)) (lf 8412670172895966150788) (lf 16175145161) (lf 139651063988252)) (node (node (lf 1008911880453030032) (lf 1153019371074240532) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 62127843434569) (lf 16577896691) (lf 7527136352371890192400))) (node (node (node (lf 110510650499207) (lf 16107044892) (lf 110510650499207) (lf 110510650499207)) (lf 1089970077883973778) (lf 1777753) (lf 3375385)) (node (node (lf 26939175837705) (lf 7822284277342989189172) (lf 26939175837705) (lf 26939175837705)) (lf 4362592287) (lf 141302345375905) (lf 3440987)) (node (node (lf 6789122479188201341064) (lf 17181179987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8560226109437932765320) (lf 16175177963) (lf 12080021539)) (node (node (lf 15369412773) (lf 140749837697080) (lf 15369412773) (lf 15369412773)) (lf 123709085573325) (lf 17114783987) (lf 954846689523630104))) (node (node (node (lf 10403029131) (lf 105563719991326) (lf 10403029131) (lf 10403029131)) (lf 99517816152213) (lf 761883) (lf 3227941)) (node (node (lf 936836693155233928) (lf 8855392020763685584954) (lf 936836693155233928) (lf 936836693155233928)) (lf 17114325151) (lf 1990891) (lf 3457393)) (node (node (lf 12550660251) (lf 8781289767206029213708) (lf 12550660251) (lf 12550660251)) (lf 100344237589254090412032012) (lf 140203907735783) (lf 13423370312)) (node (node (lf 15637880969) (lf 1153022670682914852) (lf 15637880969) (lf 15637880969)) (lf 123709085524113) (lf 17249034485) (lf 7822230218754297856024))))) (node (node (node (node (node (lf 1138821) (lf 7379535382582227583000) (lf 1138821) (lf 1138821)) (node (lf 127555698213000) (lf 1153051258119880742) (lf 127555698213000) (lf 127555698213000)) (lf 8855446076609906966672) (lf 1153058959936815324)) (node (node (lf 13624500363) (lf 8855392005370522796062) (lf 13624500363) (lf 13624500363)) (lf 828761849185206420) (lf 1007643) (lf 3195179)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 4362543153) (lf 7852564517) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 1153014972490792972) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130306155323589) (lf 16175194319) (lf 1008922875703066708))) (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 1153022671622438962) (lf 129753983303820) (lf 129753983303820)) (lf 8117540287063797563540) (lf 9445881521099734106334)) (node (node (lf 918828891447050372) (lf 900822191598796858) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953526453) (lf 6510321741) (lf 3522881)) (node (node (lf 117110136316053) (lf 123158187999296) (lf 117110136316053) (lf 117110136316053)) (lf 1613893) (lf 16040911047) (lf 1144021517400522768)) (node (node (lf 106113677910161) (lf 87970862727188) (lf 106113677910161) (lf 106113677910161)) (lf 8781650092566125297862) (lf 13577312604388730732592) (lf 1143993478645252112))) (node (node (node (lf 2617368583) (lf 1008908577555300380) (lf 2617368583) (lf 2617368583)) (lf 130854635749518) (lf 1777863) (lf 3260675)) (node (node (lf 113810124955783) (lf 1144027566593523790) (lf 113810124955783) (lf 113810124955783)) (lf 1126002723126591642) (lf 1827023) (lf 3375445)) (node (node (lf 711652314142883974) (lf 139651802185806) (lf 711652314142883974) (lf 711652314142883974)) (lf 15503794375) (lf 16040960235) (lf 13087522846)) (node (node (lf 1351843) (lf 828752502127525924) (lf 1351843) (lf 1351843)) (lf 53331750395977) (lf 2007157) (lf 109960827043856))) (node (node (node (lf 110510650499205) (lf 1008900885134966814) (lf 110510650499205) (lf 110510650499205)) (lf 3557187605) (lf 6510288921) (lf 3375389)) (node (node (lf 10035389090457605734408) (lf 8265096207105371308084) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 69823216705567) (lf 9445746397715736690848) (lf 3440993)) (node (node (lf 7969822190145161560200) (lf 720652915320127496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5302231115) (lf 16175177901) (lf 12483584058)) (node (node (lf 1368199) (lf 1071984265401319528) (lf 1368199) (lf 1368199)) (lf 114912858284177) (lf 8523833451) (lf 86871619387416)))) (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1153022671085568042) (lf 12550774955) (lf 12550774955)) (lf 1745107) (lf 137455329968348)) (node (node (lf 42333143965709) (lf 9371954882630858309662) (lf 42333143965709) (lf 42333143965709)) (lf 1098979476296204436) (lf 1810587) (lf 3162419)) (node (node (lf 15944596496403) (lf 8855337980866691924032) (lf 15944596496403) (lf 15944596496403)) (lf 141300197744801) (lf 15638241477) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 87970460073998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8707854109071898132620) (lf 17114718439) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 927828389891653660) (lf 10000343173) (lf 10000343173)) (node (lf 16040419495) (lf 8560226103384309628990) (lf 16040419495) (lf 16040419495)) (lf 778329) (lf 9408965512754617893054)) (node (node (lf 43432789811215) (lf 1008908582655885370) (lf 43432789811215) (lf 43432789811215)) (lf 105565532881048) (lf 6241755165) (lf 3408201)) (node (node (lf 954862087250813074) (lf 116561655005256) (lf 954862087250813074) (lf 954862087250813074)) (lf 112713432342661) (lf 9076870068535266164902) (lf 10939990040)) (node (node (lf 123705863905425) (lf 6789140490831622602772) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092016033906830) (lf 1153054011731837160) (lf 86871082516496))) (node (node (node (lf 13745036271621) (lf 954875276826345500) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 2023635) (lf 3211529)) (node (node (lf 1187857) (lf 15033794656) (lf 1187857) (lf 1187857)) (lf 3959857181) (lf 53332555800657) (lf 3539285)) (node (node (lf 10330573011789929414664) (lf 131955623329876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1646665) (lf 16040943787) (lf 102266125443130)) (node (node (lf 1315079680977813508) (lf 107762877497392) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 53331750395921) (lf 16443547861) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 98966650126366) (lf 110511187435657) (lf 110511187435657)) (lf 7852204085) (lf 14564368537) (lf 3359007)) (node (node (lf 114909770817679) (lf 131953475846196) (lf 114909770817679) (lf 114909770817679)) (lf 140200686117051) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 1946378251) (lf 8781289765007005958152) (lf 1946378251) (lf 1946378251)) (lf 15772278987) (lf 15906480301) (lf 954870336271843392)) (node (node (lf 11208532105) (lf 828752495148138532) (lf 11208532105) (lf 11208532105)) (lf 123709085556937) (lf 2056427) (lf 954857689203769368)))) (node (node (node (node (lf 1335435) (lf 109961363914776) (lf 1335435) (lf 1335435)) (node (lf 15772115115) (lf 1062953972912341040) (lf 15772115115) (lf 15772115115)) (lf 1744981) (lf 14093884496544902398014)) (node (node (lf 112711552835723) (lf 900818893063913524) (lf 112711552835723) (lf 112711552835723)) (lf 11437512781245633052694) (lf 1728715) (lf 3506487)) (node (node (lf 46731190509573) (lf 112163071557696) (lf 46731190509573) (lf 46731190509573)) (lf 140750441922720) (lf 16443547845) (lf 3441023)) (node (node (lf 8191075032088930599054) (lf 1153011674090078222) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 61028331806735) (lf 1974385) (lf 17046986878))) (node (node (node (lf 11074117765) (lf 102266124582940) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 1153035866970128452) (lf 12819161231) (lf 12819161231)) (lf 680007) (lf 141304358904033)) (node (node (lf 9731956871) (lf 918844286689706056) (lf 9731956871) (lf 9731956871)) (lf 105015911276715) (lf 14832804045) (lf 3457357)) (node (node (lf 2080579607) (lf 113263388508236) (lf 2080579607) (lf 2080579607)) (lf 8412670172896167502018) (lf 15638257865) (lf 107214866432028)) (node (node (lf 1008894837821472912) (lf 936830091722620948) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 62127843434573) (lf 1153054011597586640) (lf 98965710602256))) (node (node (node (lf 9740205143286557491204) (lf 14227767324) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 133603213615283) (lf 1630359) (lf 3457297)) (node (node (lf 26939175854089) (lf 17047060606) (lf 26939175854089) (lf 26939175854089)) (lf 4362592315) (lf 1585320401457348688) (lf 3539287)) (node (node (lf 10330573028832560971784) (lf 139653010145376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 128107132035269) (lf 1941613) (lf 1409059)) (node (node (lf 12148121765) (lf 17181179952) (lf 12148121765) (lf 12148121765)) (lf 62127843385361) (lf 2023543) (lf 711652306021744664))) (node (node (node (lf 1006739467) (lf 7379562407478526738462) (lf 1006739467) (lf 1006739467)) (lf 101716973740197) (lf 778333) (lf 3490079)) (node (node (lf 720655664502898824) (lf 112162668904506) (lf 720655664502898824) (lf 720655664502898824)) (lf 12819325087) (lf 1990887) (lf 3285391)) (node (node (lf 3959676955) (lf 1153025967338799112) (lf 3959676955) (lf 3959676955)) (lf 59928551710789) (lf 69826572574799) (lf 927851487487967304)) (node (node (lf 12416491657) (lf 1153019372147982372) (lf 12416491657) (lf 12416491657)) (lf 123709085556881) (lf 17114816699) (lf 7084360455804573614104)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855392002071987912728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 1071971067906097200) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726246480931749908) (lf 141304358985975)) (node (node (lf 112711552835717) (lf 1008905284121002036) (lf 112711552835717) (lf 112711552835717)) (lf 4362543157) (lf 2056347) (lf 3375425)) (node (node (lf 117108257235091) (lf 113262583201856) (lf 117108257235091) (lf 117108257235091)) (lf 581699) (lf 6912794663) (lf 94568939913232)) (node (node (lf 8191210140077751713934) (lf 1153025967741452302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100949364644900102929432590) (lf 62129856913457) (lf 6862873421732043227152))) (node (node (node (lf 13221798021) (lf 131952938975260) (lf 13221798021) (lf 13221798021)) (lf 104465014505614) (lf 974871) (lf 17248952513)) (node (node (lf 10671480971) (lf 13691617356) (lf 10671480971) (lf 10671480971)) (lf 855786745484361882) (lf 778319) (lf 3408207)) (node (node (lf 10671562903) (lf 139651667968076) (lf 10671562903) (lf 10671562903)) (lf 1630279) (lf 1080992019110461640) (lf 107213927727134)) (node (node (lf 303139) (lf 9002839851673342902292) (lf 303139) (lf 303139)) (lf 44535523123217) (lf 16443662515) (lf 7600923328666862616592))) (node (node (node (lf 10268778631) (lf 17046683676) (lf 10268778631) (lf 10268778631)) (lf 1089973376418857106) (lf 6510288981) (lf 3408153)) (node (node (lf 44531361882121) (lf 105565196386356) (lf 44531361882121) (lf 44531361882121)) (lf 8523358271) (lf 9445746397716005191888) (lf 3490139)) (node (node (lf 7969714099905612644488) (lf 17181179999) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8560262138234951729288) (lf 15906726093) (lf 12080930868)) (node (node (lf 99517413499013) (lf 1044939577892864062) (lf 99517413499013) (lf 99517413499013)) (lf 132505178595533) (lf 17114783975) (lf 10200776728))) (node (node (node (lf 11476770955) (lf 109961766567966) (lf 11476770955) (lf 11476770955)) (lf 134702322573477) (lf 680011) (lf 3326245)) (node (node (lf 936836693155217544) (lf 116560715481146) (lf 936836693155217544) (lf 936836693155217544)) (lf 1144019871287689374) (lf 1925315) (lf 3482023)) (node (node (lf 12550627475) (lf 1152999579327774732) (lf 12550627475) (lf 12550627475)) (lf 100344827885064449117683724) (lf 132507192058063) (lf 927853686511222860)) (node (node (lf 101166211170440) (lf 1153025969217847332) (lf 101166211170440) (lf 101166211170440)) (lf 132505178546321) (lf 16846332141) (lf 8855247886883911794712))))) (node (node (node (node (node (lf 1204357) (lf 7527109335172172431384) (lf 1204357) (lf 1204357)) (node (lf 127555698196616) (lf 1153052357631524902) (lf 127555698196616) (lf 127555698196616)) (lf 8855446076609906933904) (lf 140754267570412)) (node (node (lf 7453250302387237781643) (lf 116558836432926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1098979476296319140) (lf 104576584825608356753915930) (lf 3178801)) (node (node (lf 12013756563) (lf 139650460008506) (lf 12013756563) (lf 12013756563)) (lf 1441187619047669808) (lf 6778560549) (lf 3449251)) (node (node (lf 1302559) (lf 936825693676109836) (lf 1302559) (lf 1302559)) (lf 130305886822541) (lf 140203773485263) (lf 1008922877850550356))) (node (node (node (lf 2483134469) (lf 139648178307096) (lf 2483134469) (lf 2483134469)) (node (lf 129753983254668) (lf 1153025970157371442) (lf 129753983254668) (lf 129753983254668)) (lf 9003002018649834406036) (lf 9445881521099733975230)) (node (node (lf 918828891648401540) (lf 918836590108311610) (lf 918828891648401540) (lf 918828891648401540)) (lf 106115288703129) (lf 6510321693) (lf 3547567)) (node (node (lf 117110136283269) (lf 131954281152576) (lf 117110136283269) (lf 117110136283269)) (lf 46734412161093) (lf 16040911015) (lf 107212584484888)) (node (node (lf 123705863954577) (lf 828750302298963988) (lf 123705863954577) (lf 123705863954577)) (lf 8191291231262545068174) (lf 132507192107241) (lf 6641539514444890226704))) (node (node (node (lf 7305658333200028598407) (lf 12482723868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 2023641) (lf 3350935)) (node (node (lf 13892706439) (lf 1008922876307046484) (lf 13892706439) (lf 13892706439)) (lf 9224227823600260169882) (lf 2089183) (lf 3391829)) (node (node (lf 1253401) (lf 8855446078252865290324) (lf 1253401) (lf 1253401)) (lf 13490512007) (lf 15906726059) (lf 1144003926154002462)) (node (node (lf 1368227) (lf 855774099891798052) (lf 1368227) (lf 1368227)) (lf 62127843418185) (lf 1675403390463279156) (lf 112159850332176))) (node (node (node (lf 10268778629) (lf 11544018974) (lf 10268778629) (lf 10268778629)) (lf 7852171315) (lf 5973286937) (lf 3391773)) (node (node (lf 79724190736521) (lf 116560312827956) (lf 79724190736521) (lf 79724190736521)) (lf 8523341855) (lf 843877) (lf 3473761)) (node (node (lf 1269787) (lf 7674476113383164837896) (lf 1269787) (lf 1269787)) (lf 13893214411) (lf 132507057627309) (lf 12482797626)) (node (node (lf 1892519) (lf 140753327358060) (lf 1892519) (lf 1892519)) (lf 132506252353743) (lf 8523833403) (lf 810742501127651352)))) (node (node (node (node (lf 1204359) (lf 9371783742546483036184) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 936849882931986480) (lf 11611234443) (lf 11611234443)) (lf 1728707) (lf 140753864851676)) (node (node (lf 9887580933094851559428) (lf 131951999451166) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11437260579666500304918) (lf 1827019) (lf 3195187)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 141300197695649) (lf 16443613413) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 855771899660582926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8707854107422429315212) (lf 16040911055) (lf 15033983072))) (node (node (node (lf 11074084997) (lf 954849988058529820) (lf 11074084997) (lf 11074084997)) (node (lf 12819193999) (lf 8707800055974254477374) (lf 12819193999) (lf 12819193999)) (lf 729159) (lf 17249067249)) (node (node (lf 87420906365067) (lf 12483657786) (lf 87420906365067) (lf 87420906365067)) (lf 1531963) (lf 15101305045) (lf 3424585)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377215173) (lf 1908841) (lf 13087473688)) (node (node (lf 123708011454617) (lf 7010501419716539875348) (lf 123708011454617) (lf 123708011454617)) (lf 1712209) (lf 1085498367919587536) (lf 9371657637358869921808))) (node (node (node (lf 40133852274697) (lf 13690830876) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 1728663) (lf 3293449)) (node (node (lf 9346855575561) (lf 1144037462198173792) (lf 9346855575561) (lf 9346855575561)) (lf 4362510365) (lf 12986944728738600517712) (lf 3359063)) (node (node (lf 10330573028832560988180) (lf 9372026969911710318676) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 40136939708425) (lf 16846250155) (lf 112161730093132)) (node (node (lf 1315106070263537698) (lf 114359947362352) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 62127843418129) (lf 16443547829) (lf 9371954874934276915216))) (node (node (node (lf 13490069641) (lf 7822257243650597011486) (lf 13490069641) (lf 13490069641)) (lf 3557072917) (lf 15101272265) (lf 3408159)) (node (node (lf 88520417976457) (lf 139650057355316) (lf 88520417976457) (lf 88520417976457)) (lf 12953575583) (lf 1990885) (lf 3162467)) (node (node (lf 3959660571) (lf 87970057420808) (lf 3959660571) (lf 3959660571)) (lf 13893197963) (lf 8855504637150434525356) (lf 12886237248)) (node (node (lf 15637733541) (lf 855774093315014692) (lf 15637733541) (lf 15637733541)) (lf 132505178579145) (lf 2056379) (lf 1008900884732313624)))) (node (node (node (node (lf 1597579) (lf 112160387203096) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1071961172301299760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 102762974726248130400632900) (lf 14093884496544365527102)) (node (node (lf 95117487743109) (lf 918833291573428276) (lf 95117487743109) (lf 95117487743109)) (lf 11437512784544570589206) (lf 2056403) (lf 3522871)) (node (node (lf 46732801187861) (lf 7822347334334842257472) (lf 46732801187861) (lf 46732801187861)) (lf 1153027620231119008) (lf 16443547813) (lf 3473791)) (node (node (lf 8191210140627843104918) (lf 140747018207246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465414) (lf 62129856946281) (lf 17047249022))) (node (node (node (lf 13221601413) (lf 109962706092060) (lf 13221601413) (lf 13221601413)) (lf 16040583335) (lf 974931) (lf 141304358904001)) (node (node (lf 10671497359) (lf 1080973873275338824) (lf 10671497359) (lf 10671497359)) (lf 105015911276699) (lf 1810645) (lf 3490125)) (node (node (lf 204823) (lf 116561923440716) (lf 204823) (lf 204823)) (lf 8412634141899923931268) (lf 132506789388489) (lf 1335324)) (node (node (lf 1008911880453079192) (lf 140747420860436) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 44535523155985) (lf 8255348851) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 1144030862041055260) (lf 84122371432583) (lf 84122371432583)) (lf 133602810945683) (lf 2023575) (lf 3522833)) (node (node (lf 44531361898505) (lf 7822257255745224917044) (lf 44531361898505) (lf 44531361898505)) (lf 35738356244511) (lf 1585320401457315920) (lf 3359067)) (node (node (lf 88520954929301) (lf 139654083887216) (lf 88520954929301) (lf 88520954929301)) (lf 8560262142083443769540) (lf 62129722712141) (lf 1409187)) (node (node (lf 11611185285) (lf 140749435043890) (lf 11611185285) (lf 11611185285)) (lf 62128917192721) (lf 8523800691) (lf 94568200765464))) (node (node (node (lf 2885804043) (lf 7527136360068471586846) (lf 2885804043) (lf 2885804043)) (lf 101716973740181) (lf 761931) (lf 3522847)) (node (node (lf 936828446616682632) (lf 113262180548666) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325179) (lf 1892547) (lf 3375473)) (node (node (lf 10671579283) (lf 720654015100207116) (lf 10671579283) (lf 10671579283)) (lf 44535388872717) (lf 140203907735787) (lf 954873085252239432)) (node (node (lf 15637880997) (lf 7010591500505180471332) (lf 15637880997) (lf 15637880997)) (lf 132505178579089) (lf 16846315707) (lf 7379508360984463310872)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1098992666072973360) (lf 130303739076749) (lf 130303739076749)) (lf 134704738771093) (lf 141304358985967)) (node (node (lf 774698310208405636) (lf 1080962878159061044) (lf 774698310208405636) (lf 774698310208405636)) (lf 3825639449) (lf 9224371956932425629850) (lf 3408193)) (node (node (lf 117110136283283) (lf 8855392024062220468288) (lf 117110136283283) (lf 117110136283283)) (lf 1614019) (lf 16040927463) (lf 107213927612432)) (node (node (lf 88521357598865) (lf 8781532962685419290638) (lf 88521357598865) (lf 88521357598865)) (lf 100949364644899552838074382) (lf 62129856716849) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 1409052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130854635782310) (lf 103367511432038938879508502) (lf 17248821441)) (node (node (lf 113810124955787) (lf 1144026467081896012) (lf 113810124955787) (lf 113810124955787)) (lf 1126004372998078634) (lf 1040479) (lf 3440975)) (node (node (lf 10268893319) (lf 116562057658446) (lf 10268893319) (lf 10268893319)) (lf 5302198343) (lf 7315742763) (lf 954852741804097566)) (node (node (lf 319523) (lf 1153022669609173012) (lf 319523) (lf 319523)) (lf 62128917192783) (lf 16577880243) (lf 8265006115321614434320))) (node (node (node (lf 13490004103) (lf 810742501530304542) (lf 13490004103) (lf 13490004103)) (lf 1482805) (lf 5973385289) (lf 3424537)) (node (node (lf 44533509398537) (lf 109963242962996) (lf 44533509398537) (lf 44533509398537)) (lf 69823350956063) (lf 8302034753247350751392) (lf 3318163)) (node (node (lf 7969822190145161576596) (lf 140752454975524) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8560262142083443769480) (lf 15906726061) (lf 12080144436)) (node (node (lf 8412526040113556504708) (lf 140750240350270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912858316945) (lf 139654554599654) (lf 1143997876691763224))) (node (node (node (lf 11476787339) (lf 112160789856286) (lf 11476787339) (lf 11476787339)) (lf 101716973625493) (lf 1007699) (lf 3162407)) (node (node (lf 3422773267) (lf 9371900854828492554298) (lf 3422773267) (lf 3422773267)) (lf 1581121) (lf 1990851) (lf 3506545)) (node (node (lf 12550627467) (lf 87970325856268) (lf 12550627467) (lf 12550627467)) (lf 100344827939109294114947084) (lf 16175194343) (lf 13691543628)) (node (node (lf 127555698213028) (lf 1153055656032239652) (lf 127555698213028) (lf 127555698213028)) (lf 132506252353681) (lf 17248985325) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p21769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4f40cf806d02b92e262c28a5e970f0b2c4574b858c5e17a45694b838bd20bec37d4b81898612cc31d84e08e1f1c4425f870f0c292b4e2638ad296ff158c3034b7d8bce12fc17185d90c292dee25385e702de0b94558cab116f310cc21882be9647130c0d38b2296ef15543054b1d88da2c725bac08906fd297e26480c914bd1066205841896e713242598471034613825b8c4c309c213745b7c3ff03652db60888ab4955713045554b6b8a8a2ce25b4c1550ca52d2e2568b4a96cf06b453f4b65838a0a1a5aec5ef16b92d8e2538169161313045844b1d8ba22c725b0c135029d109e20684b7084d2d7e04480f696bb0bdc37d4a3d89820b9c51e4a5d8816042c20d46bb8176297232bc6a70cad055638886ba82970554219814a96b718ec59a4aed8986068c57646fb898e1bea5accaf90d41276620689d896af02341db80e08a57103429546fb8c5e160c31444238dfa1bea197c32f0845198e20684b70ba2198a5aac2cf11412d4e34e8306965311845944b1d881a12dc58e466985ca0afe25f82be8cbf12b4046865f0cd206125a8c5c50c112d3e093811f00392d3625b860c969702340c24b498c7a0c4a5a3c367093d2d162e685c90a010afe15f818a965f131c3198b2e968702d407d4aab83162aac1834b4180da29ca320c4c30c822c8a02bc06100ae007259fc63d06312cf62058327082d1a4638886909677162459c46cf8e221b3c21f4b398bb617742804b37890a2afa213c46d084d2cd626183f908de1372352c6a70d492cce38b86c18dfa1b02598c56307ee0e32597c5e90c4d2cb602781529657174425b8608965304440a74b27854e0c62592c2ed06292c8e1ff84e294ab29545714b1f8c7e2c7a524c4c905f22922590c631163f12cc2704b1d824a109a58dc5eb0c112c661f583aa962f12c41f984dc962b013c0a64b138ab617b43024b1189920bac5244b0f8176299a586c7110e1e2b0255dc4a715752c2e05b81ba954b10345524b09957604d4376818b0cef1a9c33b4b0789620fd426f4b05893a1822581c27113e92c063388aff85261a4e383869295fb129c2328abb029e2bee3728af98e0e197a57bc4b315eb17bc3044af384ce1c44348829295232a443874af189920bd45244aef89922bb617a867e95d7131c1798197093a189a567c13705c22baa336cacf0cd92bae23284bb02ea2b6c0c54ae98be617c42804ae7806604a400980a495cb10442f885c295c7131c2fa82f90c592b8620684b5084d2b7e206842693b30cac21149cb93b20c144e54add881a108a374c6eb0dd12b6e528814e8d8f04d43634ad9898e0bec3134ad78966182256ac5890b1a1402569c5830c4915ee2bb857b0a012b4614f8292956312fc5584acf8e221b82558c4d30dc21c44336870f15612b360bc80af03292ad6230840b15691a5e35386969597042c1424ac98dc22b1e388870e958b033c0c24ac38972158c3054ac1897e176416e8614957f12fc2ec82e70c292af610a8500957711942694ab986860d7a363c4c105ae05d40c546ad8d8e1c343564ab78816117420d8a7114812ad620d814f15671b1c386865c9563062c21e8614955f0bdc3134aad8d8e1c3433746758dd619d2333c70d0ccd2aae3368a918e221a72342c66d0e22199233fc13d1491192e2618a9083a300a40e8452b896a0cac212405380a619fc384864a8a5314ac29484588cf300cc05246618dd61982274c45506b1139e2a3807d043a085a053c083093d028e0518005014d073e2a18aa6808b01140de84e903c6139c27581cf15462a9a274c1bd0cfe1a04384870b0cf21a140e784e9154d1a6637a8698955317a43044aa780ee082a552c4af084d2a8e341867895430d1c00e4a9f88d611620e6c1bd03992a760bf817d00391a3617482bc8ca31c2c328433b863e0e1c19d466388d6109a324c7090d19183e32486628c0f181c245860e95370c7c19d47038dea1c0a379c7090cfd191e27686470de52a660e285170b7a077c003825a952f0c7c01e8519066d2a5618f803d0a320ce2341c7090d051c162a3856e8d1f1c2c347439189720e4233dc7050cf52a4e2a88085042d2a46257846909bd2a3e0e0804503c52a363298a8b8e2219b2544c5110c092a1e21f86710e0e1b42542c5bd04fa174a541c7b50ffe013c46f4a81810a127a2bec5010afa15ba53fc4c308de0fec26f4a7d89860f6c1b383a694f7131452f4a798a92164a53bc569033a0d860bc801c86b70d84222835a8a93152c2a4849e94eb11cc0b04a7388e6058a538c6e314df1c3436346c9895610640c286c90cd31c1c3344a6d894e06142688a6b8cce1c343714a6986ca0dea533c4c506860d9c1ec83a694cb17bc531c20d0585298626183e114bf0d0c1d54a5d8686130c1f083a694b717d43144a5989860fb425884dc94af17bc3064a5584660b0a529c15314a319b4388865a857f18540b2c6750dd61c620adc1650892056a15ec2bf093a0af22b4c14102ee06722aec55d0ad21402527c247079e02340704a4d898205a45214a4b8abe15ac2804a4982f6065a523c13702260542522c7610eba1402521c2db147911d6035815c885b102c21684750835290625d845d0946134a51fca3f05420a7c46e4a3f90260a743ff4a3d8272062a51dc4a5079a0dea51cc4bb07ae119426b44cf88ca133a51bc10504b5) (ReplayFast.packedGroup 6 0x53a62eca4118b72f4c3704c598646127a62bcc4709a531562c18a5a98a70ba41894c5189461342627c66d148131360b286189897115c0ce4c499482311e1708175188b1b845458ba8973b04d4089829f029e2ad432d847b1739310e34a86930cea310638a8b36956305d417285e7156130fe29a85390a0130f60f281fc9877182c2878b2f16d618a261cc50f0ba530de2a28500986b17d41604c338a9a14025fcc0ad17f20e6a5fec04902922ff2618c215058530be056818897db05d45f647ef8fde1fb423288c68fdf118422e87ee8d371a6c33e45878b16161c2804c2d8a220cda615c327022e1b22614c01d02f202fc0ca4c2782d228f2612c16903151a160568684984704e433446b5815a2f2a20bc4170d6a0e0235bc6b70e312dde369837f0bc22dda600cc01031129f61a580c714f930865ab859b06fd29ae53584d2983f17d43164c1d86860e9260dc48106fd306637484d4973f15845cf4c178ac60fdc2da4c1589360e32609c0ad0319304619f8a6c981f128c22e83c5064e2ee25ddcbbb08352f160ce80bd817a030c00e43dd87ba0d9c5e246fd867e1bf25f1cbe30c1930362c286da981707940234c098cda1342603c06b02b52ff65fe8418980b1b043734c03827a058a600c43b07312ffe1d98a6c97fb0c941ae4bfb85c205d45d44bf9890606225fbc66703092fd657d871097e7114c1d64bf1811a2f6a384c32b0e112fbe36087170c312fb61728b90946f00dc19b45c18b8228da5f5c4bf026e176432287190c252fa62c283a497cf0e5c59986128a932be42a44be588ae065a57ecafd08351a6634c800097c712641c74ad98bd22b6237ec0ad0df92f862fa862697bf0e6c5eec6c10ce529762e28a5c867312641c68389006e0ce25edc4ad0cce1acc0c2848306f52f661b4850097af12043094bd584260b0a5e9ca8b158e2cde59b8a3c8e0f11a43834bd182f6067235fc01302511ab635684168a9319c435f86fc874715241d18370979f04dc14f8152979b0dac1c54bcb867e0e621adc06f0a7603f407d835b006e01e40524bc981760ea25e3c13502d206225e2c585075129c653884169787129c269816917831b845dfca8b03111a160c2868503112ef656484d2977729bc37184d28d970c9c20c83790d6b1ad43654bb9883229bc37184d0972f12a41938b9708312ede0a0801c976b126c1d64bb38a2a0cda4e0c32713812ec61b383a4975f15c4054833f07392eb62418398975704dc0a74ba389a229c420d46ab88522a5c14642b385661aaa5ceca8b14792c962cb8396963304dc5944afd9566053255bc54d042d146601e851903bd2a9e2f4862694ef17a4312457b8af61892536c365072d291e29782068e23129c5d3470d80760cda385c575072d143628683348afb15f42d9470986860d5a018c02d00621092383c4af09b91bf625e8ba28deb11b45ce457d8a8a15f2378c4bb15f91bbe2648a768d93102c36446eb897629b236fc4a3156d1b762308a468db7131458c46d98c662c920e8c50703a1135e0df8aa6831b13040c642518976135a105c1c304a1078e0df81e283830704105420983820822194c31b0651074e0de81d2873312f41cc441b8816106a20bc40b082d1076205841c89ab12ec26a4615897e18520c8c4c1032106262608188831f13040c74617897e185a309c4bf0c25186e25f861a873f12f41cf439d897a0e721cbc4bd072d0e6e25e839a8daf1bac36b46458dd6191236ac70b0db11ad637e86b48cab1bf432a46d18e0e1b42369c70d0da51ace38686b28d571c4436a469b8d361aaa327c6df0c9d196637a865889db1c2437784ec8db31bc427644878db6121a36bc6dd090d1b5636b84868da71b64243443f8daa10fa368c6d1087d1916369843e8003191400046698bce05d43344ba98272062e260818a974f1194268c4bb09a1276623584b513b1186625f861894871304521432f896e0cba583c4c3160d2c8e31d8b22971711cc5c54b8987c62e2237dc5e90df519060d886408cff132433f4b21898e2c8258fc4c3163d073e0e081ce950b145c5424a9984fa2a6252dc4c714b5077e0e281de866b0c7c19a4339863e0ce22e1c4110b850426209810889c7130c27144e18986138226fc4c309bd137626184dc885310342144425881a10921b8c32306e10cde18f8336874f13141d344e58986139210bc1c9042d0ea626283a8874b13141d243ab898a0eaa1d6c4c5075918b6263862c8c4b131c3124629898e18a212ec1cb04b9096e0e5825a84b3072c12c4a37839628da0cdc4c9033506562648194832f13240cb419989920662313c4c70c4d18ae263862a973311bc5cc4ae58bb62b92273c1c909cd2a4e0e48a9294b311bc52c4569899215a25d2c13b02b90676264819c974706242418398899f119425d815315f6133a5d0c3f106b10cbe20685cd065d15ee2e685c90af52e7e2ad8b38973b057c0b1811d00ad2b362648acc9737012419283589733130c25883ed09bd1ade37586b6962f130c58b4aaf898e17d45574b978d5a0d4a55dc4bb157502be05780b30039134e25d84d2972b12c41ed83889727130c0d1867e9723130409a818a95232a441834b8f8bda17ac28046af8e0e1aba5c6c56117191a9e31785e9158519ae353866a96b712cc5ad4b05891a2c12591c4b316452e362ad85009717)) (q (ReplayFast.packedGroup 6 0x241a322c1370536176416688fd0cc219145944af385561f9415582cd101a2bae0bd85ef18da1fc21adc3fd06b52b160878ab5826e1bc2554c365073526e60bd8a6482a317bc0bd8c6c81a3322415582a505360544184830f01a126be2b2860a9357322c5fd46dd841a0af234ac4990c51174e2ba861881a705f412d40d1836206a42e987ff11ce210c1f1886d0f6a04dc25581110cb619740b48a8b0cce06240c280ad01a6023406888e311c20f6c4da45d3836206a417f81130966183c2e988550fba2174418813708c21764173814f173a1916579865a8ba719142e985ef0d2a0b3464289068d2b0b3447e45d3826e182430585c50a1e174c2de866112a2221c17382cd137223f413180dd057a086c4d7466189562ad2322c81f0fca1e7c2558169104e309c33782cd0cce20340c280dd0bde0234305856d102d183e59785e90bb6182461c860a8227183c42a81130fb9183e0878117103d054631f8150885b050c5db4151854a0aac562829b13562154421840b08c204dc0a885c509662bd42718bfd108e212c554824f10ba12fc2ec82e305261a5433086450dba0cfc027885107d21e8a0a8c8551086044c23081510f46324464d884f109612a463486c502aa10b464783af07fe0fa45cb885b0d962142216cc9b10960cfc64c885082a304dc42a8843022611842058b251096013c0a8865b0cba183c0aa8a6f085a106c63484a108ee213c27183af07b6214419f843f073217640568aea964b2154421811319492bae42e8aeb10611c2e1e38365067e1c2a365c3c706ca2c943654c9987d2323a4d5c2a5055632245628c991356239a65bc0b70331326615282ab191232645624c918962324265ac8ed0aea238a642cc85195e32ce1668872995f04442308c3b82d22b6a562c7dd196618fc65787dd0c7e1ffc40f811709561cb439784b3163e2b14224845b104e2c4420d87e518761b12659c7ff19630b344064caf8b8a2bda656c2e9062932ae31c8aea99532c442248b1e994f11bc58f4ca597fa128455a4ca385de328605b819a95d73284270844708922baa650c48d09160bcc5f282f30c4d26ae08789aa993f0bbc0cd4c9d8b0616b264dc46f07f6139264cc11113552db6255813716d9325e1758314992b05a45c84c938aca181a648c3f509c5323e25984e297370cf45cd4c8d86e2127a645c6750d29294e43687ff18fa2a0c5298bfa832331940c8441789520c9c20b4c8985560a940964c878aca089a63dcc7b190b0b8c1738872990704040a24c818a2e077a63fc56504452b6e09a8adb172131ee4aa8c7b120d2c662f38b1898fb04e409b87e498f72244567882698d312a420d4a2994520e9a581c81f08ca2522514c23b0749142e2858c6893ff27fc1338b0293ff28a44ff4c798bb21a1634284d098eb144c63a4c778a5e080263ac21f03bd31c60a78afb09a52586193841892bf257c13189609453098c5144c6d85d2298a62fc20d04412c6658c86148d2f1a5c38d4bfd88de138258ccaff0e290f8e58c87fe86bf0d0c1f1835e8fdf0f5c26a40dd81ba232a38ec10f0de11c3e2e786068d9b043c62f40dd81ba1fc219ccb5b09660fcc2b18339158514e623783f90a760d5a06ec8b301ba14e441f40dd81ba1fc2342c70f0dc119ae3368c5081bb2ff43f7883f0e3a037434241318972158c1c4412d8262001c09640dd919a22cc63681a518e204dc08884ab0f6231d42e2841b15fa0c4c3668a6f05d619ac37188af01ba134263ac3130c0e0bac2b188af117a05bc639c3cd011a1baa638c29b18df04dc635c1110de130ee5458c268d0b1a14468471f8192299a38ec83f17fa1fbc34288b311a2233461d871d06260bcc46a471d834a0444255829b06121c7409b811109562ca455a8af90b8a1b9430384d1079a31aa38ec30905361c7438f81370f662ad459785c5173e181a61dcc3b10cd31ae2b188bf0e9e1d445cf8b2e81bb03740b78184987704d40888b630de21c16169870497fb1a14459863d11a11a1634288ca958b17a41768c3b15e91a1645982030d0a20fa55ec13502d2118408884ab15fa106c36286cd151619ac56281888e0b0a6c18946858fe214e60d48867026a1184088863f096612ac29c86851172013c57e814d0b8a196c57a8a8b17f622ba342c16908de296426e88bd07c2023434288c28a7306c43d842038406232a29ac10f053e1bc2101c7ef107e31bc3f888b3119a04440d284ab0816165452086e10dc61b945378af9083610642e2832518ea235463887b10a6a181c56384bb026e2df42ec814d0d9e22bc024804f067a0bac635870511720d74289844918ee080a29acc73034a04446388c7511aa0c3452086e515f21ec408884ab0dc629bc3708ac70976102c09b829f16fa17640a686cf0eb21d5c45088af009e0cf42f7817b05820b0c45c825517fa14d429c8abc97fb01245fe8205089231da639cc73148131de2f7817b058608ac0ce4c7194821b9457c8c7098eb290408886e515f218cc1798c71062531ce08886e515f22eaa638c29b175531be46687f114821b8454588b3022204dc378829b18da235463788af17f6219a637c63305da0c4a636ca410dc22b1c5458b3710cd31ae3828c698a12181a633c2d318891c162f7817b05d62bd4161860709721c12632cbdd0739318e24484dc98c30a941894c5f853e) (q (ReplayFast.packedGroup 6 0x28ee2238cc915ba14444c9c01900362ce2384c00900162ce22fdc4af08d21382295c35703f60d62267c129003a0c7c2124001854a0aac00087fe86bf14ec1af400180020a9442141c3894a1342062c5fb093d02fe25283cb09a1000615281c300021ed203cc4b7085100065298cc115761b9457c86e30d66070c25384cf08ca000406882ab054a0a6c09b86f102a6042c3b0875d10da1c24541846b0a5623840468993064a0cc403c8a690616238c5a88361018a02fc00e4993896e109206ac0370df901e64c180370142275403c80d513251bf603c80a0899f00045298cc101a2103415582a5053604dc43684c9034a1ed437e88430e1205ec2538abb0de2133c371810b15061acc235852b11c202345678425064a28ec1b185ef093d2b3e25b80d08dfb0a9446c830f0612294c66080d1054a1d843ae884315761b845638b7d11de228425b8b2f0bd2333a0e1c001054a070c0d2886c8cb300e421441c380020a940e1886c8af7060c53441c383860bcc6518457165d0a5601c803d0849070e0008a531982034415287610eba21b442188ef15761b845638b7d11b20bac64c417398b6134a0b8c60b0af618220a7c1bf03860a52026c4230b4500061528001009a18f4476404d8002294c66082a505561ffc02687b5029e28e2026c00114a6330415282ab0ffe1194068804d04a2053e3708a8b158e2cdc08cc63311dd01361d783bf07a20f2c47188df11c20d0c235806f06560d62000ca5319820a9415587ff01a20a6c02681190216053c1698b9115161b840b9800102e223b2000c14f061200045298cc1054a0aac3ff8465053604dc02682d3172219c457c815300922a2c3708173075e03ec11d85b10aca22820b9c7111085053e15282ab0ffe01340a78b9115161b8442182a505561ffc5298abb198105c61e883cb11be32ec470414f85360a940688a5319820aac3ff804d0232042c3ae876105ce330c477411988ca1d743b08acf15b6236416982e711de296c2c4858d168901361528169108500065298cc1054a0aac3ff8465026e1d6c3af80d1082a0a6c3da8709177e1bf45d38cd308f605cc0b884d1099e1b94026804b15f200040a7865902312e9e23584650ce22a2c57c86e1029e2e9c08584a50a562382669cbfb147a2ea40c488d911de0b4c0568cda8dfb1ffc23281871506133c0a9847b0cb61bf454582d317511c261d783cd07ae0f4c1e088e111da237c471853b08d61c225dfc18714a60aac0da81691982129c15287ff08ca13443708a8b17520b4c18a4a5381a20aac152829b095e11a46698309061e06a40d88707075e1ffc421886d026e1ed40b486fd14b20f845df88e111c60c9405684250312042c5fb46fd8f6a21b43ff88df1506119c0a98a530cb623645458155147a1bf44778cdb99ae238a5dfc169075e29641f088e111c60234256836506f602b45df86b099b319cc3608671098202b419f86d108fa0e6266bc59114b52fde337808d095a2fda66ac481072d334e0688cd188d22c7a664cadd19922b7a667c5db0bba3336525860a999705ec0da4cc9807604a2663c48b091a0b0a662c20d044532660d28c98998712dc59785e9088e18a456f85890b9a2ce2626c2e7189a309a5a2c4b7168a2bd264ccc99015d330615288ea997f101c65d840486df0dbc00e4cbd87560ea422a849b033932ee235852a99330bbc05b8ca303323264224848d197300cc01b8424815f2d440574ca5971e182a2bdc5e9173e15ea2e0c2c30b820af264dc1e5047902be057836196a2066c0cc814306c132665a88ca3016e050c0cc80f502f2018c00e4c97967218aa647c0b1016a0072645c06300b2007263ac03518e92fd65fa8b2896772ba4089c627167618a2068c11305560a9406887fe991306946514c85836a18f46564c4f827205a41738c4f031531ee0d28c9698e314ec2d94bbb8bce1a12068c0d102260a945dd88ea98d305ec0cc4c39891a29925ddc113054a04dc473829b18d6210a5dbcc4f17512e7609a8c6a937301bc1ac485796fa215a34dc63d158507d65be8888822707d442a869b03ea0aac08989b896a305dc0a0819693730aac3ee84a308ba0a6c4dc4af389462eea4dcc13718e11b662ec82928d3707d406888588cc31a6c194464585d60662133c1350e39080e106822483eb0aac1018113173a07d41558645030e31f410184a7022605a414d881f08ba099c41385e90c661b64337866114de205c20d84b916a11b661558bfb0db220320fac2ab0c8a061c63e8203094e044c0b482a505360c2418781f5103e117413388270c1e123425c88170cc22fec4068a650fe1198622e84a70cde2a2c3338a6f0dc2061420c837709a1099e2ec82e7184e19bc3388a6f0d26106c133829283eb03443228187055606d4187830918fa080c253811302d20a9414d82ff08ca2b6c567814f0cb6197457c8a8b0cce1b940c481850e2202a404483af01ba03dc0fa82270442157c2b581c90cc2083463d4661965e183c59c848d14ca1da2101c2ab022619140c380d105360bfc41189490f1e1e3463e8caf05a60b9c33089550b8a2cbc37d86330c0e17742ed831512a6292c101464595e60aac08980d10536191455a888a8c8b0344155811315e619145ce82cd120226e44664b9d826e0a6c3784b25897215b4305464585a60bcc1758645059a) (ReplayFast.packedGroup 6 0x15441b84a69876e29a26b3c3b707311ad61e483650d6918d631a8c5585ee3152552c46915492a861908aa09acb18ec4d746b98a22088a32bc6570d7134a6192837c951b194c0704969864a33ba4b3cb8f1a511a8635083068df32a34070443589820d9405683b70df2062421a86d30cdd25964b3896909b625925cfc3e90c951a3e284853c8d031a04347820a970b17a43178b9f1709358e2e785cb15a935862e68ade9abf151c11f4d5d8b9a15843064b01826a2b6c5d48265160129ee1f28a7a9ab717a431789ae9a53182c30485c9149527e613789f88bbf13dc27f85df1a5113e627884f70a7913ce27984f9038e071429e81fe9ab3034418c4d57958e18626aacccf0669354e62182e70525354601c85129a9f07541464cc199820a1a54fc469154a2ecc6774347868e2a7a6a6c547042d0e060e281c904410df61be84770701240e17082e71205289e1328a269a9718cc69b4a2584ca28925f0c5d10d55138631c82ed17c213826a4c1d5044d351e082827704b5351608282c09a8703441884d41815a0e6254dc515006e2a6a221c443093d34fe2878511085134f602480fa9a770ecc0e145138a26077a69cc0bb14f531063388c409a6f17a43054d3587d616145e44d33898a0d0c54f4d31867e1be2697c20d047d34b603f82449a57031c00e4c1b85da296a5cfcb9f0c152f862238be094e30f141938a7109a12ae61d483ad06861022540c4c70bea2a0416146ab95be11ac3554a23838a0a120edc1db0519287e09a866893a711bc1f08ab88df30d94056818917ba0e6236aca2313a6136c50f46158dee1be456386b30c2a156623c8c1a8aaf15642ab86d4954f18c45534d298642103c22c4d278122025c00e4ba588da04745d2435583ee0d5401f410984a604ec0844d25827e011a605c3471815348e1a380469a43102c25486d28d5b1ab41a94aa98aea18645998aa89a3f0a3414285bd04b9347617a8c689a3717a43138113088e294a68cc5db04b5345e23783e109bd345605d85910755344e1f484df088a11241d3849b032925862548960977f129c0b946cd826e1b3219cc63b06710206244808088a30aac22841e9838e07a25d1c4a317452dae2588b6a843304f45df41d180fa08620dec1bd03a12ee622e84a317712c4609e8b1099df11a46774b4588e22d12655c1a919550cbe235832e9a2317bc5954d0f84aa2b9266ac57519aa185a1b7c3ab07520d2c1b74b1183422c4254fc40d153d0e8e1dc833f072d020604083a29a1b05ec26485ef0972127a685c5d90c29272e0bd81949393272c180830313910bc617881589a130ba41884d078bb2183a5cac31f06462e52682c469095e2b72681c32306420fa405d83a693730c7c190846f07f626e2680c49d0c1533fe2ff8222818b0c7c191840f096e031456e4cfd85d2060267dc3fd19e533e6172861519ef10f40c54cf58016005c04f80a507ee04c215cc2b9093d304e1e484168efb17bc305477585ca304a3b9c77307660f143ba47738efa0ee43b94131863e0c8c0984cf3863e0c84036847306b119ae335818a972f075414346cb867e12b42338327022210645cb86c502aa1b2a678c20d044609f415e4cef895e1092676c47116411146228844300de06ac0b14ceb85c22d8a674c2a50621339e55d8ac995922df2672c0ad02720622671c24d05212c2623c84851611338617484e6867700dc288833a987b016461e47538afe15e4280473d846e0812148c5d905211cce39987290e7a2d8c3a9454380120292104c5430411124e249849114c5336e04a801c83d313dc0f4801c9547182466d860c83a72a8c0e9427584ea0b02028c0f30b650106067804100a1337e0ea8220984717646114ca38396079465184ff00390ace0f381fe85630ac41594cdd894e118c0b941e389462ac20e0c04303c501de03b81c083c7146c0f14cdb8aca190a669c169094e0612628c45d18a1009e01381cc996f11c4270429182720b9c6218298851f0a4421e828e843718f410d4b3785de2cda64cc471035a2c1a5d3c3bf07352cde0d28cb6965f06ac1884ab788c624c237ec5bd04b500ae01580e70df9105e22f84168e9b118c12846858aea1c2c2ec8bee82bb11b4030812302b9183e23183d10d09086e2a38513043615ba10cc219006a02920acc633166e0562267c72f0f161e043c9873919321e3a0acc74d156e2cbc18f84fd088e18cc26781590c1d133e2678633054e0c4a267c74d156e002c00d801700222cbc22385e90c662e9c59584ce974f18cc630860e8e9b1d340e481c5001200545d381c9038a071c3198315044203a411e474d8392072c15e863306261d340004ba7974e088a55bc63306262adc068435d88a6111c1ae4ccf8a221454303435d86ba0d5c07984049987001c0504ab78bd218cc25b8b2b156d33061468ca3820a097264cc3cb026e2fd2007c003001e04aa5d1c45d1745316e32b86ec977f06840cb466b88ba19aa51dc08d01c905662128b2f0c660c54189815914752e9e2b680a104412dae1ed84dc968b06bc58f4b37896e2b3e0688312956f2cbc22386330bd218a4307860b14a62daa544c07d156d28ee22385e9096e28ec529c4b70b9a2a2456e4a3b9476005c5294a3b896e17a459c85cd14761812541c843049e211a529c4470e12264c59c8011099d1d363a682cd0e61)))) (q (q (ReplayFast.packedGroup 6 0x12d4195838894e70bec064862d093212741d68455033915be3188d1a842f0aa40388a72814f2a4c2a380a7042d0cde2e884b70c7e36643838d050c0e18240938511070a17b419b8b350add36ce103820503b207945ea4861859a21826bbc0cf0299165e0b48aaa80f701ec05042c783960724163435386f2165c1a94d5388ce2eaa4fcc179032926b6003825c84e726b413989f88e1f15843874191867e0ef4056819097f30f0c5fc4d3f897215b452b46458352191267fc4390c250bb6176815899fb12c46bb4cbb87961352651c2ef062930060bd8c00989717146e54c0185ea29925f7c3db1b652de65bc8cf90dc11456625862c86730fcc2b1863b0966182c30383390932145204ac095013a0072585c197161606725e6c2e9042d2ede16588b28a7f34fc2148adf070e11ac51b40778a7e01da272c47109c916ee17486dc81ab16ec2df828a80570354015835897570a845d54b2d87f611bc26e4aa988ce2cb2546c0ad17f22a32550c155151605a4600448387d2120a059c13f033e02cc0ca406d80da11cc25a832b19760fc401f8359023a2a840498bcc93eb17646a949b3876a2aa2137c26f136609944fa426f84de098c4dd4235876a2fba09dc901059a2162081c1030301031606281ab00da0344539815b027608d404b8091025e0c640ea831103fa0ba4651822919fe0a1a11ac0c5035601b407a80d114e604ec0ad831101a208d40fe81d503ae04ba5d2c5751ba9213625184a5094e213237fc16917821352228c169176d031603680c5038a071c15581fc818b06ac0368ba508e6376c22882ab0dfe005c188831919fa03126edc1ab00da2e946ed8d27027e0aac5a04cd3894e334c33386e309a9376e155806d035603d45d2815b0246323a6ecc1a714fd316e23b80e198b60382179c2f302b10c5e1778316993f04f40d08c9e9baf16f412c40fb827a322202bc13d159a065407d817700ad35b617c817b0bea131c6b64d2d9a5a085a52ac17b0bea29525bfc5d116fd153e2a782169bab0554563839a9b9717a425986310c11372617f8a3e9843176414b46ff827a06845394477894a0f3426a442f8dee1bfc0aa86e909aa094423b842f072d2da65b48b568c0b12dc2f486049667040c09449d380e2274a4dec00105590e6e1ce839b08722f5a241c0b91a26069c244848d074e11540ca443d8b0a0f7a1cfc3c117f21b846e48dca831f063c0c6843b087a120c242839f1666186a361c365076e02b4256808d02d20624361866f0ce61acc32a8c20924717d4312490b819a1ee448583d5124526b64de82711359374e25384d296f305d42f38b7904a12fe60aa8a8b17f13746360842f0739372e26a825108ee372a1abc3c11b6e1b841ab4dcf81a20ab2605c05f1815344e0d38d128103126c040496188be2582651c105194533661de8cd89857117c6154afd88c22bf2365c3b50d9518ae5f9862a9b9b10e430d4dbb86d2154a67cc175158e2a2c2f38cf899ef0b7c2ba8cf69a8304e46dd4357815a0f041ab825108f611dc217818d17ba35026e5c4330d85372623d84d48d8702b4361839a9b8f164460f4dc597a6370a3a6c3d30e990d5e1e084d51b6e1b821a2c34506ad307e17b8c1e99ef2a2c56386170c32121467b4dc38dc21352336c66d09a937062f782c29b7f0c8c18f838e8d3717bc34d4dbd8b220f7a276c4ed0b8d335630c843919a9021e109808683b70a940ed4b0988ca04d417385d902e62c2423d82be9b77176415f4db9991e03da60ccc190e31145628a83889b6f055454580ad175b063c0c6843b175929d61548a748a6f14dc298850098b3103c62c4d5787ae0942486cd570dc11ee66db87b907ae24326dbc3d307a21f026dac56307de0e22511c1cb14450f7e05d83df1b670d9c1d44db18ada1832209c41308220972692c1e51a4929d60388a74968f13145a34d2b86661092060c0c11a552fe60568bf908760e726d7c59107b30d9c1ec8c1c9b5b0bdc0894c0186ca02b46004dab81e216d2606c34318192cc625c8b3094d7129c5358cd29b030aa46c04bef8aea2fbc5364299849a0a625eaca9d17a9106e088841a9b53002400c8128847308e41024da795be10a42358a969b4b15946c44da387a209425d9c42517662b7a5ffc33f0e9a1b840aa8bfe9b2f190c4edcd9713b5042608d8108942f28643108a169b43042c3754d9f841a08f26cec13905b6063a01fc473024600fa6cdc4b30c760ffc2714d998ba22a92553cb21088e2a9a56dc169021e2b6a6cbc30513a90c0e4ef830313a936560e581c90579364e2e889d8969b17445a64be1896e2f826c8c2db16c5303605d8c0c9b1f159c1134d8d85ee296a6c5c03302551b0e3618677031136260ea8cc49b0f349c1104d85991e03d26c1c06301e934a63598d28821305f40844d8180ce04840ad4aab85b604e45554d7f87ea192a276c4ed0e012f565ea801c8df31be40c64d7d85ee30e26bdc4b107e6137a3bac2f70db90cc60ba8774807f0cc40188cb9052a00fa608c3b1182135e604d83909aef0f6c26f4d7588e2137a6b9c369042a154a6b8c48106f1359e19f8d669adf0aa46a74347827e0d1a6b6cd69093d0d7e038835e9acf02b41b28d66866b144419a4d6b8b9e172c2804b75844608842aa8b748d732a5c35c83369acf063c5ee8d669ad317d454082c30aa3) (q (ReplayFast.packedGroup 6 0xbfc06e846916b62c5c1f38417112a225c6988898882f2d1425981b10c7e38a409c8337072610fc5ad82ff01ba11a458b8169082d10fe3eb883d10660a7c5ad83e7106e152441c4393968a0bfc06e81b1066e12cc31f8e29107e05a409c8469168a18fc450839307c22dac20bc7f1117222f414f810f0cbe2aa21c9c139168a18fc3f888c3053e15243618e0a870b219c18e84b311660e1406681b308e20e4c21f84dd107e0b3c5db87590eae22844578b1d0bde2bdc465860b0b8a173c2aa84171186385c6d688d4882f0ebc1f08b6b117222f40468416887f18c426d883f05b604e42608a4d059e19cc33b88d51142195438d85d91c2e2c7455f86191186232c23f857108060cf41a1843f08be22e2201cbb10756293c45e4393872618ec468439391660b6c09c8471096613741d78393162e2dac52c883d116e23040b48a4d059e0cfc05681910ce619dc44f85710d821c6c58e83991192120422f8ac119b2234c2ea8a76872711c425984dd116623445ad83e711860b6c1d78db70d6202b45d68393019a028c26084030e1620dc45a8169095a02341b2895916ed1c2e0568d9d0cee1c6c33986c107260b6c09c80cd067e1ad41cc874f0ea212045608b850f650e163d8831d070a06b43f84385863a219c4ae81470fd222cc16d814703660e1441f8a4d059e0b2c33986770d821c6c38584db0eb21d5c45088d51b32049c08f85d90c32323c2b8857506de230a385c4b3165a1c1c1fa83e90e6222c445388a50e1622a2398cd1111410e162348147036622cc25986310bd20e14596870714a60fd454f8b530e6220cc164856f10692d4e16782cb0e9636b4449456f85ee15ba4aec8d11166051c433863b16de384245dc30716b22aa2350c04f08ce0a8435081528eab18c469b4341848e0b7466a8b52863b0c7443383410eaa32446bf863f0fd33844459475586821fc46cd88d114fe12cc45e8755116618fc2fd84e31196383441f4755917a29fc1a087f108ce04e46cd88d105b60a843aa88d517a61a1432d88c302a60fa405d8d3c8eab18c42fd8e108683366c4688a7f09662d146768471193222cc46a84df117a0b6c1f4868511850c7618e87b110ce12cc23884df075e2e045a288b319da29fc16d8139107e234446a8169059e17645e98e15057e228435888c308f2120458e83db119622f4193808d06f50c7645d82f111aa219c41f87b102720b9c2ec8169057e17942f1847914fe18fc4ae895b163e116c62086d106820c744ef8bd30d8a196c61185fb0eaa0ba43f44755809e2f3c3aa8e23119522ee53f88b31176219c46a87b10fe204d45e982a11c3938463f8883f1bee232a45dca7f069a18c45908aa7088e0b4c53b85710b2222ea1eec0c907b90cde0d983371c21293e0548a4e9c53138c3838e109c4f18ec58b4e25976e22ba711c41b1bda13b628184ec9c17382c45c46978d2e2b42710c3ff0c952b4609b824f15a1387e26d89869c3b196c5544af1827a067c5784e1b8272310c6104e1985ba2f4c1508b529c2f0f0c70a4cd5958e05542ba83c319a9267e05682470d8610ec4cf4e1585be063a709c6b106fd065609e80b70329063e2ba839b015a063a53fca7f1171329e046897e94ff384c5cc8ca7096629fc05188bd107e1ec4459808d048e25fa657c2df195d384e5ad88d0994f329c45c4c65826a1b0a617c33f0aea02b46328c2e9c2306cc707c2ff01b92c562338b149c1b0c9c230816902221b2c36488c3011a0fa43d84549815a0ef419f81350a922aa2705ca59117925de04689769177219c09c88ba9c130a5464043858966137459085d10c0a2c746cc812715ba06cc1c283fb18591ab622f832707620cfc3564e0785422db254fc01b001604a454f4d678916154a580c1ab167d15de2bb85528c0b174430249ad85ce176458049ab88ca1b32462c13913560a4a45fc0170036060462c44298ba212dc33184291b4e30b44d6828a89cb06b427248bb907e1ec445c88c302d206423d9c7b3117622fc6b388c4960305d45804e0595ee17145b64b6f8bf62dbc3834171896e17a40b84afb95f62eaa701c0d1061217ea53cc49f0bd229e2700c46d15b937fe2b2877c9bfb091c2cb4c29817a1bba10bc13d1b020aa410b816302be100c02e811b18511c76151871c873719dc38d86730d8202b42ba839a9bf711bc1f08c6318392fbe5f78de98ae218625d6c6bd0cde2eb24b0cde912c1196601e8658935f18f44d74df9837606e409e8bd09bef0b6c1508cae9beb01ac07a4df3867e0ef41ce4df18bce185a5ebcbd7074537be25c856d0ef937b608884189bd70b7c5b1490d921a2aea6f4c6c502aa304265cc13502d20b7c15f4031816e02bc65c803101e91a560d28310883712ac20d462b8d2a18aa6f3c1a919513796255811103092f2e1de8bca9bc706a458f4a69895a02345344de1969e2b7a6efc4b7093d37760bd813d033e065a4e5c13d033e272a6edc13d05ea2f426eac06702c12da615e8b6905852f8e017815a96d305f437e4b618ada080a547c20d09d5038607084d494cf154c6b5454b8a960dc24d1c0b71a391a8657c86a08e0b0f6411d8a668de705a45c8870516c10d6625c856d17c5039e1b38a6706860e2c073835889d705ec2fa82f90585135e3798683151e13ac26b499f86ca2da41cc496d9346267c1a8896c966b) (ReplayFast.packedGroup 6 0x268c3a28a4d01961dc204fc72f0f0604c43b4801100e61e3c39c809f034a1d14065c78107661c443708a8b184e0bb43cb409f8f021e0c0988769002201cc3c783b3036e05ec3b8872f0f1e1ce405b82f5033a04dc150844917ea10943c540738e721e040398793013e0ec4065409f906e0ffc04f80cb96b61dea04fc72f063e002c00d878b025604444e040738e5e1e044dc877b0d9620dc3c540118f06002c00b872301c6063439c81890ee2027c3c98247032200443c080a1194d00460c8878302621da4071818d0e461cbc005801700222e643bd8073009e06bc3a280cb114906be191840f1a1906460c481310ed2038c191840f03663434071818903661c8c3b8878302621da40c6809f0f26091c1e187390016005c3c080a1011a261c26c86a0813f1c8c39787390016005c008809f0a721e04050877b00e602341db804f12c906260c68011002e062406581311bce1da20c4c78302621da4391818d035e038c397873903221d1409a8169031219cc360839d0f260d4436187970f0218e452c8c1b0ef615c46f9439d8e46027c29c87810d6a1dea1a8c6110e7205a4071872f026a1c8c0c6878309fa13dc3c9859307861b0c2ba8c2f13420e743c041af815202b43a2819182f619120c6c18d0e8a04c43b48c010eb1063639180e30e5e1e3c3c183c1015a04d439c816917821c42071c78306a2038c3a2878f0e72129c39183c1015a04e437f40e38f061c8c1a88745015a004400b80cb02621da427e84f708e2038c0c8818d096235ec4c88cb70b26188c270898f05b61dc20c6c471032235ec0c6879283231ce4391800b002e12f43c040e38e460d443a28783015a004400b80cb02621da4005873901c606343c9809f0f02028404683b712f21d6426c84db1bfd06362b885750f2e17d417b86310c51038e1a887450e7205a40d787710e461e0c0568011002e032c098876909fa13dc071818d0f26164c1e1899f05ee1e0409c82db03220e744cd418d8e7205a439180ad0c6a027c3cb878105be0d941db8bdf0319038e39c8723015a002c00b80e3013e1e04050808d12f5038e056831f0f26091c1e1899f17f226843c0865307da038c3bd84f9009225b21cec3ed0ef50d46098876906a22bb43c7435182621da41a887970eb217d432f82f918710d463c18723078204c43b4813d09920c8c20786110bbe116c239846d04a21dec3c586e30d66343439c87b30f0104c63c187e902621e4c1ce874505e61e5c1a8878f077e1ce421ac4a70e150d463c181310f261fa41ce874505e61e5c2ba84fd09ee164c5a2863f1bc606a423784f90ef617ec3c5831f001600444f089e5064e0d443c08973192201ca1cec73902621e4c3c1839d0f1e129c1df8c4709a90e7600b801b030e0abc0c087e902621e4c3c1800b0646103c27b84c3168a20dc25987d70e5e1e2c0958a790f2e04442ba8bed13520e740d8872282631fa43c188a90cd61cbc39c87510f2e179c5f6867315161b0437081310f1e20dc2598b5b0d2e190421a8780826311943888d3b075e04c43c047518cd61cbc0c382af0ea21f5c3c0889f0f1d19ae5a2878f112e2d143c7817509fa13fc27b84f105c204e4335878b163a1ce41668a4491531d143f487390c7a0b343b088a785de3182452c0ad12d512f605084bc913f11946238d3a913306c42fd489787820ee43918cfb0ef520d626388348faf12cc2618cab0fad20d617987d6884b12dc18f800b003620d421247778c7a328a21ac4350f961ad43bb4839833e04f441c4895833e04f45a047e98fd21dc241ac83515b920f605f8c05182120e617d8ca08d5f067c6504353877e314437286af0dc61acc2518463067e0d94193835317fd20de18f800b003633bc68288358ba204a23f4c2cb0e711f5e2f488be8f670c9c534409f863e002c1918017013d1dce1f7856716690fce0d38d7e87170ffc0d3864a813f12c41f98389013e0e2a29cc31f064214e204fc567013d1d462f484c7097222fa3a7c45d14e10e7605685e707860e72392c6e11a751c2e60c8b7c8d93302461244bd815a25da10cc2ef043110d61b28175097a12a469084350cde2fb43924435826a10d21cec6770e3619cc360857505ca37341ce46a385b2185e2f385750c2d1a862f7865e8d2f0fcc098465f899205ec62c4647875e33cc3b9449782d22fdc6124459892e124422c4549891a340229ac0ad0ca62d5a26ec4b109b9146e25984dc89832b2451c447f82de119c193808d02221b220dfc1bf0a36191a21fc1370a690d0617185d90d2e2df218ec31d066e20fc5918483034e0e4c1a0847108d229fc45788d11186232c3f886cb117a324431f8bb6868329fc5908b1f160e22cc45782d506810e4e0d389a28683235446888c30d0a22f219bc31d107e0cdc1a08ca9066e0d04459843f0f622bbc1c9443f85f22a9a1c9ca7f11aa0e4c16e863b05ea277a201c63f06310d0619b8e250c7e17ec6ac43378352389419b81a91166068c1c287f10682381446543419a222d5219bc1a91166068c31d863109b61ec446a8337070a0b744688393048e0d0445c830711861a743518343158e19546f48402882f04dc3504393870a1fc446888d5026e091c16e88ba870b0a843f843378bb2235218ec31d10ce0e140d887b1072623445a284b3036218fc7148337072610fc0b48139075e))) (q (ReplayFast.packedGroup 6 0xa242e2841b110d198617f8dcf0b87037418c454d8bde0a040e4863d096e17ac688850101062f34656835183ce25020e8c63d18f6129c232828103a23444269886716c61b8437282d315162be418983511379074614083170ab60bfc0e8854d179a01fc06e80f88a9b18f443041d18c7a0c5c2ad85610ac60a040e48cf519c201f40e88cad18a619e407484a91b9e03562f782550b9603542e144a98a021d4c12285210b650c5e14081c90c7a0c5c35689810efa181c24486610b621534119899b0952314a330c2ff075e1984169883293030a0454986ad062e072431e8607135a26041d785b10a9a08cc4cd823109520c4a4c0c187094e119426886610dc21b941698a8b15f205641a88980935b18f430386ad062e1c3c2e589e50b620ebc33082d3159d218617f883381ba0c52356c281039218f425b877d0c0e182c2f585cd0a9e1d4c00b89a90b590c5e18b863d09961ab2041c00501061afc2208bb28d5b0a0425b877d0a92181c6a58b370ba2218441943178c7a181c25384650c7a1714356854d0b620ebc26886e314de106c0688887034a0c5a356c6ad0c7a152459b88868d5b18f42e2811117460ebc2d882810466129c088813716da2bf414d8049062603dc03e8bcc8503083414044a993c235ac6e743a189520e82140c63d0aca152459b86ad0c7a072417889ad05a60c5414085650c0e373c2f585cd144607dc4d04a238c7a159430385cd0bd6288a140c63d0aca181c38785cb0502288e64380f113ca16c24d6c6ad135a03424f2c1c90ea526b6356829b0c7a159430388990ba204ec4de49a18ea616b209dc13b134211944d6884715b621ca4d6c46513591ab631e856503920c4c18c81b1034a08c410885b10b5a03c41fb83fd07d6142c00886ad0bd614cc28049ad859a217416689ad10611ab60e4863d0aca0c4c11885ad190e16c41d782d3002218f4285852f0aca181c2e281d50a662e3c4d784a113ca230435684d10dc22a2c5fd883113eb0b3443649e592022034423866110e5104628f841093c316c428f85b4938303c46d5851f0b6117ae25b85eb0b9218224cdc3211336004245bc6bf0026001425b8cc900f211ac616474b839622dc3a547538b0a00443a949418b6603b4122492f8aca331200cc009003204ac5114543802a150a356c94113822524356892e9383205c49b884f10fe26c620d8aad192915f61f5857c935314cc5c749a199621f724cfc8e311c223ac18f88de914712dc54248938026001c052485f881a377a419c89d114620cc4498b7b10bd266e1f583a686c302f41b04039838a327c0648011007202f24c8c0b71b05263e236897a931b0f1c193837c9303228c17182e710d125ee25b85191c122b724bcc6bf166632324bbc58d0bba307a330c13508ca19824b9c013198500e601c8be292e31bdc2d14693897236c20adc5d90ce21a4c5684061835601840ad43f18bde2f521c8c2550b85036e1f8856d0721035e06b80da86b30c941ac496f85ba31e24b6c96d059e0b24423496d90860b2c46c496b85b60b5443948a9825a22a414348a5896e3582386c2a91ba9037e682870d1549036617c88a481af035c06c80df12d5035e4b780d71319036e4e7897101b626024b2c64b061e1c1a1c6c4b9071925762598d1692b3004459d859291930fa45e448c19606117423088228be717c42f98ad5192d22f60e381c9047d22ee411881510320c7c40b46bf800a1afa45bcda904dd22d659681b2916301ac1034443835a301a136c26d04d61b7a208c52703fd103e208840f0a1230da220c44108850e8622f8b3c8577131422583a1093d09ce139826b04d209b44d842b985760ae2454c105025522960bd8c34913f17d46d6489785f2295237fc4a70dfd06f616b8b78805300a40de40418042010227ec45d09f920d617688348d5b12a435645778be615da41bc05d1a491fa60d58df48faf11846f647b38c7a2dfa3a7c4a50e9d0c2e1858e028837118420d47839a0600423bdc0b91a25020624a80808aa302142a84751972a0042392c4891ad10d560fd83548e2304e44fa46f582fe2a02379c09b1b1d1b2e25c8db48d93118c6d146c180b22d0a357c4b31ac91a8625b8d5c8cc3129c3644149879a316a02ac14900a906f6283866103791a5e47088ed079e1ed2335c4b51a55197e524845715c518ae2c88a728c3b0bec2c880c90c5629cc30e85148c8f164409e82fb019229cc0ce864588a62ed2097c5e90c5e18a208ac12f003a04fc37a408b8956022c08a81848c830ba45974639896617bc6b244e38966138c28d8471036518d62ba8c4c8c27312c5b645fb85560c4229cc049148d13f60888af289c304f435744bd896e1a820c7c3c3031d0e6e1e1839a88730ecc2528431087213446028a6c873b06dc4e4435188ca043c379431f88c630440aa8724835f37e468e41918bb206220c6c5750bb2184a0c4c57517ad04c61508c6a80e704445d5401180e6004409887690eb2038e04d8b6081971124212409f859e2912039c01102621da43c08073013e1e3c32384a515e21d1426a86e10dda19dc5e9879715e21d141788771149a1ce204fc0730f02004409887690f0606b457787450196027c3cb40cb835a33b204fc9b90ef606b417386851b361e4a039c783002204c43b4872f00e61e3c04f878107661ce438886e11516) (q (ReplayFast.packedGroup 6 0x226a075c7db10220b3c3fd406391fa018c041cc01119502062ba8ba680c7018c40f80779612221a031c2ed12a1014641082ed1011011656082a11521009e5f3847d17d5006e0d88cd0802f0b9430b401389622d1a006c84d09a5002e00182ab160100160d582ab180d000e0028003001a159431e86070a9231fc2f7877d11460b12002c003001a31fc0e2863d0aca089400289c10c0e145c0748027171e26bc25b8dab03ee03c42d881b101360bfc2ca80cd03aa14ec0f78dd7025a0a0400385710b0a267a003c26104d626ea002c003001a31fc31e85650c0e145c0e2831901a207dc2f589a0800718f400b8003000a00d400582a5063203c407780068017144c6408606800f16d42d98c75054a1cf463040058c7a005c00980d10bd60a940008003182e2b9c137889304b5000e00b863d000a002c18b85eb0026351c15280010e961afc4ff85cd083e109400185fd171e006c2d681010a4e322c10040038c7a00140058017062e17ac0098d470002257c4ff841f084a173415286bf0e9612dc2068c170c16156c2be8b8d06e225e424f8003000e018c1008529028a06940c98314803717f45c785ad0a4a148c22c401380a20c62005c00b001a001431e8017182e0c5c2f580450026006c028c31303fe081c11b805080370c244de826f04b609640838dc0802718f40028017182e002c18b80450e9617ac25b855b0ac20c6418a89bd04de0d6c12d8259056e004c003801b0bde2ecc2be8371088101162f58d110851002e00280170c7a16b42da83eb00220c5c25b877d0c0e12dc2f585cd0ba2182c3a58259171e09bc4de8410800b005c31e82ff038a011428b80050b5a020c00b863d000a01142d6851700ee077c0178315047603d2002c0450a2e01dc0ef802f0016071400b863d0ab6001418c80fd01a207ac2d485eb12f6140422284470a59001631e8017182e011428b807703be0014017855b0102180c2fe8007153200340d280eb0d1a0602040c48f06e20fac2d9808101ed03ae17f84411c12037203bc0450c7a0bfc15285d10b85011631e8017182e181c022803d185a14641fe806f18e20a9411c80f6808b18f43038561038a005c17f80771aa209fc18c80450952020e06e85eb0ea501fe2f782c4808b18f430380771aa209fc18c8c610ac2071417f804503ce2e3c59580dc80ef18f403c8316808b0c84191801107d628a2013c3231335005e31e8027008a06940e2850b05fe0c7406e84b70bd607dc18982d30e66005c2998b8d0c1501160fb8318804f009c006808300fe18f428580d1054a07c40fd85eb01fa0c243a58753047d009e0068083063a18f417f8595019a0c6418981a501ba0b4c39984b70bd603e407581f30502009c4f589f3132a07444f4402785fe009c5058997140209a402240278b2a092c34486870cf61a0c1a88027039e01dc26b8a070b4e2812013c02713090d464be802784d2009a140ca0d1422266450181d18496135c34340838c7a0bfc041831919ea03bc06e84b70bd603e6285853303fa071c5c68ca4810701fc04185a70ab6158c042863d0a16034429985eb0a861402042c32106460e94008408380fe18f430380d1054a000425b85eb0efa182c12c849904de10841c48ae680ff18f42d583eb0022020c18c81f70c7a0c6406886070a1612dc2e8807f0c15020e2d5863d0c0e0fac008850b05fe037425b85d10c16005c03fc74b1351005e0e289a8801b18f417f8281002e01fc006877d096e0372006c07f05020bfc00680dc80ff2cfc152863d195a2cfc0068dce802f01fc04282810ab6005c04181c90c7a06c41898ce1179a001400980f9001a04ac118822906a2347c25485ab03f236e207cc63d18a602161528017039218f46e7800d05d20744656401786420c8c00883eb17d1003625b82810c7a1344042800d061208bc118807f01f203d2006c00d09a218f414081c9062a116c6a6801703a1116e2f584b70392181c30585cd0bda153c4f280171a5a16b42908500810b01f4273854f0c150036268829b0c7a12dc14082f10bd622642068083010a072438785d1165627943038b13092212742a7807f08522cdc00680170612042c6418b8f1a5a14a422d854d120621c4171888c8a9b15344058845187621c22a6c8651846233a268c63d05020724549889901060c4c18c822f046208a44cd83510e1e2cac5c78533095315342d94351913a22b4166883a862f383c6ac42b581a2314a0e8c5610c7a373c2f58b8d0ea614cc1a840838502020c3f840f983f616b2042c63d0d360fdc2b18a930b622a24598408383a20a0441f407f8c7a0c5418c82810ac6156c6708bcd00fe021407c83fd01a20a9425b88b70bfa020a0e8c281062e156c2b081c90c7a07442738d4d002e01fc15a84d101f20c2425485eb01a1134615a829b094e11941d784d10dca2be42a880490296043c0004551862e16a41fe82b5050207446a6807f09ce156c2b085630c7a03d41848d2d0612353400b8a930392034463081e7096e2e3c04142b5862e18f4189831904520ad42d5854d81e6081215ac31703a20a0431e831304620c646a6801705fe16cc0e48533171a17ac06e41d1862e158c2b0855b03a20ff42d485ab07d600442a8854d08ca129c1d784d10dc629bc370863d18f60a0433080d115160c4c1698bcd056a325400280130256) (ReplayFast.packedGroup 6 0x31ac4664281844e09fe4668c6b0fe100b620a812b005a00cc07b8227075e0e144668bf50fe101de1db807684f316440088ad484eb0fd426e4131826e04c20efc6390639073e0e781df04df035403486391195035606a894c81df17644d940d581aa03bc001892104de221c576806884df1e2c3c48921149a19bc33b86b30e3609bc4a88ac116fa0b3c23c848111fa239c4658d8904b60754106856d0f9624dc1e78b7484df24843c58789059e239c165826b11f907fe0ea82a9035a110c0358c3d1b02046c13240ef800624844a481ff094e0f2c07784d484d70bdc3188a5b1ac62bda134c255149509966938d8484b7083408482a90201092e17c81ae81ab03544a6423f916a2ff206ac81f039e0354165808311f903560e7888703be0b2c47e8169148619bc35986670f161e2415082cf1556239c123831d0f9607540718d8918be15ac49b85550abe0224256818502160354280897712a217646268cb90b3e1562100c39318020cda0f9c9a5136e136c4da41df903e073c4a48abb01df0b2c37088fd1516293407741d1949602c2034c2cb11f9017e034805f07e1073e0018920827f0be4275865f046606ba086c2cf11cd000e001885480730db42a94003800600e45888887039e00e409f8937021a1f2c17684770dc22a2c613895083270c4c0c0cd4f0bfe36220b1c139184e0b9c2ec84970ce209941358afe827f000c5a28948821b00e4086800281f30a9c32040b181f2295a028c13f02c500e60c08003007202c40284181800600e402881a103e503ee090806080a300e40e78937095a000c5a2800b0f96014443788f9079a0bc447f8b451b8a23e2028c88700062d1401c800b0f96073c49b84ad05e203ec5bd83cd00a103ee611894a81471ad45ee8330807323f400180a301f61f2c0c08b4503a21e143c382cd11ca068401c418185e6068416688e9054e08e207dc0a301f6000a051c0a300062d140c088fb110a2dec4a3418180062d1405181cf126e12b40c0886f11f20f2c6e241818006028c0c08b4503be220a0c0cc2301470bc40e7800311fe2d14178894b129e24dc1e584ad00a319b40284077811a12b41b28aa11c25000e03b80030c7e0ad203bc077000618fc0d48d5880ef23f410082f112a101465fd888880072154028818100a2000c64280a280a3028c03b881d00a230043f64149811a0522028c0771036073c49b83cb01460abc02884ad1b8a1f8a0c0c0d1046d01de051807705d630040c040779292028c176807712a1060617f80dd1a8504060ea8c3d1b0d03f60f08298814723f44a480a310aa0bc407e40a3839e24dc4a481810146000c3e5819308ed028e0c089491182028c08082198c7a229a051c181039e24dc4a484a5097618dc00182f30f9606d404684771306256c37080a31926159418c82791536279c4eb89e306ea0ac20c0c9491182073c49b818110a602fc0c9c6e115162b1c42b82f3043106064a488c1039e24dc0c0881d017e1b8456382f116fa20820c0c94903022aec3708a8b05e6064a11bc2ef1691073e11b81cf0c7e37bc18e423b8932126c63641cf839e23f211bc37303fe25220e7c237063a073a10ccbfb105d073e11b837303fe231a01cc2a7027a086417781cf02ee048401c8d1e846f05144a880d104020dcc0ff8949046e08e61778310846f06a4100cc23110d07fe031885483ef311c6ab41f599f21b846ab8433086219a20f5c2111b75073e5a880bd0335062625387ee80c7018c0e782f100c606240fa81eb01f61f2c4a881d1894e07444a641f580c606240f581a10eed07ce31e82cd164e239a0f5c95103bf2dec44341d187ae1c2a0c4c0630312073e165892083130624031419397f6221a0c4c2f1103e06066738950828b12e42b68d4a81fb03f416688e88203129c26986e115162b1c5fd81f481fb339c16687fa80c7018c42a40c38782176416e8cd50ba615d437087171ba2355a031c06311f902c610c848d093a26bc455408781260dac0bf80b1010d018e0318101028a132c07e888715de2bc417a8df90192004406182f502f604242f782c717aa0b0c11582a900cf076403340fd81fa060449040fd81fa21e2033c06703f906066008180828b24dc080892103122d7430884a70272293454586e109aa05144a683bf0f9636f449f418985b6293454586e11ba625442188463189a24b42b883d9127e0d5c3e580e311950606167889a813b027454e410180c624dc588810103020bb4444418182721a6c08687cb028b25344a883d70dfe02a4056893f06ce16445f98c1e821b0ba40688b2e82030404588888682031a6c25385d902e63134231894d0ae215d449683d9127d03f6167886a81f32a1411140f5840a09d410040eb875a11545e84065834a33a2031c93700c603ac42a881f11fa097c07a80651242020c55d86e1151629342f788890e7e1d0443189770ada34fc1068d631b7635aa032c13715761b9457c86e1158e1a4423285d9161201941508bab05ba0206560890d02a6308408682930bc61a040e040658bb217bc56381550972132c3b5876d123e21e40bd82f5161611242278455028605046868b4717aa0d8c48b8081031202a448481af065a01945d040f58d4e254458480ef8106221a075c85500c603ac55d86e515f226ac46b8abb0dca2be43708a8b1356236c526886b1802))))) (q (q (q (ReplayFast.packedGroup 6 0x1340bd82f50fe237740d782c302120aa405e822b00cd096e15b828681eb2334165890100520bfc60080f51046096c0dc82ff055236242b28d9684b70b2c48088cd180203d4411878d0f1e096a026c2cb0099053e01489550596241c46a8a410dc22a2c5268c01112103fe239835e81c3159410140b983060382026c4bf08c2102c7038137009a0a842ec82dd0172196c32e8af90d9e0c6c2818691158e29bc610814f01fe0a4a18bc5d9189903fe28e80fe8613178458643038bb218d2180c06b02c20402175c3c30aea33544b842b794ba0a12145c3db1761082e0ea8c5e81ff16e423084bf0956102c71185c70bca1c0430d86490a82082c07f848684ff29043718a6f08ba1b7c276841884d305ec17a8a6284bb03246ed41d187ea35e20b0c1c7038a07f2039c5d9097e309c09c8a86809b1184039402d82f60bd45854029805225b4167802d00521d743b08631096622843be856b113d00b6167802d005221b40b4804d148201de3708a8b14850136014819a805b0b3c01488a1180225b2014c02d005233b40d181ad009a17a426384b3117e18c4165831d1b96182c3b288730f6e2c942e785cb0aaa09dc47a80770b0e23da026c029063a01342f486af0f261e44135404d805218c40168ced08e2146c0d181ad063a37bc2f484b30c16155457b85cf075e0974123804d03a2293409c82db0b2e19cc24b829b0caa108c0858a3b0b4601242b8816108ae248a026c55510fe1dfc3c08a4d04ee19cc2b8804c84bb1c84391889e84af0aa40ff81d509e213dc4dc853d1161092e12387b084672b2c0c2421d8b96343a102ca4d03a30bdc2fa820d0586126c3ba82551b2a35f44bb8745149618346b18a6680530b2c10280290956105410e845d09a61b8454581d1149a21ca0e8c2f712ee35f43ba820d1b2a0954526874503a108763c6878f120225dc6be8775041a09a40584205805212ac466845d09a61b8454581fb949a219a0f8c32714ea23ca014c4ab005a07ec22e82fb0c8e20e409e84d30dc629bc0f88a8f05961edc47b86fb0782241412381d5040a0c04509802913dd08161548a0f13da00a62038405069a29d41b9810b005210620f8cb87005a191c00882fb027a17d4084817b17a20b1c5e281f1112d07ee4668c01014907c6223812b82421c32016c1f102561ffc08b82ff055a372420a812d005a18c44df41f1825604c4095802d0e5a1cbc1354047815215c4023412b805a0a84309402d825600b43f282db00f904ae0168111082a230457d812a805b2e0c0164037826e0a8401b419b859e23aa0ccc2cf10d9065e16787fe82f30b2c43941318596203201bcc6b014900b617f802d036e04ac3728af9026201f4180803682630bfc20a812d1b920ab41f18117134d04ae520882301eb37dc445407d882a230403e8111026e0a8461d8c6b111501f641184510fc900de016803702f20b2c03e812b082a03d42ed85dd0c4222f46c481310ada133a01bc2f7006d03d607a828082f30bfc0db830281eb1644008858d005a03d414d82cb00fa36546b18d0f025604c65258d888257219c3f8813504fd03d617f839d005b00b401b40b989562ca455987d6805b00b417f80f5055a05ec17c85f5058e2c2c30e845700222b8c05c84eb042608b4216802f040902e60bd82f91616115c57181410bea02e207ac02d05fe05ec17c85f5058e2c2c30e84eb08ae0504008821315c6225c116824b191603d206bc1110ffd00b6016896d05f600b417f817b18022c2c0998dc904fd02e60bd82fb058e164400882c3046608b4109824b191607f201bc2cb00f900b617f802d037600dc0e281d9014f0bec0378b5100220d8201bc2ff005a06ec037803680fb2034098890080df0bec31580c908ae066a01bc2fb05fe00b40dd806f0cbe10541408b5108ae176c0cb825d093a18a401b85090bfe272414581f10256357c384403780de00b400882ff03760a0422b8197093a12342ee865f117a00dc3068d6b04222e1a037c59105fe00b40dd82fb00de08cc27589c905360b2c4068c6f120101be00882ff005a06ec17d8d1d0332123424e817900de27240f881fb047a3534273856d080a035c16587b680df00dc30681c91ac5011e0378ae2805b00b412b821d017201f412b821d005a02e453d80470d1e1774315404784ae087401680b914f613e402380a684af1054460878d0e5a044457d8a40843b02dc01682570a12004410e854716720a6617d82818bd218b213bca770abe2ce212bc0b704ae0044016804700fb07bc17d8244808f00b420a85e904ee089c04b807d05f610b4316856917a21bbc22985db04ba362c645804703e20a1213bc02d05f617a428a817b170d095e05b821d805a029e17d8242805b164401640a585962402037c2f908ae2f42016c02d038e072417d80b7047900b6016851f05f616242858958805b004428f84c70c46187c016868f0bfe18042a2840f187e343c57280b700de07540f780a7047901be2a28c3f04ae02dc037851f081e187c31184c7050208b4053821d03fa029410780f704ee0d5400e4281847a07c40808b86814b050c691403784462e1a016c61f0c4600442b88d63016e15a400882ff0c1a123425c8b0b033211240998455028600b40ea81d917aa2e1a016c011005a0a3414d81f1047a0a0403e8d27014a03c401b852b1176) (q (ReplayFast.packedGroup 6 0x2094061881880df0bfc039808712da0bfc0398087029e04fc17f802901aa01cc04381bb00de0b2c05387b7197e0f5c12389ce827f0bfc03980a5010f06ec09f407385fe080403980870c8625b417f802d05ea28fc156813314560b74413871d11dd021e03982ff00520354043896c80e7080403982ff005203543218d110407097c1658183901a020448340cb94962d32039c5e9005203542e880cb04020b2c5a68905101a22bc2aa856d00e62aec47a810b03061b8c1e58d2900f1032e17f808785f205ec2fa82c7005a032c0434201814a1e343c7802901aa0bfc04380d98052035417f8643059e34444754087805a05040a18449096e021c66486fd01b1021e25b817b0c3a10342e880871ad907ce5c786ae802729f454e801283e306b45cf41cd817609020a5ca4d0cde199c0b482db1a8211e40c283170ce22be41508e1b0296010c0e0802100a5071e1238416837f2e5c34981cb171d06e619083a6832b048c33540d3857a034c1614181826a1c72096c2dd0089029e085812700e61cac05340d7823a048c05e40ab85ba1a12040cabb0dca2be43708ac70d2211942ec82dd054204dc0408072810f2b840438b4e813b067c0ca408b874e0042039c2a11569015e0e381c9047901561ff84e4806f1e7c4d187e4805300a44b682cf006e015c01484ab037201cc3ad875f063a18e447682471c2e238c2f7875d0ec20b7c0b480cd0bb20c5c5e98a4d0272165c2b885730ca6199435886c50cee0afc045871b0902178c06b8183013a1a5c47086f90ab203942ab837b015619341938054813b17bc259856d17de0f6c5d88a7d0406027415d40d7895604b424b88e080e700a44b6802901ae30040cc404d848e0c746008639111d00a6039803700ae06e418e818105be05a40c3804d00520bfc2ec83170272308c17e82bf0bc21abc15489051392091c50c84db14260f3c2cc88f50ada28520c0c1f100e600dc02b81b9063a0b7c0b485d917a604e42cb8665057e0a6c04585e50bc62f4c3328317041a05a412f84ab082a36240ea8cdf067602240c2810b03020a144f98a1b049a073418d8507052206fc33e41f1895601cc01b81b9063a08340b4804d060a0aa40ea8cdf0e222f4c044824d0cca08ca039c07302f200a401b804d08e204f426185df0346015c066831d09662e0426f82cb0eca04f415481d50256085c0af8c030ada046c02e8cdb044d053e165890480e700dc0268aed00e6015c0dc85d901ae18e4447824715da18e4447820d055236240ea8cdf0aaa15b404482eb10fe22041e786150b4a14bc4e9820710fa01244c6865701c9035e18e803680e70b740dc404d84be013406b813104be013406b84ab006e015c0dc80cd063a18e441282ff030e06cc70b881912ba20541ea845f05be05a4205820d1a820c5c5e98073090215c4358833d051607545ba881681af06e416f816900ae12ac0888abd026a325424b866f0ce2199c5378af901161f5c58a850306521aa438185c70b6e175c65c404d81ae097c0dc804d026104b625983670d2615b41ed85c507120c9420e40d784be06e401b804d04021f9202bc05701ae03be16787b481af015c0dc80370956035c2388c99035a03bc167831d12da238431c84b311da2d9c26f88df075e0fa419388e319ee15d4358857b12c103be01b81ad193206e4167831d12da238443686390906272c33f88ed11c602a416980ee81af015c0dc80370956105417f812d01ae0b3c18e896d0ffe17bc0a7886d02d20b7c6578c9513620c1433785c50cce29bc34981f31bca1f5c1bb88e0829f28fc0a740d7822e035a02bc05703e21e7c01b831d05961edc0dc84ab05fe2bb410687ad05ba05a42ec8bd302720afc33286b109020aa46c48cdf0aaa15b404487c7030a0dfc08583af0302138a0f8c25f009a06e202bc037063a0b2c02b8471035a07c43b28b8104ad07c601b8783041a0424154830080af0b2c01b831d00ae07c46fb880c83e300dc31c820d03720b7c0b4825f006e12ac026831717a620946a081f10ae21ac407184811032205c05d8a61102a07541e38b7480af06e401b82b3035a366c0d68c990f060adc57680b7090613843b2890511ea015c47b82d307f608aa15bc74304ad0ace12f8037056e0e4c15942b7809a2032159c04d0fc909fe0088c8e84571a1447941f183720c0c41241b9805200dc18e82cb120e18e44ab81b911220b3c4778df7104e07c43e98247041a293409c866f0ce61acc2118d8919be15542b68089127a0f3c361898d0b4a2514499852f13a507c63ca8256837300dc01482cb063a3004483414f834e0ab44d34037806e25b401b814f059e23ac450845d180206be5df886c81eb0b3c477407d891a1274551406790ce37ac3f8403781ea053c52086e30cce1b8456382cb00ce00dc457880d1582121403e85650ed21d9425581d50552088c6438211011206140858d4f1ad614cc159407d80ce0b2c0a780f5006e203422e8bbf10e604f452086e1158e2b042f185e50bc2120416e85d90c3222bc3b187670dc61acc12f802909560bfc3218905164a15cc47a827f0796042c0c181f106f5019e03e82a900fa04240338c01041a36940a780f500520bfc32181af0372276a0d7c45d177e1d14180407d80ce30040a782dd00f9019e0a780f50bde29043708a8b04be0bfc0fd87570eb2) (ReplayFast.packedGroup 6 0x17446cc8063011a0f3c12382a11a0a042c183832517b61a7a034c04d00b603640068469164218c406682ff084a06cc09182cb0ec9011602680d900b60134034800d08d2389c03182cb063a25b4482880d120e15b412380450bc22d32034c00d01b211a43188b6b0022296471382ff0106048c3b2872d0f221de416a81c6809b027c034805b019a0034167831d006e30040268b1d11c21a5c477886d095a023416e816902722f4c6a084970d621204085896906f50136006831d180200dc167809f00d217bc02d80cd095e0bfc0d98c7d014a17446cc8b4d1a0a042c0938555185a345c05382dd009a125c49d8935048e0baa026c04d111e0bac44040a7912224f44ab882718ca2512052c05b05fe23b40cc8a3f1bf9027e00684691c4e01a42f784af081a0b3c18e856d18021d445a6886d01ea1d74053836707b6004c199838880d317bc00684690c62294c688897705ee2abc52d85db0b12027a033c04f077a039202dc06700b60034165831d18021eda033c00d08d2016c0d38b21095e37643bd838b07e60e4c0a78063059623d447b88f30d0a241a031c2d505ba241a018c0b700ae00c202dc00d05fe016c0318b1d01de06b4710405b801a11a4052805b163a019c03480ef03e206b459080f5014f0b3c65a831680d32c7400684af08d21eb444781f1035a2d9c4408b2110fa02ac07a405b814a003423482ff084a0b2c167805b0f6e1ed43e380d70e421eb40d985ef04d617442568a4d02d2192c5a687d31a0a19bc1d785551a820c943598d7080b70034052831d059611a421284af05fe029c2e88d9900d234140858127023e02cc0b482db149a19bc338866715f203540c280890702323c02d880d120e354c0a5405b8702083435c83fb18be09ec03f80f700b62a7206ac16908f212b46a0893c81670c94006887f0e86223c4488873095a323c16e85d90bde083452b86b90aaa02cc4408a7b0d76163c24d8a4b058a16fc1c840b3876a0d942e986b706f1029e006831d059e11a421282ff147e06644b6875d11da083416d8a4d0cee1c6c2b780f50bb2386c18b85d303c215c40e688e2814b00340528c99163a03ba052c00d08d20bfc04180a50f5a1f440d987d3062e33f42ba87c8814b0034052856d07ea038c04d838d09322d344b640a5863a003200bc165002d021e064858507ce32f2041cb210c6209d40d940698ba234146cc8127096618c4302823f1859018e31d8b6e806f003431d831d0c7215944b685d10c0d00b616688ea801b00340148069001a0364016400d8106018c01b800d033603bc16784a705ba21b40d783171b8a0d5c2318571079a238c46f83d900cd018e0068c0116a900de043800d0336129c0418063005a00dc05281731b8a0b3c231875d11be303403688e30766019a052c00d0331021e0418611005a018c236800d099204f40bd819f159a044c2ef80b302ba047400e82cf0eb9020e00680f516ba00da033c2cf11c1018e0068029021900360168b1d00ce00dc0148949110e018c2538a4d15161b841b9800d09aa11dc23183b30f9624b4606893e80cf019c58e802c80cf00a4041402d806e021c016806710461f9441384a7156220340cb8029039e12dc2e88a570aca1fc2033c067005a029c0528deb02f102960528067805a029c03380d51bd6066206ac19b00cf029c0168029039e00dc06a80670aca17bc5a640d58052073c01b84b701a9029e0168087112236444aa402d805a04c40168c010fe1020616688ee805b021c01680a7014900b609f8029039e12f42f7817b096e0bfc01682f5089204cc0a18141058e1c7404085d107e2049c56f413f8052073c25b8037059e23ac06ac5d114ae159446640a785960b3c0c14081855e021c04088ee810f029c01481cf006e0354167862f0bd22cac04387fe81af0b6c3d640d5970600da05ccae90c59029e01481cf0f1a1e3c01b806f8c5e05c201bc02901aa00dc0378b1d014d01ce1df83cb10fa2204587887e80df00dc01480d501b202e417f80730c8601bc0cd80f5094e0b3c43688a11b8a37bc1e588e0817301bc4b6803700e60bfc037819b00520354236813d0992177c321817b15e2376c12e8c0105ea17bc054824b058e035c65f84a7027e0f5c05c89c2827f1f4c3e482dd077e28c2091c2fb1a35044e09e819f08e901ce039802901aa00dc06ccb1d12d9030e2f9811280e701bc053802901aa01cc0378037096e11b406188a515be0b3c2e4897705ee17d4522821501a5030e08e812305ee12dc263840d03360b3c6ca86f510da1d84450801d149a1dd45458d190dc20d1c36488de814f0b3c476407385f217d40bd82c7006e04f45e884c700520354236840d04ba25dc00880d7096e229424f8adf0e4a17245ec406f806e00a458e80d4806f01bc09880731b2201bc01b817880e70294037c2ff00de190c0538197006e01bc17f864300e6029c0cc8deb030223ba053c0291a220352039c0d900df01cc0cb803700de01cc043cabb0dc22a2c09b871d149a21b2039c06f006e25dc17b85f50052035410e8b4d1b2a01cc3978a4b0fe101ce55d86e1151608140fd406f92ee00a406a819b0f1a1e3c2fa821d169a292c4664037806e25b403780370406029201bc2ff00de190c03981bb030e00a406a802d05ea31a409980a90192036401b871d18021cc201bc037104e))) (q (ReplayFast.packedGroup 6 0x94487846301ea042c0928c7301f7248448a8ba30bd2052a07ac04b001a243c05c80650f86249c0c486e314de1b840aa88b3055e00942648b1d0bd20aa40ea8d6f050a347c2e285cf082605dc10b84b9168e127c48e836306d20e8c4c98571053102e6025800d00ca1f0c49383d7094e1c2c494409d859a237203cc3c1123501be0e58b6480cb009441c804b004a129c265800d0c86249c49485e7013a0b342ec82e311ba183c48781311609015e177820080970bbc01281a10bf5009602b8065021e00940258a3f15690196012804b00c9015e025800d004a2372025c2f30096119455d86e515f21b3402b8c01004a228202bc04b08ca2aec3728af90d9a129c012804b08ca23bc12588d880972bac40682cd05e601bc0018057004a1e6c3f988010bce05bc25384bb16fa092c38587190856118c1eb83cd0dae012c3fe87f90fce0d8c3b9406f804a0bcc22e87f3094e092c400405780f2015c0128a3f158a01ba03cc02500ae003446e406f80ae0094032c00d0fea0b34401805f980222ca02bc1a5004a0bbc644844900ae109401840579b9e0c42025c7f7059a2012012c05f1802009400688f100be00940b7807900ca012c2f48abb0dc61acc232800d0ede1dc43e18057039e17445a6806f0d261554493891507ae31cc046810b01ea0df202bcabb0dc6199c27e81110b8a2d2c3498056809701e42f4806515761b9c211846502de017c01284cb001a1dbc3b8804b0ba212dc0378b4d0d26249c48a83cb0172075407d404b801a04dc3b8876f0bd22aec37384230dca2be43718a6f0cce11940e784fd0222027c6f28c6b0b8a0534044829b0d2601246a4805703aa15941bb81fd0442249c114804a81f7088417d820f0282322c02540b98112368429f404b842217a42aa856b167218b4025857101f501e60128065001a339c4944075952e048a032c025001a204a02fc00d004a22ca02bc00d1229009610c8024806306941778c8900622cda012c2f30049012e0f3822d01710096012805715761b84563804b180224145be89568097015c55d86e1158e02f4032802508ca0bbc26484bb054a012c482817b00be17644ab405f8bde0b0412a8253028604dc3728af90dc629bc370879300be24c412b8b15129a042c42f8b4d00f20e0c5f0404b96fa234a012c057157602f4371866700ca01d4600802507ae1194483825d054a353c0828b96804b01d4600806500ae0f5c55d86e515f21b8c3708ac7017a119412f800d054a07546a78cc1021613bc27a84ff037e2df43b3876311ea04dc6398bf1029a05b40b5802505a2012c34c407591aa019402b8abb0dca2be43708ac702aa0bbc00682a5062201d40bd80dd096e10342f782c104aa094c0a18759026e017c45c8b150322042c4618b4717c101d655d86e1158e2df4457406580ae02f409087d300ae019405e812118022aec3708ac716fa1eda010c02100e904ce58e898e811f0e1c0474115822a04a2090c2ef166e322434a848d089204cc14d86f118d6042c56f8002817b17142e8812080bf36542f78c3f00be020a032c2ef00ca1ec2008c0c9002202f20eec1dd051a00cc11041438bf230c202bc82504d6015c4138c0104dd015e413826b03121b84177800d03e20a94188805704ea05ec2f78bd1058611240a182130e5203742e884b71bc109d6135826f87ae129c385880c84d70bbc032879e83e302a406481f10fd509760ea82a5055e05bc68f810b0dd62d2c044893d0ada3522090c4fd0005035609e8a750236048405e80d4822715c408942578816044404f86cf069e0532125cbbd16f9067e2b3809b07ee067a124c1b713bd08fe2c88ab8806312342248030846b106c001423385ee335a115c50d066a16d2113c1cf10a908760068248842f245448783a11241085623081110299081e43a800d1051081642e884705ca20c2101c39b184d08065a8836083f73764013890e802f005c5f641f187862e920f5c7c3121e0f2448a41cd87961eea0e3c13508ca2f0a045c0f1011506ee493800d10b506ce492800d10b1022e1908323011506be2b58276834f17a4592419f891a30520cdc31f10a1033e216819c807b00d401e838e811f144451b407580ea033c0474199891a122c17d8be50c4d065e69a80bb0b0a1b6c244844516e106564158829064e20ba0c5c3271241060e1b28575076a060a0c2ccf910f5060e25f86d30d7a1c4c67f8396830304a45998d4482f30aac320417189fe034a0b2c2e71a810586088800282bb0bbc34a40278776119c2ec8575067e009a0a0c14102ee2c2a0a7c20d01a5036e0ea80da81d303a4078824103de16ba061c21d12ee12e42ae8a571ac6030c6b5414b8b8a1a4a09fc1eb1ad504c644a82831715048e616822682271754140410d87ee158c2d740fb98ee168207ac32500f103be25584ad126d039e31d83e709c5036e4548d4e81b30b7c2e982350e3210ec33a818a81af28cc51684db13b9032e5c780ca81ab302c61440638936018a042c08506dd030e2fc8d72816718f418a40ab8136036a053c3b71541029615380fa813f12ac3eb408788da0652041c1611b6501a66ca8bd480c71254392405b88c620f201bc3e501cd00a617a8086801b00a4006803704dd01362ed8ad2808b0bec0614037809a03640348037008a013402d800d059625b447a8905101a) (q (ReplayFast.packedGroup 6 0x402e831106320bbc31f87aa80bb017406880011a120c4417787a10f52003c1668ce70f4e2c743cc405d80ba03440a681430f9d0176319805c829b1ebc02587a48297308c48040d181a2050e31f805c81a30bc40008b3f1a120344092c95718462412068c00106220b4c684812505e22cfc09d802502d22ea46118a8b01a2255209dc015108d049617880011a1200ca091cda704e5043e09b8891120e24cc5fd8a5116290176000831880632404018888a800f001c51289be80a301740284105851a041414340f58002314a068c6e10311031e00082388143000468440738bea2a7416140338fa6308c3db40319846255200dc2790c590006050800b0142034400d82ab00020a94019829b00e6028406882ab000200cc06382f3006203d2059c1250fb900c60598727006103d639a8030818f0344050801b10b2034409180a100360aac08787dd01ea031c418884f188e070a091c0d10142006c1558001054a00cc14d81450276048c039c2cd101a240413380728277028404d856d01a212d46df803082470a94019829b0246043a09ac90710e62c244064129920e21cc66e88f282472a0c418885d040a04e42ec8b18821f00cc42340b386821cec01840a1814202cc019829b01a20a9400082ab061611a44b2863f02b2378c16685eb04b2048c09b810f120e1edc43982e7092e2b6c47a846707da23ca091c79d101e1f84173813902d2289c0b284970bc22c9440340a181660344234830b055600041528033053605646f18847014220c4102885d02b62fea050c0a10fbd02ce01981230166050c00040b38166048e09181290066034400084b71ab6211c092c34110b9048e0198123016600041558124816704a4019829b001e012c25b8d5b00020aac0da80b305a604ea094c001025200cc14d8135158a050e1668900826b216409480f5000200cc42387a310b60d040fb885d05e620c2098c5e9165504a6019812300020aac6584125859a202a091c2ab0fb9045e0858d99000503d6232885881430b8c3ec87d50bb2093c4624025920e24143db890107ae00942538dc510e50056611885c8013005400481c503920e0405085670445023e04b81290a7d01d62f78693096e38042138a57011e00ee01d807481bb118c55b83cb1255031e42d83cb109d00ce17480d1096e17bc15582a5018e2bd452b86930066086c05e40338bde03740c0803318bd037625b8a570a7e317a063c5ef0b92053a05eccc703ae369c59985c08107196462f407b83aa07945a7828c806f11ac195803680e7017c3f0843f10d101a62f78c6c801f003c31e82b500d1019626986e117a6092c439400f80061174253800f09a61b84178805900ca05a4039895711da33e408b89050dbe31cc46885c51a7e24ea039c00308ba003c25384d300ca05a437082f100b201cc03d81170dbe31cc2e280dd0bde0bc434980f880f7000c02c82f100ca117405e407387ae05a422e8073022e0b3436f8a6b18e62ee447a80f5115d01ce4778b7b11b1019602c800300be21b403281170105019602f8cb310d90166032806905d2000c22e800f094e134c02c85ef05da033406382a701f216ec1068c6d18720c4c03980b10bfe077403d40f982e62352039c2e900e503765e9893c80cb0194041806880f701ec1054083801e000c36f85c508ba17bc02f88671a7e31b443f816718e50196265805f001e033403482e900ca0a9c085819310cd01ce69f856d19e101a61788083120e01a4039408380e6129c001845d18ad01ce02f887305e20492032c1b519d101663728af90dc6199c3708a8b02d2044409a8bc71aee3792007c00300e6003c02c82ed08ba0192007c08300e6000c22e84a7001e045c36f826d0b8a2e7417685ef018e05cc46a8693018a24f40918932818f05cc413400f8006020c007807308ba0bb405ecbbf11dd020e001800f010605e4039408388ba017c253808309a61b9457c86cd0fc9020e02f886c80cb2efc3e9400f80e6003c03282ed0fa50196007800308ba2efc02cc05f0f5900660638064801f01cc07c82a500e60164001808314821b84545816917520b4c1768ce90032000c52086e314de11742538797104e17bc05e800e8107017c176889080b30164034cc4f0005016603980f9054a01cc00185ef08ba017c253801909a61b8c53782e9062201a405e8745001f003c02c406980be1f92007c0190bde003c034825b0582076454e4069801a094c6c5820b01b90166174828903b60a3412a825303b201a4647805903ca020c122823d0a3e30ca039c13100e6002c3db4131826201cc02f800b0f5901ce1788072828306ac18c4073828201cc001845d177e241a0a0c07300be21ca039c0031892117402f87ad00e6224209fc05f13e904c6624800280e7179c02f84a7111e17641718bbb0c1e01ca092c05f1122000c22e84a70495048e08b8c0e813b003448e405f8096003402f802480cb0d2c41b4025804a012c00688f0804b012c006809d00ca2c74012406580ca012c253800d124211741258b83125103ee006809c81eb1714044835881730f5c0e640658096003404e80b90096003403287c3124e0624371866711660f5c0b7802501ea042c0928b4b01f503d601280f5027a29d2090c5dd0bb6292c2f48b250d26188409f40f58172003402580650f86249c45983d702de) (ReplayFast.packedGroup 6 0x22cc16688af05da2354173871104c6005417489c7061e27f200ac9f7138a0c344fd400b907e0034459800b08c622e400780071142017c43380090fe204cc14d8071002a2354130829103c207f200ac8a1001a22cc17682cd115d002e02f886702d2129c00688b301f2374c633815880130a7c1334007907e0034459831d119a017c02c84a710ce2c7401d87f108ca03e2002c8f1001a211a001c09306d60e32000c009001600b400a800700060004411890105e225545be82e30e3219d464a888b018e0022000c009018a009405281ab00020754002806b09e630f4458811b09f20992016c025005a12dc2e88d3f00021aac08f812700de344400480a1061a1b74068827b1b3e317c0458074805b020401280010065009600a8007000600b40128015000e000c176815111d62554411888b18860c5c63e82e7053e30842b881e105d234ba012c015000e000c040802c802b001c0018858800f002400081b10805000e01280070006003c02f84a7002a2c7401d805d00ca04d455884650fc90176007803b163a017c448882719d6241a01dc6330261005602f8015023223645bd886c802b017c004800102820c4c16987ff16c621b2001c003001200040ae88308007041401d80030c2200940c380150269000e0128009000206ac58e831100060b4c42380c510b6128c2f38d07109500ee0038842804b009400784b70bde0bb40048001007617445a6806f1a7e1aac2b5855f024e047c0348d0905d2083411d86dd01a205fc11e825504f6090c0f48c5f0b26032c07881b88077009400784b7010217bc00480e300d20ba4106817d16d2295c04780bd18bd0096012815101021f745848830806703d4174820d0dba30e405885ff03ba036a012c2ed10b9001e12f80b300be00cc003813f10e5001e0598033004a001c308805f16f604d2019c0b3001e00942f7825f00120004071806905d20182012c0070c2202cc02f8009018a02040128b7b0251009602f8cb2800f097c059800f0076021c041805f004a00042f584b704be131c2f481451a9620d402e856b000e36a435f8103006606bc42f858b0a95021e04180b304be18cc01240838002314c05085ef0166003c01d825f0012000418680e300d20186106817d16d217bc25b825f14ae048c0478083030100ee059800f096e097c0048001035605041888633018a021c0488061007638042ff8225045e1fa2030c46d001200040308bb2812311b404b8bb3023a0242043c009035612dc04d856d010e36fc1c0800500d60402048c10b00be022404880fd14d6037466940fd8e8e1d2408a40b3820a184407e80b30fba2c244238c011061031e0d280c6820b0bc442e40fd90b60204004800103560c4407e80c505a6001403584f3108e1ce442585d90bce183c25284a3109e000c04d8087020304746c240fd801200040a0863310b9034605d827e81030024000864080f71e0c0ff407583aa01ec082820f020101766eb8b1b04b1012e19c84691c4d00fe25b8966805b00b44804033971e3332012c081120d0026012800900ba00041788075006612cc31f81a9106221cc3f28891059a2df4436871314de075407e8b1b198100ce02e800900ea0bc40128001006600fc11b80310096240442c895516fa00b4389866714de034407ec5c50ba208d2068c1d5120205bc3c78d4f1982042c27784f5169606fc49c404b8096211c42e84c110b500fe43987ad111622445be834108ca1c6443680650dd212942518a3910fe221c3d9888e8067208c3f2804b0fb900c63d1805f0f99009601281870012017400082f100ea00c4259863f06260b4c068803301fa308c5e988470d6205a40b285e1164a26bc30588f5007e241207ec139030e241c42e817517f60b3433788ef0cce03f449e808d092e379408b40fd90ba18fc2b68a590c0e043c2e8816081a3209c611880c807f155401f407580d203d431f8cca807f02341e78558804b061c004805d099606d2004c05d168a0684004888b05e200245a2802501ea052c4aa402582720bc40128009168a017418689551886308c17383170bb224042b886dd01fa34ba012c009168a2162004c075007e034400785eb096e129c000831305a603d4178805d03422d140128565001226bc30385e10b9a1d4c2d883af09aa1b845638d0b112101d601f80d1001e000418982d302d2049462282d306ae17ac2538dd309aa0ebc03a85650012181c2d885cd0ea501d60c48075156e1c144a14125807e03d4178803281a301740d08831007e03d4178813a80eb062423b893a807f01740d08b450c7a18cc186807501a2003c01f8025911e129c3d683d711221c2c01240d180ea01740d0883080eb017418686330c7a01d442d800f007e049203ac0d100ba0c34319863d07ae053400781890dc22a2c03a403f963a17bc6ca820d02e22c7425b803e80eb129c09c8dc517f61bfc0548907163a17bc10686dd01a62da412184f509f616fc03a84270b26055c699414d81a218cc09d806902ce0f5c42e8dc5028711e40b240d18c7a03443e8403f8bde01a410686dd0926034c5b485bf00ea0d1c01f8a9c81a318cc3d184a70fa62ac40b983171b8a1edc23185710aea0ebc11d87c5183a1f2202ec0c700ba03440a1888a80bb01740688001167e0bc4684831105de223c1eb8891106210d4439405d81a2)))) (q (q (ReplayFast.packedGroup 6 0x3cc50b898b133a25d40108040803b0074012800d001e217442c800105ee003439b862f017a06ec42780db0dc22a2c521816702010076000800d001e217417b885904be0174080862f020e059c0dd8d190502371c2b88851073e1e8c071884f00ee036a007c001001a216439b861100ca190c2f7807900d604740708061006a04e409e8bd3188600741d786e1049a290403f808f026a01f435085c9001e1d4c07486c080f3003442c8611023200940898078823300345848bd30fba1b8458e8a4110a901960068859000200345e986e1148204d409e84b702320484032884e8227003442c885d001a044c14e802482272c7462e8854821b0034034804b16b618ec427802f079228844ea84d9024103263488297051e10dc15840b781f20342031c3930002030a02dc0c90299011e000800d008e01640868858808f0004006802f00b600140bd861d00020be405b81bb0d921b840aa83d102f617d42638851067e018c25c8113093e0d8c1cb80470731044e227844d033a2ebc14040638002214405b81bb0bea131c427806306a6217c42a40b78d4e04bc42785710b02066a02dc001005e132c5c181bb0d921b941e8805905f6003416a82c9024e006c02d80310812091c509405b8002213c01781bb07a2132c17d8463097620e405b87dd029a04dc4288401067e016c4b181130da104366e584b30c6204343aa415d9b9612cc3188755012e02c20a6c62b0c3a1644322402f800200ba05fc0010dc202fc0dd83fd001a216402c8a4109a604d42528103109d02fe0068859006f000405f884f04a2290426983bf026a128401b885081ff12b436940f78002012c48a887b0f862d6c073802f01462472007c001001a0b7c07b835710a22c2409e87dd07a60f5c01780ff001d027e2ba818d0e261c545378af9026e102c230809f042a2e6c5f5400986920022075c11f01921264075413180020532067c0f50261031e6118830803717a406785cb0b9e031c00d415b859a21220acc0cb007501362f8804c82a300040a8415789661d520a8c0690f850086326864f0ca21a2c10e8020814b17d4259863115ae1d5428780a4829f17d4259863115ae1d5428782f71b2a02920a6c2c9024d015e68a8056829713d42778087019d05162e485cd00e9050e0b48ce4828311943ee413f87de040a09ecdc508f6050a081c46b02060cac2988344827718bc492884910f62dec494413590aa00344904133922a003442740858f8624741e181ba8023068c2388010810703040424081810215dc0418624826312246b3412b825625ac170887a825725ac478412990ba017c4aa4127804a2102016c0010059045629989a0821b143c022410386562764365832f0b920da403a40db894a32ea05ac0b5193501f6000807c80a70f9c0648052809f00343ee8b5b00d20bfc027802e81730c9c05c406981b603dc31d83ff0e0e015400682ff00962c8c5ad8d5500d2081c0ca8a350762065c41640f7801a1e8a06dc00d0f46036c5ad884a81b70034025863b00aa0ffc3838227030e0bfc06d819710a1036e006884f064e0d341d880da809f013c23381370542054c32d83090205036e1158a3480a71614029402f805e243a001c0030229014e1d583a9088a318a021c04300a60702047c08f0589030e424805f124902e61d88a3480f3003415187dc80cb0f2c0dd405780f2015c032407980f21efc1e7895280f30f341e587c080af030c02b83d90172244a02bc05700f21f02061c95312220f6402bc05712320f0c3df405787ae0efc3de403f8b06090a017c00d1095000e0e28003034a0bbc02b803f1321000e00184b9005e3764321402f805e000c32180cb025100be0018a9507e6190a001c127038a02dc1fb802f01b6000c061809901ee07e40868231001500be01a802f01ed003e00081ba800f003c003412983a2001a04ac095000d031e0638006824f067c0034125834e001a03ec07d000d03860708006816702cc00341238416001a090cdff000d047e1348006816302c4003407b80f6001a08ec92f000d038e0718006815702ac003411b96ea001a08ccdef000d045e6978006822b1bcc003410f8dba001a082cd89000d040e357800681230244003410194ca001a07ec21f000d03e60eb800681eb084400340dd83aa001a06dc567000d03562b5800681a3088400340cf8d26001a065c56d000d026e66785cd1a09026604d800680a33004003401d85ba1b62008c13d055204ac0af8051023600444fc801c811712cc306403f8132022a007c00f007d030600780c0812b003c04a4057801e015a063c00f0241031600780d48187003c06740bd801e030a022c00f008902ce00781f28027003c00940b1801e06ba057c00f1ad50296007889e8143003c29b4097801e358a049c00f170902460078d26811f003c54e408b801e02ba043c00f171d020e0078b388103003c5744075801e140200ec00f003901ce3708071958e0052037c00f00e501ae106800680d321dc006882a80cb1ee448587be80c31594003405980b21dba02ec775000d016600687368077088c003403385421c42016c8dd004b00344214015908e2df442e400f801e1dc4000c001000d003e00687388017089400340098b1e0a2a003c007063a2332003c83f001a22cc00388a100be219c00487f1001e04cc0058867001a) (q (ReplayFast.packedGroup 6 0x244b680c2800f000402c800b00c216c42d683af0a16001c094853b005e00640078ac30a66021a00cc0010026118c00480050bce030c252896e800f000403085ad0a1616c41d780590012002c30385c50026001400f8087000e182c09a801918a2172c00e86e0803f018429985ac803b25b4000818512510066000806100b212dc25c8135001e1d3c01780cf0141004e00081b2801f0004099400b80c2160c53b8093193a01342ee84890a1601d407a808080130004005802100a221ec000801d002600640058021001e06ec4248169003e24a41738bd3062e059435885710b3e16742cd80d70052245400483db07b21a3c51740298ab20224035811703de034200fc0010066007600080130032002c010800f03762124061892510f604e400e89290b22371c229801f075e015a00fc5910dfe02a401c40138002002c010800f0376212417b82f5125221ec0098925003b0c5c2cf813c80270004005802110920bd443d816905ee24a400c84c500b2007448a84b106ce0f6c51481650896178415c801301f2056200ec0010016008442482f510f605a417b892905a6006400781bb095a2f4c18b81650d62167c2cd848106fe023403587c301760fa401a40198002002c010801d1252016400c80410f850076000800b004200643e1806310f6247400781bb0606212200cc0010016008448e800f0376212400c800105ee0bd4494820310f50066000800f0376002c010891d1092016408780190bee16f408f887b02721b0c0a589148033000400781bb001601ac010891d10920164028887b0272050c361839b122a24a42fa80bd01a5003e000800b0042077c061887b124a2d7400089291092016409e8bbf062e0ebc22e84630ae204d4017807702062452005c001001e00340378079001600643e183ff0c76288200cc001001e003403c800b0096245404680cd00de007400c891d06ca007c43d82f51726204c0148155007602a45e58399005e0cf423783f90056261a01dc2f5007301ac1214029811a194c358806716ae28ec534802f01520124192846f07f213a45e8401f814e14d200cc001001601e401480e680170004007800d007e1f0c00c8915011a06ec037800b1252007c48e8575151a014443d401f803a007c17a80ea803f0004007800d007e1f0c43d806b00322454005807900de00744948059007200ec0008059001e00340058929003a01bc03c803f0f86006448a887b007212cc2f7806b011a0abc2aa801f0c1237ec2e2802f182604d4688816311b9007e00080d5122a01642ff80d112e61b5400f83e109b600bc51b80df0316273200fca1d1412020c4f88209003e141413881d28073023401c80fd00ca25fa01cc0010bde05a4035808d001a022c01c803d00f60b4c37c80a9075a058c24d88dd04fa0b1203dc4b30202043c24d817d150a0eb40608469052900f6000800d06860d2401780af028a237461589208033000403c801d001e003402c84b100d6006448e828b06ce112c0ac85ef019600f400940198002003c006800b037624a42ba8018807f0004007800d00c621ec00581bb00f20074494806b007e15d448e88c90176126424d8241058a078467140798002003c00680c310f62494037800b027a24a2037c001003a003c00683af00de249403b891500f61f0c1e083d300f2247203dc001001e003400e806f124a01dc48a80c310f60f7c48e807b102606dc0e3839513a101ee000800b00de003c006801d124a01dc48a83df123a0ee401780c310f624a402c806d189e248203bc001075e0ecc1e683c500f501be00083af003a003c0068077122a01bc03e81bb16b618ec01781eb076213940cb891c80fb00041d783b5079e0f1c03dc91d0f8634e4017407780020074005800f001a012c0dd807b00c601dc43d407b800206ec1d787c3010a0f5403cc367183a00ba03bc001001a24a41ef8303123901be0008373075e0074007800d07261f0c0f583b714be2472032ce1f131100fe000800f001a018c43d800b062e24a200ec0010ae2002c007800d12520066028831710f5002e000800f001a01642fa811f00d621ec0a78925003200742b885830b2206ec48e839f077e10bc3e185a301321554005401d8bea0bdc03582c302fa043c31680bd1a310066000800f001a053c49285f505ee01ac161849b023e21ec48a80190f86052405480ad007e08fc48e401980020164020400f8002016442480511062003c00e800110920144418800f021a06ec70c87dd05b601645e9869d0ca61bdc183829b053a009403d81050246037408487a30aaa02240c788510032025442783cf0b4a14e4072405d9932213c0d6847116ce137c01783e90d0a2142019c05901490086000800d0e6e00840dd82470f460104019885c808301ac2fa82f7021e02d4161810700de024405b4033800200840dd800d048e1e8c03580511062003c39b82df01c6213c019885107d202ec01a816700fe093438882a1053a1f7403d8024806b2f4c35885d9147a059433b847909021c6c30c85710b3e166c1208559023607b45af4033801e12cc16f800d0bb21a1406c802f02ce2d9c03f87dd049a00ca010c00d00a220c40ef800e803b029442e400f8002003442c8187001e217417b801d18aa36341198aaf037615c442882db073e0efc12489df0f4628c40a380f101da) (ReplayFast.packedGroup 5 0x40048005018e2172003c00100060024002804b0c762d6c007802f000e03340058013002a212442e80a310622dcc02740158002000c025800f000e03345ad802f0c7600240028059001a24a407b8b73102611fc09a8061013617ac08a80b28027000404e88508017000431d805301cd001e000800316b600bc025800f0c76054459183ff00aa1c1c1158197026a02e4034891c8007000400980090006001c006805f10f6002c409812b16c5002e000800d0012001402f887b0376311c000800d00b2062406d8a410d921f0c007813500da00ba003c001000606ec0098009000a016442480070016190c00a883105f6006406d800f003604c200cc0010dda1a94001800b0c86004c003801510620bec42481bb0012001402c80190062091c16a830712da0a8406287dc803300044248009000a0b5400080130006001c0058643002a20c441c81410fba0bec06686e515f21b84348805b10a20d3442484bb0012001402c8131026e2eac150801b0216054c0078663004612941b281350192102c02182b108720a4a00ac001109206ec004800502ea0b5c62280011092002400282d701b6290400781351b5e0cac42880ab06ae1e8a005c001000e212400181bb00260024002800b1062005442e81bd156207d467c84cd0f461b8401b4015800200240028125001e311c06d400b8002001c00180590016049402d8ad9008a03542858ccf1a6e0d740cc400b8002001c0058849000606ec009800910ba006400e8b1d002a04d438c8ac708ba1ba405f87ef006100760008013001200140a0824a803300044b688488017000400984a3094a04d4007801913b1001e0008849000606ec0098009000a00bc1e880070c8621740de88310016128c2528135001e032c30380198ba20062005c001001200140dd802f07a221242f3846312dd001e000802f08c60f444248009000a011c418817505ae311412840038002004c0048005000e18bc00580c30252179c00e813509461174001800f0042007c01740218042004a001c0010026007409a84a3000e002c00480050c5e04a402f83dd0006214401883c10e150076014801d005d00a600080070c5e002c0098059027e003c010c4a500be2e2442883b31b860024038401d8002002400280070c5e002c09485e70186004c231801d001e129400fc3c512dd0076004801300be000c01880730e99002e000862f0026002400280590016003400e885d106204d455881bd094a003c09f802f07720f4c428843d0f45002e000813a800f000403080130012001402c86070016001c2bc857f015e051401681350032056c00ec00d10ba078c41840198002))) (q (ReplayFast.packedGroup 3 0x5425f85e70022204c00b8013090621ec1728b91143e19bc33b84370e3637c42b883df1192003c1b180fe802f00042f3801703f621ea00cc027005d004600084b3193206b458e800f01de35d409a83e90816060c009400b80020024002800b001a24a40088c2310f500460008009000a000c00381bb0016005400689290bce1f0c0b78b7d0e261c543338af90022204c09b801916962c54007802f08de0fb438f8013013e364c09a40198002042c0888d99026900460008009000a002c001801500b2004200ac00101f5002e00587a300020024002885d0bce001c0dd8849048e000c02c812d05921f7400880248017) (q (ReplayFast.packedGroup 2 0x1640ae896c800f00040018009000a12cc00381bb0016003c006885d05b2004402e87dc802300040048005001e003442e85e70016001c0dd80030966004400986a30e3219d436388311bb20062008c001001e0024002800d10ba002c0018483018d003e000800b000e06ec00184b300120014424892902de) (ReplayFast.packedGroup 1 0x40058849000e000c004800500b20b346e581570c6202c404b88dc8017000400380030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21769 : (runProg 6 (evenMask 217) (s21769,get4 s21769 0) p21769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s21769 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z7511 u64 64) u88 88),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2096,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z5295 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1348,(R u45 Z2309 45),Z3500⟩,⟨⟨(R u65 Z434 65),(R (R Z5744 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 Z1626 30),(R u113 Z2521 113),Z3842⟩,⟨⟨(R Z665 u78 78),(R Z6926 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1969,Z2821,(R (R Z4640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z7677 u64 64) u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2201,Z3242⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5440 u22 22) u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u27 Z1419 27),Z2329,Z3616⟩,⟨⟨Z499,(R (R Z5776 u60 60) u124 124),Z499,Z499⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2605 113),(R (R Z4038 u60 60) u124 124)⟩,⟨⟨Z809,Z7160,Z809,Z809⟩,Z2035,(R Z2861 u64 64),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5117 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R u87 Z1197 87) u88 88),(R u107 Z2226 107),Z3310⟩,⟨⟨(R u87 Z342 87),(R Z5490 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,(R Z1515 u94 94),(R u45 (R u43 Z2395 43) 45),Z3684⟩,⟨⟨(R u107 Z551 107),(R (R Z5844 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u43 Z1792 43),(R u49 Z2693 49),Z4232⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2058,(R u113 Z2937 113),Z4864⟩⟩,⟨⟨⟨Z178,(R Z5211 u22 22),Z178,Z178⟩,(R u30 Z1308 30),(R u43 Z2246 43),Z3437⟩,⟨⟨(R Z377 u16 16),(R (R Z5629 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u27 Z1584 27),Z2484,Z3758⟩,⟨⟨Z615,(R Z6532 u64 64),Z615,Z615⟩,Z1889,(R u126 Z2771 126),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨Z936,(R Z7380 u16 16),Z936,Z936⟩,Z2080,Z3105,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z7572 u88 88),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2101,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z247,Z5302,Z247,Z247⟩,(R Z1356 u94 94),(R u109 Z2315 109),Z3547⟩,⟨⟨Z455,Z5755,Z455,Z455⟩,Z1657,(R u113 Z2549 113),Z3866⟩,⟨⟨(R Z746 u16 16),(R (R Z6981 u64 64) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1990,(R u87 Z2828 87),(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5064 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1185 87),(R Z7732 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2206,Z3261⟩,⟨⟨Z300,(R Z5457 u22 22),Z300,Z300⟩,(R u84 Z1453 84),(R u45 Z2334 45),Z3637⟩,⟨⟨(R Z506 u78 78),(R (R Z5787 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1754,(R u113 Z2616 113),(R Z4064 u22 22)⟩,⟨⟨Z813,(R Z7185 u16 16),Z813,Z813⟩,Z2046,Z2869,Z4773⟩⟩,⟨⟨⟨Z141,(R (R (R Z5154 u60 60) u78 78) u124 124),Z141,Z141⟩,(R (R (R Z1222 u20 20) u22 22) u23 23),(R u107 Z2230 107),Z3339⟩,⟨⟨(R u87 Z346 87),(R Z5495 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u30 Z1520 30),(R u109 (R u107 Z2421 107) 109),Z3710⟩,⟨⟨Z579,(R (R Z5854 u60 60) u124 124),Z579,Z579⟩,(R u107 Z1827 107),(R u113 Z2718 113),Z4252⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7333 u16 16) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2062,(R u126 Z2978 126),(R (R Z4886 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5236,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u30 Z1318 30),(R u107 Z2269 107),Z3454⟩,⟨⟨Z381,Z5642,Z381,Z381⟩,(R u87 Z1600 87),(R u49 Z2491 49),Z3762⟩,⟨⟨(R u45 Z622 45),(R Z6730 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 Z1924 109),(R u126 Z2777 126),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R u87 Z981 87),(R Z7410 u64 64),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2084,(R u126 (R u109 Z3134 109) 126),(R Z4955 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5015,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),(R (R Z7651 u64 64) u88 88),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3211⟩,⟨⟨Z276,(R (R Z5311 u60 60) u124 124),Z276,Z276⟩,(R u27 Z1382 27),(R u109 Z2320 109),Z3572⟩,⟨⟨Z472,Z5763,Z472,Z472⟩,(R (R Z1672 u88 88) u94 94),(R u113 Z2554 113),Z3881⟩,⟨⟨Z750,(R Z7065 u16 16),Z750,Z750⟩,Z1995,(R u87 Z2833 87),(R (R Z4710 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1189 87),(R Z7807 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2213 43),(R u126 Z3293 126)⟩,⟨⟨(R u87 Z329 87),(R Z5463 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u30 Z1472 30),(R u109 Z2357 109),Z3671⟩,⟨⟨(R Z511 u78 78),(R (R Z5811 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1772,Z2660,(R (R Z4130 u22 22) u78 78)⟩,⟨⟨Z823,Z7200,Z823,Z823⟩,Z2050,(R Z2890 u88 88),(R (R (R Z4810 u22 22) u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1279,(R u107 Z2237 107),Z3373⟩,⟨⟨Z356,(R (R (R Z5503 u22 22) u60 60) u124 124),Z356,Z356⟩,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z2457 u16 16),Z3719⟩,⟨⟨Z589,(R (R Z5861 u60 60) u124 124),Z589,Z589⟩,Z1853,(R u113 Z2726 113),(R Z4340 u22 22)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z7340 u16 16) u88 88),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2066,(R u126 Z2991 126),(R (R Z4898 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5263,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1325 30),(R u107 Z2275 107),Z3463⟩,⟨⟨Z394,(R (R Z5714 u60 60) u124 124),Z394,Z394⟩,(R u87 Z1607 87),(R u113 Z2509 113),Z3767⟩,⟨⟨(R u45 Z631 45),(R Z6773 u16 16),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1939,Z2787,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u84 Z1024 84),(R Z7428 u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2088,(R u109 Z3143 109),(R (R (R Z4963 u22 22) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5039 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z7666 u64 64) u88 88),Z1127,Z1127⟩,Z2177,(R Z3236 u64 64)⟩,⟨⟨Z286,(R Z5436 u22 22),Z286,Z286⟩,(R u27 Z1386 27),(R u109 Z2325 109),Z3602⟩,⟨⟨Z484,Z5769,Z484,Z484⟩,(R (R Z1677 u88 88) u94 94),(R u113 Z2558 113),Z3885⟩,⟨⟨Z774,(R Z7136 u64 64),Z774,Z774⟩,Z2018,Z2843,Z4734⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5095 u22 22) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u87 Z1193 87),(R u43 Z2222 43),Z3300⟩,⟨⟨Z335,(R (R (R Z5478 u22 22) u60 60) u124 124),Z335,Z335⟩,Z1506,(R u126 (R u109 Z2363 109) 126),Z3679⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5829 u60 60) u124 124),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1781,(R u84 Z2670 84),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z827 u78 78),Z7240,(R Z827 u78 78),(R Z827 u78 78)⟩,Z2054,(R u49 Z2902 49),Z4859⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,(R Z1302 u91 91),(R u107 Z2241 107),Z3417⟩,⟨⟨Z363,(R (R Z5605 u60 60) u124 124),Z363,Z363⟩,Z1576,Z2476,Z3735⟩,⟨⟨Z603,(R Z6097 u64 64),Z603,Z603⟩,Z1885,Z2746,(R (R (R Z4360 u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 Z923 84),(R Z7354 u16 16),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2076,(R u43 (R u27 Z3018 27) 43),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5271,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1337,(R u45 Z2300 45),Z3488⟩,⟨⟨(R Z403 u88 88),Z5738,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1614,(R u113 Z2514 113),Z3827⟩,⟨⟨(R u109 Z659 109),Z6895,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1964,(R u87 Z2817 87),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨(R u84 Z1031 84),Z7451,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2092,(R u109 Z3151 109),Z4983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1039 84),(R Z7530 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2098,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z237 65),Z5298,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1349,(R u45 Z2310 45),Z3517⟩,⟨⟨(R u65 Z437 65),Z5746,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u30 Z1627 30),(R u49 Z2530 49),Z3847⟩,⟨⟨(R u30 Z688 30),(R (R Z6931 u16 16) u64 64),(R u30 Z688 30),(R u30 Z688 30)⟩,Z1975,(R u87 Z2822 87),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5048 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z7687 u64 64) u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2202,Z3246⟩,⟨⟨(R Z297 u78 78),(R Z5442 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1425,(R u45 Z2330 45),Z3617⟩,⟨⟨Z500,Z5779,Z500,Z500⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2612 113),(R (R Z4040 u60 60) u124 124)⟩,⟨⟨Z810,Z7164,Z810,Z810⟩,Z2038,(R Z2864 u64 64),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u87 Z1198 87) u88 88),(R u107 Z2227 107),(R Z3315 u124 124)⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5491 u22 22) u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,(R Z1516 u94 94),(R u109 (R u107 Z2409 107) 109),Z3688⟩,⟨⟨(R u107 Z556 107),(R (R Z5847 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1815 107),(R u49 Z2694 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7282 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2059,Z2942,(R (R Z4865 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5216 u22 22),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u30 Z1312 30),(R u43 Z2247 43),Z3439⟩,⟨⟨(R Z378 u16 16),(R (R Z5635 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u27 Z1585 27),Z2485,Z3759⟩,⟨⟨Z616,Z6605,Z616,Z616⟩,Z1890,(R u126 Z2774 126),(R (R Z4541 u60 60) u124 124)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z7382 u16 16) u64 64),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2081,(R u45 Z3117 45),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5007,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z7577 u64 64) u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z258,(R (R Z5304 u60 60) u124 124),Z258,Z258⟩,(R Z1358 u94 94),(R u109 Z2316 109),Z3550⟩,⟨⟨Z459,Z5756,Z459,Z459⟩,Z1658,(R u113 Z2550 113),Z3868⟩,⟨⟨(R Z747 u16 16),(R Z7015 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1991,Z2830,(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5065 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1186 87),(R Z7747 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2210 43),Z3262⟩,⟨⟨Z305,(R Z5458 u22 22),Z305,Z305⟩,(R u84 Z1456 84),(R u45 Z2336 45),Z3641⟩,⟨⟨(R Z507 u78 78),(R (R Z5793 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1768,(R u113 Z2617 113),Z4078⟩,⟨⟨Z820,(R (R Z7187 u16 16) u64 64),Z820,Z820⟩,Z2047,Z2878,Z4779⟩⟩,⟨⟨⟨Z146,(R (R (R Z5162 u60 60) u78 78) u124 124),Z146,Z146⟩,(R (R Z1227 u20 20) u22 22),(R u107 Z2232 107),Z3351⟩,⟨⟨Z348,(R (R (R Z5496 u22 22) u60 60) u124 124),Z348,Z348⟩,(R u30 Z1522 30),Z2435,Z3712⟩,⟨⟨(R Z586 u16 16),Z5856,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u107 Z1828 107),(R u113 Z2719 113),(R Z4318 u22 22)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7335 u16 16) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2063,(R u126 Z2979 126),(R (R Z4891 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5241,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u30 Z1319 30),(R u107 Z2270 107),Z3458⟩,⟨⟨Z384,(R (R Z5644 u60 60) u124 124),Z384,Z384⟩,Z1601,(R u49 Z2495 49),Z3763⟩,⟨⟨(R u45 Z625 45),(R Z6732 u16 16),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u109 Z1925 109),(R u126 Z2778 126),Z4566⟩,⟨⟨(R u84 Z1017 84),(R Z7422 u64 64),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2085,(R u126 (R u109 Z3137 109) 126),(R Z4959 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5018 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),(R Z7661 u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3232 u64 64)⟩,⟨⟨Z277,(R Z5432 u22 22),Z277,Z277⟩,(R u27 Z1383 27),(R u109 Z2321 109),Z3575⟩,⟨⟨Z475,Z5764,Z475,Z475⟩,(R (R Z1673 u88 88) u94 94),(R u113 Z2555 113),Z3882⟩,⟨⟨Z762,(R (R Z7067 u16 16) u64 64),Z762,Z762⟩,Z1996,Z2834,(R (R Z4712 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5089 u22 22) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),(R Z7811 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2214 43),(R u126 Z3294 126)⟩,⟨⟨Z331,(R (R (R Z5470 u22 22) u60 60) u124 124),Z331,Z331⟩,(R u30 Z1473 30),(R u126 (R u109 Z2358 109) 126),Z3672⟩,⟨⟨Z512,(R (R Z5815 u60 60) u124 124),Z512,Z512⟩,Z1775,(R u84 Z2661 84),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R Z824 u78 78),(R Z7201 u64 64),(R Z824 u78 78),(R Z824 u78 78)⟩,Z2051,(R Z2891 u88 88),(R Z4812 u22 22)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5179 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1286,(R u107 Z2238 107),Z3392⟩,⟨⟨Z357,(R Z5505 u22 22),Z357,Z357⟩,Z1572,(R (R Z2458 u16 16) u64 64),Z3722⟩,⟨⟨(R Z590 u16 16),(R (R Z5863 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1858,Z2731,(R Z4352 u22 22)⟩,⟨⟨(R Z908 u22 22),(R (R Z7341 u16 16) u88 88),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2067,(R Z2996 u124 124),(R (R Z4902 u60 60) u124 124)⟩⟩,⟨⟨⟨Z189,(R (R Z5265 u60 60) u124 124),Z189,Z189⟩,(R u30 Z1326 30),(R u107 Z2277 107),Z3464⟩,⟨⟨Z397,(R (R Z5722 u60 60) u124 124),Z397,Z397⟩,Z1608,(R u113 Z2510 113),Z3774⟩,⟨⟨(R u45 Z633 45),(R Z6776 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1943,Z2792,Z4592⟩,⟨⟨(R u84 Z1025 84),(R (R Z7433 u64 64) u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2089,(R u109 Z3145 109),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z7672 u64 64) u88 88),Z1128,Z1128⟩,Z2178,Z3237⟩,⟨⟨Z289,(R Z5437 u22 22),Z289,Z289⟩,Z1413,(R u109 Z2326 109),Z3613⟩,⟨⟨Z488,Z5770,Z488,Z488⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2588 49),Z3886⟩,⟨⟨Z775,Z7146,Z775,Z775⟩,Z2020,Z2844,Z4738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5097 u22 22) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u87 Z1194 87),(R u43 Z2223 43),(R u126 Z3304 126)⟩,⟨⟨(R u87 Z336 87),(R Z5480 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1507,(R u45 (R u43 Z2383 43) 45),Z3680⟩,⟨⟨(R u107 Z542 107),(R (R Z5832 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1782,(R u84 Z2673 84),(R Z4188 u78 78)⟩,⟨⟨(R Z829 u78 78),(R Z7247 u64 64),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2055,(R u113 Z2921 113),Z4860⟩⟩,⟨⟨⟨Z174,(R (R (R Z5187 u60 60) u78 78) u124 124),Z174,Z174⟩,(R Z1304 u91 91),Z2242,Z3432⟩,⟨⟨Z365,Z5611,Z365,Z365⟩,(R u27 Z1578 27),Z2481,Z3737⟩,⟨⟨Z612,(R (R Z6289 u16 16) u64 64),Z612,Z612⟩,Z1886,(R u126 Z2762 126),(R (R Z4457 u60 60) u124 124)⟩,⟨⟨(R u84 Z924 84),(R (R Z7361 u16 16) u64 64),(R u84 Z924 84),(R u84 Z924 84)⟩,Z2077,(R u107 Z3037 107),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5274 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,(R u45 Z2301 45),Z3491⟩,⟨⟨(R Z404 u88 88),Z5739,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u87 Z1618 87),(R u113 Z2515 113),Z3829⟩,⟨⟨(R u109 Z660 109),Z6898,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1965,Z2818,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u84 Z1035 84),(R Z7452 u64 64),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2093,(R u126 Z3185 126),Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5003,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z7563 u64 64),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z2099,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z239 65),Z5299,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1354 u94 94),(R u45 Z2311 45),Z3519⟩,⟨⟨(R u65 Z440 65),(R (R Z5747 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u30 Z1636 30),(R u49 Z2531 49),Z3854⟩,⟨⟨(R Z693 u16 16),(R Z6970 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1981,(R u87 Z2823 87),Z4674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5051 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z7696 u64 64),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2203,Z3258⟩,⟨⟨(R Z298 u78 78),(R Z5455 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u84 Z1450 84),(R u45 Z2331 45),Z3619⟩,⟨⟨Z501,(R (R Z5780 u60 60) u124 124),Z501,Z501⟩,Z1731,(R u113 Z2613 113),Z4048⟩,⟨⟨Z811,(R (R Z7176 u16 16) u88 88),Z811,Z811⟩,Z2043,(R Z2866 u64 64),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5143 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u87 Z1199 87) u88 88),(R u107 Z2228 107),Z3323⟩,⟨⟨Z344,(R Z5493 u22 22),Z344,Z344⟩,(R Z1517 u94 94),(R u109 (R u107 Z2419 107) 109),Z3707⟩,⟨⟨(R Z559 u91 91),(R (R Z5851 u60 60) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u107 Z1818 107),(R u113 Z2708 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7297 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2060,Z2946,(R (R Z4873 u60 60) u124 124)⟩⟩,⟨⟨⟨Z180,(R Z5217 u22 22),Z180,Z180⟩,(R u30 Z1313 30),(R u43 Z2249 43),Z3451⟩,⟨⟨(R Z379 u16 16),Z5638,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1588,Z2486,Z3760⟩,⟨⟨Z617,(R Z6715 u16 16),Z617,Z617⟩,(R u45 Z1892 45),(R u126 Z2775 126),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z7389 u16 16),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z2082,(R u45 Z3119 45),(R (R Z4934 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5009 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1070 87),(R Z7596 u64 64),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z262,Z5306,Z262,Z262⟩,(R Z1359 u94 94),(R u109 Z2317 109),Z3553⟩,⟨⟨Z460,Z5757,Z460,Z460⟩,Z1661,(R u113 Z2551 113),Z3875⟩,⟨⟨(R Z748 u16 16),(R (R Z7056 u16 16) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1993,(R u87 Z2831 87),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5066 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1187 87),Z7803,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2211 43),Z3263⟩,⟨⟨Z309,(R Z5459 u22 22),Z309,Z309⟩,(R (R Z1462 u91 91) u124 124),(R u45 Z2338 45),Z3653⟩,⟨⟨(R Z508 u78 78),(R (R Z5804 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1770,Z2626,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨Z821,Z7192,Z821,Z821⟩,Z2048,(R Z2888 u88 88),(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨Z152,(R Z5166 u78 78),Z152,Z152⟩,Z1254,(R u107 Z2233 107),Z3352⟩,⟨⟨Z353,(R (R (R Z5500 u22 22) u60 60) u124 124),Z353,Z353⟩,(R u30 Z1525 30),Z2446,Z3715⟩,⟨⟨(R Z587 u16 16),(R (R Z5857 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1837,(R u113 Z2720 113),(R Z4326 u22 22)⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z7336 u16 16) u88 88),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,Z2064,(R u126 Z2989 126),(R (R Z4895 u60 60) u124 124)⟩⟩,⟨⟨⟨Z185,(R (R Z5244 u60 60) u124 124),Z185,Z185⟩,(R u30 Z1320 30),(R u107 Z2272 107),Z3460⟩,⟨⟨Z388,(R (R Z5647 u60 60) u124 124),Z388,Z388⟩,Z1602,(R u49 Z2505 49),Z3764⟩,⟨⟨(R u45 Z627 45),Z6745,(R u45 Z627 45),(R u45 Z627 45)⟩,(R u109 Z1930 109),(R u126 Z2780 126),Z4568⟩,⟨⟨(R u84 Z1018 84),(R Z7424 u88 88),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2086,(R u126 (R u109 Z3139 109) 126),(R Z4960 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5026 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1083 87),(R Z7663 u88 88),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2155,(R Z3234 u64 64)⟩,⟨⟨Z283,(R Z5434 u22 22),Z283,Z283⟩,(R u27 Z1384 27),(R u109 Z2322 109),Z3578⟩,⟨⟨Z477,(R (R Z5765 u60 60) u124 124),Z477,Z477⟩,(R (R Z1675 u88 88) u94 94),(R u113 Z2556 113),Z3883⟩,⟨⟨Z772,(R Z7081 u64 64),Z772,Z772⟩,Z2006,Z2840,(R (R Z4726 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5091 u22 22) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),(R Z7822 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u43 Z2216 43),Z3298⟩,⟨⟨(R u87 Z332 87),(R Z5473 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1503,(R u109 Z2360 109),Z3675⟩,⟨⟨(R u43 Z519 43),(R (R Z5820 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1778,(R u84 Z2664 84),(R Z4148 u78 78)⟩,⟨⟨(R Z825 u78 78),(R Z7232 u88 88),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2052,(R Z2892 u88 88),(R (R Z4835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1287,(R u107 Z2239 107),Z3395⟩,⟨⟨Z359,(R (R (R Z5507 u22 22) u60 60) u124 124),Z359,Z359⟩,(R u27 Z1573 27),(R (R Z2459 u16 16) u64 64),Z3724⟩,⟨⟨(R Z591 u16 16),(R (R Z5867 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1875,Z2734,(R (R (R Z4357 u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 Z920 84),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u84 Z920 84),(R u84 Z920 84)⟩,Z2068,Z2999,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5268,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1335,(R u45 Z2297 45),Z3465⟩,⟨⟨(R Z400 u88 88),(R (R Z5729 u60 60) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u87 Z1612 87),(R u113 Z2512 113),Z3823⟩,⟨⟨(R u45 Z634 45),(R Z6862 u64 64),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1949,Z2795,Z4596⟩,⟨⟨(R u84 Z1029 84),(R Z7443 u64 64),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2090,(R u109 Z3147 109),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5043,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,(R Z7675 u88 88),Z1131,Z1131⟩,Z2180,Z3238⟩,⟨⟨Z292,(R Z5438 u22 22),Z292,Z292⟩,(R u27 Z1414 27),(R u109 Z2327 109),Z3614⟩,⟨⟨Z489,(R (R Z5771 u60 60) u124 124),Z489,Z489⟩,(R u49 (R u1 Z1694 1) 49),(R u49 Z2591 49),(R Z3990 u22 22)⟩,⟨⟨Z776,(R Z7151 u64 64),Z776,Z776⟩,Z2021,Z2847,Z4740⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5098 u22 22) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u87 Z1195 87) u88 88),(R u43 Z2224 43),(R u126 Z3305 126)⟩,⟨⟨(R u87 Z340 87),(R (R (R Z5485 u22 22) u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,(R Z1513 u94 94),(R u45 (R u43 Z2393 43) 45),Z3682⟩,⟨⟨(R u107 Z545 107),(R (R Z5836 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1784,(R Z2675 u124 124),(R Z4196 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7255,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2056,(R u113 Z2928 113),Z4861⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1306 u91 91),(R u43 Z2243 43),Z3433⟩,⟨⟨Z366,(R (R Z5614 u60 60) u124 124),Z366,Z366⟩,(R u27 Z1579 27),Z2482,Z3739⟩,⟨⟨Z613,(R (R Z6291 u16 16) u64 64),Z613,Z613⟩,Z1887,(R u126 Z2768 126),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z926,(R Z7372 u16 16),Z926,Z926⟩,Z2078,(R u107 Z3042 107),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5282 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1342,(R u45 Z2306 45),Z3496⟩,⟨⟨(R Z405 u88 88),(R (R Z5740 u60 60) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,(R Z1621 u91 91),(R u113 Z2516 113),Z3830⟩,⟨⟨(R u109 Z663 109),(R Z6900 u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1966,Z2819,Z4624⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z7467 u64 64),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2094,(R u126 Z3189 126),Z4987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z7565 u64 64),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2100,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z244,(R (R Z5300 u60 60) u124 124),Z244,Z244⟩,(R Z1355 u94 94),(R u45 Z2312 45),Z3545⟩,⟨⟨(R u65 Z449 65),(R (R Z5751 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1650 u16 16) u64 64),(R u49 Z2532 49),Z3861⟩,⟨⟨Z724,(R Z6976 u88 88),Z724,Z724⟩,Z1988,Z2827,Z4676⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5055 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z7711 u64 64),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2204,Z3260⟩,⟨⟨(R Z299 u78 78),(R Z5456 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1451,(R u45 Z2333 45),Z3620⟩,⟨⟨Z505,(R (R Z5783 u60 60) u124 124),Z505,Z505⟩,Z1742,(R u113 Z2614 113),(R Z4052 u78 78)⟩,⟨⟨Z812,(R Z7178 u16 16),Z812,Z812⟩,Z2044,Z2867,Z4771⟩⟩,⟨⟨⟨Z139,(R (R (R Z5145 u60 60) u78 78) u124 124),Z139,Z139⟩,Z1221,(R u107 Z2229 107),Z3328⟩,⟨⟨(R u87 Z345 87),(R Z5494 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1518,(R u109 (R u107 Z2420 107) 109),Z3708⟩,⟨⟨Z565,Z5853,Z565,Z565⟩,(R u107 Z1819 107),(R u113 Z2714 113),Z4250⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7299 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2061,(R (R Z2968 u60 60) u62 62),(R (R Z4880 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5219 u22 22) u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u30 Z1314 30),(R u43 Z2251 43),Z3452⟩,⟨⟨Z380,(R (R Z5640 u60 60) u124 124),Z380,Z380⟩,(R u27 Z1591 27),(R u49 Z2490 49),Z3761⟩,⟨⟨Z618,Z6725,Z618,Z618⟩,(R u109 Z1918 109),Z2776,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z7394 u16 16) u64 64),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,Z2083,(R u45 Z3121 45),(R Z4953 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5011,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1071 87),(R Z7646 u88 88),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R Z268 u22 22),(R (R Z5307 u60 60) u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u27 Z1381 27),(R u109 Z2319 109),Z3555⟩,⟨⟨Z471,(R (R Z5758 u60 60) u124 124),Z471,Z471⟩,Z1670,(R u113 Z2553 113),Z3880⟩,⟨⟨(R Z749 u16 16),(R Z7060 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1994,(R u87 Z2832 87),(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5067 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1188 87),Z7804,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2212 43),(R u126 Z3292 126)⟩,⟨⟨Z328,(R (R (R Z5461 u22 22) u60 60) u124 124),Z328,Z328⟩,Z1466,(R u109 Z2356 109),Z3654⟩,⟨⟨(R Z510 u78 78),(R (R Z5808 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1771,Z2628,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z822,Z7194,Z822,Z822⟩,Z2049,(R Z2889 u88 88),Z4783⟩⟩,⟨⟨⟨Z159,(R (R (R Z5169 u60 60) u78 78) u124 124),Z159,Z159⟩,(R u27 Z1255 27),(R u107 Z2234 107),Z3357⟩,⟨⟨Z354,(R Z5502 u22 22),Z354,Z354⟩,(R u30 Z1531 30),(R Z2456 u64 64),Z3716⟩,⟨⟨(R Z588 u16 16),Z5859,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1841,(R u113 Z2725 113),(R Z4338 u22 22)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z7337 u16 16) u88 88),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,Z2065,(R u126 Z2990 126),Z4897⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5262,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u30 Z1324 30),(R u107 Z2273 107),Z3462⟩,⟨⟨Z390,(R (R Z5651 u60 60) u124 124),Z390,Z390⟩,(R u87 Z1606 87),(R u113 Z2508 113),Z3765⟩,⟨⟨(R u45 Z628 45),(R (R Z6767 u16 16) u88 88),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u109 Z1931 109),Z2783,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u84 Z1019 84),(R Z7426 u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2087,(R u126 (R u109 Z3141 109) 126),(R Z4961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5033 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z7664 u88 88),Z1093,Z1093⟩,Z2176,(R Z3235 u64 64)⟩,⟨⟨Z285,(R Z5435 u22 22),Z285,Z285⟩,(R u27 Z1385 27),(R u109 Z2323 109),Z3579⟩,⟨⟨Z478,Z5768,Z478,Z478⟩,(R Z1676 u88 88),(R u113 Z2557 113),Z3884⟩,⟨⟨Z773,(R (R Z7117 u64 64) u88 88),Z773,Z773⟩,Z2017,Z2841,(R (R Z4728 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5093 u22 22) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u87 Z1192 87),(R u43 Z2217 43),Z3299⟩,⟨⟨(R u87 Z334 87),(R Z5477 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1504,(R u126 (R u109 Z2361 109) 126),Z3677⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5825 u60 60) u124 124),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,Z1780,Z2666,(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z826 u78 78),(R (R Z7237 u64 64) u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2053,(R u49 Z2898 49),(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R Z5182 u78 78),Z172,Z172⟩,Z1290,(R u107 Z2240 107),Z3399⟩,⟨⟨Z360,Z5602,Z360,Z360⟩,Z1575,(R (R Z2460 u16 16) u64 64),Z3733⟩,⟨⟨Z592,(R (R Z5870 u60 60) u124 124),Z592,Z592⟩,Z1884,Z2737,(R (R (R Z4358 u22 22) u60 60) u124 124)⟩,⟨⟨(R u84 Z921 84),(R (R Z7352 u16 16) u64 64),(R u84 Z921 84),(R u84 Z921 84)⟩,Z2069,(R u43 Z3011 43),(R (R Z4906 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5269,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1336,(R u45 Z2299 45),Z3467⟩,⟨⟨(R Z402 u88 88),(R (R Z5735 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u87 Z1613 87),(R u113 Z2513 113),Z3826⟩,⟨⟨(R u109 Z657 109),(R Z6885 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1956,Z2815,Z4600⟩,⟨⟨(R u84 Z1030 84),Z7445,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2091,(R u109 Z3150 109),Z4982⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5044 u60 60) u124 124),Z35,Z35⟩,⟨Z1140,(R Z7676 u88 88),Z1140,Z1140⟩,Z2197,Z3239⟩,⟨⟨(R Z294 u78 78),(R Z5439 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u27 Z1416 27),(R u109 Z2328 109),Z3615⟩,⟨⟨Z495,Z5775,Z495,Z495⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2602 113),(R Z3992 u22 22)⟩,⟨⟨Z808,Z7155,Z808,Z808⟩,Z2022,Z2850,(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z87,Z87⟩,(R (R u87 Z1196 87) u88 88),(R u43 Z2225 43),(R u126 Z3306 126)⟩,⟨⟨Z341,(R Z5487 u22 22),Z341,Z341⟩,(R Z1514 u94 94),(R u45 (R u43 Z2394 43) 45),Z3683⟩,⟨⟨(R u107 Z547 107),(R (R Z5840 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z1789 43),(R u49 Z2688 49),Z4230⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7256 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2057,(R u113 Z2934 113),Z4863⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5209 u22 22),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1307,(R u43 Z2244 43),Z3434⟩,⟨⟨Z372,(R (R Z5622 u60 60) u124 124),Z372,Z372⟩,Z1582,Z2483,Z3756⟩,⟨⟨Z614,(R Z6348 u64 64),Z614,Z614⟩,Z1888,(R u126 Z2769 126),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨Z934,(R (R Z7376 u16 16) u64 64),Z934,Z934⟩,Z2079,(R (R Z3047 u91 91) u124 124),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5289 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1347,(R u45 Z2307 45),Z3498⟩,⟨⟨(R u1 Z423 1),Z5742,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1625,(R u113 Z2518 113),Z3831⟩,⟨⟨(R u109 Z664 109),(R (R Z6920 u16 16) u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1967,(R u87 Z2820 87),(R (R Z4638 u60 60) u124 124)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z7488 u64 64),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2095,(R u126 Z3195 126),(R (R Z4988 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21769 ok21769)
