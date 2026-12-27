import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s34692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 129756533588076) (lf 57349)) (node (lf 1279072873654468628) (lf 123154966364176) (lf 8781587017975575740452) (lf 1279072873654468628)) (node (lf 106115557187757) (lf 864783498035396638) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778560549) (lf 900825490804768822) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 136352529317912) (lf 6493893502061884063756) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 139648177504280) (lf 1062952878098710578) (lf 100616656707719)) (node (lf 14564335817) (lf 1117005967889383454) (lf 14564335817) (lf 14564335817)) (node (lf 1144045712696983758) (lf 17047486656) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113809185431687) (lf 927848737702264884) (lf 846770197963816974) (lf 113809185431687)) (node (lf 130304812884139) (lf 1008908581313396760) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 900814488306303020) (lf 1744981) (lf 1744981)) (node (lf 17114816751) (lf 1004410478438940684) (lf 17114816751) (lf 17114816751))) (node (node (lf 83418980840616371454885892) (lf 7822104113566684741648) (lf 103365100175396) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 98959536537628) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 109964048269358) (lf 2056415) (lf 2056415)) (node (lf 3162411) (lf 116009483042852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3408241) (lf 1099008065611399276) (lf 1597579)) (node (lf 88521357598865) (lf 7822239221555506102288) (lf 1062952877293404198) (lf 88521357598865)) (node (lf 17114259615) (lf 1116987276191432734) (lf 17114259615) (lf 17114259615)) (node (lf 2023655) (lf 1117005969499996214) (lf 2023655) (lf 2023655))) (node (node (lf 7379454313395251101828) (lf 15033720860) (lf 1098966279404814348) (lf 7379454313395251101828)) (node (lf 31339370061833) (lf 756688303369289752) (lf 1062957276816310340) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 1116987276862521384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260282928) (lf 139652204494924) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 26939175837705) (lf 107215270133818) (lf 8781587005880947834894) (lf 26939175837705)) (node (lf 8707709974640019669132) (lf 136349643014168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729159) (lf 1008906383632285740) (lf 729159) (lf 729159)) (node (lf 3293449) (lf 1004399483456716814) (lf 3293449) (lf 3293449))) (node (node (lf 2080579607) (lf 136349105750032) (lf 1071953479075741744) (lf 2080579607)) (node (lf 134702322573477) (lf 123157382332444) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101305045) (lf 136353266909230) (lf 15101305045) (lf 15101305045)) (node (lf 3195187) (lf 950357389050527782) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 8781316786604770230280) (lf 11074084997)) (node (lf 319523) (lf 136352327925776) (lf 1062942977796014122) (lf 319523)) (node (lf 46734412161093) (lf 810734799445983262) (lf 46734412161093) (lf 46734412161093)) (node (lf 126459139653800) (lf 1117002671233499194) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 13624270987) (lf 954870333990141982) (lf 792710503989641228) (lf 13624270987)) (node (lf 90067113590792198824411146) (lf 7822194189957278826520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405532717199) (lf 1144013272673321000) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498644) (lf 950340894362599432) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 97317584773263) (lf 16644571299) (lf 9002749779680795328532) (lf 97317584773263)) (node (lf 3288719405) (lf 837756396002066460) (lf 3288719405) (lf 3288719405)) (node (lf 1826967) (lf 1117002670293975084) (lf 1826967) (lf 1826967)) (node (lf 3326229) (lf 116011094409236) (lf 3326229) (lf 3326229))) (node (node (lf 48932092846101) (lf 6346436645261274316816) (lf 846768000416923684) (lf 48932092846101)) (node (lf 11437512781245968695318) (lf 123157785034780) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 876645) (lf 7822257255745224917044) (lf 876645) (lf 876645)) (node (lf 3473723) (lf 950373881993625642) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 123158389719056) (lf 7674638242969750470664) (lf 13355786375)) (node (lf 125905692598437) (lf 139653010292752) (lf 1098975073886732336) (lf 125905692598437)) (node (lf 13893165191) (lf 1116994972772941854) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 123158725656648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174300680324) (lf 98966985670702) (lf 9003074034455920082956) (lf 79174300680324)) (node (lf 59926672416811) (lf 810731500911099928) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416017) (lf 136352328122408) (lf 5436416017) (lf 5436416017)) (node (lf 16712114393) (lf 1062972116733624328) (lf 16712114393) (lf 16712114393))) (node (node (lf 7674638256168252850316) (lf 136353670520916) (lf 936830091722686484) (lf 7674638256168252850316)) (node (lf 105564995911824) (lf 92364077334556) (lf 105564995911824) (lf 105564995911824)) (node (lf 16711885001) (lf 837768490630152238) (lf 16711885001) (lf 16711885001)) (node (lf 3490079) (lf 12617777235) (lf 3490079) (lf 3490079))) (node (node (lf 972861642219094152) (lf 864785696119160848) (lf 7674647265562168016932) (lf 972861642219094152)) (node (lf 1531963) (lf 17046274076) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 123157382529076) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 116011094655026) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 130856850522222) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 6862999522521609830416) (lf 792724797640802342) (lf 1302559)) (node (lf 105565801365676) (lf 1008898686111252510) (lf 105565801365676) (lf 105565801365676)) (node (lf 1876133) (lf 123158188703798) (lf 1876133) (lf 1876133))) (node (node (lf 110510650499207) (lf 92369915805724) (lf 8781289767206029213708) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 6641539518842936737816) (lf 9002893911361545863218) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 1144030864188538910) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630414) (lf 123158724706376) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7600770206283894702214) (lf 136351522775092) (lf 7674638246268285353998) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 105563317436440) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 123156845412396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 1071972719187050508) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 711647907975233552) (lf 792724804620124198) (lf 117110136283283)) (node (lf 29140480991253) (lf 109955994992668) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728667) (lf 15033958446) (lf 1728667) (lf 1728667)) (node (lf 3309867) (lf 122608164306980) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3228021) (lf 720652915320127496) (lf 1089541)) (node (lf 123705863954577) (lf 864793392700669968) (lf 8781532975879558823974) (lf 123705863954577)) (node (lf 139650863120542) (lf 105563719843870) (lf 139650863120542) (lf 139650863120542)) (node (lf 16040911015) (lf 1144030865799151670) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 756694358199435294) (lf 8707601870102859120652) (lf 1138699)) (node (lf 11342766245) (lf 864783497632743448) (lf 1099008064067895404) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 837761893560336424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 1117009269645541454) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 136352529596474) (lf 87970862792724) (lf 10035389073414974177288)) (node (lf 61026184060971) (lf 1144027565250953240) (lf 61026184060971) (lf 61026184060971)) (node (lf 974919) (lf 837764093791649836) (lf 974919) (lf 974919)) (node (lf 3244301) (lf 1062965520066510862) (lf 3244301) (lf 3244301))) (node (node (lf 10671562903) (lf 711647909048991760) (lf 12617777208) (lf 10671562903)) (node (lf 134702859460757) (lf 105565330522140) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843423) (lf 139652204494894) (lf 1843423) (lf 1843423)) (node (lf 3326259) (lf 122608164323366) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 936836692550746120) (lf 13221601413)) (node (lf 1368227) (lf 1144024266179149840) (lf 1071960076816597034) (lf 1368227)) (node (lf 117111478853765) (lf 6863008537417445982238) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742763) (lf 139650459598906) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 139651064250398) (lf 846774595876175884) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 810731499300438040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297806) (lf 7822239234749645635624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1103514964915290292) (lf 1004392885984198664) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 97316510998665) (lf 139651400097864) (lf 8707628896098669903892) (lf 97316510998665)) (node (lf 26941055115281) (lf 927828389891653660) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002143725928598) (lf 136350985191468) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3490073) (lf 1062965520469164052) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252196339615170568) (lf 6862945479326081286160) (lf 765702100364902436) (lf 84628054252196339615170568)) (node (lf 16577388723) (lf 12885524508) (lf 16577388723) (lf 16577388723)) (node (lf 942183) (lf 900825490670551092) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 1071979318270083114) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 734173610880778264) (lf 936823494652919816) (lf 11208417415)) (node (lf 125906229502117) (lf 774702701744455704) (lf 1071960077219250224) (lf 125906229502117)) (node (lf 44535120437257) (lf 927847086958428190) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 116561118134348) (lf 7315497005) (lf 7315497005))) (node (node (lf 94567664820356) (lf 12885450798) (lf 747685508603494414) (lf 94567664820356)) (node (lf 26941055082509) (lf 1144013271599579160) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 123156577222696) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816755) (lf 1004380791624548364) (lf 17114816755) (lf 17114816755))) (node (node (lf 3422724115) (lf 17047486659) (lf 1062952876085444628) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 139649251344412) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1007709) (lf 123157382332462) (lf 1007709) (lf 1007709)) (node (lf 3227941) (lf 116012436684880) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 7822194185559232315408) (lf 103365099323428) (lf 3959660571)) (node (lf 1414197357163397146) (lf 139651801792540) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1925315) (lf 1117005969365778484) (lf 1925315) (lf 1925315)) (node (lf 3539277) (lf 1071972721737187378) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1062965523690389572) (lf 1335429)) (node (lf 1288081172555022350) (lf 7600869285471334072336) (lf 801731996895559718) (lf 1288081172555022350)) (node (lf 12953542815) (lf 6641602572536254922782) (lf 12953542815) (lf 12953542815)) (node (lf 16443547845) (lf 1117002670965063734) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 100066497314844) (lf 7674512144379207122956) (lf 92918464454789)) (node (lf 31338833174565) (lf 7379409281792660979736) (lf 114361826410552) (lf 31338833174565)) (node (lf 44535388921925) (lf 6641602578033813061672) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976881) (lf 1117009269242888264) (lf 7449976881) (lf 7449976881))) (node (node (lf 927828394254614662) (lf 107214598144054) (lf 103363622928398) (lf 927828394254614662)) (node (lf 103915460010125) (lf 136352327991320) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 7379508371979579588652) (lf 134705007206597) (lf 134705007206597)) (node (lf 3260675) (lf 950340894765252622) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 810727101253779472) (lf 792727003643379754) (lf 117110136283269)) (node (lf 64325255864357) (lf 15032762396) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 123158724673582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506477) (lf 1062972118612672548) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 8781280757807751200776) (lf 1409392645)) (node (lf 123708011454617) (lf 1008908580776525840) (lf 846773498377797674) (lf 123708011454617)) (node (lf 12953460897) (lf 954849988058660894) (lf 12953460897) (lf 12953460897)) (node (lf 16711999657) (lf 900825491073204282) (lf 16711999657) (lf 16711999657))) (node (node (lf 5033271307) (lf 878300893987373086) (lf 8781397853597086302220) (lf 5033271307)) (node (lf 97318121808009) (lf 1116985076765491224) (lf 97318121808009) (lf 97318121808009)) (node (lf 100948774286038799349235726) (lf 123156576976936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 139653010849876) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605734408) (lf 12886237260) (lf 6272631656766815633428) (lf 10035389090457605734408)) (node (lf 25841409253391) (lf 136354475474968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777875) (lf 900825490133680172) (lf 1777875) (lf 1777875)) (node (lf 3375377) (lf 1098994317085540366) (lf 3375377) (lf 3375377))) (node (node (lf 12282159251) (lf 864777999537651728) (lf 129754989854828) (lf 12282159251)) (node (lf 1098981675319574676) (lf 954863182198259740) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709890896033) (lf 6863008549512073887796) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 1071972720931880998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 819744752043212816) (lf 6494001586253917896712) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 139647641026576) (lf 801737494453698608) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 7822239229252087496734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 1117009268303364154) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217805837) (lf 139649252352040) (lf 1062926485121597452) (lf 42334217805837)) (node (lf 837764100167843978) (lf 900803493190025240) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465229) (lf 837761894768394280) (lf 5436465229) (lf 5436465229)) (node (lf 17114800375) (lf 1004399483054063624) (lf 17114800375) (lf 17114800375))) (node (node (lf 114910844559501) (lf 15033983052) (lf 7674638249566820237332) (lf 114910844559501)) (node (lf 106114751766697) (lf 139648580173852) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973286937) (lf 1144027566593130540) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 116009483894820) (lf 3440925) (lf 3440925))) (node (node (lf 84122774184073) (lf 7822176171160722800656) (lf 6567833613938326896676) (lf 84122774184073)) (node (lf 31339772813353) (lf 16644571164) (lf 31339772813353) (lf 31339772813353)) (node (lf 942147) (lf 123158188687412) (lf 942147) (lf 942147)) (node (lf 3293509) (lf 122607358115888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 819744752580083736) (lf 1071960074534895624) (lf 22541666164743)) (node (lf 8412526037914533249156) (lf 837753097467166744) (lf 8707800048277673082928) (lf 8412526037914533249156)) (node (lf 12101460473106039095304) (lf 139650862923806) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130307833233580) (lf 954876383585796174) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 43433863553039) (lf 15033983022) (lf 1071944681774759950) (lf 43433863553039)) (node (lf 11068532859376786292748) (lf 819738700165857304) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322158224) (lf 1117009267095404584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846250171) (lf 1004392886252634124) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 6198790635077291409424) (lf 8707745989688981749780) (lf 7748434236364146507923)) (node (lf 102816619602099) (lf 105564659351580) (lf 102816619602099) (lf 102816619602099)) (node (lf 614427) (lf 123157516566574) (lf 614427) (lf 614427)) (node (lf 3162407) (lf 134154579869812) (lf 3162407) (lf 3162407))) (node (node (lf 10671579275) (lf 810727101253926928) (lf 1098968476816965668) (lf 10671579275)) (node (lf 16845873339) (lf 16644833308) (lf 16845873339) (lf 16845873339)) (node (lf 1597603) (lf 1144030865664933940) (lf 1597603) (lf 1597603)) (node (lf 3457359) (lf 14966816824) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1071972723750453328) (lf 1335431)) (node (lf 10805829783) (lf 1144013271062708240) (lf 936839987327336486) (lf 10805829783)) (node (lf 17114341535) (lf 774706002426953758) (lf 17114341535) (lf 17114341535)) (node (lf 7449927719) (lf 136351656280118) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261177481) (lf 13086851100) (lf 103364831576076) (lf 110512261177481)) (node (lf 31338833174537) (lf 1008893188150378520) (lf 1062963868517138488) (lf 31338833174537)) (node (lf 44535388872717) (lf 7379472340983537303592) (lf 44535388872717) (lf 44535388872717)) (node (lf 893009) (lf 136353266909260) (lf 893009) (lf 893009))) (node (node (lf 44531361898509) (lf 123158390030390) (lf 1071960074937548814) (lf 44531361898509)) (node (lf 6936768500368374268044) (lf 1117002668951797784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406084) (lf 6863008545114027376684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 1004393985898496014) (lf 3547567) (lf 3547567))) (node (node (lf 7822230218758660702340) (lf 79169937702928) (lf 801737501433020464) (lf 7822230218758660702340)) (node (lf 103915996995749) (lf 837768490630152220) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241820701) (lf 116553870311470) (lf 6241820701) (lf 6241820701)) (node (lf 3244337) (lf 950352991003951142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 7674485120582419595272) (lf 4630683653)) (node (lf 1008911880453079192) (lf 105562780565520) (lf 846774597889441834) (lf 1008911880453079192)) (node (lf 1614019) (lf 6715425577628246376478) (lf 1614019) (lf 1614019)) (node (lf 15369576617) (lf 123158188736570) (lf 15369576617) (lf 15369576617))) (node (node (lf 11476770955) (lf 107215269904414) (lf 7674611223571009454092) (lf 11476770955)) (node (lf 792726454291169416) (lf 6715389545532692463640) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912858300559) (lf 810740297004122152) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641320629) (lf 130856044576863) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114908697059469) (lf 116561118781524) (lf 846766899831537684) (lf 114908697059469)) (node (lf 11142328842871013425166) (lf 774706000279355420) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728711) (lf 123158188621868) (lf 1728711) (lf 1728711)) (node (lf 3522833) (lf 950352989795991572) (lf 3522833) (lf 3522833))) (node (node (lf 1253401) (lf 7822131135164449013776) (lf 1062957274937262148) (lf 1253401)) (node (lf 31339772796967) (lf 105565598990364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1013431976714764448) (lf 1116992775226048564) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277113) (lf 950357389318963242) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 107212048007184) (lf 846770197561163784) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 1008922874427899920) (lf 9002812845468741419056) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 864793393640194078) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 139654621249594) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098436) (lf 927848737165393964) (lf 1071960074803331084) (lf 81000834017453136398098436)) (node (lf 1053944578863022218) (lf 123155503235096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465169) (lf 105564391178280) (lf 5436465169) (lf 5436465169)) (node (lf 17114783975) (lf 116011094310920) (lf 17114783975) (lf 17114783975))) (node (node (lf 114910844690577) (lf 123159128334414) (lf 7674647256766074994708) (lf 114910844690577)) (node (lf 864788446778294416) (lf 819747494782369820) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564368537) (lf 136354475638828) (lf 14564368537) (lf 14564368537)) (node (lf 3359007) (lf 122606956314666) (lf 3359007) (lf 3359007))) (node (node (lf 119307817394313) (lf 774698303832293392) (lf 8707655926492527198244) (lf 119307817394313)) (node (lf 11511025036863824265240) (lf 136352864206876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1990885) (lf 1008916279773954100) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 1062965522348212272) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926016521) (lf 927848735823216664) (lf 8707800026287440527368) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 927825091356753944) (lf 936846584397103154) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 954849988058906654) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 123159530963028) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 105565197197364) (lf 747675607227482126) (lf 81605370723237347941498886)) (node (lf 130304007577771) (lf 1144014371111223320) (lf 130304007577771) (lf 130304007577771)) (node (lf 1745107) (lf 810742494416715820) (lf 1745107) (lf 1745107)) (node (lf 958573) (lf 950357387305697292) (lf 958573) (lf 958573))) (node (node (lf 46731190542357) (lf 6715299469142098378768) (lf 747687708834709540) (lf 46731190542357)) (node (lf 8929061901273753084066) (lf 954857684640038940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810635) (lf 954865381221548078) (lf 1810635) (lf 1810635)) (node (lf 3309863) (lf 950352990869733412) (lf 3309863) (lf 3309863))) (node (node (lf 837756402512576650) (lf 900799095143514128) (lf 1071960076413943844) (lf 837756402512576650)) (node (lf 12550758555) (lf 756691601904173086) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 864793395250806838) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 134154579509304) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 129757338894444) (lf 90119)) (node (lf 1279072873654468620) (lf 136349105897488) (lf 9003083054849314373668) (lf 1279072873654468620)) (node (lf 103916399665325) (lf 7379454321087469649950) (lf 103916399665325) (lf 103916399665325)) (node (lf 1941733) (lf 105565330702390) (lf 1941733) (lf 1941733))) (node (node (lf 79791760605869320014209030) (lf 139651064201240) (lf 846754804666581004) (lf 79791760605869320014209030)) (node (lf 819747502366670982) (lf 6198817661073102192664) (lf 1071960077353467954) (lf 819747502366670982)) (node (lf 14027399305) (lf 1144027565653606430) (lf 14027399305) (lf 14027399305)) (node (lf 139654017663206) (lf 17047683264) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 113810124972175) (lf 954862087988478004) (lf 6567833601843698991118) (lf 113810124972175)) (node (lf 130303739125901) (lf 1116994972370288664) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045637) (lf 94563100639276) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114783983) (lf 950373879980359692) (lf 17114783983) (lf 17114783983))) (node (node (lf 83418980840616371656237060) (lf 1008889889078575120) (lf 936838893184614436) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 100059182383132) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 12885524526) (lf 1826971) (lf 1826971)) (node (lf 3195179) (lf 122606552809508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1099008066416705644) (lf 1335443)) (node (lf 106113677910169) (lf 1008906381753237520) (lf 1071960076548161574) (lf 106113677910169)) (node (lf 105565600006302) (lf 1144008873955655710) (lf 105565600006302) (lf 105565600006302)) (node (lf 1892551) (lf 1144027567264219190) (lf 1892551) (lf 1892551))) (node (node (lf 7379454317793297612932) (lf 15033983004) (lf 6272631652368769122316) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 6641584554839210524696) (lf 1062963873886077008) (lf 10920724719606218145800)) (node (lf 100344827885064449117683724) (lf 1144008874626744360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852679219) (lf 16644833356) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 927848738104918074) (lf 738678309751390228) (lf 44531361882121)) (node (lf 8707709976289488437388) (lf 139648177897496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974937) (lf 1116992774689177644) (lf 974937) (lf 974937)) (node (lf 3326217) (lf 950357387439915022) (lf 3326217) (lf 3326217))) (node (node (lf 3691192343) (lf 139647640633360) (lf 97867272749106) (lf 3691192343)) (node (lf 134702322573461) (lf 136351521865756) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034196180) (lf 139651801792558) (lf 15034196180) (lf 15034196180)) (node (lf 3227955) (lf 116009617260582) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 792721504474628104) (lf 13221568645)) (node (lf 352291) (lf 139650862809104) (lf 1098971775351849002) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1008905283181117470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136354878521512) (lf 1144024268997722170) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 11476885643) (lf 123156242350110) (lf 846773496364531724) (lf 11476885643)) (node (lf 90068884532267570048622626) (lf 1008900884731887640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532684431) (lf 6863008542915004121128) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117027414004498612) (lf 116009215262728) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 114909770817679) (lf 16644595904) (lf 846767999343181844) (lf 114909770817679)) (node (lf 26941189333009) (lf 105563719712796) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023623) (lf 1144024268058198060) (lf 2023623) (lf 2023623)) (node (lf 3375385) (lf 103364025901076) (lf 3375385) (lf 3375385))) (node (node (lf 10330428896601853558792) (lf 756683905322778640) (lf 7674593222366639472676) (lf 10330428896601853558792)) (node (lf 11437512781245968597014) (lf 136351924568092) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 942181) (lf 1008908583192444980) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 1062965521945559082) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 136352529252368) (lf 8707655911099364409352) (lf 10134610055)) (node (lf 99517145063557) (lf 139654620905488) (lf 882808892869345328) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 1144016570537164830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 136352865189960) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 100066497314862) (lf 720657313769357326) (lf 774698310208405636)) (node (lf 24741897609229) (lf 7822230218754297856024) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 139650863005736) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708437720) (lf 1071972718918615048) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7674638256168252850312) (lf 139652205404244) (lf 1062930883168108564) (lf 7674638256168252850312)) (node (lf 864788446778294416) (lf 927833887449874460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564270233) (lf 105565196288046) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 14161510560) (lf 3522847) (lf 3522847))) (node (node (lf 972865490711134344) (lf 7379472327789397770256) (lf 8707664933691781955620) (lf 972865490711134344)) (node (lf 32439015923739) (lf 954876376337989660) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 136351522062388) (lf 1892547) (lf 1892547)) (node (lf 3440973) (lf 950367285460631602) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 134153036005459) (lf 1106053)) (node (lf 10551960965571011592206) (lf 864790094165737488) (lf 846773498109362214) (lf 10551960965571011592206)) (node (lf 103916332548268) (lf 1116985077168144414) (lf 103916332548268) (lf 103916332548268)) (node (lf 16443613413) (lf 136352328237110) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 107213658325020) (lf 720657313635139596) (lf 92919001325703)) (node (lf 1035927981061849222) (lf 6715326495137909162008) (lf 9003074055346641010738) (lf 1035927981061849222)) (node (lf 15772278987) (lf 136354475524126) (lf 15772278987) (lf 15772278987)) (node (lf 1144045712696983758) (lf 136352864239688) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927820697673220230) (lf 139651064430644) (lf 8707655914397899292686) (lf 927820697673220230)) (node (lf 103915728511117) (lf 927847086555775000) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762089264516544363790356) (lf 136350984945708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3219847) (lf 1071979316256817164) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190661) (lf 756683904920027152) (lf 91270202982438) (lf 99516071190661)) (node (lf 64324987412517) (lf 5100650524) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 16644571182) (lf 2056395) (lf 2056395)) (node (lf 3326251) (lf 950367284521107492) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3277173) (lf 6493884492663606050824) (lf 872488965)) (node (lf 123708011454623) (lf 7379535378184181071888) (lf 8707800042780114944038) (lf 123708011454623)) (node (lf 139650460467358) (lf 900806791724908574) (lf 139650460467358) (lf 139650460467358)) (node (lf 16577781927) (lf 136354475720758) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 6494001588452941152268) (lf 1006739467)) (node (lf 97318121824393) (lf 756688305382555672) (lf 8707800059272789360708) (lf 97318121824393)) (node (lf 1695823) (lf 105564390932520) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 1144030867409764430) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429028706310520840) (lf 139651064479802) (lf 103364831641620) (lf 82209907429028706310520840)) (node (lf 26941189316623) (lf 1008922874964770840) (lf 26941189316623) (lf 26941189316623)) (node (lf 581655) (lf 7822257251347178405932) (lf 581655) (lf 581655)) (node (lf 3293453) (lf 1062972117136277518) (lf 3293453) (lf 3293453))) (node (node (lf 10268893319) (lf 6641539514444890226704) (lf 114359947362360) (lf 10268893319)) (node (lf 134702322458773) (lf 900819985864507420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827023) (lf 16644833326) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 950367284655325222) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 774708755769425936) (lf 1062937482117349384) (lf 11074183301)) (node (lf 1400995) (lf 927820693310636048) (lf 7674728333653995716650) (lf 1400995)) (node (lf 1026937276696404162) (lf 864791194616905758) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960491) (lf 1117005969768431674) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740957921293) (lf 837761900606865448) (lf 8707664920497642422284) (lf 24740957921293)) (node (lf 102815948431499) (lf 819738698689396760) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 1008906383363850280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027413064843444) (lf 950350789967396872) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 114908697043081) (lf 113262784528460) (lf 6567833605142233874452) (lf 114908697043081)) (node (lf 3288702993) (lf 954849988058529820) (lf 3288702993) (lf 3288702993)) (node (lf 1777753) (lf 139649520074796) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 1062972117538930708) (lf 3522841) (lf 3522841))) (node (node (lf 10330573028832560988168) (lf 864783497095872528) (lf 846770199440212004) (lf 10330573028832560988168)) (node (lf 135801968418983) (lf 113262583201820) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 105565196484660) (lf 843843) (lf 843843)) (node (lf 3178821) (lf 1098994318964588586) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 878288798956634136) (lf 882808890184990728) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 83565970948120) (lf 1098981674983522352) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 954868684722700318) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 15033958476) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 116559171977262) (lf 792721504877281294) (lf 1171471)) (node (lf 59926672416805) (lf 6863008534118911098904) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329751240) (lf 136350716756008) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114816747) (lf 950340894631034892) (lf 17114816747) (lf 17114816747))) (node (node (lf 10134659219) (lf 17047683267) (lf 1071960075340202004) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 94561087356956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 761883) (lf 136351521865774) (lf 761883) (lf 761883)) (node (lf 3260709) (lf 129756533358700) (lf 3260709) (lf 3260709))) (node (node (lf 3959676955) (lf 1008900884195016720) (lf 936838887815708708) (lf 3959676955)) (node (lf 12685107379) (lf 123159530078236) (lf 12685107379) (lf 12685107379)) (node (lf 1925283) (lf 1144027567130001460) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 1098994319501459506) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1062972120760156228) (lf 1597573)) (node (lf 88521357615247) (lf 7822230214356251344912) (lf 846774597621006374) (lf 88521357615247)) (node (lf 17114341563) (lf 6862963501421172195358) (lf 17114341563) (lf 17114341563)) (node (lf 16443547813) (lf 1144024268729286710) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 107214597963804) (lf 8707529812508821061644) (lf 92919001325701)) (node (lf 22542605918217) (lf 711652309108768792) (lf 129754989428792) (lf 22542605918217)) (node (lf 59928551710789) (lf 6715389554328785485864) (lf 59928551710789) (lf 59928551710789)) (node (lf 909393) (lf 1144030867007111240) (lf 909393) (lf 909393))) (node (node (lf 1187857) (lf 927848737836482614) (lf 1071934784022183950) (lf 1187857)) (node (lf 130304812884133) (lf 139650862874648) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 7600869300864496861228) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 950349690858405902) (lf 3285391) (lf 3285391))) (node (node (lf 810731505810817156) (lf 819734300642738192) (lf 103365502828586) (lf 810731505810817156)) (node (lf 64325255864341) (lf 16643375132) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 136352864206894) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 1071972720797663268) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 720654014831771656) (lf 2483134469)) (node (lf 123708011454609) (lf 1116994971833417744) (lf 8707655929791062081578) (lf 123708011454609)) (node (lf 106115557105825) (lf 123155905888286) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503794345) (lf 105565599137850) (lf 15503794345) (lf 15503794345))) (node (node (lf 2885804043) (lf 819744752982736926) (lf 6494019602851450667020) (lf 2885804043)) (node (lf 11879653541) (lf 1144006674529714200) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 136350716510248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852433461) (lf 139654621462612) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724190736521) (lf 13087801420) (lf 6493992585651732906004) (lf 79724190736521)) (node (lf 61026049810471) (lf 139653010358296) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777863) (lf 105564659613740) (lf 1777863) (lf 1777863)) (node (lf 3408145) (lf 116009215361044) (lf 3408145) (lf 3408145))) (node (node (lf 10671546503) (lf 7379409277394614468624) (lf 130854501482606) (lf 10671546503)) (node (lf 1098977826827436180) (lf 123157516566556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622460577) (lf 864791196093300788) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 1071979318001647654) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 878301992559493136) (lf 747672308692598792) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 7822347307946563190800) (lf 846774598292095024) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 1008906382692761630) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 1144030866067587130) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 105564660326444) (lf 882808890453426188) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 83567984361496) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523155985) (lf 7822257249148155150376) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130791) (lf 950357387037261832) (lf 16712130791) (lf 16712130791))) (node (node (lf 97317584773257) (lf 16644595788) (lf 8707655917696434176020) (lf 97317584773257)) (node (lf 97318390276241) (lf 774711497837576220) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 1008922876306948140) (lf 15101272277) (lf 15101272277)) (node (lf 3473693) (lf 116009618112550) (lf 3473693) (lf 3473693))) (node (node (lf 88520954929289) (lf 1008898685171728400) (lf 792723698129174564) (lf 88520954929289)) (node (lf 31339772813337) (lf 17047224348) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 136352328220724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 103365904850992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134925950983) (lf 105564056256536) (lf 7674728314962298044424) (lf 40134925950983)) (node (lf 8412526040113556504708) (lf 105563317043224) (lf 8781713125362212110384) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 1117002669354450974) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906717868) (lf 123159128309838) (lf 15906717868) (lf 15906717868))) (node (node (lf 43433863667727) (lf 17046986798) (lf 6493992582353198022670) (lf 43433863667727)) (node (lf 97318390292645) (lf 7822239225953552613400) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329702032) (lf 136354475606056) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144052310303654074) (lf 1004393985764278284) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 8707800032884510294036) (lf 1220629)) (node (lf 133602945179827) (lf 900814488306286620) (lf 133602945179827) (lf 133602945179827)) (node (lf 1007643) (lf 136351656099886) (lf 1007643) (lf 1007643)) (node (lf 3211559) (lf 134151156957279) (lf 3211559) (lf 3211559))) (node (node (lf 12550660251) (lf 819734300642885648) (lf 882808892064038948) (lf 12550660251)) (node (lf 103916399648939) (lf 17047486492) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 136354475704372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539279) (lf 116011630624824) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1071979320820219984) (lf 1597575)) (node (lf 10805829775) (lf 864791193677381648) (lf 1062940778772758566) (lf 10805829775)) (node (lf 12550856863) (lf 7600833264370896437278) (lf 12550856863) (lf 12550856863)) (node (lf 7986798631) (lf 139650191163446) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261243017) (lf 113262784528412) (lf 882793497290637324) (lf 110512261243017)) (node (lf 31339370061861) (lf 1116979579207270424) (lf 1099008059235991608) (lf 31339370061861)) (node (lf 59928820162573) (lf 774711499985092648) (lf 59928820162573) (lf 59928820162573)) (node (lf 892977) (lf 139651801792588) (lf 892977) (lf 892977))) (node (node (lf 26939175854089) (lf 136352529563702) (lf 8707745986390446866446) (lf 26939175854089)) (node (lf 8707709976289488486564) (lf 1144024266716020760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117540287063797563540) (lf 7379517379178834346028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3178761) (lf 950352989393338382) (lf 3178761) (lf 3178761))) (node (node (lf 954862087049461892) (lf 927820693310242832) (lf 96767761121328) (lf 954862087049461892)) (node (lf 103915996995733) (lf 105565196288028) (lf 103915996995733) (lf 103915996995733)) (node (lf 761933) (lf 15033008174) (lf 761933) (lf 761933)) (node (lf 3260721) (lf 1004396186532397094) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 846758102933078024) (lf 4630814725)) (node (lf 1008911880453079184) (lf 927847086018904080) (lf 8707664936990316838954) (lf 1008911880453079184)) (node (lf 1630403) (lf 6862999530218191224862) (lf 1630403) (lf 1630403)) (node (lf 16711753897) (lf 136352328269882) (lf 16711753897) (lf 16711753897))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 8707628891700623392780) (lf 13624254603)) (node (lf 1400875) (lf 6862963498122637312024) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 7822230227550390878248) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641205973) (lf 1004379691844468744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417992841) (lf 116561320345684) (lf 7674584206371291693076) (lf 88520417992841)) (node (lf 1450033) (lf 86864505847836) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 136352328155180) (lf 2023635) (lf 2023635)) (node (lf 3178773) (lf 950356288330924052) (lf 3178773) (lf 3178773))) (node (node (lf 31337759301653) (lf 1008893187613507600) (lf 1098986071956291652) (lf 31337759301653)) (node (lf 65424767508531) (lf 900822184887795740) (lf 65424767508531) (lf 65424767508531)) (node (lf 1013431976714698912) (lf 1144014372990271540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 116009885696042) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 7674611221371986198536) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 1117009265484791824) (lf 103365904629808) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 837756397210255390) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 109964048302152) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 123156846370860) (lf 1098981672567603212) (lf 95117487743115)) (node (lf 1417261) (lf 136349642768408) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 927847087629516840) (lf 5436448841) (lf 5436448841)) (node (lf 17114783927) (lf 122608164077576) (lf 17114783927) (lf 17114783927))) (node (node (lf 6493974569610265067656) (lf 136353267867726) (lf 8707664924895688933396) (lf 6493974569610265067656)) (node (lf 105564995944616) (lf 837761893560287260) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101272265) (lf 139653010522156) (lf 15101272265) (lf 15101272265)) (node (lf 3408159) (lf 122607358967856) (lf 3408159) (lf 3408159))) (node (node (lf 720660063086346376) (lf 6641602564839673528336) (lf 9002803831672416895012) (lf 720660063086346376)) (node (lf 1405154423445291048) (lf 139651399090204) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1876163) (lf 1117002670830846004) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 1071979318672736304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 8781587002582412951560) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 954846689523630104) (lf 1062947375842525234) (lf 88859811120685952419553314)) (node (lf 14027399365) (lf 136350045667358) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 136353670496340) (lf 7449731119) (lf 7449731119))) (node (node (lf 87420906365067) (lf 107215270084660) (lf 846767998940528654) (lf 87420906365067)) (node (lf 103915460059301) (lf 864793393237540888) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 819749693805674540) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 116011094343692) (lf 893021) (lf 893021))) (node (node (lf 46732801155093) (lf 6862873421732043227152) (lf 792723705108496420) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 123156845395996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 123157785034798) (lf 2056413) (lf 2056413)) (node (lf 3326247) (lf 1004396186398179364) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 79169937850384) (lf 1098981674178215972) (lf 15944730714125)) (node (lf 16845856939) (lf 6641584558137745408030) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 1008908583326662710) (lf 7315693605) (lf 7315693605)) (node (lf 3473749) (lf 116011631607876) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 130854501072979) (lf 155655)) (node (lf 10478164980977407000588) (lf 139647640780816) (lf 765703199876530214) (lf 10478164980977407000588)) (node (lf 106115557138605) (lf 756691603917439006) (lf 106115557138605) (lf 106115557138605)) (node (lf 2007269) (lf 927847088569040950) (lf 2007269) (lf 2007269))) (node (node (lf 79791760605869320014209028) (lf 89620801110044) (lf 7674485122781442850828) (lf 79791760605869320014209028)) (node (lf 1035927981128999074) (lf 6346391613663047041048) (lf 1098981675117740082) (lf 1035927981128999074)) (node (lf 7969930299079227113608) (lf 1008922875367424030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407344877774) (lf 927851479636213832) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113810124955787) (lf 123157383241780) (lf 792711603501269006) (lf 113810124955787)) (node (lf 103915728511141) (lf 1144016570134511640) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327672045589) (lf 927836086473179180) (lf 64327672045589) (lf 64327672045589)) (node (lf 1148555360443678942) (lf 1062965519932293132) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516071190675) (lf 1116976280135467024) (lf 1062939682751217700) (lf 99516071190675)) (node (lf 31339638579221) (lf 102258474074140) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728715) (lf 113262583201838) (lf 1728715) (lf 1728715)) (node (lf 3244331) (lf 103365099544612) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1099009165123027054) (lf 1597587)) (node (lf 123705863954585) (lf 1116992772810129424) (lf 1098981674312433702) (lf 123705863954585)) (node (lf 139650863153334) (lf 810734797835321374) (lf 139650863153334) (lf 139650863153334)) (node (lf 1892519) (lf 1008922876978036790) (lf 1892519) (lf 1892519))) (node (node (lf 7379454317793767399558) (lf 16644595740) (lf 6493992581253686394892) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 6715371531134182948888) (lf 1071971073140834384) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 810740295393460264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 17047486540) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 123157785894970) (lf 792721505279934484) (lf 44533509398541)) (node (lf 26941189349415) (lf 7822347312344609701912) (lf 26941189349415) (lf 26941189349415)) (node (lf 729111) (lf 1144014372453400620) (lf 729111) (lf 729111)) (node (lf 3178765) (lf 116008006647822) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 6198817656675055681552) (lf 103366039699506) (lf 3691241495)) (node (lf 103915996881045) (lf 139650056749084) (lf 103915996881045) (lf 103915996881045)) (node (lf 778319) (lf 123159530078254) (lf 778319) (lf 778319)) (node (lf 3277107) (lf 122606687027238) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 87970057486344) (lf 10000375941)) (node (lf 417827) (lf 900799095412162576) (lf 936852087995236394) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1116991674238009374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136354744303784) (lf 954865381221695546) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 13624500363) (lf 123158389833758) (lf 7674638245168773726220) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 1116987275788779544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 864791195287994408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117027414004367540) (lf 122606285029384) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 114910844559503) (lf 17047224483) (lf 7674593213570546450452) (lf 114910844559503)) (node (lf 3288719401) (lf 900806791724777500) (lf 3288719401) (lf 3288719401)) (node (lf 1630359) (lf 954857684640301100) (lf 1630359) (lf 1630359)) (node (lf 3408153) (lf 950367283447365652) (lf 3408153) (lf 3408153))) (node (node (lf 10330573011789929414664) (lf 6641584550441164013584) (lf 6494019616045590200356) (lf 10330573011789929414664)) (node (lf 12282388647) (lf 139650459451420) (lf 12282388647) (lf 12282388647)) (node (lf 827459) (lf 1116994974249336884) (lf 827459) (lf 827459)) (node (lf 3522875) (lf 1062972119015325738) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 139651064135696) (lf 7674647250169005228040) (lf 11208351879)) (node (lf 125906229469349) (lf 711652306021744664) (lf 936852088397889584) (lf 125906229469349)) (node (lf 1646665) (lf 900825489194156062) (lf 1646665) (lf 1646665)) (node (lf 893005) (lf 139651400073288) (lf 893005) (lf 893005))) (node (node (lf 94567664820362) (lf 107214866432046) (lf 846758103335731214) (lf 94567664820362)) (node (lf 59926403964965) (lf 1008905282778464280) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858284177) (lf 1117002670025539624) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056315) (lf 1071979315988381704) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252833928) (lf 16644833475) (lf 1071938082557067284) (lf 7674638256168252833928)) (node (lf 1466419) (lf 123156576927772) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 98961147199534) (lf 16711884953) (lf 16711884953)) (node (lf 3178789) (lf 14966816928) (lf 3178789) (lf 3178789))) (node (node (lf 972865490711117960) (lf 774698305845559312) (lf 8781451909986754379812) (lf 972865490711117960)) (node (lf 67623924949035) (lf 123159127375900) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 139650056945716) (lf 1892515) (lf 1892515)) (node (lf 3457357) (lf 950373882530496562) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 134154580099188) (lf 1138821)) (node (lf 1288081172555055126) (lf 7379508356586416799760) (lf 7674638259462424887334) (lf 1288081172555055126)) (node (lf 105565801316524) (lf 1144006674932367390) (lf 105565801316524) (lf 105565801316524)) (node (lf 15906676933) (lf 139650863120438) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 98966985670684) (lf 6493920523659648335884) (lf 110511187370119)) (node (lf 1384489) (lf 6862900447727854010392) (lf 9003083062545895768114) (lf 1384489)) (node (lf 13893197963) (lf 139653010407454) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 139651399123016) (lf 909421) (lf 909421))) (node (node (lf 927828394321764490) (lf 105565331415094) (lf 846774596010393614) (lf 927828394321764490)) (node (lf 130304812916909) (lf 954868684320047128) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632852) (lf 139649519829036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 1098994316951322636) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235077) (lf 774698303697944592) (lf 103365234393126) (lf 117108257235077)) (node (lf 64324987412501) (lf 113254932529180) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663131) (lf 17047224366) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 1004417077119418404) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 846753704886501384) (lf 2483101701)) (node (lf 106113677861009) (lf 837748700628860944) (lf 8781587019075087368230) (lf 106113677861009)) (node (lf 12953559217) (lf 86866519244830) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 139653010604086) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 89620801241118) (lf 846767998806310924) (lf 1812045835)) (node (lf 11879653543) (lf 7822176175558769311768) (lf 8781713136357328388164) (lf 11879653543)) (node (lf 61028331806735) (lf 900812289283047464) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846315699) (lf 139654621413454) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750796) (lf 109964049014856) (lf 1062937482922655764) (lf 10035389090457605750796)) (node (lf 61026184060967) (lf 1117009266021662744) (lf 61026184060967) (lf 61026184060967)) (node (lf 974871) (lf 1008908582655574060) (lf 974871) (lf 974871)) (node (lf 3162383) (lf 1071972719321268238) (lf 3162383) (lf 3162383))) (node (node (lf 12282175639) (lf 6715326490739862650896) (lf 129753110380600) (lf 12282175639)) (node (lf 846776247694688404) (lf 100060658843676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2089183) (lf 17047486510) (lf 2089183) (lf 2089183)) (node (lf 3506485) (lf 950373881725190182) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 878296495001272336) (lf 738665109437841416) (lf 13221666949)) (node (lf 1466531) (lf 954842291477512208) (lf 8707800044979138199594) (lf 1466531)) (node (lf 954873085387358340) (lf 819741998700740638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181262891) (lf 1144027567532654650) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 107215269986344) (lf 9002812825677532119052) (lf 42333143965709)) (node (lf 129205167038635) (lf 837753097467314200) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1116992774420742184) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 950352988990685192) (lf 2023543) (lf 2023543))) (node (node (lf 97317584773261) (lf 116559171977292) (lf 792714902036152340) (lf 97317584773261)) (node (lf 3288670225) (lf 123155905757212) (lf 3288670225) (lf 3288670225)) (node (lf 5973385289) (lf 1008919577772015660) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 1071972719723921428) (lf 3375389) (lf 3375389))) (node (node (lf 10330573028832560971784) (lf 7379454313390888255504) (lf 8707628904894762926116) (lf 10330573028832560971784)) (node (lf 12282290327) (lf 116561118134300) (lf 12282290327) (lf 12282290327)) (node (lf 942187) (lf 927847088434823220) (lf 942187) (lf 942187)) (node (lf 3227973) (lf 950357389721616432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 756688304778575896) (lf 936852085713534984) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 810731499300290584) (lf 7674728336952530599984) (lf 8412526040113757855906)) (node (lf 12101460473106039095364) (lf 123158188507166) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906717924) (lf 16644571212) (lf 15906717924) (lf 15906717924))) (node (node (lf 25840603766799) (lf 116561319460910) (lf 103364831592462) (lf 25840603766799)) (node (lf 59926672416781) (lf 864791194214252568) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912791167120) (lf 139649251639336) (lf 114912791167120) (lf 114912791167120)) (node (lf 17114816699) (lf 1004384090159480844) (lf 17114816699) (lf 17114816699))) (node (node (lf 10403094675) (lf 684626310076760080) (lf 1098981673104474132) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 819749693805658140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778315) (lf 139650056749102) (lf 778315) (lf 778315)) (node (lf 3309861) (lf 130856044986478) (lf 3309861) (lf 3309861))) (node (node (lf 3959644179) (lf 1116987275251908624) (lf 1062939679261130788) (lf 3959644179)) (node (lf 12685107371) (lf 136353669611548) (lf 12685107371) (lf 12685107371)) (node (lf 1990851) (lf 1008922876843819060) (lf 1990851) (lf 1990851)) (node (lf 3408207) (lf 12617146424) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1071972722945146948) (lf 1138823)) (node (lf 10805829787) (lf 1008905282241593360) (lf 8707664934791293583398) (lf 10805829787)) (node (lf 12953510047) (lf 864785697058684958) (lf 12953510047) (lf 12953510047)) (node (lf 15369543845) (lf 954863182198439990) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001391241) (lf 12886237212) (lf 8781316788803793485836) (lf 92919001391241)) (node (lf 31339370061863) (lf 7600770210677578252312) (lf 130854501072952) (lf 31339370061863)) (node (lf 42336231399437) (lf 6862963506918730334248) (lf 42336231399437) (lf 42336231399437)) (node (lf 909361) (lf 139654621364296) (lf 909361) (lf 909361))) (node (node (lf 9346855575561) (lf 954863187500105782) (lf 936852086116188174) (lf 9346855575561)) (node (lf 130303739076749) (lf 900803493458673688) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 1008905284120641580) (lf 134705007206549) (lf 134705007206549)) (node (lf 3293443) (lf 1004392886386851854) (lf 3293443) (lf 3293443))) (node (node (lf 954846693886673028) (lf 837748699420655632) (lf 1062942981286101034) (lf 954846693886673028)) (node (lf 64324987297813) (lf 17046028316) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820749) (lf 139651399090222) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 1071979317867429924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 6493893499862860808200) (lf 4630618117)) (node (lf 864779649745617040) (lf 1144016569597640720) (lf 9002803834970951778346) (lf 864779649745617040)) (node (lf 106115489988768) (lf 136350045421598) (lf 106115489988768) (lf 106115489988768)) (node (lf 16711983305) (lf 927847088837476410) (lf 16711983305) (lf 16711983305))) (node (node (lf 9597722763) (lf 878304192522305566) (lf 765688906225369100) (lf 9597722763)) (node (lf 11342749833) (lf 774702701878804504) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 139649251393576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724904574675183108148) (lf 17047683296) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520417992845) (lf 113262583898190) (lf 6567779561946705330196) (lf 88520417992845)) (node (lf 61026049810447) (lf 139654620971032) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023641) (lf 927847087897952300) (lf 2023641) (lf 2023641)) (node (lf 3440913) (lf 950349691261059092) (lf 3440913) (lf 3440913))) (node (node (lf 12282159239) (lf 711647911062257680) (lf 134153036365940) (lf 12282159239)) (node (lf 1098981675319459988) (lf 136351656099868) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1013431976714764496) (lf 819754093328646196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178809) (lf 1098994318696153126) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006706695) (lf 105564056190992) (lf 846767998537875464) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 1117005966949859344) (lf 7231925414389403238448) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1116992773749653534) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 136354475753530) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 107215270019116) (lf 936852085981970444) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 927825091356901400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465225) (lf 1008908582387138600) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 116007603994632) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 17047248972) (lf 801722101290909716) (lf 114909770817673)) (node (lf 106114751766673) (lf 92362064068636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 1117009267363840044) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 122606687879206) (lf 3490077) (lf 3490077))) (node (node (lf 88520954912905) (lf 1116985076228620304) (lf 846773497975144484) (lf 88520954912905)) (node (lf 31339772715033) (lf 954873077803057180) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 139650863104052) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 116011094638640) (lf 3375433) (lf 3375433)))) (node (node (node (lf 22541666230281) (lf 107215269855256) (lf 8707745983091911983112) (lf 22541666230281)) (node (lf 1368103) (lf 900803493189877784) (lf 9003074054247129382960) (lf 1368103)) (node (lf 114912455614661) (lf 1144024267118673950) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233580) (lf 136353267843150) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81604190059559036492267526) (lf 17047248942) (lf 846766899428884494) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 1008906382290108440) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 139653010489384) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 950352989259120652) (lf 1007733) (lf 1007733))) (node (node (lf 15944596496403) (lf 684626311284719632) (lf 8781713109969049321492) (lf 15944596496403)) (node (lf 133603213615283) (lf 94563100622876) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608356753915930) (lf 139650190983214) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227943) (lf 950350791846445092) (lf 3227943) (lf 3227943))) (node (node (lf 12550627475) (lf 837748699420803088) (lf 936852087592583204) (lf 12550627475)) (node (lf 12550824107) (lf 17047683100) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 139653010587700) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 129756532932664) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1071986467847127148) (lf 1204363)) (node (lf 10671546511) (lf 819734302119346192) (lf 1098969576328593446) (lf 10671546511)) (node (lf 17114292407) (lf 7822194193255813709854) (lf 17114292407) (lf 17114292407)) (node (lf 6912794663) (lf 7822347328837284118582) (lf 6912794663) (lf 6912794663))) (node (node (lf 6198790635083801870468) (lf 116559171977244) (lf 936836692819181580) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 1144001176971493400) (lf 1099009158747635768) (lf 26940786647049)) (node (lf 59928551661581) (lf 7822194198753371848744) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315529777) (lf 123159530078284) (lf 7315529777) (lf 7315529777))) (node (node (lf 44531361898505) (lf 139651064447030) (lf 8781532962685419290638) (lf 44531361898505)) (node (lf 8707655931444491223180) (lf 954846689524023320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406036) (lf 819749695282135084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 1004396184921784334) (lf 3211529) (lf 3211529))) (node (node (lf 954862087250813060) (lf 954842291477118992) (lf 103365905481776) (lf 954862087250813060)) (node (lf 134702859460787) (lf 900818886352863260) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241755165) (lf 16643620910) (lf 6241755165) (lf 6241755165)) (node (lf 3309873) (lf 950356289538883622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 7231790284410349322248) (lf 9463472261)) (node (lf 1008911880453030032) (lf 954868683783176208) (lf 9002812842170206535722) (lf 1008911880453030032)) (node (lf 1663171) (lf 864790095105261598) (lf 1663171) (lf 1663171)) (node (lf 136354878750920) (lf 139650863153210) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10403045515) (lf 107212987531294) (lf 9002776796880513089548) (lf 10403045515)) (node (lf 32438747504683) (lf 864785696656031768) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 1008905283852206120) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641205941) (lf 950337595827666952) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 97316511015049) (lf 15033958563) (lf 8707601874500905631764) (lf 97316511015049)) (node (lf 26941189365801) (lf 810734797835190300) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728663) (lf 139650863038508) (lf 1728663) (lf 1728663)) (node (lf 3227925) (lf 950357387842568212) (lf 3227925) (lf 3227925))) (node (node (lf 31337759301641) (lf 1116979578670399504) (lf 1062963872007028816) (lf 31337759301641)) (node (lf 11437233557518980268054) (lf 102259682131996) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1013431976446263456) (lf 864793395116589108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391803) (lf 116011094589482) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 954852740864573456) (lf 792708304966385672) (lf 10134560903)) (node (lf 99517413531813) (lf 1144030863249014800) (lf 936845484885475376) (lf 99517413531813)) (node (lf 13490512007) (lf 7822257243650597011486) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 927851487286640712) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 123158389948460) (lf 8707745985290935238668) (lf 95117487743109)) (node (lf 26941055131685) (lf 139648177651736) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 954868685393788968) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372063017957968363702) (lf 950367282642059272) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674566190327676371080) (lf 139651802751054) (lf 9002812830075578630164) (lf 7674566190327676371080)) (node (lf 97318323159184) (lf 105564390883356) (lf 97318323159184) (lf 97318323159184)) (node (lf 16711950553) (lf 139654621134892) (lf 16711950553) (lf 16711950553)) (node (lf 3440927) (lf 116010423418930) (lf 3440927) (lf 3440927))) (node (node (lf 7969714099905612644488) (lf 6715389541134645952528) (lf 801730897383931940) (lf 7969714099905612644488)) (node (lf 11511025036863824265240) (lf 116553870311452) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876131) (lf 1144024268595068980) (lf 1876131) (lf 1876131)) (node (lf 3490121) (lf 116010422566962) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79790579942186610048679940) (lf 123156242300952) (lf 9002947931467330224136) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 123155503087640) (lf 1071954575231483954) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 139648580550686) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 139652205379668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113809185431691) (lf 900818892459933748) (lf 8707610878401625505806) (lf 113809185431691)) (node (lf 95119232770189) (lf 837753098675372056) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 837764092583591980) (lf 1990867) (lf 1990867)) (node (lf 1711434936395595868) (lf 122608164110348) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801187861) (lf 864774701002719248) (lf 801730904363253796) (lf 46732801187861)) (node (lf 8929061900174174208146) (lf 136350984929308) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810587) (lf 136351924568110) (lf 1810587) (lf 1810587)) (node (lf 3375401) (lf 1004399484933111844) (lf 3375401) (lf 3375401))) (node (node (lf 1279038238836817932) (lf 927820693310390288) (lf 7674728330355460833316) (lf 1279038238836817932)) (node (lf 9224218816401005428890) (lf 6715371534432717832222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7852564549) (lf 1116994974383554614) (lf 7852564549) (lf 7852564549)) (node (lf 3490133) (lf 116012436914256) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 130856045215854) (lf 155659)) (node (lf 1279072873654419468) (lf 6715425569931664982032) (lf 846770199574429734) (lf 1279072873654419468)) (node (lf 105565801365684) (lf 7822176178857304195102) (lf 105565801365684) (lf 105565801365684)) (node (lf 1876165) (lf 954868686333313078) (lf 1876165) (lf 1876165))) (node (node (lf 84122371432583) (lf 107212987154460) (lf 8707502790911056789516) (lf 84122371432583)) (node (lf 1035920284480454790) (lf 711652307095502872) (lf 8707746006181656166450) (lf 1035920284480454790)) (node (lf 1663051) (lf 1117009266424315934) (lf 1663051) (lf 1663051)) (node (lf 139654017663182) (lf 954873077803089992) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 711647915559436422) (lf 123158390014004) (lf 846773496498749454) (lf 711647915559436422)) (node (lf 97318390243469) (lf 900825488791502872) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 954857684640055340) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 1062972117002059788) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 1143997877899690000) (lf 765703206855852070) (lf 117108257235091)) (node (lf 64325255864371) (lf 12885278748) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056403) (lf 116561118134318) (lf 2056403) (lf 2056403)) (node (lf 3260715) (lf 116011094540324) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 5239505895649074839560) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 1144014370574352400) (lf 7674728331454972461094) (lf 106113677910161)) (node (lf 139650863153310) (lf 837756396002197534) (lf 139650863153310) (lf 139650863153310)) (node (lf 16040911047) (lf 1117009268034928694) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399556) (lf 17047248924) (lf 846766899294666764) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 6862945483724127797272) (lf 1071986466303623276) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 819747494782418984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846332147) (lf 17047683148) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 123158390063162) (lf 801728704534691860) (lf 44533509398537)) (node (lf 26941189349391) (lf 1117005967486730264) (lf 26941189349391) (lf 26941189349391)) (node (lf 680007) (lf 7379535393577343860780) (lf 680007) (lf 680007)) (node (lf 3195149) (lf 116011094360078) (lf 3195149) (lf 3195149))) (node (node (lf 10268893331) (lf 6346391609265000529936) (lf 936846589766008882) (lf 10268893331)) (node (lf 134702859460773) (lf 837769590141796380) (lf 134702859460773) (lf 134702859460773)) (node (lf 778271) (lf 136353669611566) (lf 778271) (lf 778271)) (node (lf 3309875) (lf 116011094556710) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 878285499884830736) (lf 103364831543304) (lf 11074117765)) (node (lf 1351843) (lf 7600959357463881646096) (lf 1062952877561839658) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1144013272002232350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 136351924715578) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 136352529367070) (lf 8707655913298387664908) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 1144008873553002520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 819747496258879528) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150688575524852891828) (lf 950349690455752712) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520417976457) (lf 17047249088) (lf 6494019607249497178132) (lf 88520417976457)) (node (lf 3288719377) (lf 86866519113756) (lf 3288719377) (lf 3288719377)) (node (lf 2023575) (lf 123156845658156) (lf 2023575) (lf 2023575)) (node (lf 3424537) (lf 950373880517230612) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988180) (lf 6715371526736136437776) (lf 6567806592340562624548) (lf 10330573028832560988180)) (node (lf 12282388631) (lf 109964048269340) (lf 12282388631) (lf 12282388631)) (node (lf 876647) (lf 1144016572013559860) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 1071972721200316458) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 107212584484888) (lf 103363220275208) (lf 13355835527)) (node (lf 99517413499013) (lf 756688302966538264) (lf 1062952877964492848) (lf 99517413499013)) (node (lf 40136939708425) (lf 105563720089630) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 113262583201868) (lf 892973) (lf 892973))) (node (node (lf 94567463469188) (lf 12886237230) (lf 8781316789903305113614) (lf 94567463469188)) (node (lf 59926403964941) (lf 1116991673835356184) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573265) (lf 954855485617045544) (lf 123709085573265) (lf 123709085573265)) (node (lf 1007675) (lf 1098994316682887176) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 17047486627) (lf 1098959680723943444) (lf 1204243)) (node (lf 32439284441139) (lf 136350716461084) (lf 32439284441139) (lf 32439284441139)) (node (lf 761931) (lf 954862082686615598) (lf 761931) (lf 761931)) (node (lf 3195173) (lf 116011631378500) (lf 3195173) (lf 3195173))) (node (node (lf 2080612379) (lf 7600833256674315042832) (lf 9002812838871671652388) (lf 2080612379)) (node (lf 1414197357163462682) (lf 136353266909212) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1990891) (lf 1008919578308886580) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 1062965522482430002) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 950373883738456132) (lf 1204357)) (node (lf 1288081172555055118) (lf 810727102864588816) (lf 8707655927592038826022) (lf 1288081172555055118)) (node (lf 12953542839) (lf 774706000413687838) (lf 12953542839) (lf 12953542839)) (node (lf 15906676901) (lf 1008916279908171830) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 107214463729692) (lf 846758103201513484) (lf 84122371432581)) (node (lf 26940786663461) (lf 864778000074522648) (lf 107764756545592) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 139654621020190) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976913) (lf 1144027568472178760) (lf 7449976913) (lf 7449976913))) (node (node (lf 927828394321764486) (lf 107215270101046) (lf 8781451897892126474254) (lf 927828394321764486)) (node (lf 130304007577741) (lf 123158188458008) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726246480931749908) (lf 864790096044785708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3252619) (lf 1099000914021089292) (lf 3252619) (lf 3252619))) (node (node (lf 117110136316053) (lf 79167924437008) (lf 1071947981517602854) (lf 117110136316053)) (node (lf 31339638464533) (lf 116553870065692) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056347) (lf 954873077803057198) (lf 2056347) (lf 2056347)) (node (lf 3457325) (lf 1062965521542905892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 7674476113383164837896) (lf 4630585349)) (node (lf 123705863905425) (lf 7822257235954015617040) (lf 792726996664057898) (lf 123705863905425)) (node (lf 12953559201) (lf 927828389891784734) (lf 12953559201) (lf 12953559201)) (node (lf 16711999689) (lf 139654621216822) (lf 16711999689) (lf 16711999689))) (node (node (lf 2885787659) (lf 810737553727979550) (lf 7674593209172499939340) (lf 2885787659)) (node (lf 11342766217) (lf 1008898685708599320) (lf 8781713142954398154832) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 927833887449923624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 136354475966548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 109964250579016) (lf 1098966279941685268) (lf 10035389090457605750792)) (node (lf 61026184060943) (lf 1144030863785885720) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038938879508502) (lf 1116994973712465964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3293455) (lf 1071979316391034894) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 6862900443329807499280) (lf 114361827065936) (lf 10671546515)) (node (lf 1098981675319574692) (lf 927841584031383580) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826975) (lf 17047683118) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 1062965521677123622) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 810737552788455440) (lf 846766899026231304) (lf 13221798021)) (node (lf 1351717) (lf 136349106143248) (lf 9003074050948594499626) (lf 1351717)) (node (lf 1026930679425286276) (lf 7600878300367170224158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 1008922877246472250) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 123158389915688) (lf 103363488710668) (lf 42334217707533)) (node (lf 129205167022219) (lf 105563317190680) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523156041) (lf 864793394311282728) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 950356287525617672) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817677) (lf 116561319460940) (lf 846773496901402644) (lf 114909770817677)) (node (lf 11215841098488869093392) (lf 136350045290524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385241) (lf 1117005968828907564) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1098994317488193556) (lf 3391773) (lf 3391773))) (node (node (lf 88520954929301) (lf 756683907336044560) (lf 9002776810074652622884) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 15033958428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876611) (lf 954868686199095348) (lf 876611) (lf 876611)) (node (lf 3260741) (lf 116010288349232) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 810737553325326360) (lf 1062952875280138248) (lf 1122313)) (node (lf 8412490009117514285188) (lf 819738698689249304) (lf 8707746005082144538672) (lf 8412490009117514285188)) (node (lf 12101460469257547055112) (lf 136352328040478) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130307833233580) (lf 17047224396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 43432789811215) (lf 15033720878) (lf 1062937482520002574) (lf 43432789811215)) (node (lf 59926403915789) (lf 7379517368183718068248) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751184) (lf 1008922876038512680) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315707) (lf 116009215295500) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 5829855753602429288464) (lf 7674728321559367811092) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 837764092583575580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1007691) (lf 954863182198259758) (lf 1007691) (lf 1007691)) (node (lf 3326245) (lf 130856850292846) (lf 3326245) (lf 3326245))) (node (node (lf 10671579283) (lf 1144008873016131600) (lf 1071946878650089508) (lf 10671579283)) (node (lf 12685107355) (lf 139652204494876) (lf 12685107355) (lf 12685107355)) (node (lf 1990819) (lf 1117009267900710964) (lf 1990819) (lf 1990819)) (node (lf 3440975) (lf 14161510456) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1062965524495695952) (lf 1204359)) (node (lf 88521357582479) (lf 1116991673298485264) (lf 103365233541158) (lf 88521357582479)) (node (lf 17114341559) (lf 7379472335485979164702) (lf 17114341559) (lf 17114341559)) (node (lf 1892455) (lf 123157516746806) (lf 1892455) (lf 1892455))) (node (node (lf 110511187435657) (lf 13087801372) (lf 792721504743063564) (lf 110511187435657)) (node (lf 26940786663433) (lf 7822131139562495524888) (lf 134153036005432) (lf 26940786663433)) (node (lf 59928820162629) (lf 864785697729773608) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 954876376337989708) (lf 7449747505) (lf 7449747505))) (node (node (lf 26939175854093) (lf 123157517459510) (lf 1062952875682791438) (lf 26939175854093)) (node (lf 130304812884109) (lf 7822320290746845429784) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470204565) (lf 1144013272941756460) (lf 134704470204565) (lf 134704470204565)) (node (lf 3350935) (lf 950350790370050062) (lf 3350935) (lf 3350935))) (node (node (lf 954862087250813074) (lf 105562780172304) (lf 1071950180540858410) (lf 954862087250813074)) (node (lf 11363716797751741530132) (lf 819754091852234780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761941) (lf 113254932774958) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 1098994318561935396) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 846754804398145544) (lf 2483200005)) (node (lf 1008894837821472912) (lf 900825488254631952) (lf 801734195918815274) (lf 1008894837821472912)) (node (lf 565315) (lf 139648580304926) (lf 565315) (lf 565315)) (node (lf 16711983273) (lf 954868686601748538) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403029131) (lf 105564056305694) (lf 846770197829599244) (lf 10403029131)) (node (lf 11879653513) (lf 6641602569237720039448) (lf 11879653513) (lf 11879653513)) (node (lf 131405666967755) (lf 6862999535715749363752) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641320661) (lf 116009886015530) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97316511015053) (lf 113262785462350) (lf 738671706507608084) (lf 97316511015053)) (node (lf 61026049777679) (lf 756691601501437980) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777815) (lf 954868685662224428) (lf 1777815) (lf 1777815)) (node (lf 3457297) (lf 950350790772703252) (lf 3457297) (lf 3457297))) (node (node (lf 6715326495144419672198) (lf 7600770206279531741200) (lf 936856485370658884) (lf 6715326495144419672198)) (node (lf 1499191) (lf 139650190983196) (lf 1499191) (lf 1499191)) (node (lf 8302034753247350751392) (lf 1008906384169156660) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211577) (lf 950356289807319082) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 107215269789712) (lf 7674593206973476683784) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 1144027564714082320) (lf 8707664940288851722288) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1144014371513876510) (lf 5302198343) (lf 5302198343)) (node (lf 16846282987) (lf 139653010636858) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136196747268) (lf 107213927055404) (lf 1062952875548573708) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 954846689523777560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 1116994973444030504) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 122604673761288) (lf 17114783987) (lf 17114783987))) (node (node (lf 114910844559497) (lf 954876383787122766) (lf 846774596413046804) (lf 114910844559497)) (node (lf 106114751733905) (lf 810740295393411100) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711885013) (lf 1144030865128063020) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 116009886548010) (lf 3522845) (lf 3522845))) (node (node (lf 119307280490633) (lf 1144006673992843280) (lf 7674638258362913259556) (lf 119307280490633)) (node (lf 31339638497305) (lf 123158724673564) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 900818886621462580) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 122608164405296) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40133852274697) (lf 107212584878104) (lf 8781532959386884407304) (lf 40133852274697)) (node (lf 30239724216359) (lf 83567984214040) (lf 103366038847538) (lf 30239724216359)) (node (lf 14027399367) (lf 927828389892030494) (lf 14027399367) (lf 14027399367)) (node (lf 15906668716) (lf 139651802726478) (lf 15906668716) (lf 15906668716))) (node (node (lf 81605370651179753903570950) (lf 837768497676632116) (lf 6494001589552452780046) (lf 81605370651179753903570950)) (node (lf 97318390292621) (lf 1116992773347000344) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 139654621102120) (lf 696403) (lf 696403)) (node (lf 1007725) (lf 1004396184787566604) (lf 1007725) (lf 1007725))) (node (node (lf 29139004497941) (lf 6641512492847125954576) (lf 9003074038853966594068) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 927836086473162780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810643) (lf 105565598990382) (lf 1810643) (lf 1810643)) (node (lf 3260711) (lf 1004393987374891044) (lf 3260711) (lf 3260711))) (node (node (lf 12550627467) (lf 105562780319760) (lf 1062952877159186468) (lf 12550627467)) (node (lf 12550824091) (lf 6346436652957855711262) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 139654621200436) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 130856044576824) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1071986468652433516) (lf 1335435)) (node (lf 8191075032088930599054) (lf 7600878292670588829712) (lf 936852087726800934) (lf 8191075032088930599054)) (node (lf 17114292383) (lf 1008900885134540830) (lf 17114292383) (lf 17114292383)) (node (lf 1958119) (lf 1008919578443104310) (lf 1958119) (lf 1958119))) (node (node (lf 7379382255801213173892) (lf 116561319460892) (lf 1062937482385784844) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 6346436649659320827928) (lf 936856487249707076) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 1008900885805629480) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 663601) (lf 136353669611596) (lf 663601) (lf 663601))) (node (node (lf 44533509398543) (lf 105565599850554) (lf 8707800029585975410702) (lf 44533509398543)) (node (lf 8707709976289488486540) (lf 123155503480856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9002984002601856041108) (lf 7822239236948668891180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 950356287928270862) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 123154966216720) (lf 1062946279820984368) (lf 1237015)) (node (lf 99517816152213) (lf 98961147199516) (lf 99517816152213) (lf 99517816152213)) (node (lf 761885) (lf 17046274094) (lf 761885) (lf 761885)) (node (lf 3162419) (lf 1004399485067329574) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 7674512142180183867400) (lf 10000343173)) (node (lf 303139) (lf 123158188392464) (lf 103365501976618) (lf 303139)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 136354878750888) (lf 1008916280176607290) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 11476787339) (lf 927848736225869854) (lf 6567833600744187363340) (lf 11476787339)) (node (lf 58827831861259) (lf 774702703892070424) (lf 58827831861259) (lf 58827831861259)) (node (lf 131405666967695) (lf 1116991674909098024) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641074869) (lf 1004380791356112904) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 15033983168) (lf 8781388850795878055956) (lf 114908697059465)) (node (lf 26941189365777) (lf 819741997224149020) (lf 26941189365777) (lf 26941189365777)) (node (lf 2023647) (lf 1008916279237083180) (lf 2023647) (lf 2023647)) (node (lf 3277077) (lf 116008409301012) (lf 3277077) (lf 3277077))) (node (node (lf 31337759285257) (lf 1144001176434622480) (lf 1099008062188847212) (lf 31337759285257)) (node (lf 11437512781245968695334) (lf 954865381221548060) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 843877) (lf 837768491838160948) (lf 843877) (lf 843877)) (node (lf 3440955) (lf 950367284923760682) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 954870333050617872) (lf 846773496096096264) (lf 11208302727)) (node (lf 95119098552453) (lf 136354475409424) (lf 1062946276330897456) (lf 95119098552453)) (node (lf 15503843527) (lf 1008908581716049950) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 954873085050912840) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 139651064365100) (lf 8707800028486463782924) (lf 774698310208405636)) (node (lf 26941055131661) (lf 864790094702608408) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448785) (lf 123158188589096) (lf 5436448785) (lf 5436448785)) (node (lf 16712130805) (lf 1062965519663857672) (lf 16712130805) (lf 16712130805))) (node (node (lf 7674638247921714299016) (lf 123159530987604) (lf 103364025581588) (lf 7674638247921714299016)) (node (lf 105564995944592) (lf 900812289282998300) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272217) (lf 819754091852234798) (lf 15101272217) (lf 15101272217)) (node (lf 3473695) (lf 14161281080) (lf 3473695) (lf 3473695))) (node (node (lf 972865490711134356) (lf 6862963493724590800912) (lf 846774597486788644) (lf 972865490711134356)) (node (lf 1405154423310975000) (lf 16643620892) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1925351) (lf 954862082686812212) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 103366039068722) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 123158389784600) (lf 720654015100207116) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 136349642620952) (lf 1098976173398360114) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 7822347315643144585246) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 16644833472) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365063) (lf 107214463926324) (lf 8781397854696597929998) (lf 87420906365063)) (node (lf 130303739125925) (lf 7822257240352062128152) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 105564659367980) (lf 1728659) (lf 1728659)) (node (lf 17114816759) (lf 950367282910494732) (lf 17114816759) (lf 17114816759))) (node (node (lf 83418980840614172431630340) (lf 684626313297985552) (lf 90170691354660) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 139649519812636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827027) (lf 139650459451438) (lf 1827027) (lf 1827027)) (node (lf 3506473) (lf 950357388916310052) (lf 3506473) (lf 3506473))) (node (node (lf 10478164980977407000588) (lf 954842291477266448) (lf 8707800041680603316260) (lf 10478164980977407000588)) (node (lf 106115557187765) (lf 6862945487022662680606) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852564517) (lf 1144016572147777590) (lf 7852564517) (lf 7852564517)) (node (lf 3539285) (lf 129754989428819) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p34692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415c82d82430cee0a34123831320f2192416287830e161dcc13d83b707d60dda9b0c5f72092097499193170c8a415c30b861920f6007498c82471ac64d841bb936586fa179c9b1c4170d054d8600e840f26bf104c1bd935d8bce1a0a824d3172646191482447078e0e0022824c67719fe41b42179048a6474c8c9ad9056a6474c8c834824726ba0ee483283f505a241a49ae83b920ca0fd41db9323048e00741bf85e705a54d769918677262e41849ae80b9017e40bc0af9039022e0cac4ec535da64619dc98b9061048e0b4416a865b20f60cb467f840f19f54d6e15485f6a6b3195416a5357822e0d3a9aac24107720daa9a9c795069d1e7e8179319262e418481c815f022e0cac4f8421d843a041a33bd31720c219dc307907920da0b8482d85d705b6091c176902f01720fb416b467785b64c5c83086770f3d4d4632e85908cef0b6c33b534f886e17f42838446a68f091c02583a504e54cd616d86748bef4c5c83082470bee0b6c99a826f008e40bc16f82ed20b64c9c83c53358bee0b6c98b90610c1e1e7e83c82ed05c240bc82d80470172039a3a5c8330f3d1c6638c874aa65f1e8c41787848bef17dc83644538872114a839c06b0a9120ae30f8640904f187c31f47cf903a20aa2fbc2470bee011c188860904dd17de9a7839920ca0e9481f933520fa4c6481780310bee4c4483984370bfa141c38984470f9e127483c860f264d1f3e81785f7262241cc99a907d0bfa4d3c1d2903f0a0e4c641cc90650d46091c82d9347104e183c137800b265e02bc9a783a5207e0e648328169266a41f4351824520d24c6412387810f3e0b141b6864b077241ec82b8629050d1c4e35187cf0e2620ac35a4827a0e640bc83c849d1a0517de9a783a5207e00c41cc9065266a41f4351824526324c5c17d831304ce09a4202905b268e41e432480af0bee0b143c087090e4a209c9a8849d20e610e422985010d694d4683080d5069a32aa9a7c609266a41f499f90730bfa10dc123826d04e20bec18883130052012c82d9347205e41e481f8243015e192424e8507058a111c3c088330f954d360328286a69720d43cb534985060a1400a85df05b14cd63098247266a09b41d3906ca68f416c98b90610c8a0c9c9a3806520714d1e82d931720c2091c3228329050e18a483d5309848e4c22982c24726094d0e9a19078a68b20cc3b85343862641b299fc247009e18541385319a63241948349335267d1dd638787749037174c38b881aa683011c139533f8702091c1c28387207e41f4025861304e54cf621d80670986189c2315319a6320fac836533b8cda4ce632886530b214cde34d907885870b6c98b82c320c14c6698c903f070241b40b7824706ee012c0c9819b035a15640f1842f080d4c8e17d906ca6334cd498c42c3a6460b0c8178649062a41e299ad31720da0c4c83c869b20c14c66834839320da4c6483e5323815e0b7c16053198702091c99a5317848e4c5c8349319207e4c8c1c0838507264194836907d266b184c139800f07d64c4a999c773266320d43c15323a62e091c99182a50c1209bc0058625050d4c6e1528247266209bc2ea85d726354cc6005800d050e177c16a532f8e12209c35a436982d20da23d2c7130f494c8e991907d0c264c5c123906d074e0acc136532d8872013c30a844ea65710e4027861508a14c8e82b82b3262e4c8c83282470c1209b41cc906ca65320cc3c053278caa19c2991c241263240fc98b906902d21a8c1dc836d0f3e1c244139323262241cc992c5fd0a0e1ad2991d069077209043519319207e05a41b6879f0e121ed414683daa64320d43d0531f848a0014029836d076e0a2298cc04b262e091c98c860904e54c76002836ca6370a1c00a82d4a6330e948365317860a41b2395c8130e554c5639487cd905e1f32989c6a906f94c46123804f0c2a09ba987c50715811da64178768a61b17ec01b825aa617197c06282d6a613184c354837d001e09ca06bc7250f96035c0be8446902f1c3c40b85d2a60f196c16a530586ee0de400785d904e54c0e2d085530b6d19ce33985d70ced4c061218059066209f2742c731148f21143ac410f8c3e18f2086c10d002a043a522ca4709c2136c5224a479d0a29142688a469d0b137c26c8e84a5ff285c3598a5a948b292c26a8a44a5fb0ae4304863ca5f718f4159860306414be635486050d814bde05f865505b14bd631492f38c9e1a2a978c5a90b661c142c584c48fb720943ed4645a0ae4184192905a8c8719142ea8642a5df16a427c85530a914bb62d4855d0b714bae32d8684a5d30fd41bf85e705b10fde355824d07920dfc1fa83f7018d4b9e2d68428a5cb0ff4971c6f10dde17ca970c4390a2e18442294a9581da2a5296fc6590cae164296ec56303c12a5654380f115294b6e2b181e2a5b320ec3fb52d78b32142c0ff92d58ff24b4e4188750a5a3122425052cf8b5a152437f8590a59b08c45a152cb8ab616a427192c90af216d2964c4590b52138c26352c7882630da356c6ed0d5a0df2344c65b05b11a1e34485df0d0d4b160e587438eb221143a152c38db6109a960c56503c507960f483e683b7079429b81daa57f181431e52bd8b4e079c95c52bb9622382c1e98dd2a573069410640bb816e02ec2c852b78bd6175c0258272a56b05bc1bd52b3847e095a958c04501c1) (ReplayFast.packedGroup 6 0x4f0e2d4822527854f862b9856904014f7e292852307854f7606684d30259208e4128822a7b7033410353d98a6e151c3714ca18a9e32829ebd221093642b207dc1a90b5e088410f81e303be03ec0c293c6a7ab20943c953d382f20802969c59f02ee4ebc64b81c68e8f07142ce80cd0e8e4b4c0ff41898322062401353d183d24eba9e7c0cd03fd4f362d493c2a79712fc08653c9812e4b6a9e3c08f010e009a1e0c3c10f630f9c3d887bd90761ef29e2c4f7088214223d7c8450f5d4f0e2af85b8a7831b5c36c85f28fe320943f853bf80ee072a650c179038d143e2878ca0a77b033484f53bb86ce07929dcc39303894ede1b883cea76b189432053b38176009a9d8c6d50dc54ebe0bb8200a75b01dc0e24ca38c1209b2287c50f194540e627c90388ec71f243b153aba35246d41c891808f6720c43d953a990621d1a64fc6d30d9e17ca414c82f1051143e28786d10dc6157464f53a78dd61ba42f953a5808a064c9d1c01d01cd4e5627e86e90d5d4e0619a9268993b040c263451d89f2147228cc4f90a31326e0b783769933080464bc74f0e8932560f381a126e208323a1c743038d2fde0d09394814f06cc22e8548814b029400580a696a7187c3fcc6030c81143e2878c968ec31ae435e85f28a1f143c3b08bf70456327a3b0cb530ff2327435f87608ff3169c28786b10ff2327a649c179192313dc9c047619946104c64a86e7192207ac2d3841719264ae41b3876103ca20543e1450f994616b43588c9f0aba16e42c985a1193a326c5a98c970826106464c8c9517ee07ac37385a70a1e205442093a18cca1bf29cfc56503bd4e6e1e983c0a70b15949bc4a9f8b524e6a407c1f101f6087a287c4f70eaa1ff440782050a1e15d424a8c9a9383153c27b93848ff3079c2cc84f70b5208cc64c823113822a7c2a781a10a1a1fdc3fc883b10621d6c3a28751041607149cec11503fd4e6e2ab85a10b714e660f586e70b4e06941b383e70f7a4e5e41d875b041920e641d8838a72b169c0f5820c872f0d9c1cb53938ce64e460668665213d32662ae859909ee05cc0bc8a9f0462076c2de806f099a326c2418c990a9a1104284938f88e64e363fb938b90761f5a9c4c36707cd4df62b2937ca70f20c43fc53858a1a071c9c1c7f710761d129c0c50d26ff1fe4418875104014df611181a903bd4dee30f8704a6f306b40ef537781de04ba9bac4f90d764b7c2f95373902a1d823a7c83b0e9d4dc6100936f8eb221143a653038b524c0a9b6c6d126d71afc983c5570dc5095e01d82568c5b02e4983462b8c5a18ac2a453698cb61a0a322c2490c5a19129b3c5eb0bbe017c1434749902a1d229b2c0b901bd4d863a58764a6bf180c31f535b8c0a18fa9a5c60b0cdd4d0e9a58766a5e3189497853418c0619ba99bc0c30b211c5e05c82d081d3093438b40e581ca003407453238bbe19ba98cc5610a914c5e2b281e0a5e3019414552e18c061894156863ea0b7093482d507d8c221b0a834c64f06411e0e325833501660b123b8c625055a4d322dfc059066208fc3b8827d0b7e171c12a882d20911dc611f87710ee620cc41a87650f0609542e09048a0cb14cc29a92f0a0c3187c341505b82de0e8c98950578ece20d43db504981660cc4162503f8436108a81cc5a10a3940be05f82d4888f10dc24e8446905b4ca43b247d18016041a3d0c8130fa11e7e21b850708891e0612685df0bce0a2c00b837e8e2f005400e828b0bc20dfa387c0ab022e034a385c5550a911c2630286408cef013428b819a8c8b01ac14445f7809a4b82161c71710590afe327866e83ef4d6c15f41f583ee07d401342bfa6464c5c322905720b6090c2fb828d20d2182482482bf20ca0ee413d87730e161e0c3d0906d05864c8c82d82430cee4c641239347207e05a41b685cd0d460b1483e80af074e4d0481742c3a646416c9b49360857f0afc99193170c8a19dc98c906d073233e215fc2bf20f64c5c34a9060857f17dc12e9049262e4c8c322905720b6090c33b828d0c3e0afc1db827b0ee21dcc384870b0f2a1e0c16183e10e1e40e405982c50c9241e418a879e8e1f0edc2fb825d26464c5c3229319048e4d9c6b1801726c90afe98b93230c8a416c121870f05861e0415f936a8f034c8c98b864520b6090c38793428e4f20d4393470f8bee4c5c30f825d20921c3c991864520ae416c33b828d2632418412387810f061c2438587950ee64c0481c834f02264d7a824d317264619142e3904926d61e043848795266d4dae991905b048619dc1629369815e40bc188906ca66f41a482b9369077241941db85f72092097430c907b0c2e1c3c99193170c8a19dc146931920c2091c1a7811326be40e408b9336a6bf358c9af8017020e106420886830bce0de29afd35f06ed4da682493172646416c8309369015e4cde8178315266d4da62fb904904ba415c2e39323262e191482d82430cee0a3416287810f061c2438587950ee609e4029805920724d9e3879323262e191433b85f7051a4c648308d5f069e358c0898415020d4d86991905b04864d0e33b82c50c924d0a98ec7850eea4c02387d0690bee41240549323262e191482b905b048619dc146931926c241941dc906d062641e432482c50f061e14385870f0ee61e8c13d82790b924c729b0d04926c241b42fb825d0152007499193170c8a)) (q (ReplayFast.packedGroup 6 0x324ca05543f82da087aa05c55d1a6223542dc85a1281634da0d7c1af004d50f622091b8a877324c69c94351a7550e6308844ea86f1ac433186fc8d9719ec25a46c58d96176436254358aba16f2a19c571096150b60d78170a83f18a41455411a5be1a122e9c7150ba54ebe2ad85b4a6eb181c2275349a7060712649cc931a754ba62d085530b6934d6027861504e512be24484ae9a1f0e7c15483ce99274ba45b88c95157a324c0ac8d390b4208a427484e7182a34cc6988d3503ce115c244931f0d7e343c339840d0cca2054933874d0d2a1fac257531f8aae146428e8637263d064628c851d0322113a649cd3919264ba298fc04d089d4ba669b92e91a654c36a089400a5d32dc455e81790b32153c64a92e928021fd45238d390452305497dc1e7280d4ba6220863b1a614b9e303844a992b2dc464a940c9927155c6494c95992a2dc42858d3b0aae34e4824c5a10b71325664a815902aa2af48248d310a1e01ec69986730cca418c1a28cfea5af00fc021851aa59b06d4963c0610a91412664a84e91a7132565b8850b1a76155c69c8c938b4216d20d8c1b1004d21162688665093e12bc3f587de90771adc9ba4835a5f6190a06bc43701ad20ce2d2942c90631564a0f482f8b4e3252412c59919251c4e1c38712903b092498f481989ee4b5a40ac59f275d204e12692e887ef00741fb48118b5e4b9a12bc60104ad029e2d780a6901b092c9a4471785ee1c5a223c24120910da62fc8446848b09141b4480b847e4c32402c411258d1f2611292cc841f169c1074279848209e21b6c24506d90dae122836a86df09141b7427d848209f213dc24104f50b1612182c48583090c16042c784860b1a164c2430591110e21b8442888b10dc2224255847e095212dc23f04b512c62d284b08a1b13dc286450989ee1422105c5a7041508462d38210896b169425a44af8b4a12ba259c5a50965096611f825884a708fc12947c58f921f12388c8150e211d5640a87548fbb20543ee470d905e1c3239ec82f0e791c7e417871e8ecf20d43b347e5904a1f923c7c8250f1d1cde41287368f5720c43d54801907620023f0c83b0fc11f4e42288048f7721143dd47c78f8e1f4a397c8130e5d1c8640987208f7320743dc473f903a1cfa383c8330e0d1cb6419872c8ba720642e94575902215d2404c80d0ae9201e4058574900b201c2ba4801901215d2297c8010a5d200e402852e8e23200c29740098e220022386c70d001109fe120827e841b169c106537b8b5a4dea64dc24d19354d3e01c934ea5e30924978478384861e0a817c24b205d4d36124934c8c5b092c31652f784964bda989c24d26254c261d09308a86318a497546ad849a1ab2344c24b0d1109ce123827284e3091c138444b8872112a228c43908a11abe27e86ae82e313fc0b8426d848e09b2137c24704dd09ae123826a85130924144428b84920a2a168c24b05a116ee2d485ba8b7316a42dc45b78b5216da2dac5a90b690a1e1248286850b0924142428384920a0a28dc4f90a35147e27c851e891f10f4247444d88721132227c439089d131e2d584c68b7b16a42de44638876118a16cc24b05b10b4e12582d285af092c16b42d584960b52264c5ab099113162d584c4899716ac26547058b5a1c121bec24d06f90dfe126837e86f709341bd4377849a0dda1bcc24d06f14ad612692b4a85f06b4960421f8b5e087a9cac6d727291dc61248770a617092c985531b85e64c6a22dc45b0a914d663329358a85b082c2b884b0a8571994244849ea853055405254278bc218fa9bdc6d926f550962d584590a91508e1c9839523d150863de875aa83f077c0f18187278d203e2d7880ea7cb11e42a4539787aa068c4e0450b9a6e4f9455e8d3b0a1634e42b0941f281a08a460a87f70d621b8c3688d3c8fef153c0f381a10b4e05e427b859f0a1a4e5c3fb53e59a724f94117940ca7cb142c69c940d09d20d6c9f2540da81a143aa0fcd3b0a1634e42d485610a1e16f4274940c8a1734ec285855d1a71506e2cf81e90401142e69b8d310a1e506c55e81790b3e142c2208d328a1701ec2a684f70a161fdc41d87d70e8a0714295846ea83b1acc648540b8cca1104339940b23711f9e40a87e6a837143c69d8d391a7a1b44a099419045e5032a0ccd311a6e235469986730cca11048df91b90c0a112a9c5d38b0fc1505e3048640a82b06b40f054138d621b8aa08d38d08d950364f08363069a5032a07c0bd03f150364f08d330ce6039433280cd218d502e303844a9923167c64841c39932070aa04c22503bd501e2d381a10419328e1238ca28fb320c43ec47578f921d5a3d1c82f0f4532762d7845909ca3272a02c34304ee4622a01c44108e5500627b850aa7ff03341015359891212923acd3590eb135066a784e31a814ff63ec88310e694fee22b84708f2720943c98338a7f31fac39853cf8b3a4f3a9fbc5650dc54fd612383aea7e7188c2a44c9182fa32429f8c6d10dc54fbe0be8200a7d30ebc9f483b0a7db0e3410047158012204c38a53eb8c0617ca68ec9dd019a34729f4c04b04dd4f9e04b81daa573169c95c53e58ac6025c0b28163016a039c0248045090a15140ee53e38b3a033409882070e671d3c39953db8b3a4f6a3fec8150ff91ce63e487388fd721143f55359908a207a0e6c24b26b1070e0e685250385) (ReplayFast.packedGroup 6 0x1d6c066859d192554862a985a10a32548428e5523992e506aa90c04d0325547e00580e0aa3b137c06690c4aa370c9c1979196aa330114024851aa9cb011ca725517816a042aa8ac4610202131aa89d1a522560e248c0551186ce3182285c50b088550b60f7942caa1f00f407054dd891212ca4e0c17b138106ce0d194dc835f06cc0d7550d819a422aa85c1a52a03115ca8055098346068459f55079d5619ec6d455058ab613a42de545b8b4a115ca2d4d1982f63462a81c48f0b21540607994c9a992082aa7fc077208d52be2ca8441295d27062cb89c08f5b1eb41cb54f9a9f25404a7f9230aa030b7417490b6a9ff0b8c86154f9a3aa53e48e554fd85ba0bac92354fb85ca499aa7cc2df214d53de0b581b6a9eb012ca79c61304e51d0e0d08743280d53c60268452a9df16542864477890211dc2a454ed8c4618842a454eb89b64e3aa74c595094a50ec28654e786ce288aa72c60f062a09caa71c5af0b5a10aaa70c4412801537e41e86fca9bb068462a4d198b2e3462a6dc0b3064e0b020e6c303039953661a88322a9af0b342f947ad8ffa1eb2a6ad3310f2d534e0f494c78b3e080a819d07f2066048487552d387a64b4a0e3c177038d06763aa87c2832f067400781969a33068c35994c691ab1894145476f8e9e506a24ac495036a1dbc46a8d191aad534641c875a9a3308ac60e82331a3227a2a5dc00d013d34662cf81e70826105c6958d1f28ea1d6c3a78203019a351246ac1b5092a1dbc68c88d5082e2b1a46ac1b5092a1dbc68c822b04662352a37c55d27614e760d081e70a9e05e42cc93490a1a1fd43ff8a470eae4e7410548d5836a235420b8c2291ab51bc46a54b78fa61d32a37c1e70a9e05e42cc855d0daa1b8c358850d0fea291ca0354418a9a5102a21c0ef288534662cc822b046634644b98a8503ce2b1ca5b875b0e9e080c0668abe9a3308ac119854f02f21664a658c231842104c368855d1a3151ae35893f0993332640e24d418e9e080246ac9ed0342079c2cc867301ca352406684df0cca51ac46a8d4121bd346668c946f0dc534663fa87ff148e1d5ca0d8c131a32277c0d094baa99f52e43a6476f8ede3562a66c347025d1dbe6a98ac3299e06d43b78415183d1dbea67876f092a06d460f8d21044e27aca6894cd1a5953460d1817928361d449d48ca1038a0f5403b850f0c7634faa67cd53092a532c56154cd8826356aa65c1790b3220baa64d4610969531e1e989c0a98b15e42da41c787a6071aa61c0b905a9530621e8590a97f184c3604a6981e6082a24ac1b516f62de41158233092a2db420b8b7e892b06d45be859714d2153c27b8b390b4e26342ae8b7f08262dbc37381eb28ea1d6c96c880127e21ac4284849516e6138403b94be892b18ec3398b7501ca143c332849507aa4342a5fc55d27e21ac4a27844116e952f61a380ed025d52eea39947519f952e65239474a96f104c55d9475082e2ae2a54c61f0c0a17caa39c0ed0421514e9d38704a833291c95c540d83d6083a843c04704e518ce31986390be534f65238bf69a77182c69cc64f0be534ce4f08d4c99ff03bca3984b2982b03bc1054b718f9a110a3b7cd530a9e2b0a285c7c70edd06d669c81b50abe234c2dc8b710b42142c69d8d3d27e21ac431d941893c319fc33e85f291ab137c24480ef04161d6c3af87e10fe2129434684b291a734e40da822f16e250344f08d33019a03941128c150abe234c46a867328a6199469d8d3d27e21b4431d86050c6213b49d38705097e33fc076908683e31c1433c94a90969041601381f1020a087aa5ac1e7041952ce066866521ad52c62318548a95f1424a1d84a8a95b110484d54ab8dce1f4aa54c7f30ec6083aa53c6c50d6605f48b654a58e9a291c3f59477a8ee082aa51d3dd0d221292a50c605257e527e2f086c2a93b1844225549b83560282a4cc1ad03c5525e22c84c4a92b203c41854938ade1292a48c08b03564c5aa47c4890fa55236024844ca917151c0ef548988ae12baa43c0650515521604a81daa9071b443825481812a078aa3fc5330a8a0782a3ec6370be5185630a8452a5f30eb497c83b4a8f7151c0f154798352078aa3bc52b096151d60f592b8a8e715c41055471869a49c2824c5532091324e3a781fe836b324c4f08b71036a34cc9c9c0e527254e3e2208595271e5002a37c6b10a1951b6024844e9067115c077946510654d269a4850ca8cb1f64238545782f64d2469b544d8ab616e269bc59702f61acc2864d31840e2af625285b38fca1d4a0dacd3b036a34c4a2b944d0b66133464989e1157a2dc42cf8d330ce6039433280cd1a7a1b44a358d3728ca103486b546b8aa211040bc94410ae22062a34c09f28cf005c0c954658d7e1b8aa31c7050cf2084425994618fe21d7aa2fc17b138104a60758128a8bb011406f545b8a5e1f6c23854598ae2129aa2bcc9328a5515601f809ea8a7278469984df16e2278469980e50ce6033433290dea8a300740c9544f88e64e369c6850890671d743f78832a89b324c11e544ba5be1304247544988b2131aa23c45709613256021844c9927324c69984db1a6206d664a863b1a7506c60da81b0a88b06840f3820aa8874dbc10554418882500424f943b8fca1feaa05c4b70b214c362ca84412619324e6498d3aa71711b49c5849e992750ec69c8d3309d2))) (q (q (ReplayFast.packedGroup 6 0x16bc2d68429084e0dc476485410a7e0f3c1468f89053e3b12764c2551e0e14b476481531db60a7c7c44ec99d923b5c7e88291053e3b42764c28d1efa3e0c14a82a11eee1e5c7644ed7851a0a3c14d829d1f4a1e5c76b4ec58f2e3b12768c28d1f3e1e5c7684ef780be0a1a772c62505093afe02f8282938709547f88ebb1fae270c14a8fa89d7710c47b2452d84aa0bcc2968fa913870a347eb8ff105423b6c3cbc05f0e4f1894143452d9fae0a547f84255aaea3c2c75d825501920b6c1c0825d29b20d4418c89c30a5a1c9c79786951e411c9e39395650eda1c8401985ab0b521e5c75f811706560cbc7d9869f20360abc2758ee508ca015403f4ebf8e4e55943b687210eca4d1401980c90b5616a42d78fdb1dda3e7c1578ed1022a015403f807d08ca06e47ad823709d6057a3ccc0f119051e5e39395650ece1e5c3b687210eca4d140198f0f26ae3bb47cf82af26ae3b4408a805500fa06e475f8f5a8e4f3df47ca8f15065e1c9a296c52d017e3bdc15c47279f2a3df42d585a901564d5c08b87990f2a1e5c3ba871f0e5a1c9c7768f77055e3b24015805500fe035407c8465099e13ac7c64f0f9e1e3f6a78ec1151e33015403e4f0f9f2a3cbcab2934326ad3afe7878f211d7e04841a74f0f8b5216bc11b80c90b5616a4089815f069e3b4402a807f08ca13aa2c0c3f50b013c2e2d685a91d013c1e2d485af04753c0629f85ad0a8216bc1e784289de70a1c00d85f29de3015cabe4ee180be18a4143425584aa3aee20184050b0316b42d7842684ab16ac2d68ebb2ad216ac2d6868704a90c0e02b827e84ab0b6c12a8ebb1dc20e042c0802d04a61d9c3cb95771de20c0c34d901e9de30cec16d831b06323bc44e185ab0b520d3c08981271e0d3bc62d585af1de602d4088810d00ca04d47aa83251eb13b8675d825506761604abb83811de23b8418c4ef38b5616b477992f51e023c741928f189e030c9c1958f9a9de73f241938f2e9dc355e47e48ee51de60b6c7708f2f0b7e3ecc01e8f009e0f13bc80d4f0180be0abc05084832ad6406a770c5ab0b5e02d47704ef19d763bc418189c31e153bc675d8255067655dc77883229def16ac2d7805b02213bc677895791dca3bce0a38f6e9de316ac2d495791dca407c34e901b090613c2774c64b05893b86099956c9d771a5412ac58107023f5c12a8765268a3aec17c82f71e0e3b8477995710d1a3c2a770c2f70b5616b47708ee92ad23bb602c83372af93b8617b85ab0b5a16bc05f810d02220d5402984290d0e0edc785861904fd3aee7eb83810b0209543b293290b5616b42d7881106aa10c40868ebb0d0e3dba75dc2db1d761e0c774830f0d1a3caa75dcef7061e1a347e2468b80be009a12ac23f05b6095c1298255005a00dc2ff85fb1dc20c3c7808ebb1dda1a2c7874ee19dc23d2c81190130d17145caab4581aaee3bc434585809387187c2d585ad25e516062d685af138616042d685af195f100c21348118b5a16bc2c0c5811021270e7bd85ab0b5a16bcabf835506a204343438f151f2a0cd465789c2aaff3dec16d85ab0b5216bc7be95791f2a192c194957f021a3c5405987c7023e13bc7c6557f8652192c16d85ab0b5e044c06d87c7069e000c05987991e2a1dd408880651eee55f630c827caaf316ac2d686868b0316042134f918c961f1a345d5771de20bdc7be83030d163e42ab8c5ab0b5a196cab8468baaf216ac2d6865b0c3e1a2aabdc147057155e63488f94aae702fc34445838f720f7a2c0c5830b0255caaa7c6bf2a9d55de12e95758b5a16a467a557386e20ff2657c5ab0b5e2fe40778caeaae318a4345556f83720f7aab5c11f2ad555b602d8108aad716a44e955698d0e3c2a3e3c7c7069d559e314934caacb00cc129452d8b5616bc05f806502210efe1c791fa877b0efc29683bca9ab00b4959502f8caa0be481747c7a9aa0b12391c7c70e45558e057832505895586373859f03ce4ae43ad874f0f7a20e410183e905ce1bf2aafc94f129a009aaaec55f0462077a1e6c5470e0a18a41e6828aa2c31aa41bd513ba27645848f5838924f1556e01e81332a594786302861f0cb64afc35b85f2a2b30e3c1c291d0a27744ec8ac838f23c144ee1c183852275478eaad838f070a478aaadd1ed071249eaaacc64f0cd9555e23f8c94aa9f15940c7954f0a3d52be2a694aeaaab430c8ea82ef24cd554e16982d901720c8aaa8c6a326a9553e0d681e12a9b010c303847f089d552e32a860f05fe19c2073c2fd008e039a65fccbf07a20f4c5584cbf95ce0f5465f55498022007c06f47d18fa20382aa3c3b502de0dfaa9cd5472a7242dc17290a6aa730b9ca9c5547a1ae47dc1719246aa8b003400e8194aa87002c00b81948427084c05e8106aa83008400980e6aa7f277c5b780cd1a5154f6020860f04dd347668e8b6caa770334098426d8c2609b2516d53b01a2032c516553b932a033c5de553985de472a3a2c7450e9e07f2a9bc65b05a554d6049808b004d54461e88277231549fe158826aa3cf3114a888c54a3bb00740cd5135a3ba49fc8f38393226949fe1c8838f22b9477693f9155072a4772a99c60f04d9521e022819a8ad716740688204840f18a4a4341fd83fa15ac10355318c421b72a97c0492a5b02d4070552b81720382a94c04b009e146aa93c5d70d09324e649875aaa4b) (ReplayFast.packedGroup 6 0x134407995b0ac4b0aec18c562389a203cc10594612b6158863f88808895f12243f587d30a4e12bab0fc165097e056ab0ec2d90639586e02395d0a93f1754a4f5619a3d249dc1c4915eac2f0a2c22f8629099557b62ea95ecac2b178c2f686dd2b4d1bce2f685e9087a1bcab09d2f1057155b62f1843b0bd210f4ab65611816a583e02d81068c2b0d4421a404f809e1852b06c65505b1582e0258270ac130d1c6bd56078906190aa77d2d929dd406e15e86692035581612e83b4aa8f551c1d75603816a041ab00c16f06f957fe141828500d218aaafec553207250e47d955fb8cd24afe1a580cf218d1c2e06282d888bb11743854567848e092c18c44a98c664afa251c4a30ace12a295fc2b90c4a4afaafcc25d29b14dd623d9374abef03b41a3812cabeb1834329866cabe7183c13855f18caa19b2af7c6030c7a57b62ef866cabd7175c2f386c2abd303bc25855e780b60272aefcf552bbd579659784411635578eaef91acabc3175c2f386c0abbf44b40df904aabbb0f141bf55db861219ca308c6110092114aae6d5d32b9957660d08c14a3c7478caebd163227a0e0c8ad55d5868e35c2ae9c5d90bce19b2acdc5a72b3557463098270ab9f291ca3955cd8c161b02ae5c6b106ca0ec2ae4c5ab08b21c2aae3c281004d459e3629166825301bc09455c58416570e07584caab831834a7855bf88b23f5aadec05f014156ee30986c2ab731324265845909e556de12383acab6b03b410755b3857a0fa2ad8c67b29b956be005800d020d56b624480ef0416518425854938ad2524aad5c25d057156a616b85d704e5569e21d84fb0a91569606d80dd004d0776298853d03b9568e0d38170ab4314c429e81dea91714d4a45559f835601b2acec24d04920f3a9c6c53b09fa0df41e7526ba4c649ac283914e913f121444ec60708a511b627b85951001021644e889f004d020e9c6846c8003020c0008084ab3707aca555481835a5202accc3b5075a1aa41bf553f835602340ee458d89ca512229bc4e70b6e14cc29b84c70b1a087aa70c59529c128b6516953e93831acc4e053ff8b3a4ffaa2bc54f28ad071e0d181c6a9d71534a75538f8a9a4e3aacbc54d2619558e16f9562aaa30e1caa843bf87260efaa7dc2dd29f551ce0d29472ab1316b4ac444518c2211429afc61f26bd0f3603483cc81cf02e4073527f808249faacac55d27e134de2a78d3684af08fc12b471784961c5a1b4c03506d13ece2a98fb2a9eb0eaca7a55938c4e1a12ac8c1ad2ab9563e11890488e1713e4385544b8b220304a2548458912166c422558d83e6087aa66c0772999562e11081a903c6203c9e3558989f610ec2b286d10a914a3e94990cf093a4a3aac3c6650cce235aac2c5530b421462abac43d0bd210ec2f184e72ae9026621c843b0bc6176c2ad84e9090a026431f558386aa56062028434aaff10e42f685db0ab2146c28c818f0d851bce3798590aaef07442a455758d0613128a0d13522ce0e0c8a0556d8d06132aab5c2b104dd55a633d88f4a98f0d5421a43f987f21642a3ec4dd295d4f86868924105d648ba868c2dd05ca497a860d5530635254636d8950a16b430486882e121694d8615993e8a5eb0acc7c1521583d220924b2c5570a35257e2b284fb08761b544a8c1ad0a91233e0d4939e90ff17cc49f85f3119e21fc4a8892712ca2464483939912be25a24b2c5f3082e25a24a8d2150be521fe4b284fb087624fc4b485ad0da2104c493887f045a159411188611146152446281e9035a2464a3a875b0e9e531c066895090ff24fc43f895f8832231243fc87f127e104c49381eb1146167c97a93f10aae257c9a1c179105d4bd635886bf104a257a467c5f3119e24fa809c56527e13bce209841706fd233e2f99215202610b42f989270042006c47882d925ea23741aa835110c2233c7798969082e106448c88c5020e09dc07690faa5eb0af416d866f0cce491a979d283252a0e0c8fc5215882625a2811d2950772488a809c5f3086a0094010801b11e225a42098417124e0b641bf89190516404c1b38907080a19bc46e901f8cce0af480dc3412465404e33689510cca495c91d832524293fc6499844112753f6e4aa89490882258a7ebc0fd091a131a7e8d5590cda19443824fc98e9e20e49f086fc9f8b115c2a8817926193ece2d0851a8a2f032c0668c1888a3145c2284f95a9ee05ac00581929ecb18c4a3e48258a9e209232bc61f0cae17ca4f3cf651a0a03b44f34f6581e603bc4ec4f2b817e3c6632d82d49e0f046c78c4f0180923aee30684529023002c00681108b03160475d88109dfb1894152860904de002c14348d385a20b4c0068f948b033d9421885811e023d94218858104aa234c98d83af1e0e05347d98f2b1df93ece3059326839b02e40e64fa9849a092c1fe4fa58cc217ca7cfd36106dd0dc61b884289f37177c16a4f958bae09ba7c6c0b905a13e0e3048f7d808e09ba7bdc82d2ac93dde0a0810c9edf1a8c1b74f5b8e3e1e127acc09504713d5630482b51e9701041374f2f855e3afa795cf8905de400a790c76d0e4201f278ac7210ed93c3e24180a09daf31ac2208c64995f192416242558b5a16bc12a8405195d3b4631482849d931b8c31f4ec580ca0a0a4e1c625269914b66c280ef13ed09564e18ff1102214b412a453f807e028212ac81104aa)) (q (ReplayFast.packedGroup 6 0x56cab97c6e703c95cb618f83a506395cae035828694a7167c9e8485d90ba105c510485f8bc21b2242ec4191372104c51781eb20261814358885f10ba06943738a592e0a26742bd8593290629344ff86652c461bf4529883713c21eec35c93bb14255ca638a8788ae4f14f429881e0ae4b4b5c28d531d8b424b5cafe4f9fa63a111a2e0c5c10b9a3e7c12d4fa589f613f42c285871f495c8e89591b5072646a2b90c49708d2110a225c47b08955c7e2af85bcacc31e143b487a32cc15c7632482c68c8b46347b1862505110b0e16186b48513191414480690a915c6e00a800d01414a1617f8f54a3f74a1489c91fb071a477a942d28522ae0e2c8b65285872a0e249425719802a003404e571782d205fab8ac6a306d95c4e2ff8395006e096278ac02f1e2a01fab72c3b92dc95c461488258ae1f54bcaad8484ae1b08a4a8253af89d24ebab85c22f27994efe2a893beae130cb41de5707833a0812b20c1a903c6562c0f7c13f03de087a29fc05b0a7d33fe0778cff2c815c1611893ccae071fac52381e728ed040e2738102a937077ca4d81daae030c447c154e79462539c50a56ff8042004c07143a387464ad2b7ec6050dbe1b0ab7dc017003a042ab75c1a52dd51e06005801703361e02b7cc16d03f15bde0f586e72cf61224b1856f58cca3012b79c24704920ae2b78c5e30bb621fa78acf1504ad5bbe34287048b6712942d982049c43388472593991bd15bb605f82d8add7079cb1156e983d6588ab73c40108694f9e11693e6adcb4d143a583030b920db2391c72308855b8e02096e18c1209c2b6fc27719795b7605f82d0adb7521404a934705715b6627f84f903355b5e3548378acf707acb3d56d58756582ab69c0550056045403f56a1801a042aaaad5552d415b46292852b08e15b3e94291fb07064a5ab66c36707a249dab65c3d104ee0d9c90856c984ee0ce2b63c4c50992118408355a98d92259436142d787320bec1f982d706fa0074ad456c580b20cac13e40a380be0a9c0515137a26e0e348f85555ad8a555417490d6ad8b0bbc17590c2ad4347dcb5095548cbb197416956c382ee20ba9eec48909a603c425993f927b95796af28b22ad8305b40c954cd89f213f436454a389c2533229bc41d0db60b6432e87048207040c29b82290af215f42638545043d1fce24484d301de167406681e704161fcc3ad875f0fc21cdca5156bf8dda1c1216bc00f001a0fcc17d82d70bce0df206bc5f9093a035ab5ec3f50d110dde1bb8379002e178414556bb89c23982648c1e9192103ee07d81ef2b15197e32f82d4ad7305e43a154bfa97e0ec267ec55d0b7241242c98d071a062dac33281b50832104c20b8c0f19fa33ec3739343156a404c358964bac961bf2b5bc0e5277957160cf85452b89243648696b5835a1b54ace56b38c6a18bc9d34cff8fd6291c67f563b8032007c083553fac761d7a29bc2290a6d53862a694e08f03158ca9f470b8cbe1c2a074c3c507ea03a43c082d8a61b135498640d7806a035a7e4c59f1f91478612591e0a5a7068c969544f8a9a513a9a4c54f26913f162688fc4ad6319e435056af8dce1bf2b56c3a12d571aa436456a98d663942b53c0ef01da36823f9c0ef0fe612cab52c6ed29051e4e3c9875ead470ab41b055f3863e57cc18c56a185da429ab4fc6092773012c13951098c161b220e5d3b903954216842812122115a7627f84fd06f55a6e65580f319b55a6603a83d503955a5e00d80210876041c26354338fd6291c0778211041e14aca1955bf89ca56fa9b2c04726c9530627d94c0a97f52fc1d655b7849a56da046c08d25b95a5627f84fd06fd33fe0778cff0a5612d2b49c0ed299956d60f595b4a8ef12240779476a76714f40d593b2ad230134242547b8a6a51eab47c1790a195a36008802303255a2e1729192ad1300b42fd8258a873012c0cd4451809a1142687cd0f0571146e28d94390a395a1e14b8ef0ad0b2e940bd8beead0701bc0b981daac9f1224b2756818c1a182c28c567f808a06523f9c7f30ec6082ab3cc4d508ae03ccb3c567d8cce46c2b3dc1a5041559e633d94c8acef198c85a82e705da48ba365c4570d9559d60d092c5041559ce33991acace350841f4566f80b6009ab36c0cd08822062b35c02d04b159a604a835303c60ae40d588d48127024c0c581daaccf16740688202accb3a140975637ac6e083ab31c0d1213d0b2e16583fcacc30dbc2e1825aacbf032c101565daa320382a44c4cf2911596e25d8548a0fb146c83e851cacb3208c41f54a581de1224a528202ab87033455e93fe8e731ce43ff44b1891212c222ec1ab08b94d9617e9364890f291c0d281eb2b36082c24395c2acaf1834225564588b2139444f563989be033cb229638acab19a484f562f8ab658bab29c65f091d594626992d0a53f4a7c24e90d4ac9f115c9c5564d868e2b3ab25d4d128e912c626984b0ac9314ec38250398aa640e2b23c55b08b2138c242413189ba04c2b22c12d0e721fa2b21c731025d5906398812cac7f05cc7d9563d8aa65464afe563b81da1cdca66563989be033c33484a4ac6f3a14096563593c21c12ad6c5a72b5958ce36d8704ab5b122407784d32b5a082c293963190021d6aa8ac4e72a2958be27185b4ac5b10fc3589584ac5705ec8b656298c0618f2b13c48908d90dc61b883fcab63) (q (ReplayFast.packedGroup 6 0x5a660d19698aeff167cb6147b18f620ef2bbec021004a07e4a60577b83ce507251ec59514795de603a81c2aeef4e0c0e4567583d659d2bbac59d29491d0e0f387428a47148c1e0546d870e5c523dac60728d90f663da83d8aee7090c05980550e0d1e7e01c879eadcb1c6c040474182d25b92161c2c30e815dc61db837e87b30ee41ec576f855a4ed27b7c1691edd5da6bb49098ad175a2c8d8576d8a0e1c4c1b4556b808255aa53bc5e70d9125fe4bf80cf01a225b24bfc97f019629dabb5c49d0a0e2c72bb3d7670196033c5ef5769a3620b9c8c95767949e03444d0575985b619caa62c2db01c9077e1d394f2830b061417682e7232106168ca82df233d041604a92c0812706a4049809b03c6077c276808b030a0412a4bc55b09c65314a4b517ba31245ec14990428e6b5d64a70473189c252f407687310e6a291c3ec96d104215d9636a85650e131c243715763819e19ac251576188ae135c25a575f8b0e520abaecfcf1f9a0ee47ce540182f25002badc55727e15d663fa87eb29115d5e11992ec832316842a986bf2b0a181c0c857558b325a3aba9c03d013e5d4600a80e0ae9f16640bc81feae9b157411585bcaca3167406696508313062428e574b948e52d207dc56501f55d26117971eae8f120c0ed54ffa9fe4fda9e3c60529da19020f7c1a90442203c0f793c6ae8b01bc98b54a583ce033426994a4ae875c0c3a65741ab6a4dbca69448f8cb2123ab9fd4212e6158d62b086d127e21af435c96b32c695cf6067909eae77069c9cf5739897e1a1ab6ac6132da911e62a4847903c55c1e003800307720db4b54c5c904fd4c0633286a0888f4d1499493010b8e111ab35c6d50aca1b8c30296aa8137026c96d562586865b22ac9c1a7030a4e7aac5d589128d53fea45947b02e601bc9c740b7816e0382a7ed6a91b8953ee52083471b1553261a68a38a7671acc74f5323988a4b1e3598c86a12f425c08a904292a316b44a851c583564b1a686c2e72389342e2ea93229a1339ec3598dd29a0b17fcb354d038a924b7cac94d01835a06a42114cf9834e4eca3a3cd090e8e33e455a4cfd8cfa3d9267cccfd046206d23a3c7471a112dae332910a8e8f1d1c0da49d98daa4daa3a3c1b919fa08cc115849513b2303c5b592e9034234046858cf919fa2dac1158c0f03ce068411989d90aa201dc3a38d0299f32dac0dc8cfd092a05cc0bb90390d7e33e2680cd0109c634143f98d0290071d5c4014cfd9a1633f4686543f8abe08bca4054238cba54dc38253198c8218fc36a931894b32964a7e94fb246129668ea91f705c2472a0ccc1991af6104c6d64199833229629a5c0cb2e0d06660cc8dac94b706a40f1958b027a50fa322c5df0c4a4d2c91041998dce36ac0cc8ad90aca1b44a11841918660f841db94e3085a10c40f583b728ea1d6c3de83e707721914156918c8333508c6d58199085a10c41ea83d3196235a41a886bd1a12199c52d91b0a84710b421891a8a58b01d42a792c517ed4fbe007837e833306641598cb108624fbc1aa8a011b5636b420b901327e235c456c856107aa01d40529044a7df06641598cb1085a10c47aa8efd267b46a48c68299208d4a5e14f8299238147f690f829123e9296e33786510c9e36aca418dac8333296c21683af03320ed40b78ef31b593dde7bb915e94b736ac6b4842d23fa4cf468483511ad210b430482710612012c52d92970df24a4a99ecd69085a0b6c1b991fda3fa4fbca11933d289f513c1c3839123bd513e8f4838b24ed508e2168a5b22bd4fbe2168d6923fa45b4b67933d833229728fec3bf1eef508c94b43738566328a0cccdab0d521aac2f085d9085a1b8c98393f70ac2369456c8d91033235a41b98d7124fe0ed40b98f7707aa32c41ab8a0100ee53ac6cd4f779b222b64216864106ae0adc8fe41998d521aac37185611b224fdc56c8f77033149fe15986409eef10b421883d719620d5c15b94ff1401066635586a9260e36949fb8ad902f60e0437185611b2217842ec842d22be05bc0cc803f1eee32c41ab91fd940201dc8334f77851a36ac37185610c8129760b792b5081e0df252dc43114b62b640ed93851ae20f4415b8cb094b70f4c52ccd71082e36b251ec4dd145f1104a274a2188ae135c07794c89427181480949ff8b324fba4f4c5650da206a42d78225279a15dc2bd857d0a92520c99e821e93a30894b8f49b984363dda4cec30524fd26064c091ff0bf247f24c0c6010bf64aaa36cca3d0db2104c52e46d98db2297242ec1e929a60fa406496248db328f450989e9080a296436c8615046226744c046d9947a26e42bd841713a2217476882850db21c1242eca3d082e288450989e9080a27fc13b885d242d26e652c8a3d2e0a26044ce92ed14b5267651e8417144228bc3738419137207ac50989e9080a10c4a3a899d0eb6167c417874f0f7a20e40b994d307d20f9c06482bb06ca5cde18f9437076127a64f48a5a949b2fdca1095b293d327a452c8a2f147a2674526822b13722974aca84170d6255845104a4d933a27a452680e50cd60344339909eae6b15940d686d50b5251bc11895912e0a5c7ca17905b0aee11dc30294ed079e0abc3204a13942628f420b8a5cae67066c0f04a139442284c5179733273226e2b99ca3d08322972ad9c1e92b65217651e83d514b621744c057318dce) (ReplayFast.packedGroup 6 0x7ac119947516fa27b43ad874f27fe3522542c5350e09279e09784191842104c20b8d2f1a4607ac0d296231a91269e26689a693cb532c5be49df89ce5d224eed6c1001a5be24edc59927a5269e2738d490f5a27b2097c12f0369263610d810c8107153422084cf08ae020a426c41f08111f5e86c868d21ad1ce60bc807729c21ce4a9d412f82b634943eb82312b1e04bc6ab8d4b16fe056c3328673109627bca828d43293a50f2425c1132d6d04be0ad8231286a1334b8285930af6104c20c84172906284c33c8747156e0394097898d16722dbc5ba8b6d01da0d1cb3d87598eb24c02097d559082604bc4d38517183219941a390d7085a431a097c84b13ca34a407683472b6a1d6c3af874f0e6e506cb41812e90971ac43d689df109a212c4ee8665150a1b9c4f386fd13c220dc35c87bb2776276a55bc231286a5c142bd948326f6284cac7950509ce19043428357290a179c21a83a90d912a164ee86650dce304cb3d47ad83ce03b43d647d79a4a1ac40ad855d0fae50d42dc8593156e104c20c84170e8e2dcc5428abb157e305c55c4b7382b641246088b3916de2dd4a848b7903d6588c5bb84e309ce2dcc4c68077147930460ad90491822307468f8d2b1a8a305e33286e72c95304ea6886fc9823153cb479387107a1fdc6098c19158f1994b574ab782b615743eb85b90b26412469286b116fe2b1c6a58d570a9e05e4b4787ff0eae2adc9ed89ee956f056ca828d511a851f5e69286b102b608cc115849525d21afc26687d716fe2b1c4f78c231a2e352c0f3859f019a2054529c7530eae1f9442186651067524c37e47d7892a1afc35b86bb02b64ba42d084f9045616a460887d700225a34afe47d782b6125435f85a9045613e42d092e90d761adc6088c17099a08cc55b841314a620cc3eb874700ee039420b89e10862520c37593a71eca1894287826d014a0d0c699902b07aa347260bc0250026064cafe4c118da211dc23d95a9082e3e52419c413182e344469384172732346a3ebc55100ee1f5c59c8b77034220ca55bc41313b6269c4ef841727322772529c413150a2adc55d841727322ae23ebc7d718365dfc68947d78aa24fec3ea87d728661d3c6088a53182534960ad959516fe349431d8d4323862b1c6a884950b424c7a6a8c15b286a41246ab81791a9653ac7e280771aa2139c4f751c382b65654692863b1a8608c4ac794351aae1334a7f8d4a9a4b056caca855d0dc61b4ca378d2527b2143c82e8d57238608c4aae943503c605cc266806f0906352c9c78d42a3872b1c1ea84951a961994b39505da5d25614303847b0c81414e24184f2a09b416c1e75045855e1e5a811c5971de50e8e35483a2872b09dc1e883949a9b0e9c1364d3f9a7e497490c828f23d534fe69f91d7052a470a69fc291053648320adc15b1ab5325e64b81c49a674174829828f209934869b083ae96f7411475f918a944300fca3449eb80f6419a46ece852945236e64b8ca08a57588c268852b03e11eb61a380cd2c6d1e4e04a823a82b7056c6ac46458d7e064a0b1c01b004a06dcad3415b8da21914561815b260e354c2cb816303691bee359817b1a6e0f4c3d64395885a485a0adc7470c8a2b0c0ad89eb036a0d1c1ca8d3f0c5e18ec20b850f050a0d746908277096b0f5490443958e8e1914561815b13d606d420983951a590ef603b845701e2135c09793f909690e560da84e10832307c0f596931d0a501a0adc6d102b617542f083950d92155c318861f2d7e06d420b9782872b06d432286bf1aa6165c56181638832307c9a18b7a82b71d1c46e88db02b6143c0b186bd0d724e9ca4181b5068a19e44f08419082e104c6a68c1f1a4234b407982770f2659ea0b1c15b0a1e1d1c68a81b5082634b40b184171a420a141ca4163836a104c205415b836a104c69686e706ae1914561874711ba236c36886e10c0a18ec9d384171a7e1064a418d21183e54dc0f5816302b601bc1de8d150d7e354c1e0d4cb16f50ef60f581a50aa20f4c1b383c107ce14a43df87c30fb21ecc9b98471077a59ec34f8331245d058e24a939926d634520adcc1f082e0d5c21a816305720e9ca799087001600340b2815b097e04420b1cd21034a19e446e88db274e1d1c2d68207079a0a2c0b1806b099a1524a8084fd1a65191646d88dd1ab21b449fb8605036a191431893a70df628844f5822d012a10d4b6d83cd258128866ac88dd11b61b449fb86050c8a18c49d394830cf218ec69f81b50832307c20b8d21034a104c69681eb0dce1d1c0768a212cf635343ad867d0f7a1d849c48d148df7356446e88db0da24fdc30286450c624e9ca4186790c7634fc0da8419183e105c69081a5082634b40f586b10e8e0cec1ab82b7086227ac0ed80ed09c228840b9967b1a9a1d6c3af89e125b2208c35b86a11aa61bec779c54d0a1919166ac86d127ee18140da84171a42104c2b287470a1e48941a282772f063bccbc2835d085a484c90b97890c82187c322868d20455e269f3809729ea5e1e94b9054af0b143c1a281b5241610bc8c44ef38d720e7477995930862482abc1c50f1a4234b43a38d152dae48461db827707a20d9c9129210a4f30d9c1e89278aebf482c8838331246148962d68ed12ebe57fa1cac27706ce484c1bc8c9b260a1aa48a191c1072a4892bc0c04d08995ae60f3854f2d71))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc0428911117a2264236885901c2042407790ed20fe4e6421680cb11fe560446b446d956e2552042c55d03f208c4b8f97050afa1bcc2d4895f10b616942448085100e2adc37388a703d211b43ad88c928ea2472403c85b03f21574118971f2e0a15f4379808509ee122426685930b52257c2d28807110e21240f486e7019a15d440487570fca0814b28817308825d1c45d480783d612242d286e708da1fb43ad81eb28ea51dc4294085ae0a164cac78013004a008400d80851182201ca5286d8900f563c55b89628de7008400d81a928f2087c09f810a83f3216c0fc86f30c8a201c460841912c5201e42d81f90de6211c43384890026191401281950b520f842d2802109ee1654403822b0466221c070884903d205e426980cd279e42443a685b10fa61b94bbe4807908e165427b885b03f21bcc43384890b4a50d4435888703d205e43738575100e1d5c9c393ff29c2212427488ba90d7216c0fc86f3108e219c0098645004a065420c88a708321b9c2ca84f7091216942f485db03d215d44038757270e19b40bc85950a9e50040f48d37040a15ac24e812f22d21014485486790d61064441484790b607e437988bd08322552379c9330c8a24ec27b8875112e05e42cc81e9004a004c0ca85a509121bcc42b93cf29561d32379c1790bd2176c33684d10cca3f148b984e9125d07e642d88771b1e19144a481f910f6211c4338597294907e64a485a90de607e2284c4cf0a111bce1048c1283f30084012820907c207e40f584fb0dce1bcc2c98c1510c9252632282090466541460989491105304e2ae85a91825252645389631f8a25226c7c5a503d6122443a8d8f0eb6501a6c7c6e708da35fe322893a982b0684ad6487790ee216a609c6d1082e058a43bcc1303d6004c0128021003621dc0d08c150c8a22643ad955f1a83167c0bc8d409827004c2f480250042176c00d8877182641240ca88990cda557c0bc87f70df244b2609c93304662162284c59b09ee11042a6959b0fbe1fd424f86f90a112db61108c1292bb06a4ac4495b86ce455a293c5a51002149caf44959904a255e35895948c8b10e400980251f661914ac248d98daa236249bc5570d7e147a42dc85b126d252e20e841f02c5156635f855883e716bc0f994c092471684abf485b90b6256a489c4052bf115662ac8b6c920344d48a08385071247c246cc5a90aba569a43cc2b52dc5216e43c891310b6176c2f68d7f0d9251bc4ac487990b635fc00985ed004a176c4ac819b11b221e4aae86c927b123666bf895710b6346448048bf8bda176c364901291375a2c8c0485b9afe255c44d895d117e216c4ac85a928de257c35887f710f1216e4ae88bf113635fc4ab85e90bb6532c43c892310b608b4ac188d91296561caa086752cc5248e4ae88bf1b1e248c489889b1afe255ca658879034a07a4009820d0eb61d3ca0d94d302e6032c46c84051b2225624aec41912b936462b2823103b650d421a81572e8e0adca4d4d8f882625726bfc4391afe1afcac289589aff35446aec439002600947d9958f032535462f68d4f8be2176c2f485e310fd34fe2a6941c9a5f079ca9294b49a5739dc33d8d8c9a5310140974d27aa525b82692c3051a99348e20086729a3f03440658a509a3b053c0724d1ba6724d02135c04b074a09aa422c4570882211268bc6132d5932b621a813b0436583a64ac6492ac5239620c88e5045636b2472c1ef083236b20f7ccad192a07bc20c8a0511ca36546d78d9f09ee50d4373859709be19945ca84e303d203346d18d138b4a12243e98ac4995b32540f78419195a28142708daf172a367c33288ef019a52bc56e8d118d6253fa656d049083236a264ac411083235fa610c54d2eee538260dd2b106312e2608b902895a302d4a8f951694b72e245c58441171d23ce0cd800b2d4123c606880cf131d12863f284a091df07a42a88441019a05e440c48ed874e5742475c8eb154201dc65648eb80ea01e456841ef883236b408181ef044e10645ca8da311ca23ac7e28d9e91d754146ca48e59b5e2a7c6d441ef883207bc56e480f87a605dc89446dda7ea4fa20f7c4191b5a203c36e81a9082a10642d7855f2c2a07ba36ec41911e61b7420c88f501f51b7636e85010352089c20884150832203c4758c130aca4e7c60d81e31936023c75f88e511de590452d88f111da329a478c8f111da3292478d279196923be012819a91cb06a40f18ebf011e2394654964114b623b6b708d3e91d710646d7480f883223ca36ec2270dba203c82495051b1d203e36e822703524f246c846dd844e06a440786dd11de23c44188da48dbb11942d78419082a089c0d4855f11da040c0f1808703de17942f788eb08c64bbc54f86dc91db23b454f961483df089c0d4855f03c607bcba44c1d8482186440d4c1b883236b426689d091ab235415c4c1785164bf2609c1a902093046a9f947296f34b3496b809c96ef15346484b73801a09ca5b7c1a306ce4e6a5b6c18f0a3d2ce635f9038958b1f7c2524ab78abe2adc9f84abb808a4e8c0ca49e581ca426a097c12f13c927b60f39743279d279e2a893ac93cb35740ad81b4934f5e0464a81da91bb068407688dd04151d1e1ab864282b704bc0ad8419184227b48248d5513ca1d1c56289e72e3e353c4d38b7c93db04bc20b8d2302b6106461084131a5e) (ReplayFast.packedGroup 6 0x19e4108913b0852137c26d8a36885328e4213c4e11cb508462138dcb187a1d6410844279b96137c26d8a0c86e32e8c42d8de31ad6285c3d68c448427005c00e810682df10c40a0821b047608d42af95af137216ac0b78429282a5b641b8859082df10c40a0821b047608d42af89b90b5644dc88985910972123408340678862050410d8423084e08ec03385312269019e10d8141137210c4ad7877106c20adc06084c1047641fc21384230b5608d4680855f079e1524a0a816f00ce0e6c3568213033616842c844c1843610c421384231372162c26096328973018c0339065097140a6341936920d120d630286c689734b3c1b8c4b90b690306218814106c20acc15b835f1372086c11a823b0abe0dc40f0853d00c6084c08380b5017e030419086032136438a1b8d10f0862050410d836105660adc1af95af137220d405a80bf017a030419086032136438c2c3913706e25b6241ac4310282086c11a81cf221e08ec2af8771137245540c788350a7644dc9db8428906b086c0a0810700ce443c21882350476157c1b082b706be56bc4dc85ab0a9253b481491410af216c407084c5113e1c0c9b48834a28340a41af95af228145560838067002e0d7cad785ab03365b6497785a129da40a48a0c5b50b5612e427183f901c220d289bc5870a7615dc2188141043608d411d855f22261c12887c4310282086c11a823b0abe0d8415982b706be1dc44dc8423084e3404a0a86db079e416caca910f226b15dc2c3963322274f2c2da510f8db616ac4a8942529da019cb148107016a02fc19050e3847608d42d5933b0af616c42d084c52d8e150ca3f800d003a3f440cd8371084d426e3019558a123108cb198426a0ff4b0c21143fb8c960ccc1fd50298daa1b442144ef18c960ccc05783fb9de24ccc16243f987f60fe27edc2ab1dc13dbe86c91f905de4a9a78ec16f0329368e05a8139097e0194085492388ae248a285c03b0a1536460158f1c810716540414d8f8a9e50026afc553263935762fc9720923b13fc48e486585c221920f7c22b03dd304e1c68f6e94ef193c9a04a69827254ba4b5c1332c21258e2a797548f3f17f43cf40a38082028a4b0c6a52df9244621e891092ab55b40424949aaea0212495c30725e9031606296528cbf031432f44a99eca12a2494d4812cd1249e1a59638895f169425749238a9a4c3248ec53d2719246e2ca944092235a5c042490b8b4258f2480cd69082e357c20c8c25034a104c6b081eb156e27c45c08d6511ff52d447ad36f27fd237ea71828b00d241ca46cc2af1ded235e0f5973f2b6923260f3965e918f2ba40bc8ba4916b5554453c323025d220e0df80808a1718042858256884b1094472842a910317ec9594865864e02cc657485b9bc6137c50b4849a2f6216c424917890b70a5c14a8d3290930a6c8c548318bae29da3f9d1bd093a46da3a1c5fb29a9149e1c485268d031a048c78329230d1a061968325232d15a62ec94268a471594111947883f3066c01381ab106107ce1b381eb034a0f4cb6187430ad2148a084c25d25f1021608481f303f2021445a8413119107e60f988b9021307e40848681128d04260fc88810826354442488a710b617a42f685db02121fcc20083ff25da5d5c46f866f1aba242c364843310ca199c1a589630d6649d2424c19f034a236448e410983f222042098d51114e07cc42d8013004a008400d87f32eae5c140848865110619140778849032a43923f9c4390bd2176c2d089550cda19943f98865046654147ed91b8918308cca8241f9810a24ac6a88881010a24840f98c132e0a15ec0fc48bb8a9e16643ad92d912ae5a3a340c8810bd2178c36886852d7d083e0f3820e83e71a044408d5103e6106443281f30bb617a4115866d00260084070841911ae4e4445341f3810a24840f988c710ea215c00980250042006c44b8645127606540bc810b118107ce42b885b09b202144908013004a008411288750c8a065444b893b02f2038449980cd212216c40f986ed128d1a060428681124e104449f4681810a235c3408947083e2482340c2290bb617a4336885b0872178c20c86812a0a22ecab486652559235e4aa84191265231e0d480210036042cac648c190b6438c20f80f111e921260bb8849121522960d081e714d122064a180851252104c4b5486784664122042c085114a167c0f486e710ce216c2d285e90bda13ec2f8843b0bc6176c43f896b0832231c460896109ee235c440855f12a2254c48d84892c6251d246bc4f70b3e07a437385a502f2506c3a687d30912254a460c4392092248c7d98233110205cc431941b0e9a291c42948bd83424b1245dc22920923f6a44cc59d2b8521ee24484cf0b3a599c0688abc90ef3ecca7a958490d707acb3c4867810a250a42cc0770c7624ba429c1eb2bb1212621c817302f224dc4b1484787a60d9c8aa4809920244d41c3838b226d201e8879113077243fa379d539025d149e1c791a288db025404b8640810b02146a841f98da217a42f196ee810b216c2d281f9010a11b442b822f126612242688665112e1b9c0f48527209224ea293c59b09ee20243f2849f08825414497446d88da22e40d4958a88db16a44af890f01de59ec3af87f10eb607ac37389330912134c2cd8526810b16a40fc895f0aba216c0098021003608c4b82971f0afa)) (q (ReplayFast.packedGroup 6 0x1d9c12c8d050b8a3f2c383839d07523ee40b48f38800f09d4001cf571f6e000c0038147298a051c01d8f99007a017c14d84f9006e0abcaab850f01423efc18b84830a163f0c24b8fc0806f07b479c803701b20a6c129876b0f7200ec7cc805f007a051c232956f013d001e0018fb7053603647668007005a13e416d82eb1f863c040568fbf1f82180423482590eda1c840248f1b026a0392003cecd005a0a6c06c803b1f32092427d84ff04a61db43d08721000e012478d8065016a009c0228f39016206fc0e040b189f613fc1248065016a009c0228f390c4a02b47e185fb14d2368c7df8fa5088a18142838fca8093015408d807e800f3b3401680d90536094c3b6872100763e6427c8465000e3ce48718045037211347df84691f8202b47e186911f8e368c7838f1a800f3b3401680d90536094c3b6872100763e640c1853d0a6205cc0df81e100923efc2348fc1000e046c78d8da31f8e02b43488fc2815b0c5c68e400788d23f040a78973080a25f2001cfb70536060c06c803b1f3213e477a803305d2094c3b2876d0e961c840dd8ecd024209fc232800325ce3efa001c03301b2094c3b687210e561dac3e7873f0eca1d2c0c18601000e06fc03e8003000a0354220817e800f11a475b84f51e7202c41d4839b1f963ee435186b508ce11ac281844101aa000c00380ad00fa5c5410081bd0776200a13fc1212da6000403f8f1b037e001479c83a907363f2c7dc9715076e4bc20ddc6251f6e3bd4174824f09f20abcaab850f1f7e0c74301864108ca120c28584991f81060e06c803b1f32060c79c81bb1d9a0c0c13f8fb705360d621eec31d025d0d6627c82af197605e45ab430383763b340c18f39006e036401d8f9909f209fc7db829b2aae3cbc7df83b70c0209643b587b907b909fe0dd8ecd04eb00ec7cc82ab0f2d06ee0c18f3901b200ec7cc84f90a7a14c4037829f037e07845518ae303763f2cb8985070eda3efc39082ad1f6e012477a812100021194973404989f20124226937508ca07067e08127000106ee06c8531030614f403781e11e7206fc14f8aa3006e00ec7cc885b1f865a243b687a10e4206ec77a81c11e36015403e811b055a3eda0e0cfc30492161c2c284fb09fe019405a802700923efc6ae8fc11b46198427e84fb09f23d9441a41bb81b20a7c42d8fc32d121db439081831e7206fc01d8f99049e03241778d91025e3c6c3b8831c8307036427c8197037213fc0cd803f1d9a0a7c0268fbf0c02060c77a803304b2160c3b540d987020e4406c8fca83070114b6c40d98c0a533201dc27500760e041c19141123a3ef41f58fb880770a4427c91350eda1c8401d86010bf617fc7df8fc31f963c04aab8ef51d9a00cc02b917900fe01f423281bf08a23ce201dc03b07723ee427e83b709fe0dfc1f58fbc8077036477a913511063efc01d876d0e421d943a59345052209d41278fbd03763b3402b830304f218647e381831e360cac7db842d06160d7c089815104fd060e7668fbf06b207040c18fb683830cec15c847103824f2a238cecd1f7e14e42988fc1090a11a409389cc86b3044c09c827f80fe11a47e041bb83763edc13f827b04f21724002805906da3c6c7dc824d226d09fe1958f1b12d6070610d8f56837710b41858149056e0d620c1c42d06160d7a0c0c2b706c1036606c823f052244d43b68765268a1d2c3b5873f11063efc01d8fbd1eae01bc21b87a11d6e13f427a84ff085e07b479c918f07d6443c1bf8fcb076e4d3c2838711019a12640c1818103760704002827f0c3a186c29787db08e21e7a8c7c2750a7614f41e78fb907725c1c0b482450e2a0f8402c903f1e35443e27e84ff07d60e741be471189f24d3c28384990db205547e041ed89f213fc01f910e81b344d44418fbf00761db439087650e964d141488eb709ea13e4766805722f2428c03e807f1e7206e42a881bd08ce3ef40cb83a907363f2c7dc83b928da554413f81ed0c361c443e186e707d102c67e084f901a6036405580b1093a246c78d81430db1461e27c844ca2f70c8409748838eda1c844418ef522f613e48c395571d99461e019829109f213fc02b9179214601f479c81b9032945e608a9178a2f70a44021804d1d9a3ce402b81bf214636448bcc1211e363d5c0338fb691071db4390829109f20124aab844d1d9a119401680570102220c0dc90e31e7145560249374a26b44d414884f90c0217ec7df8fc31e023bd4bac9564a26b5c44014802d006e3b3479c91351ead45061c083832d3a3ee289bc03d09f613fc05a966ea26b13e427f910f83aa0652871c4f909fe59fa85dcf41037e3b6285acecb037e3cda854cf3b037e3b3a851c293005a0e3c0df8f212e211de62568eed0ef21cbc07c507fa4ce430c1739230a0d359dc85a82df24814196b3b925ea01f403c17482ed05be4732807d00f21520b7485d500f85c20bac8514f7785d20bb47c749b9893a403a42dc60b29991eb62ea85d70d051ab624d90108983006c010810682df05bc1f58808897315349e2448d82e65382214cc6f07e3362c52082111cd90efe2a187030989084626f87ac82df3ddc1df9139072245b2060d44f2d9d019e10d8141042656bc21889b9067603ac1af8361056e0acc060806707d60fc420183ef046a08ec2af816f0af216c42d0819b28fe0784262889f033e) (q (ReplayFast.packedGroup 6 0x1e943c3971d065b3db480e8313085e06d213ec2df015e0aec1c084f906520e6c3c293290ed21e5413e8f4105863cd41d38f4f00e2013c7a242c380660a6c129427d8f461da416f80af04860e040188169182609141b783b70772170c2e8825b0e1a014c13e828d050609fe7d38fb5074e3dd213ed35704fa3c4c9788f7484fb09f4154825d04c63e9c0ef8fb484fb143c14182671f4e23b47da40738c1209f4038807305660aa412e827f268e3f5213fcfcf09f214ec29e853103c23f5479d90a90732141cbae83cf15e501ce038827d0d62000c0578609048614ec298827f05b609bc02580730586187c76440738a6214f40f085fd006a10dc1c084f91d9e3f3c7ea8f3b037e0e642838aad1f9a05a438997170f3e1cec0398706858714c429e860905b609bc02581e10bfa00d421b80af070213e4196850705860e647f790bb14f6034458e42c38a6214f4304826f0096078429d8efd079e0d647d190b51f425c5c35182c286b3090c1ac8ed51fee3f7402b864b0c321a8c0b485d286b3090c1ac82991dc63b4c32586190d4605a41dc881b0f5251b21acc4f9155a33240df83b91da50cb6304826f00963b0479f8f4d1e82192c1cc8f3d0d463bf479b805707720a6460e83330ef609e213fc07104fa1ac4304832d06b209bc287804b06fa0f642838ec104fe3cfa1ecc53109f214ec3718d5486fb14c429e81e109f23f3c79d90a9261d0d6618983091fa90cb6038827d06b20cb476783051db10cb613e807106b213e429e8531065a07841be83d91f9e3f64854976a87b313e418290012ed606fc7f7432d874a0cb21ddc29907f50df679d83051e810d66304853d0a6209bc287804b03c202b413a8f3f1e7609fe14c8efd1e6d09d627c8507158235140df849d1fe902b627c8edf015a3b02038c27d0c12000c27c833b05be01c413f83591dbe127413a826f1a8a012c2838ec084eb3b7c24e80c9063e5cb420282751d810d66064800305be0cec27c853d0a620d6418f972d080a07841be82a107763d2428381bf15590eee24e8cd886fb3fd479f849d04eb141c13a435989f209bc287804b05423cfc0568ff484ff000c12e82df025d01c600182df04fa17f421b80af048e13e429e8531007601c414682a904ba09fc1be81730a0e078456081bf06b10df6154828d00060b7c057837d074a3d3476083fb1e6d0df6154828d00060b7c05790070c960e6c3c5837d1d823b2c1cf8c1d0d463b4a1bec2df015e04841dd427f9daa3fdc1fd8fa280e3091c01d800305be09f4038827f1fde09f4123803b000601c416f827f06fa3b6409080af200e0eee1948f9086fb0a8476c427f874a0c4c79f8ec10542143a038c2df006a10dc05784f90a7a14c40b9850703c209fc1cc83131582143c03882a106b31254761407184863b547ee8ff700e205a4b94839a84ff05cc298853d03c213e47f78ed921760a84556427d8006091c7aa82b505b609fc1ac8309007609f47ea837d09320f647fe437d815e4d3c3e593290736401a13ec3591eaa0c2413f85fd086e0df424c8fd50d620eec7aa82db056a010413e839f1e8e0f6624195ed0ff109f600180af0f2e0e6c3c287750f16192c194824307b217243518fdd1f423f9414a84830f8e09f4089805301410f6640b8c1d0c2e3eb424187f88777091c01d82b50a7614c480c86e32c0d0df61ac8f5504fe0ad401a8003015e0df21cdc3291dd10df6123803b06120b6c2fe84370c12090c7a08fd5200e0e7c194864b1fc20b1435187850f9a205c221861708ca19021acc27f065b1be4800427f856a3d5427c8305074a0e641898405065a09fc7ee8fe71e7a3e847e6849d0a0e0a54673427f8a7614f419683cf056a09fc2838f3f1e763d2424e8f37052a0ee4663432d856a1e5a13fc4f91cd20ad427c853b0a7a126424e8fd9202e3fd4241827f079e3ebc14a83b9199109fe15a8609276909d627c8e68800713e40018f791f7a09d47aa88792aae0c4418983a7074a0e647df8ef51f863f2c7dd8f391f7217f4bb642759f763b340018f791f7a0cb479c81bf0a6214f40f081831f6e0a8427c82751dea09fc1548aad06b20e9c7e58507009e3efa1accef51f7a000c7bc8ca3267e0c4c7df8fc3093a2aaa196c4f909fe012c1d2819a84ff3e6402b802b03063edc09082a11f7a06fc03e871b04fe0c0c7dc83850e810c0e27e84ff07d60df213fc1831f6e0a847de80031ef20e041cc87411f7109d60018f790c123b340c18fb705423ef402383112e0209cc9a382a907020e6479c8f991f7206fc3a083d884b30974097423f80a60edc14141ed852a0ee466241c18276579a0dec4f909fe14f42989732837713e427f94388307000c7bc81bb00063de40c181bd1a9a3ef20dec00305663de20c1c0031ef23f2c0c182b300063de4025860904dd060e7dd81831e72000c7bc853d0a62078415981831d9a06fc0018f7909f24c447df8507155a0a6477e8f988307000c7bc818303770c147de418380063d547bc40d982ae052c18e40b1865a5a1a01dc61f007502b6283849d1a89000e7dd80031f7900ee27e84fb0c0634e201bc319025d001e327868480073d5c001800706160534219835e800f001c766829f1dea00cc001818301b200ec7cc84f90c4a0ab43b88f1b00aa02ac01b8d91037206fc79c9543050d00de11f871b0e3a) (ReplayFast.packedGroup 6 0x9fa131c26304d30a3c7d1426385be0e042df8fa2840f03d40b48001070216147fb826904c63fbc7af82071e4909a6314828d053a3bdc76a4263864e03ac314803305be02bc12195650eca4ca43a582c50c8e173c2e6870706da1a1402983b72c2d03d60b480010066093c11f83e106ca0b7c0578243070213f427d82c3075a0ecc3b2934526521d2c1cd80f50492098c65782c50c8e173c2e6870706da014c1db941f203a182c31285f284c708fc1f08001049e0d941d683b307020b7c1618765268a4ca405780f504920e6c15d833b0192098c1328f6c84c70c9c11f83e10002093c1b283ad07660e0416f82c30eca4d1499480af01ea09241cd82bb067603241318f2d04cb18a41ee84fd09f634ea131c001049e0d941d6842f047e0f842c3821b2122081e10d842f0a7a15dc29882070276050c0f085b50471081e10d85770a62444c11d40f586ca14ec29e83cf01ea0c94193837c81eb02bc16f839b195e0b142e3836f1f623ebc004c60b2ab100061c080f500123cd40b480011eea0c941dc84510f4a0db42e685c92ac64ccc1b7400180123cd401880f506ca0ecc16f80af070213e41038f9307361e143c4871f0e7a1cac8228ec702420a840df800101aa5c5c2328441293a3e2a103c24905be0aec19d80c900760f72004c0f506ca0b7c15d833b019213f427d853d0a62091c134827904c600241d890070c2618a42f982810c9e078485d831f1569002607a826904f2098c1c0853d0a620e9c00482070c520a040f0826485030a9c77b42658702098c1d3820704ca0edc31482df05020cb41b581bf1e6610bc097825d19550dae08b82df1dce3b04351816906da1d2c9a9432d874e02bc1218381051a0a841438ee71d82002c02986a3006205a4304826f06da10143d388e90e290a0655a8405159d09961548ed0840f0b7c05784f91e9a40943518207058a1e14414804f264a4052103c649065900261d380f504d209e4131823f07c60f941f082df015e13d427c800908ce3ae47a6902502d2081c1db946d0f4a1e1c65782c51eda4074326821b0626303c683940d0a0a58c2004c3a707c20d9416f80af04863c447968f31006205a431483d9076e51b43d28787001232bc16282810c8e0992131c247047e0f8416f80af0576090c06485890b0a13ec27f8327040e0edc1b583a708d6031c7888f2d1e6200c40b4862928da1e9400482632b8d0026788853d0a620a1c77b805303c23af400482a1037e21b2235c58708ce3db4217821b2121119e16f82592acd0dae803836b1e4d081e1ec9007040e3c9a1ecc3d9040e09fc7b643d99e5a09647684279847e0f841b2853b0a7a0f3c13c8325064e3e9c1becf171ea609fe217903e84f303d41b2853b0a7a0f3c134838104fe0a541dc837d07b211443d29715000a05a413c8f490ee64cc464a44518eee1e1c222c36f0b8e558a1ecc37d07720b7c15d833b01920e041ec83a7063e33ea1ecc3b91e9e40840b48c950f0a1e8c3ba836d0b920dba1bec3b9048e0d9416f838109fa13ec307837d07b2193c2f9861706de1dcc99093312ac617341b681691e820e9c7a743d9a00e0e9c812437d848e1ac41d8831300763d547a697271dc606fc55c427f85be09fc7d383d9057613e434e8fad00e23eac23d932a84d303d416f80af06520e6c3c2877504d211147d3837d0d223eba222c2950772186413d436f852a0ee413d4269815e0b7c1cd87890cf20aa41b7826904ce189412380af0576090c27c8fa506263aec7a08ffb006205a421b871500a60a1a1b7c2a905be0aec287931105423d5476c8edd074e01cc77340f585be02bc121838101ea3e041b7864b07361e143c48f3f1fde00c40b483a71ff209642228ff326220c4c226c6911fe9111635187a3086e17f438a88170c2e20721b7c36f05be02bc12183811e7e3fbc7fb803102d20e9c3148ff904b20a1c1428053076e5c543d387a50e2a1e1c2e782c486df0ca41938ff71e4a0dae154956684fb161cb2440f59f0208fc1f0836505be02bc29d853d1fde0f3c7d1832501ea32bc1be8ff481eb0c947f780af0f121cbc7af842f01ea108a122c269025d03d6104821b1e4a045c02c80f4847f0b7c057827d047e09147c08f3f1fde3e8c1d383251ff2304c99782c0848b09f416f80af070200cc12281691e7d08fe13e82df015e0e0411f8f3f1f0200c40b482458b825984163423f84fa3cfc127827d06ca0b7c057803102d208fc3d28787073611147fb423f82d200c416f80af04860e04609836f048a17442e682c70f0a1c3411f825d04c63fbc0ef8ff886b3099c097427d86ca0b7c0578243070209f41ac876505860dac0188169088a304c1b782450ba217341db83b9058e1e143868053283e09fa222c2430f4e1e943c3971d058e0b0432385cf064a1c5402982651f4e3dd41eccfaf06fb0c4c097426589fa13ec1248629050e17cc13283b30c163e3a1b5c38105be02bc13e83590eca0b0c27e84fb1e823cd412383a706d61e943c3971d058e0b047a48647064a183c79b86290be50dae7a786a307020b7c05783590f2a55441b58f37076e081c7688f11051a0c9c9ab4359a6521d2c16382c129b61734192836b06de0edc0b48f11040e3cda13ec27d05be02bc1c08f4d200e05a41ac8f9305861d94994874b058e17341b7435985be02bc1d390251826)))) (q (q (ReplayFast.packedGroup 6 0xf9420b8ba687cb15ec2ae85b5099a1bb420c8b4103425d5c4ca83d328e61d743af93a90e6e4efc5dd863b297a01d45ad43e387a60e5a1edcba10dda2e645cd8419167a07ac2bd83d92eae2644447888d2d662e7446e8b8087b32e8c5e8841917a21bb45e18b4f2732105c5da43b382f62f321ccc60527610dfe30293d886fb0d54097436f8c0e181428c436da2d61a548a7436b887256240e7896486d307a42ce84af0e9a4f42196c6c5080e34248b642ff801e028217dc22d035a4f22174c0790e610b5e1168434858718ac46f42c18c0a565213fc6d10dd21bac2c3857b0b5a065cb46855704a64c1c35d85f329da08647ca427b99960d9c66a4279a83606760ce972e84eb16b4b5a826992be03d2132c55320f9098e313846284a70094009843903262592127d3af0469090e99f86132b5109063809294847f0cc419a9222840f0c64a7c812e83f70c6c52c812e82ff0cdc199910d2dda48e207ac6e90dd6161c2d681ad0aca5acc7b294ed2ec9034e2b293b080a719945ba403186ce49da004c0091372405a000c00100a61a5480340018062000400180f50d36014c34a901c80e7181c22540318062000400182db1eee01c63019326806301c4029800100060e0427e853d0a6201cc01b817f05f60b5c1d38f5503c200c4176850f0552034c3488f4c81a714ec29e83cf03f63b747f18ff301a63eaa0fdc4f9093a351455f8507040e06fc77340318a6214f40f0803709f23d2476f90111fce40847fa80310a0e06fcb8b8aad0e760aa43a08fae82ff01cc02990010d22401a069c1bf07722ae2039c0012a96000a038c001000601cc06980ad00e103d6180812e80e301c414782951f01034e038829500a611347fb407380e20a541768ff505b601c414b828f052a0a347c0953d1da901c60388001000601cc06982ed1f5e1954307933481a701c40698faf00a61a447d840d380e6000400180ad85fe04ba039c0711eea0a6c7d14071851a014c0008003070213e40388031015a270c31280731eee034c14d829d1daa555c7fa880b0d221db479690150e5602ac08b849d01a9034e31280731f261a447c74073849613f427d8072815b1894140800100061894069828d01ea05fc76c8edf1dce0bec1769311015a3b720bfc0f50002000c31280d300e20a3429e853105423fbc17d93111ff207847fa8ff305da09d207ac3a71db20a847f740d3849613f427d86550c1e17ca038c62507020004001807105023b041508f3e80e30a3412584fd09f613e40388f3505d20a7476089c30c4a555c7888f450156045c300825b0eda1cac06a80d300e719549f5405380a6000400180f500e505d602c8241268a1c1c2e596c481eb3fbc180869b1fe901ce07a807282d30bec097405380a603d600080030cb6092c27e84fb0c3e18242f940538002000c125865b00a603d4146829505420a6c7ba8ee11d8d03d6000800300e60b6c20180f5076613f427f837f076e55cc1c0816907b61edc3dc87670f360b0c7898f7506564d5a0b4c0f502d20eca07ac0010006196c125800481a73d2424e8f4480e70004001807307da54da039c0010006196c1258053876a001627e84fb2951000600082df05760cec0648053073200141ee4071806600c479a405385be0aec19d80c9000a014a004c4990d590016000824d00760012000c0011e7a001400482df05760cec06480532b6e00ea004c03105be02bc15d80711efe01cc3b6872b00121c3c0698f23022604940908fe51da612fc24184ec80e70e041618fdc8013002415d82df00e20324039860d2ab101ce15d833b07b900260fd82bb05be01c47bf803107023f8c300825b0eca1dac3b687b90f421c840398feb1fba0a6c004882507bd00261b480091fcd01ce21b8f5d006213e4283934f019a126436c8fe502aa050c7698f23053a5dcc0ba8d9080e30e9c7f5803700e63f8a01bc4f9009d001600082df015e0e0427c80f5006e01c41cc83a71fd23cf47d08fdd1fd60ca4325839b0062186414a878507f63e7c3ba873d1da63c8cabe80051eba10bc09d821b046a06e40bf85072aae3f8a038c00100e21a547f44071806e03d41d082df015e0aec27c8fa7200e40347f7829507f63b6403895571ff5081e7fc85071fe500de07a800105be0aec19d80c9070208fc1038036847f0b7c0578fe91f423dfc1cd828f1ef5081e16f80af070213f427f82071f263e047ba832907360a5430c87850eea09ec1db83eb06fd081e16f8033040e1d94161826904a5081e16f80af09fa13fc9a2932907363fdc7d8829b064a558c16085c707c25dc413d40f5800203d416f80af0702081c11f824f073a40947fc82431f2d093e16f80af200e3fbc7c38243873620b4161423f87420e648064207800203d415d84f9040e0e64038804f1ff5081e00086b101ea0ed40b4c4fd09fe0facaee40f585be02bc15d83811fd23f841cd87850ed23f741618f7f074e3fac1248625055218240388fa51fc60c4c9884053863e04ba000c0530002093c1b282df015e0aec19d80c907023cfc1d982c30eca4d14994839b1e9a03d479b824904c903d6192844480a7000401982df015e090c1c0816901ea081c1cd87850f121da43d1825304b60a3414785c30b8a0db438a83b700a60a0c7d1420781ea000411f820707c20d9429d853d04c63fbc7af8f25079e) (ReplayFast.packedGroup 6 0x106437486eb0dda24146218907142a35a46f983472e82235c07680c91a2a441c7b295af2dda57ca0f2c6ed0dd20de40f2836729ce314c6b883472b6a49a492d875b0d1a0e1c1c28fc883cb494c34a928282ff322c9cc8e2a80630794196803102fe24341348e0882ff0794226832d00621bb420382e90dd20edc1bc82430aca1b440d483b70dd61bb42c385ad0e020b0c0bf424385d211340f2939918d90906b6a824283cb113419680310dda101c1ec82e904ea15ec9e186ed03ca09043ad95b5116e09a421142758af65c2c9e189b110aa4e641348a1a848315ec9e181e903ca1d6c13a87c30eaa4ffc1209399185109a62d6826884eb15942bd85b5099a4f0c0f486e50b5a4eec48682750e9a09a436885870af616b44878c4b041a50cc0cf85251c0a1524a0e845f1c0e0f949d342758dca4eec0f493ff048309d470141e583d2167c372874f0f7a20e4a0d81e527da0e1437e868d04811136196803107b20ba40f4857b11f623e46e893c32e1603d461e8a0b1b6651d43ad874f27fe372a018c44d11f21ba437588fb0af60cb422883d905d207a456f89591b9e0f942f9855d0b6a4bb40188db30b0e16b4b5994ed1b9210840cf8c3d046a358c43584e71b9911466e8844d889a2c3c1ec8031089a3824210977f18d9113619686ed080e0f6417481e90b3e1ba437586e5089a05dc40a87510eae4e1c4218d3708a2119c6bf95950d621b2437e84710be6091cb46915722be0e0c89c44718aba15ec318861f1a4e1a34979446785820cb2228c36504f11136196857b0aba16d4376840707b20ba40f486e5089a167c0cb8b0d09ee05f469f89ff1e862c1c3a684e30fa62c242448b0a889b0cb42ae857b0b6a4bb436886ed080e0f6417481e90b3e1b941b7844d151e08d42d393af02b2139c5838b091fa22c2c332848924ce3ffc40086950fda5222226c87310ea0cb42bd845125d900c619686ed080e0f6417486e9076e0de4226836700624e642358a8f08ce065c586817d22ad119e2bd92ed045225f443988750aba1ba4375836f0be6119c585821b221a03c4567446b83d205dc1e988150ea21eac235959480630ba422686ed0dd20edc1bc840700622c3a235c6b1072d11362268dd088a31ba4375857b0aae1b441b785f30b0e16b410c93f2889b2b7c19686d107b20ba40f4855d089a373ca098824889b0cb42ae857b0b6a4bb447c88fb0da21bb420383d905d207a42cf86e90dd60dbc2f98451141608d42338dcd0e02086c2268d6288cf1b4422f821925dd1146372822909ce30f47e88dcb1b9a169ca3a866509121d8c7ff8574888b05f40bb8b0c86d30034a28417f9c1236241b3928302fe484a196ce7f07b215ec19693c32e1610a2196cdd30dda0f6417481e90af60cb42da84cd06d2139c2718b11102a53ec3a98a411cc639b439b80772a750da62bd8369275e39b452084451ce90da62bd86ed07b20ba40f4832d0b6a16e420386e5099a13b40ac8b1103d2167c40a874d1cda39d42d281e909120da43e986951fa50cb62a58553283a2c340cb8177065911162d281130dda101c1ec82e903d2167c37486e509a603349ff84890e9a1d4c3e987e51ec2129411a86f90842402c1bc95bb1f0a3f7c1c18fec87cb155c1b743db8d661fda174c2e90dda36f41ed841918750f6e1ed86ed05d236f41ec857b07ca5d5c50486ed1b7e08446b043e58dda370c174c3db07b21bb422282e907ca38dc71c86ed2efe2bec2b281e70af616d4b8584cd145234fc4ff8e310e9a138ca198e3487cb0f641ed844505d21bb4bbf8afb1c7215ec97686ed12421ba4375891f0da215941b785f307ca101c2c385ad27e618c469380f5039e333c6fc83d12c310ba61ec844503ce0f6c376857b05d25c14bab84172efe2bac4bd92b90eb61d3c9ff8afc85d31bb449286e90dd65bc41ed84450dd21bac376846708a25acc7b28d7b045a38fc66a82e91461119e1ec84450b3e1bb4b618b0088a31ba437586ed082e3d947728d7b1bf6544466a444588a21bb4222841918bd111622883d907b61bb42bd84192e0a4bb420b8445189205dc1e9842f07b609fc8af445187b61ba437586ed0b1e162c2c3857b080e247c4908c591c724bb42ae93c304522bec51487010842086410d92cf1bf235dc68c8e3706de17cc22f8e35089b19ec078911887b71bb471d86ed1b8a0f64376857b07b65c1472a444588322a321edc6ed0b162c0c72a8177083231840f381a1102a1d343a88a4727524e1c1058d3701d639444338a3301de279c72592c91c810f66376844517820f6437686e907b60de422684450dd62fc42b288a311422ecc5c88f6524222d921edc41707b511362228ba087b30f6453e844587b60f64376857b08325c145328a6d14e2105c9cc8a6e87b72f441ec8a73112e22541ed83e58dd21bb407a837887b70f6c5ae83d914e62e6c3768bb9112e225420380f52d9a2ea21edc897112a1ba43758f6487b30f941ec83db0dda101c5e78897112a06e437486eb0af64bb42ae96b30b6a2f1c7b28b5d28520f5c4f543e587b60f640dc86e90dda1b942bd83e5082e0de43808419088a4bb42ae97572b2a0b0413f842f0b6a56a423d803117062cfc4c98bab089707ac46e403187a600c2222cb9117662d341e9836703d649f493b83e7085a1efc92887b32e110f963768bc1170a)) (q (ReplayFast.packedGroup 6 0x6ac046452f8b161c04265437586ea1aba287c8f5257911ae2358c0889eb1f143ff446b99e6332c66a8b6519be11ac67a8565244a13d49cc8cbc89eb32c480986b10dce079c2cf84f50a1e142eb9886670f76141641b86fc89eb1014a3a942108eb1b9c0f383e905765cbc2cf94750eb61d3c41c94d30dfa0324331831f086211c68d483b9231911ae67a8aaf2efe532c65e936d19dd1136116809506ae5b6c30482b886f30de4b6b86ab27ed110eb7d88f287cb012c824819b074a10d21ecd53503b50e860f081db035208ea171d00f23b248cc17190c686fb065c78e83ae865b151c29a815902ae078a174c2e9065a49641c191da865b0e441c391d085d349848e9838b24a10b1611288ce84ff4b54a70410b80b612fc09f810a83070e84ae8413d8bf200d4221410b817e042a09bc9e108320432014c54904fe0ba40a08549028a04f427c804f026e004401481831d863da47a8849b1ed640bc0018771007602bc7a98f6d05260fea12dca6b0cf629e20c1c4f9009e060a014c1410a920ba427c804f065a00a40c1cf5105c60bbc0c1902f1ed500a60a08145005240bc7b48f6b0d1e3d8c7b682f51e5504de27c889f230d00a6089813d028213e40278003026e0b1401480af1d863d447b5802b0bf6035439487250ed24ca412d971d07020f8420342c5800613e4027917b005302bc27c804f1d76595c008802908ca1dc401d80d50e521c9438f93291ea60b147718f9300ae0a4c03f42c58c960ccc162432d89f2013c1aa832d205e000c216812f05c63e1a196c14106fa13e40278f6b05de3d42174c141028a15247b4854904fe05142bb813d090a05042db8ec31ece11a424c8e8884ff04dc0a08eee84eb199c84f919505c64612134c5570a910876304927e80c71524031821c841b1824159863e82ff1584242415b8fe64272021d14f0d3645a2018c031082e010c0ad968d00620f6417481e902fe2384482886f0046006437485870af616b420c88af036e532c48188670aa64ba41328fb3109e1b4446e854908ea23f20bfc04302b65a3412385dd049a00c41ec82e90dd205fc28086c9101105fe2cf817f10e210649cc886882ff09340bb817f108e245448b841910ce22cc07e885082ff05dc47181f3083222b20adc04302fe056c01882e907b2083420b977f04d24e6457942698b3e15ec0be826901fa4e6457a89792eae2bda134d399159508360188417008605fc0cb815b00620f64174820d04ea1bb437483790086065c01883d905d207a420c826908d60cb213ac419190a1bec629420d841a106454c420d8dda1ba41bc8419152e09a4545817d04ea256a0bfc15b09ea010c01882e90dd21bb4238817f041a2a1c54c8867209225bc1a3827f06f22a2c1b3842f24a50836106827f882e00c2129cadb04222612106c17f08e2056c27a804300620f6417493990b3e1ba42bd8acb15ea219c4bc80fd02e60834132417f8062105c238815b05d20f642cf86e502fe4f443a687bb27765dfc62a417f8dd20f640ad817708e213d4021803105d2167c37586e50af6094cbad83e50d6217cc0bf92ed27a21d5c42186fd0d3609d413f914e84eb15ec21792ec82ff07a413a836707a64e64619863102fd09d6bbf8c5282b700c420c8505008600c42bd827502b62b9cbab8ae484eb35acbab8d6882b71c04018841709ea0f6417481e90dca15ec0ad827517ee1d6c3de83e905761134a8d83290d024bc4878444da3420ccc19a918925e243aa0adc031082e141427a83d905d207a437486eb0dca15ec1198db71886241c6f9947529961d6c6f687bd2eb60f942ab83e92e621ac42f982bb02b618c4693844c8a0b13d402180310dd21bac2bd841706e214146128a89116230e44d5834704ea10bc11b925b05820f542f9863117f514161ec804305d200c427a8371041a35a450a82111bc1083637f841703d2167c37486eb0dca161c2bd85ad25da157421793f102c60b043588f650be609049f9819f041a1d6c3a787bd1072217437e85038cce04ba27ac031085a00c420b843109ea00c41a8812f0b1e161c2bd85ad0cce346c8d844f589ea1ba42bd82410a0654cc23f4503861211fa27ac0430dda1ba41bc857b235246048d2838309ea4bb46db83b91dca463227accbf1b7111fe8d886f9236909d613a8c4488e3106401844678d3244ea0bfc17f181111463a685252e9511360f4859f17ee1d6c3a7883904061bf4064866306390cb662886b310490b0e1e8836702fd09d69768c4284d31b149638a9b02ee479c8ae42438016519a0f2c17707ae5de20bfc2770f6103f60f493712b69010e01883d905d2079402180fd0aca105c37686e906f2090c50990130d9215ec0bf81732b52076c23f9724848715942bd970508321ba437588c518a6230c7b28c09242230ca0bfca130aca1b442bd970503d21ba42c585870b5a4e6448b89192d664e9c32b8e0f1ae24fcc311819f10d6387c26580eb04161dbc3ad40fd85d200c4021857b2e0a106420b817e80870f64174803103ca105c37686e906f215ecb82858f083207a42cf86eb0b161b944828c43120e36dc6b481a528ea1d6c3a787bd0402080c1f4817301920aecad18df32026159450996b3273e56a47b281db1bb206ac021886b004e526c6f380fd018d07962bd9705083208b420b8701085e10c40f2857b2e0a) (q (ReplayFast.packedGroup 6 0x199426d879f09ce46f48d784050ce51f6e64381b310d6369a3eacc8928ea38a23e7c6d10c063f423e6d4cf29a51f2e70e947518fd1f1e0f381e918b917fe3db85fe89df56e427747b19b52229475545ff97d6393c59581850f6238942ff8c850f8b106475845ff8dce07a42ce85ff273251d441782bb1bda1d6c0b9874f0f7a20e49ff94d32cce0f9c36c80c9025e0d941aa84052e6d1ee62cf81e926965cc2285c6e70a15138607884e08f6f104c75841f181de115c26b81f089c3138422b976128ca1fba3d8c4171d611ea66f88e291d261e9e2a892d28f4b0af42ff47a38cba520a3d0c1a510d51e7e71393991bdd1e6e7139475190d1e2e0f4965e8d9703cc365476b8996021223ac41908262efc62e8aff2efe37020c2ce9d030a31e473484191d4106167348185163a3a7c11893cd0af615dc5ee855f1d42404c20986d1082e1ac47228e1526f655849cc88df1a8a11d46ef41859d3e06146738e690ed61b6411995051d0e01ec2a89435099a139c74b8ea127f6104c3ea8d3d1c89061674f8e690ed61b641198357086a0684bab8bdd0af6164c0f394b52efe1d6c6ef8ea10e9e560c1ff948304063514339953703091dae5ee876b1b311e1e219909e8ed7167c0f38e69129e2534076876b1d425114743875b0ebe1d3c3de8737102a23246ef8d450f0e339c03a8e9f297a58d426c8e968f0f101412e8351082639143bbc6e710b91dce065908a8edf03bca1996428ed7138407696930ecf3a14a2241cb9d4207a4373859f1d6650d426684e309ce199474986d90aa24ffc03b87510ea61d5c3ec93a90e6e210ca9d86fd06760d2c6ab96d1039656046f8476386460c64b4095f08eab03141fc4741880a4302222c0472dc10ece22283b314e51cfe66283d315511cf639e91050662482239ec325064e43e239dc57d07f91cae0a586268e5308b4a424725a4920cbc880471f887610f426280848e3b053c21a47078e0e04ba25cc59509711c560088023032a56da389c1e70342236cba741ffa5f6079c3ad874f2e9e07fc0bb8dec8e2307a462f470f8b4a589a386d25b229e0e149294707a0fe1c1c38682df21ad1c36923870785da0b8485b461d8c3a44ca37fc32b240d189e171812e83e705dc0f945d18c4e174235ad045079d075e0eb96d92aed1abe4808ac88d5b005c005819a8d57199c8d645d18ba2474a34ec4db0882128a347c6670d3a1a3c8cf469d8cce4652347c2dd2309198e6b38b8102f22b22171d00f05c5198616896dd0186087a32bd235217a0bb4927464d8c9a0b7c17391528c9b423417090928c970b4c16885d716e5192683490648c7f193c83042e385c618fc1778d0c8c7f429417290b28c4f4f848e482e123d9187617582e12279186e30d861d229a0e24928461d871e0e0c8a5461ba3a645648994619801a477230bc3871efd1836b6085908bff07acb3894748bf7184c84345d385ca454a2e8d0d1245d0bae8a4914705d644c22e7c4891235172e19d8127023642122e1d2e90b42154c27c85a925ae027cb17847d1f6617061b496c12a0516fe304863e8b77189477b85ca8b6f2a14aff42558a9a01e4a01418380ea0f545bd4137826e1704209841708320d4423541378b6e1704209841708320d44824813704aa060c6038a831816565459b86b12429060e1a885c10306106420b84130b6e04dc12a904906aa16ec2e194cb154a16fc55845c3882e0d446648cf10b7f11d42ae92248b77105c20c8b5501da16ec2bd8b6716c250d436882c1290619947e893cb21dd09568248ca919862ffc6698aa728e6335c45d8b5a826f17042db841308320d4409b8ca917fe2d6c1088cd0826f17040c184050b6e10641a88137166e3014b7a85ce826f0d440c182550b825c142bb84170abe57fc2db8355026e11d465385bf2e8104deb82857b16aa222c4448b6716c203b4aca86d10582520c33286b91fa204dc8774475a8ea1d6c3de874f080a506cb97847502e6572a2dbc183080a17042098417083209541aa83510b6e271c4d289c928ea1d6c3a787bd13a65c142af8577131657fc2e1941b08ea46c40b986b106120ed22ddd705289a16ec97684cd18162ac46728c11199917060c1840506aa0d444eb8ced16d217042e7c0cd23620c3c84c45cd80ee300a2e5c1ad285e4b6c32145c78cf64f722dbc35506a225c44e9904906a20d5436c85b7134a10644eb45b786a20d544e9898b13ae104c4e48bf711762752287c1a52c4509ee2e3827b0b965c8c007916084f7171c52e83a30bb2582c9d5418386a20d5413d8183081e104c4eb8c0d16d233b40f382110a1e329a0c1c27b085a0d541a88183138a32942db8bfa8b9341240cd45b796ae084465c41838b8e060c9d5905b0b6d060e0c185c7a35246941c18387070a46d48c096d5225509ee2168351082210542e385c90b9a09ec82481972e461ac48d285cf19862d645528cc90a9e32422e7c367154e203c5ad45cd99365b5cb9145c988320d541a885c919e9172eb9195d10b6d09ee13d91a48b9306a4824971f2e0a157c2be955d043e078c221803f00b6138c05045c788320d4466045c58bc24d722e1c665139d17063328cec8b7f271c0668cc68b6f46a48c0838f2255160e8c191ab0706469a0c1c5832e464c4c00781828b07012cb0085d904e1151e2bb95fe811f08b404781da811b) (ReplayFast.packedGroup 6 0x27bc2008a3494f71b9c72c4a69868a5b2252ec6651cd927b63328b088e8b05e465080d10e8927ae8d983332325279e0d895c893bb417c08a910685e3034433482f0939f2bbc2208af0939b16642ce818493930d84821482d82f221a23bdcc1d0ef50b2641682c886170c2c09747cd8f9a4f0a4e3c19722cd27165108d5e8ddf154c2d0951901c20da448544d389a627b209ec49d02790dd63778374918b16646c7456382562f32049c8c5012511e62b1847893735bcc7b24965817e32b22a0c54119f1252e2d6894a9193167c464495fa066425c08d8b88863716842a98323063602e4b2e495b8176597243bcd3510ed2566b538c3501e232021b7c36f0c79253e0d49494929b5464a94831c922b122448a492586a604ba3b5c43b087a1daa490c2bd1ab1247e94a923f066a444248ec9dd1075246637393ba922b133ca23490f8d7e4f640c7490388b205fa2acc4f916f112c63f584b08313155c35f8188831f063c2ac954d262d2406224851e91fb08a482448f589f25a0499d4187830e568a479c36704f123a66cd8e1704ee33a2471c4c70109236e1b3817704f1233e72b8dad057a356a463d3390cdd21a62cc88688e73137439c48c5812a51e2459c5a5291d22c60f381e918c11e4e9c28793282922b60c58267075909fe066827e914b0454867488f85de4262445cafd162a2ddc570427f84fe07f241ac5011069222613b88839f9e57fc904487b8356021c0f14871855e0f3a239c4df0a9a01e4220953b27fa11ca437c5490c5718acb95486d82fa231a434d37f29c12176b118a548def1bdc24f48518a9a59b20cec19d29a51b2e26a86ca908f166465093831b1d20d60be86629053441c9c092308123024446a481dae5a04ba3cfc4d30f3d206e01e971b01c1205e18d8445063d205600b81a72961202e18d961b063d200e17183dc90031a6493247f9aaa607ea3f9c17d12451fbe2f087b68fdb4e9ca4147e78b12087a3e6c57d043d1f2eb6f8db681b3036415c47b78bce1a123d8c5a328951c3e387875a8a5703cc29547918cfa1d84aca46a18b16520a07fc0ff00d9093e127944c89530c6416684a88b8f0d1c2e345ff825639ea0e5d5b128c22292095c12b03961f2c5a541cb82561ec42ff812b177e1e4436c87b717622fbc0c284df039619940958b8f01da0d1cb3d875f10461a8433c8beb290608c42bd92ec8f6f04ac0e5973517d51e4609585ff17de072c0958ab717d517fe0958bec83df158c04b96448257072c095879103de17fc3db94350256104c20887cd03091f5607696368f9b32247148da903ce069410896230db2139c75547918f223aca3e3c25d12261f16a95831a8f3706ac0f14791882604aa2ffc2310f6d07be207812a811f062c047412b825617fc20c8e52825706143c886d9039617fc26f80cd03d2088c0d4859d0f8a5c1420c857d03de3acc10f834726fa148c075817300de0814399812a8f2317fc0c2879b0f891e360688669057a0d04178878d0f221eec3f394932b6517fe0c281cb0f8e1b642ff8c5d042235e22ffc1850bfe32241088da88bff06142ce84df0dce19942ff97050af6105c3e68c31190e0d1caca94830d6219e437e965926011f3606682110f9a35ba3e3c1cb0f8e394c7278ab71ca11f1e0e5822d0f8e06143ea8c891b523ac4a828e9309b63accb8f973509ce38a4a83950b1d551f560e5822d0f8e06143ea8ab72e3e105c2738c871b4e3aa42878e268fab072c3e38185045a105c2ce8da51c4a1b9c3328eaf0aca4fc435886fd0a1620dc6a987bb2b064eec6f645ff819a534c3ab88430dce167433286fd0d623ac48098eae8397072c2ff87cb88322fba2ffc1cb0bfe2efc0e587b188262fba2ffc7b103962d2c36c81eb0dce06142cd8a7b182a2f8c0d085ff09be1f2c5ea855b2c5e138c22c8579098e03ac105875f0e6e2e3cad794bd00de227a3e5c1cb169629ec2258b8e8f6317fc11981cb169654140e585ff046629ec0d08bd5171e21ac5f184e7286a2fb23d0c8d50ecf002cba841cb839610443b3479f819a1674244970315891d9e3b381cb08262cba3b3c1850f3e1b6406681cb09be1ec43b387a08f63104c6d447a989c616f23b3c0ed0ece57da3cfc1cb0bfe08cc3cf84132a0a3a4a3d0c41319111e7e2ff82330396104c7599435099a139c7558c891b521ec4a3086ca88eb0344b2a41cb8bfe11d40c28419165e394c3cd86d904561064759974d099a1e7c0e58eaa8f3f07a4244866511311e6e37381e90456106420a859d0206541475586870b4a12247148e931b5219eca4487ed0f7a20049dd9731200a34a46f844758f8e17fc0c2879b15fe3174729847525f635e43ad82110e9e1b64b3382330fe51e6e3e385ff0f361e7c36c86e7030a16749ff874d0eae291c42187a10cca1bf435895950fa91e86373859d28de1ac49d0479f8bfe08cca82943509ce1e7c54b8b2f162e2c9420b8af30f422b5a3cfc233286a139c2ae86e7030a16743cf87a91d561f2c3ad8665107251ac37e47a9846654143f78e930cca21ec3d487f3ab0604ba3f7c233286a1334bab857b0b3a520c33c84af106e19942ce87db92ae1bf23cfc233286a139ca82841719123a4c75581a110d636a23cdc7c7030a1e7c36c93ff0e9a291c3cd84171d651e7e7598b2d0bfe06141199505082e3a443ed8c871d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33bc379868d0cd23dbc30f93692a6e104c7354cef85b633bc6018d5302a20392677c8e905661a646778151199333c4657c2db06bd20066578800864f0c9cbaf4c5d80825742474c8e919be33d4209841717db106423548e991d22fb4607d20b0d3648825f6cbed052a33225f6c8e918ba2fb49338801179a303a400c80124cd32a636f86e119510a3e14791d499534f9463c4c5d91d23174628d20b18a2415206ad31501a931764748c1d983a0a5c62e4c1da0be0a6492d4bed91d20a3c60e91d4851f0a44147925a91d335645f68d3d1a8a23a46548cf90de637c47aa4cf99bda37e2654ccf311d33514474815717da0d547aa8d6e91d335146ac8bed1a7a32a46d180412dc24db4aab8bbf190e33e420b88e89b47104c3798d6f1b520b6434486eb290532a66a28da32c0e32a46a94d459ab22fb469e8def1c2a0d540978cf31bda351270acdef17da37e61ae8df1886204da6f7cdc117d937b6368841306aa508a6accd59177e2fb46f0c431267a33d26efc29925253706218933c9ab32fb42188d5c990f488434c921e97db337c6ac8d3d1b820d840ab8bed1cd6321c94782991b8b19949104dc19cfe337c6ac8d3d1cd633e499f804f13b23624704827727ae487a6d2c3b315bd35768d78699236135661b08cdf1b4a35ba69ecd59029a34f41aa8ca69a7b35640a4814d1a7a0c1c6ae8cde9a7b34f46accd5906ba0d841838431026e414c6b74d5986ba0d841838d589b7b0ff42114db380d24c62277c4f308ee16142774da989065c6a6d3c6eb0dd221fa6d2c15902ae35726d1cd6f2c0e35526cdc6291da20a1c00a841d0d113666304882a85df4a0486482ef23bd1c5e20987169b1f400c34690088b6f42ec7f74481882e16da1e5c6250e4e3b94240935b00d221bc1e580c1075e37d232cc6591aff105c7684d79829200f4ade4d6f9abe1a648fb92211acf0a449494d5fa3fa4a4232cc61f0d0e1a0c3d68659289220aa6aed18d208e0a4c8c04d598862355409b4d578662491a6aacd552f0e485a6aacd5505264a5c8f44d55a09e0a448334d539aa64a9434692a29aa71a4c34c92a6913710c444d4d07a0b2341c8384d47a3d20a4c90b42e5a3f20b949244d4588625da269ec14d194d34ee69d91df070a44e269dc383071e455a677ccef254534e686c90ad066642da69ac23f1a0b019c4f54cf999f24a8c68290d69a53445c84182ef21e90a0e1418285002a3e6a68ec7052d7e19723d1d6a50f4533ee67d92209a2b33a49104d0da0b241c419a90369a0f0ccc82a426989f209a24f5c9eb2319341624c92a099f742b417791c08de70c843794cf9a53e126c24b90d299e310c4b3e423f847e488c903833521f508fe678823f06664462678d249066e4402677d24505ca47d2674d1c105ca481a673c65b0c3e1a12672c2392339335e33e887e99a7496c1dc920a93bb27748614cd1823a441a0ecca8100ee2f6a0e9c1d903a61522667c247049607ea666c65b25d656fc16c4ccb829e560a664c69b25252d5e0fd865b0ff11d5635b9306818b03143aa8b56998f41243644cb9997207ea662c1fb1987196c8304cbf970e2d741a1899699771d849f84cb98cb6104c3fc43cd8b5a0ae446a83cd20e50b4e16d82d2995f1a6c656c69f254532a63048826994f59f409746ff802a0b52193c32722020c9487d4327864e1bfa1c4d0f5221a0e248724c11982241b408f9036984b30948764ca583620f3a64dc49d16113256472821b0e491f3611287cc9923000477d4c8997922f1c5e580830ac5321e816906f093a41aa642cc85205a045c81b4707863e1c1a642c11b0242420a63fc12120e131e605080a50aca471262ec29520cd31461509216986340347fd85071e81309608d90468e4b1c9419483272231307614a91e89827119423487b525413046093811b2229301e6039267181f1a349344c078d361a549534c038cb6300a602c055023a03e2601c2f72985236630f88d897ab016c5ea4bcd89062f325f7c21b12d52fae314865b0c5a4304145841d0d05017e02f82af17d52fb623d932c977f120c5df4beb807a052c7874be38c1e0c24ab54bdd888e1d9412b4bd5827e02825e6c61f056a505a5dfc15709e52eee4d8834718512ec67048d8904ee337a5c7c4bf25d52e2666f83451b112dee51f834d19bd2de616d836296ef2e1c1a389968f53156c3d447cd83521f322e6c5cd152201e454145cd80ea1732296cb770a5a03b40798a3a96ef26c463480f118512dce5b9899b01e6263a5b9c0ed01de2e32525c9fb01e6292a5b3cb47168a11045a54b65972a19ec5f44b5b97c211045ed4b57a66e0b62596c99701de2f2a490ce55124236aa595d4c919b118763328c6680a7199c02945d38e164d42175c6670cca351a16ec61d05d60b742e94b259dae319a58ec55f0352502258bc9b1019a319a447d1b1111e460255ad0cf23d20bbc949487785b621dc2a985a125d241240a7815915692bfe28a933895e70b6c2054aef8c4a5d9255ac2db15692bae1c190c895c709dc8554ad789ce437ca4692aa958b5dd47384ac19b9611046e44ab98196034451c4ab5aaaa53e4b40932695630fb41714aad8cd652ba553c6730cd2212a552d3712889256e27c895a8d6b06b436a94992cd61ad2551c1e910d12a5e521807519c50246005825f01212a360bc827e950b) (ReplayFast.packedGroup 6 0x1a425b8e7f0da226e413484fd0b460fe203fc02f005a01fc38388b509de0b92278c413082e2032277cc070552366a172c02f00fe1c1c0168445180d01fe016807f05520b94017802d03f61d9c5f544458c524da21c7c72510510196032821b2c050b960178c0685073e0c6658444841b30441c7905e805f00b4156802e827b351482340d58d5a5242017c02d005e06dc016802f027a4004801820d05ca0d5414180d507971894393806b1b650b96016802f0e4e3b9400a85371d01083609e9001200600b4017931b06c218943b887271dca01ac03484172632354c30284ef09e60f2c29a93b0827b00b4017813d036f18a46cd9368827b04f4016802f0e4e3b9400a8537036e0d5474041b7805a00bc7728727002a14dc034877126361a346c78d53200e13bc27986d5079504f6016802f05060d6c3938015081e0b4206ac5d50bae1bfc143402f81aa4004801802d005e1bcc1528625041a08742b081b71da21c9c36a806910dd0356016802f0de60a9417286292ace3b44143806b00d213c416d85812af208742978465006e3c9c77d8ffb027a02ac08a802b093a03522c0c02d005e1bcc15282e50c520a1c034806b1da23f6c76d8ed90a5f182498c44f1805a00bc37982a505ca18a4143800b04de0d6c6bf87ac888f229488842e5805e1bcc01681b7849218943048fa5054a1c9c772800b00d601a4b708581263100be0178703005a0ab403fc02d0ece1c9a017c02d005e01fc15687710e4e19640a8876680ff00bc01682ad00fe04bc1aa87271dca01a420b8eb50d1a363c6a986d5200e11dc279407f92561a34172402f805a0ab41b08151029a3572016c02d181e00b4474802f116a0ad4016844700fe10d438e869911d201fc0168447086a089c116802f0e0e333c0af8c070c62196cabc92eb26d212dc25d852f0da2105c2098689002a007401081b71eca09a427e84f08d3300b401788b511d20ad4016807f088e10d434c871d8286200234cc02d005e23a4223870702be301c30f92fd09ca4baa223c02d005e22d4383807f199e23a42238435180e200430f865b056a18dc5c7887f0d060bbc3678755082e104c20c86892a6e08dc006801d12260de40cd86990d364a4c88b928106560ee44f94699a4b6494c38683b9140d111e016802f116a1c1c4748c071002187c15a8b8f14be0bbe64289dc805f23a401782b500fe00b46038cb9198906f60a3950e805f00bc03f802d0e3a06f2017c07f005a23a414682ef008e10d49b281bd22aa038407284f3016a0b6c232832711ca08dc0dc802f0d36491c83791170236111c9a9402fa0be015c9189263220e00bc22396e4837b00b4400407f837a39fc0168707199e23a460388010cb6187c31b807f10fe13f42f687551d023c2c67393a7096e13c62d180c38b220fe40618688837b00b44748e7f037a200431d814b09e506f601681bd100204e4177802d01ce0f7e1938d88837b39fc01688e9180e200431d84f10b5612ec25f82b9008e28fc07b823d047615940d481e100fe4fdc2a483ab03790e3e668926485df23a401682b881ef30948ce407f8da23a02016c8e9056603dc0168353025e33ec0a6918c805b03dc03f802d071e0bbc0408c86871f23a407b807f005a0acc9108ce9025e0bbc6d18c8685df03dc177922080ff23a407b92170566470415b905524420a341a8812f19f6345405c945d228606fc1c783df20ae5a22016c8e9056e03dc82a90fb00aa4884159802d0d3204bc17b807e8d3323a407b802d24420acc67d8c0305df1a34911402d856e415487d8055056647040169221051a33a4440876d0e42321c67c918c81ef23a434c82b720de0acc3a186f321ae0bbc097835106a61f5c02b828d222e04543a5861f25d612ac8d88115015608f411d81b9041203dc6c8474ba22e4a9c19b8a0085df23a41598743056e1a641468cc906ae0bbc1fac14123610bbe16d90d70de641bc8fb92931a7a187c9b4953719e20f8420f8d2900ae057411c81b91b220fd438d82ef268a1d2c1dc83832d524d5269ecd5319e305648d84765886246c23a1c8e90d321d0c097835105ee491c3b28cefa22e1f5e03391b08ecb0cc46c447438d323324381c14d23611a6647482b7056633bc097835106a61a6434687650de637bc02b807f1ab237b4040c61f171d01fe379868d11d20a3469e807f047a08ec0dc8209010247e487a90a70c3e4bac05581151b2212ac07bc0f70e5a1c6a040c5af035206e4125868d11d20a3401687431b521db4390808108ca13c43eb861f0cb64da425d87031cfe15949fb80050a911f5e3eb8115223101fe6a291810e861db4390802d19e201fa69ec699051a34f48fa8da91aba06e411e4def9db23b6c83690710c3e4da497584bb208e08f411d81a90e0615242b28e7e8ecb1a344748cef025e0d4c1a882b705660bdc3b28d591b4637b603391b29b470d4c1a884bf09e218ec73f4d5980ce35723b2c69911d20a346ac80571b4645543b28ded23e643d48e5802f088e1c6c67c4ded80ae00b43a1876d0e4233e26d4c02d1e421d0a3b2c28d232643b43b291809b47491488a91f50ecb111c3b287429adf08fc6c44d59a09e40dc82c906d088e45543b2825720d5351684c811521d934f669e90d5022a445269ec123023a420a67cc23d03720204678c46509e533be47482b305b6)) (q (ReplayFast.packedGroup 6 0x20940f48e3c8d172324a19874c8d1310bc824465183ce068432846818d6637da338d4cb18dd05ee2cb817a8c57139c955449f90a63a14315423f9646166caf28b2f093e50ec11f409fab3a1a2c652405d80ba027a030c0a3079d017602e806125dd198e0668e328cb3153c0bc8c9703f9194e0b98179167239f20e2c54f02f2071223ec47d2c7d19462a789db02f2325a315c4d926ed16ee0bc85bb225918a668f909e884f137c21345cfac8e39da2ddcabb213d163e14f969a89e3153c0bc8c97283513be73d8e631b1639d41538e6c898b1994af144819a12271a223cb132d7231c21efd5bf13cd0f2e0bc952319410db6637807116210be65bf867301ca5cf2177ce411ca2392c6be82a78cf62112143ce131c52173c711423f8d6634dc25c8b1a840f0d7c8cf41cd8ffa12e2038c22500e105ee2cd81848267047c09290268143048c84040718abe51e2032c5450c5500b605080710ee200b405089c300e100b60508071005a04cc15380651cfd04ce01681331cfd03a62098eb4805b0284157802c80cb259421a8065040d00b6016860300e203a4b0986d51fa23a04099c071014200b421a806501d2584c103840f25ed03a615480a080e30284038879701420abc038c0a1005a01c4970807102f604cc0508dab1d6a39fc278838e80e307340bd876b026601c4050802d06ba0c3c17c830901d233d46d68a611a1a0a1c14f8446839b05ec3b5813300e2028401681cd01d303a4a4141cd9b5a0db4530417b826600b49af8133014218a4768802d0c9e01c40bd936306c104ce05082ad005a0bbc0e6823f071e36ac016823f0ed602841248133005a0bbc0e6823f071e36b20bdc0a1005a01c41e5817b0da218a432782490826180c21a8419082e507c00d85f309fa237c2b2823687970284314802d0c9e1a0a099d4830ca204ca177c2ef00e228fc01680a105de01c45308413082e1894154828b040e0054b06436d85de07341c7433383d222620bdc02d0f9e3a02074c2490c4a180cb59864080e308fc0bd80a1005a03a403883331cfe520c3b582492d66180cbb7433384fa16b41aa841709020a142bd858f0baa231a038c0711d010a1e8fc90f5066a472a038c0e906aa08fc0bd80a1005a180c03883331b5a33d4337891f0bbe4d9c1438d0d001601ac034829f04de3e1c7c49318866705ec77280a082f703a415680a081d308fc3b580e90142092401683331cfe18940bd4333814203a411f8625082e104c3b580a1049200b40bd828b1b560054b06838e82f7180c3f640e9814200b44aa83331d0236b41c784350caa552c0748227045a189475a80a1049200b43018c9f0be61d54740812b1d6a2ccc1e58761032e0db40bd817917410f2e06083af1742532c62143338492193c31487ad0b8a17ca0b0c1611eb2057a172d5b70ec10a3e331883502f629aa061c5ad0e02030a11fd09b00590286016909b0141051621d843d11c504ce3748f6482230054a5d40a1805a180caf8802d0266044405086d10c1e3f4209dc63b013d0286099802d028a2f8c0208333056a10d41e5805b027602842418658828b0444172802d0266183c13e85ad290615ec2c788c70666106420b8413028a0a3c11f846a85cb0ccc1ef843505ca0f2c0a1865887970c9c6d642e5898a0a341ef8133005a13bc16d831514c20f2c34a82e489df19cc01644c587be08fc67a43df866604cc1598de08797482c918926920be3bc48614333822200b4099860f1d021b447e840e3862a02d4071428f84ba00c20a2c3090c1e16b413e94830af6163c463411182220a3c1e58dab064e051419943cb822236ac52f834706650d8e6488fd4851f04441b183cb1cfe10d46d5832702860a3a1b1c363079636ac69c8d070242297a1e5c111066636aa1b1c133005a0c5407242e598fe4362148d08f21a6141c86d423f983a31420a2c13b0d01044601681330c1e091c1848363047e051438f82e506ae09bc005800d0522106408883bf0ca619c2172c2e5047d0d8e09982b306c50efe26283bf08be514a1b1c02d02660c245f183631b8233ca11fc23f1b550a3e34485ba82670a3c09983cb040e13bcabd8434826713bc1e58207051e0f7c09982b889df13bc34687cf00591a361e584ef1cfe081c6d58327016a10643e844ef8796081c1478e8109de36b232cc6590d131a4c34f92688cb349942ddc695254913be19383330d0232544b582b887970a3c01684ef07960d4432c85bb1a0a36aa32cc28f07960d44277827d0b5a00b411f8dab290615ec2c78d1a8b77520c30186510cdd13be2778d051b5913be11f8dac852334146d7428f8b760a3c148820709de32c22ddc291051e32c41998cb1068e274a148c28f1a6a32c2147c5bb05221a5414745bb9aaa0a445df86931abd0a3e147920a89df0c9c09a89ea8667482c918833324d10f2e6b782e59a0a3622148d22323f20a4494a4283890650a2032c13500c901fe304802f87963b92016c02d005e01fc17284ef180e200415486091056139414194310e0d160635295ba8a6f0bf47c6452f9d8a3b441c744ef85ca00bc01681fb180e32e422243f980d22352172c07f005e00b4603880105ca0aa46cc8cdf09ca3a04a1887071da2053c2dd8d8908420d1467242e5805a00bc6038801116a07ec5f5805f017211146cd95710cb650c4344801b00d6) (q (ReplayFast.packedGroup 6 0x2c8c70d841126fa239409f8e4902e6294437387b91a9610142488de50f521acc9dd8e8d09ea408a0ecc12d045605ec97684150b264124095974d099a06e425181d91182040c17c81790ae2065c346844129c21fec3ff87e50eae15ac09784010dfe3f1472686fb1bd51bfe33282868d1b1a1c7098e8f1b2a3774332867b0df645d46918e428ae304b40bd822b209204ac25181d91182040c17c81792e9a13341ff84050cca18a4220891b0ae21bfc09746299c8636543c6812e85f32f6c5f48b65108907660bd812d094606e41158415209204acba684cd03b20be431481970d1a289c5248a190d661bec3b68a848c530ffc20280e50ce619949de8a05146a1e344f742f9825a05ec1159049025607640bc84a30a9e06e420a974d099a138c17c81970d1a289c52b8a1909121acc37d866529d228d4068840113dd0be60ec812d094608ac20280e50ce61994314812e83b304b425181b904561054824812b176e268c0d1866505f21ea45ed81d90ee62e94b4283d318411dce096822b209204ac5ad89a3080a4b9c0728b7f0ee319cc06790dc85f305ec09684a3134619941158415176e4124095854f2e9a13345f4848905f22e94b4286b30df653a45e280cf08022dfa17cc12d0946268c332822b080a0be2251c12d0456412409581b9082a2f8470d81790946040c74d8d9f0d0e19ec3b881971bca0f4c8b24771880a352c3398667068210b493944a3825a08ac20a8e1b17c241240958d191bca10140728d4b1a3e19cc251413fae9a148c09f87cc84b729e453a825b108912863fd857109411d2e4f18a2b0f1a27e2346c0cd02f21a340fe87d10e951a360728773025d16ce0728673025e199c8494575a25a1a6c892453f83d21f4a251c17903fa427c3a886f90ee1123636f94fe88f731a44918c64888f19a42d94443868e361a0e3c489066504b65e9817b0b3e39bc22384071baa071c638812d1cca110c23d8a4313be5c2cba48e770b42133433284891cfa05f448d447b83ce033426e82031a7e1d4c3ab8e7d0fca210c33285750945110e0e38c711baa5b0c589412d98e239bc0968c711626093c2d083db1cf9071e6ea81c70f9a4f0c07585a11cfa05f42218e6529c21fd43fd87eb0fca245473b89df14860334332869c888737549e185a11cfa05f411287cd13a25c34271878114865ce42219517019a34ac84a41c7962605dc2468e7d25d241241148a4308f603343a8875327521f9429f8e650aa2071c20d8e0c8a7f133427193591ced123658981771a6e1ffc3ab868d08f74f6c521444797a639bc2cf817b0aba11ec73e853f18e2111c0968e650a9a11042468a4313be5d2473b84cd0cb31994b27448d98e2079c24693ff1c1a1d340d2974a825b19940968a430ca713a4ba4412d83ce033426f879f27fe39dc3a9863b25961cdc67180eb069a04b2223cc7103ce157458984470ca61fdc43486b11cca1b8c36a863b1c1a0f54671453f82f611ec73e8945128e157432c89d10f9a089403882c50d0203ec049853e88f71afc23d81908cb32f4c5898e6f0cb21a36081970d1cee3f14732465997a605ec58986531cde157452180cd0d1a09fc7068e650346196431d8a968fc72b1436c47d18d621d443b8d38712c511ee974847b2b09198e4b187ff0eae05e441281fd03d22ae40da84030cc628a2387d70b0aee08bca82855d0b52034c0d6943f278d1c0654081d900ea18ec5b4448d81a606b424683a92e891a064e8848300e1129e0f5870e891b1b5437186b1147905ee7538e8317ea05ec433812b139a2304253848d166a5d2426686811d2a12e49c3883d0eda04bc20087008edb0344556448d894e3a9c5fa8e8302f6219c095823311821014339876d088204bc068866b166a5d2426689a7094643743f1814b270e12340ed476d91823a52253cea71d062fd40bd886702562734253868112c61fdc9c38c8f107a1044380ca7b2741129e7538bf51d0605ec43389cd0256230420284a7025d15ae068866b28b215aa253c0d102f23a54220870129c215c43fd87e50cd6129a0bdc17b14c51dae28081791b491c96068871d899e22cc3ef92d08e03110437fc179118a4b542b54509891214220bdce830d1205ea2bad4932c5a1bf2249cc1517d105ee741817b17ea04ac27b86ff04623a9c38e86c50e02100453d87250aea0c5ca46874311621a048df91bb27fe3dcc24994b68e8708c42af87cd0352556c0f145758e4a3a0c5fa871d1d4e033437f823102561b142ba86f921411c965fa871d1d4e3a0c37f823102261ea42488c8f2eea3ab2380cbf51d4e1c04741471d97ea3a0c2028ea70e031bfc11887008dff3a0c5fa812b0dfe065c362871d0e4a1d0c59a874b82f244bca8686f9062e44b23a1c7010e391c962178e828e3b1b140cb812b1642378c9d981790a9e5dec897822b18f51bfe7418bf5080a3a9c37f870182264e4a37fce8317ea0ffc753812b0dfe2cd472c88ef1d291bfe7418bf502560ffc7538a7b02f608ac45893ff09ee1d344598a47166a323c756944501d64b2a2bac6c52142427c3599657295a376a248c7cd0352110caae4129819a167427b88c50aea22cc21f84911cea4b2c0949646826301dc09846ad8daa06b41e746a5935634644d645738ae61bf234cd3b113b21ac43fb812a877b0d1c33d83bc8d1b1b5420d86e30d62) (ReplayFast.packedGroup 6 0x129a096c23f209204fc07782870da24bb4a1a857b0e0a19e4096950509ce03645a58b45108a2d2206cd43509ce54142ae80ef0da24bb42bd87050f9e4dec2bb8419083e108420488df25d61a142eb864106a6097406c412d850e1574077823f286a1b44976857b0e0a1f3c33c937b0b2604fc0968887110a262417a84ed0cfa32ea17ac665286a13343d484830c762d2459b8489069a4c0440f88210fd61f84a6e84a5022a412a096c0ef286a1f3c824813f08320bd44f4812c85eb50d407784190f9e412409f8681025b1994096423f847e08a41198b42847f08fc14387c905ea10bc5a142f581de4db4368855d027e106417c8409132e1f3c26f8665025a16d480b857b26f6086c46f911f170e2ddc915927106620bd4926412d94e6265c2b18073025a2f1c03b844120ea2ddc05282b724dd04b64cb863b09062d7465f836102590be621080ee850f2d3c077841917a108fe07783ff02f7107c5a1413f979203bc09f8bdf0aba05ec5a392ed0b260ffc20293f1177a2dd43588b8b040b07ac285417b88322f2209fc42f179104b603a906281df05ec096813f01de0be4a1a9049099a04ac4e68205047e0a1c22381e70922139c2518deb02fa1acc33284bda9c2246c9c3856f29bd128e22084f70912128ca7f86b109721fd43fd88b30fca1bda251c86d12451246077817b025a04fc17c8205047e0a1c824812b088e148ca1a84cd0aba124450c898702fa1acc35a94e10eda289c3fa812f0f76100448c8a348923079c06693ff0ea619943f2869c888f05ec096813f01de0be4102823f050e412409589cd286a1334623817d0d6653843b69387184620f42008ac718c50a1e824812b0a9a31f4bbd8de4847f0814096817b05f2412409584f701de2734a1a84cd027e0ffc202823f09ce0a1c220844703ce148c097876d01a21ac437a94ff0e3a2ca2223cc631846320c37381e90e490a1e0bd82f9286a08fc273812d080a0ffc824812b040a153427b80ef139a133409f8c7d1c92352c74d86e70cce532c59197351c36069414386b107521bf40ed884100de1f749fd4287a7ee1b34a3d806f28b508fe096840502f6081417c9049025650d426680ef027e08fc1438523088e27bc27a8986888f03bc17c812d209204ac102823f0882119406684bc850f26fc6118a8d0eda344454e423f825a10141ff820501de0be482489cd02f604ac09f8c7d14a2128c7248d4b16461e2cb9a874d2972386a102c12d02f60be4824812b286a1334077813f0aba124410288c109ce31d47468ddd1d1e079c332817d0d6612243fb823f088e1ad46a1828708024e647214205892203bc17c9049139a04b40bd812b286a133409f855d0a0a08140f38525149228643d4817d0d66295c3fb8489130e111c35a89ef144e10049cc8a348a4b079c26680cd2eea080c3a987570fca210c2b987a90a4a37722b9cdeb0a4b19943598832840b13344df8c75188e03343d4817d0d66320c3328489094a1fa43f28757107e15cc102450598fa29447468de503ce1ea4bbd89ff1d361494a214491825a05ec17c9049025613dc07789cd286a133409f83ff080a04bc24888c109ce3a3463a8e431d1e034433581e709271b9c689449185f204b4202812f07fe05ec824812b09ee03bc4e69435099a04fc68f8491092626fc5248a3503ce19ac3d486e71a26295a249c2f9025a10140978491154e03ba248c17b05f250d426680ef027e31f45288e8d0f521a2c74d40ef82f604b45f0859b05f250d482484cd025612445d286b301de2f6c5ad84b90ff61f9424989a309ce50ac5f44493825a05ec17c9049025612445d286b317c203bc5ed84b9270e20f43fd87e516b650d4266859b2ec62dfc2008ac7178903be09682f9209204ac2488ba50d6613dc5f0859b027e2d443d48be90cca12240778401178a1b9cacd850481df04b409f8b511182268c17c87a917d203bc5f084890b36249c5bf4491825a05ec17c9049025650d409f8b5117c20ffc2028bc509222f6c9738b5b0926139c2848be889272f845bf866b134603943b8449182f604b409f8b5107fe2f140f586e705f250d45f0859b0aba230424887a91346124c540457195021c04a2b44478b3a0344223453fa73225e2291c1e7105913d6688876c897b4124096840525ce2792251c13f025a05ec2ae807702f219442518c5b08020ffc28b8c4103fa4b5469b44a38ca207a4278882503461ac49d88c4c89235d1c1d486e3090651ea246c4cd25d204aa17cc42f025907660f38aa4827f05ec096822b209204ac0ec82f9091a2304081813f16362ca41538adc891b124417c81d9025a08ac0bd8415209204acba684cd0b52128c27a853f0ae2148c20887cd26fa1d0c4728379007e10b425e81d7091a29247098ddd1c8603341a38367217d15c64c38b1b15d20334359856b8cca52ba29fc12d045605ec251849105f20764824812b2e9a13341ff840525ce039433986650a7e4df41d494ff0c5114fe4c395e5019a437227ac4a3025a05ec276974c8947124417c81d9025a05ec1159049025613dc97685932e9a133427186811652261c33285a50912033425287df09462c1420083ff10da065c2d944a38dce14fa248c2f903b205ec096822b209204acba684cd1502148c9be806f02e61a049c78bda85f30764096822b02f61054824812b17c2)))) (q (q (ReplayFast.packedGroup 6 0x1fb433e83610e4e399c086852d09b21dbc87b829321e5024e06c805301de024c3e7959505821ac41d482c518ce26c458b861d09be04a49b68c65295e31aa094c8b7117218ec3178c010ec21fb41a6867d06c20434296910a8127157c0dc805301de39b44a08a4118de250c1b680cd044a10844e887cd01263afca7d8d8b06c2382caad8ae319c10366029859f01de04a406c813104f24db4586805301de4db40c2866503ce4bec3ad874f1072599c0da84031c6e1b9c3ed427980a639b458885ff25d2139c73a81cb1b1504c602980d903ce04a42cf80ef0a0204c43e781c7161227b413c92e7160e136c220854d2556139cb278b0a84f321cc43a86d10aba4ebc31a862f2d6615dc3f68279161650944f086b927b109e6368852b159d071e4ab87f68263532c58840d9825203bc09881c726da036463541c798de23f42ff4131825204c402980ef0a02071c3e7827925ce03645478b2518ca18740bc84db0c5611ea13cc0ef00a604a428081c709ee04c42cf970d0c6a18ec31788b9116e2a3c3f68c0102f20a1462c81e90dce506c13c88250e9a0d9435888b3272a2784634428580a603bc20e8403189606d40d183d50e89071e637970d020613ba098cc671cda036611480d88253014c094820903ce08d48248131030a2c3436c81a111fd04c609894cb12fa08445674131a9962c22094c3e70252071c02980ef050a4db45868c6b0db2397c20f80cd1c6e534c3a98737088604c2142ca4118de2c4473180cd083e38eca7d94d30e6604c20e3c3e70252199402980ef038e4db43e7863b0c5e31ac36c8cdd06c20be46c3834d1c0e0a141a941c7948231bc2ff84df25d2138c20f8e75038e38ea144c34506a504a61f3805301de04a414489b112fa28dc20f8179154628a2144c12907ce199402980ef019a0a241998a8f160e107c34e8afb0fd21d5ca69428996222a34731412980a603bc0948a41136225f420f82f90c7628a450d89cb03460f541e54129825231bc1998a8e8253014c1f384df0ab6199407785a906be06d420181290da21f3c17c863b0c5e0efc2bb828906c20ccc5548aed159e0d341a943bf81de18bc31d863500a658bc042833310e62c2c55487ed069a19e49ee8ace866703bc1df8052825303345888e3b066607a437394d30ada1d343a887530eae4e1c39b812887cf014c0778b091cda4db40c283bf92ae198a1afc0ef05b62132198c1e71bc634fc7454073988201cc549420f83ce27fc9b7820e850f079cbba93ff1c0a3614ae7874c84b703bc20f8406847f381439a8e00840f2c0c5938b190dce19ac2678d12839b1f8c635413f882e3862096c6b31bd214246ed40739a323132029c073025a219c119805301de00c409f9483286a139c16095950d924dec3db413f882e106420981cc825b01cc02980ef00621034203812d17a21574a4187cf07de0fb433c813f034a2e6c5e482072e16277c32985a104b5081e539817b07a627042b1417b8b5213e497490490b4213a4273815925be25342e0851a827f014c203817b01dd01ce02980ef027e106420b841300e626644d08995132226244c9859b03d60d9c37383e72b2a1eec3588837274101ce077813f0826014c018841708320734a4187cf085e10b482494350582565409593cb0d925b5c9bd80730bce1a143d4823f050e081c198866506be2e1452d8367250d0d7e076834722150cc65a08b3b16ce0d9c1a39254840f2cf45c0820717390a1e5cf8bbd168e2e2c1b380ed068e440a11fcbad167e2e0c5d582078cca03b4220911a839b2e8c5a78bc327322ed209fc99701de014c203841f006204b45e48b4317a22ddc26f8b87290619e43ac9472825b03bc0298407083a2ea2029c1cd209204fc07782072a0a04b42ae92ed286a1f3c2bd9483050e0ffc2028ab702564fc4a9b8053074e0ea411f4287827e073482482072a0a03bc096943509ce4bb42bd94830cf2096e5e38563108a2f2a11fc4e704b6578c0a581570c4d04b60e682072a0a4124096813f17a20ffc202812b0ce608fc27385bd0a663f5c168842d17862df480d8b92840f073409f80ef040e0a1c20280e50ce6014c198855d25da4fc42bd842d0d62520ca9b82f5025d0cc61438405039a014c33980e5025e5d9c84f4287840e0734824812d027e03bc44b8563112a265c5dc84f70b2a137c0f586e717a24bb42bd937b290619e43c885a7165a2f2c24496210965081e20180530ce60ffc0e68b77040d08fe1438bc2839b0734119822f06620d7c077936d025a04fc16095950d72225c44a823f09ce278435083be86bf03bc19887cf26da0734119813f083a100c02981b51752158c5c3834106be4b9c5e384db088249bc0ac92aa86bf06d45c383410b524ebc31a863b0aee00bc1ad8b5d06a709dc9074331839a08cc5e841cd885e073217ac2e3074e438432b8a2d057a23c20e6c331025a082409f80ef046a157c5e886d126da4fdc16086b1073a0ea417a81cd290620ac2118d0110e250520e6c59b0dca199437e8841178e07342b142f5825a082411a80ef17a21b449fb83a70f9e0bd2198c42f0ab604b4104813f01de16a411a8bd10da24db431d87cf16ee0d84198962f2596116427185772b5e074c44f4331841204345b98b6a85eb100c072835f156204ba143cbd90a122f9a11fcbcb14e62ee42b18bf70dce) (ReplayFast.packedGroup 6 0x139c358812b085a105c209840b0f9e10640cb8073027e0f34188895f025a13144b7413f82225d4c43c961c825b071c0e9817d1a5e14fc4bd407380e6071c44540f581b2157407787cf011a104c20293f1074e03d4b828ab70af60394a41842d2a6e189a07ac0d901de1f3c07a80d9011a157407793f1074e0b0420284130da208cc4609757286a15dc2bd842d082e520c41595370e560f3207ac0d9011a157407793f107521ae435882c100a64db409584050f9e104c36884190b52039407a8665025a058c0e6813f25da50d40bd857b09da10b4a41953713c20bd445541cd81de03642ae808d0f9e014c202936d02564fc41d480f50cca1ac44e6841303ce071c09f884b12f625cc285897482f70364077808d25da15eca41842d080a03942ae93f1074e05ec317812f25d60b8a09fc42f011904b6046841701dd03d62ae93f10d62104c20c812d082e03d2096c0e5136a2a4c60c86670a2e05e484940f5838e2bc457e9561157d036606c81f12e921334077808d13be014c07a813f082e219c09589cd118210640e68401025a311463987f3190104b6332812d040605f425e8e4127323842101cddb010637a2096c12d29f907c6077808d01b203d44338053082e04ac20c81cd080207c46228c5515361bec63041f1a9962b9c57b93991605073607a820e827f219c09589cd118210646f18c7b1d164ecc0be854d0fee143459087f513be1fac74c86cb1b3903d6046805301b2219c09588c1046603bc20c83ff080a03d409f89df2e92133409788b1025613dc4e6866b01a20bbc3738d130f1a368209fc12f0cd204bc33988b1139a03442dd84f71632081c22084db15ad03d604683ff00a60364433812b118203bc20c8c7b1c8e3a2ca658b21027e277c0d28e9910d6367206cc0ef011a106402980d92b1e157c11889cd0b7a105c0f880f5047e10040e689bd142e28cc9cc8a24839b199406684191162133409584f704064c8c0e694af09c631ca101c0cd083222c42669775040638843a984e30e6e1f94afb869d1b2508fe0f8820f841e102a07ac1f1011a0364118855f0b7a1334077841700a6563c09584191bc631ec70c83312732138c723840101e9083e0778413011907c604680d90462157c2de84cd00a6563c09583ff080a07c427189a7041e04bc33980d10cd2039486e844110961d2a107c0ef011a10141ff841900a63524bb38d9d149e31ecba08e4683e3014c046840501ca19cc06c82310abe16f426680ef083204bcbb3965501e90736640849318c103d607a8c7a81b3023434480d881eb293c74c868b1a910366077808d0832014c09580d9082e03d40e694cb04a5074e4bb82111591073654d8c451a32315207ac0731bc60f6c59040d9811a014c095840501b20734a6580f4839b0394339812f130a014c066808d0cce1e1cafd417b811a10bc3d440f581b2014c046840501ca19cc07a8475025d03d6077808d0832036420280e50ce610cc24a95fb137903660468053025603bc20c8c7b29962c82049ca8f18d631a47e28c64811b014c077808d0062167c2068407083a036420f809329060fbc1f6867901ea5c2c4ef86532e921684266817b03ce07340e98e071b0e143c73841d383ce19940e986b302fa08fc0d284bd1b02588c72e41d39b9a21146e441cd9c06399c72d950b1b0505ee6338c6b18d2211463240f58062520c2ae87cf0b3e05ec07a81cd03ce1dac0e3820115da50643a6409381265c2c4ef86530b4217fc6e98e6d1cc61fcc73a4093883e107495d80930bfe4ba42748c6f03ce374c7058b110f4e398a06cc0ef00a60234203841d006216a406c9483083e0fbc0e981f109f24ba42d0859125be12dc276862f0d0907c601894830f9e167c0f8820f04b6361c10886d884b7096c5058a370d6605f433284db0979096e0f382111ac634fc6c0420f8c763b441b0820f143627dc4e586650511083e1b084df04220a1c655866509c651c20f8cdcb1472360c0c280ed041d074e01894830f9e16a463388b9116e26c458b861d09be074c31d959518ca1ac431894af18d6168441d41d398522eec6258c011da20d841a941cd961a04a6bbf8dce81eb2a3c6258c3d1a3231aa06cc053011a096c21440938a021dac240408d80a603bc06c808d045e5c2c4ef86532e9241242bd84cd0126520caca82c110560ea4a4240938b3e39b452e8e751cc617fc2448457088215349c5408d81b2157c02980ef0b52024c10481e707e21b449b6959505821ae41d383a9011a03d497381290db2073449d893927fe27843a6827d29061fb4523858b2b8a4fca094d5950d620b040f3859f0252074c42a8857146e278433284b929064e1c37294de83a7033426f813194a64ffa094c2c10abe1f3c36885a909da2914a1a85b5130215dc2bd948326f620aca48846303a62544a0f866524564a648ff917320f2015c14390a281eb0b04aca82090c7618bc07a9497259619f4260963b0ec103d636881e7010a03d442a8a3b2d6614ac4fb40f5810a079cbba84df27fe24d466d87530cca1fb41a688232d610236aca86b905821b440f3855f0b3e24cc4988a39030a13dc0468e5b084e04a44f094832d7e1fb42c580f51c66117c3188e0309963364595848701d601e4b2141299cb628e42768e670b6a15ec0f8408d947224cc104863b0c5e023466c8b2b0ec2)) (q (ReplayFast.packedGroup 6 0x255205bc0b711e90f2e327831e87870c6419182cd0cd90f06039802c877f09ec4f043b7a2fa0e148bf43b5868e466217fc01705fd0ec61a18888875f5b5462e81da875b0934123825a87531f1419143a78c8615a4a988478839b002c00b81cc874b16bc76287e72bfd0e76369845a870314d436b907c86db1394481435f9b764f446ff4353901a14ba077c34701dd0d0613b834524150cce2ca8a2e851f1404147407f855201fa198c0732a8d0be6039959885eb01cc36e40e38272038a178c07315e50bbe0298876855701cc45642a380e65812144c0730e290a1e0958c6a850b0aac6bc427b8d9e1d5213cc0730761099603983b484b701cc1d7423f80e60eb2113c0730815083e039840c840f01cc203420580e6216a0fcc073133907c62b384a883af5b642e041cd83f2064a0e4c0730f8d060e1db8182838f0e0413d410980e604220dac0731a41063e1a68472831313fc40a417b807e075a096c6d327e503ee03994be81eb1684132405780ae428a077c34d154101ce039805301de395c1ff8e8081df01cc0298e8100e6014c75a807300a62fcc2028d5b01ea259c4b480ef01f60f8421540fba6fa03ec47281730f72298207ac07300a63a0402980731d6a014c0398bf3080a356c0968c8d0b3e199c217807300a62fcc2028b33105e532c0b980f5025504b603980531d6a01cc02984051ab6199c096822708662984752867301ca4afa096c05300e62fcc2cf84051ab61b9c333812d0dfa1ac49ec83e100a6356c6d688cf0cc20d042169190825b01cc0298bf3080a356c41b87bb2b6636b207ac5570d7e147c339954d2bc503be0d680d30752029e217939e811b1ac435f9215025501ee0298e8080e7014c039807b07fe101409690130832284c20b890f075204ac0468c5f1bf62f046bd8d2d03ce1664217842d03b6411407780a7146103be69683410cce1ca42368cd51a160d4a046c07300f61014096890f025602340298419082e404c358812f01de2d345c88597040903be2cc81e902f607a402980f501de142c500417b80a6142c61940a7a57a4dbcb2f408d80e601ec202812d20260e9c1d48a130da2159439493e70e1220ac6858d1d040e04ba03dc053014e01cc73f807b0db605ec0468053035a4c5c9cf823b010e1c9c0d686db079e0e749fb417b80a62f3caa78e7918da107471c81eb031205cc31d817b1cc106262b28792814f014c03d8c6d1c122f3c0538053080606d40f392b90eb61d3cb338e6a814f108c03dc42100e604fc4ae85650352014c49e8d8901f601ec1b08bb11b1228fc1a386d10b5a3b947ce918929da086c87b80f11ce65094384407b80e606a4029895d127a03ec51f818f00f601cc368863700a624f4318863b1cc215349fb87ed0d720ea433c8cd7262e39cc03784e0811b0ea49fb407b80a639e2039c07b082e029c03d807326da04ac1ff81c7011a014c66a8b011bf62f0411f8c5e814f01ec20b807b038e0234202807326da04ac053805303122bd456c8a990dce1e920c4c6e700e64db4095859700a61014053866703121ac490a86fd176607c441b4189880a01cc9b6812b014e0ffc9f88561031254dc53b8d99040d0626039840529061e8c10786eb2681029e02981cd1585023620c807b80a601ec73f8b0f011a31b45e780532996276473c408d884201ee0e3813f00f6014c6368e09161e337c1ea8bcf2d724db473c407b80a601ec20f8e3880f7014c7048b0f038e337c1ea81a3027e1b445e7859f03d201ec2b08189147e08f45bd807509e2070c73c817309f21afc04680a7013a27220c4c05300f62f3c7048b0f19be0f540d186d11b122e240e4856103d2167c3738053127e24f427c80a71cd60624739867b09a212bc40f930083133274adf8579031107261e58e7880f72f3c5878e6119be01ec2a88e0907aa068c5d88b8905461df43bf87af0e921f741e181c90a5205cc0bc846f1cf210fc49b4253aa6e1e8a11fc3d52d71071e0e3807326da04ac0298419047e230c45094cb10f908fe03986370c624db40958405025e0ffc0298da7290629dca9b820f16022f04a658c5e841f10b4029820f203e2b620e3c0531cfe4db473c8b0f038e31b4a658bce838f014c73f841f1c7218ec730936d1cf22c3c0e38bce841f101421782070d56199c1d295de840f10bc216868e83e31b9c3dd81f117222d34101c1eb2e6107c63dd8a472b6651d461941cd80a60f0460f41c783d205e4029817b90d239aa09fc0531cfd04b6202812f00a62fc41ff80531caa1b9c20283ff00a636ac49083412b661f043c782f11d4503d651188d71ae103bea6788c8811b1554480407380a62fc4202812f011a01ca06cc489157902361ff80531caa014c3738dab149a106464540739662014e04680ef01b2104c368855d0832014c2d487cf01ea00c420b9483085e10b482492ed286a565416089cd025615dc26686b12dae4dec36485e70d0a139c27184bb1056152403981b9025a076c0378879027e28bc0e38c3f185605ec4d941c78cca071c0be95d6838f1abc1088a0c827f04fc4da8c41185a05ee1a3861a827f04fc0be861b0d36575a09fca0f1bae1cc46b2412d834e105c0e883e5079901ce06c855d0b520234077805301ea10bc97685770da250d4018948326f64124aca82c10d92179c34284bb0a92067c271882b097e) (q (ReplayFast.packedGroup 6 0xbfc5438ad32eea2b5217fc277152a43a2165c98515362b6c0d294b501da1d6c3de8b0308e23b14876426792de25d4201827721f5082e02984350676412409584130832082ca848267174e22444498993167e2e0c03a81eb11ba515c24f8bb517562e5c155d635175d099e209820b209204ac20c83d504ce09dc772918a84cf263c59d88bd1709082e20c896d14e229bc5328a6b034a07ac0768a7f04164bb43af857b27aa520c33c8a688333066467a8199026e5b9c5f641998332099c71641a9835210920ccc26700b62ccc20583d52336066413b818314c1099e02d841905562bd45118c531ae201d413383428557016c20584190826071c1ea919b04cf10b401641c796020f0420641a984ee060a07ece5519164e646f9405b80b604dc25180fd082e33d207ec05b01fa1004235841919e903f6248805b835203f402d840f2e69016e07e81a9153e04ac27b943505560c840e3842b163a01c43e6803f00b63c3a0e3c1a901fa2a7c09584f705560c8497685770afa15ec2bc943508220f6c1bf826706424bb4029857d0af650d417f88052e8e05cc20883db0aca28140e3848303c60b2c0cf8d2f1ac90bfe02992ed0afa15eca1a87a908220f6c1bf85770b521594aff833305fe1e644df42ffa1f609dc62b426780a616a427682ff04cd0dfe02995af075e124c16542ff80a63ea42b2839507460ff416682ff0a8a0dfc41584ca85ff16a42b281e3025a00fc17f87610b910e5637185430da619043d684ca84cf1594a4581db273e4fdc384826706fe217a199c05325da15f42bd85770b521594aff94350f52104408681e7066603b48764333890610d43438411021a0f6c2b2947b03c60b2c9fb819f034e458419980f32c4619ec4038a1c866728441ca8a1e86434bb42bb85a900a610d42b295ff067650d426685930af60b0420c841327e21b44a4187cf26f6190433c93cb0f525d1c23b92eb02e65b540cf832101920e9c1998c27185e11bc616433383ce0ccc6978cff1b2d0cce4fa89fd066627ea1d3c42908f20e9c07890fb04ee31242378c4c874f313c1d38c7688f326bc4da89b708df07a4199c6e7066510a60f387d503ce100c10590fb0ebe09dc3f88a1d2b62287a201ca4b01e6287c1d3c2771b890aae0d480fd286a0aac1d3842b163a01c43e6803f09062f521d3c2ab035203f497685770b52014c2b295ff153e04ac27b9435099a164c2bd82c108324fc436894830f9e4dec32093cb0f525d1c23c92eb2daa067c19080c9074e100c59d8b3f168e2d2413b866501e243f2201c5a716e643ec2018b83170a2e2cb7b8b8c880709dc5d68ba72dd22eba1d3c995131226644cd86e703d60cce3328d12855703f40d48a9f025650d4976841108262d442bb85a90aca57fc4d183db0afa15ec02983a706660b2a133d5930aca522cba38c792e36206c38482ab04ce204caf683208667109c5ca840317c203b419942cbab263ea42b281db28f6078c0c593f70356009c1d182ca86671334037842927ee1ac4241833317b510a62bb85a90aca57fc2bc85432916062c249847b21fa426c26543af842656bc24985c903b50e9e5db8427174a100c1e886b324364874104d5d3221103f60d4856501fa06b49c2942f0daa00b420093b10f2e413207ec0fd1c5a06a401680fd0aca1004039840b1b5a09dc21694e311060f446fa40fd841200b42008073035215949f88419244a0ebcb6b842d08de03f412ac25518a503f6205859f074e35c46db8a2301fa05cc30d43a7874e4e64a028d68874f2804b658a14874b15941d786e310f251ea104cbf3035208242b29225005a01cc216837908522e445d996cb174108262098bf2835306a424382092b2205cc20a841717ea39642cf8c8f1b5e03f453142099d6a105c0d4c48100a612442408209092a129c20c8e2f0412120424a84a70352157c20c85a9074a239402982771f4e0e9a253c9bd18aa157c02985a9094630d4b8282770aee31ecaff830f819a1994856830f244112561048b4f08322fd2240c2091916106475a425583d230cc373802d058601cc6214209890e082412a8137094611aa12ac487092a16a42af82552e0a15dcaff8481144a38641088d728903079c029848125721d6c3de84a708e311c4b9744a79afa08447234481834a079c24087a90c85095624a848713422ed45e181a503d65c7c8248bdf099a04ac5c9962301da2f9cb3d87a90eba2f643ec82548947014c21a4495890e2fc472a8e2b14be36ac13b859f273203f46f9817300e6076c75f918c892704342718bd4892304dc21a4487890e104424844878826121c5fa440593ae101465a44918826323a243cea714c608446d74481949e2174501447b8d0e2dcc5b48b65084e43fa23ac6e715b22bd41618ae483e738ac0f98c8a88e731146dc8de31bd2143c6b5446f946237eca028d7a88a3507422889fe88c7079c0f28dc688b7099c00680530aa616841f244579876358450482111b7d111e4ca896d13261bec4c84429932a2e14a028ba6884f2e5413b8bb6881b2b949cc8a9888170d141a68a0087e30d141a6898e83cb167c0f24343868603b482183f121d510260958197294d01e603c8b150b9a0844475440795062a841088aaa880b084467644038cca2f821ffc54f0a190fc6b8c960e87cf0d141a689f287cb59743b143db8982) (ReplayFast.packedGroup 6 0x2e445e080ed03d62ecc5eb81a52cf621ac3ad8be50f7a01e446e8a7c80f3228445186e72026284c31887ed13c21ae49c48ba080b7023403c805b061e08c411580ef026e51bc358841702c6082c0958ab3181a4e744eb41638b3e2acc60689d7196a3304076817703b104de0468079082e33da077c08d00f2105c5b440a5a60e04aa046c07900b60c3c115808d01de1014606408d81de016c187822b014a01e40b184132b2a10c409b808d17fa06840cc408d80a6068c0cc8bf917fe0d1c92d808d07a62fea0ccc6b100a64e74a5a977f02561d6c2d086bf04f61d3c3de8cb704821dda0b1c9d51966302c1088cea826f104c0cc89a481df016c187822b014a01e45ac8b3713162d5407694730ebe1fc439b94a316be2d8426f95b1297a2d8c03784e32596591c97495af1139029603c805b014a08c41158a67080e25c2052c07900b60294235841319e902961118aae80f3016c09b830f00f2105c1158231014a06a40778c8f137e318ca3781e903ca023462340ef882e08c40f382ab28de1ac40b1807503ca4e7409589d901dd058ea3786b10aba0e6436a80530b521a643fb94cd143204ac01783d70b42156469381628353103c03c40ef835235b2052c987153a2b742078b052e820334591407980b604dc187833300f203bc11582310382070c03a826718c6029462b42678b3e4beca65875b02561d3c105835f00ea029423141c3937e5dfca6583948383298c03a8e59014a38ba0c1c59f15f22a740f381a5296a1d6c3a787bd10722c1437393992836534cb9783e915d205cc064836505761c1ca1b827881df08c40e08b3480f30ccc02d830f026e01e4029822b046203bc2ae95950862070c133828318920f9c046818318710a0e03a85a907aa02941d88c2684cf01d4118855d2b2a10c43588053244a4e7497d977f02561d6c2d0936d25d21d3c3de8d2705061ddc69983d51b61070e0298199135226b41a283d524b50666aca86b10aba014c3fb92fb2efe04ac3ad85a126da1d3c3de8d270eee2822077c22b046203bc03a819918c23154052c1e90b3e014c0d183d509e202920ccc07504ce079c03a859f00a60f54b5c80a58256419c0e192e908fa0292077c22b137a28945018277033216a4b5c812b0aa610c41a2888280f30c3c029833300b608ac1188137067215749128431068201e41658a8a80f308c4029834101de08ac03c8343150d01e61188053068203bc0f392b90eb61ef403c8acd19a65cba03cc1e725721d7c9ea80ed04ee589433c8078868325e41a089748673261457b80ef1536079c21892b90eb61ef4581972f24b60ee4905835315b50cce02d830f045616a409b83330aba104c0e0837f07aa10c41d383b106710e9e1bf83d5137e5ae4bbf83958256082c50c437f944e315c03a81a91ae90ce661b81e703ca5ae4095820b1ad907062ae822b046216a44c380ef153a2b740768af904ee4af43af93d5067219e421880791d8a3c7caff4079846203bc11590f72b5e04340e0949700f24142199c05b061e08ac118813708262cd464782ab94c601d40d48dae84cf06a46b941639a8e419a09bc05b04ce08c40b18a81055604da190cb950e622f6a155c22b16a2268c1f8840f00ea2f145ca8be117ee03b426f9664826f016c133822b0462058c09b89a284cf2fcc0b1c41704ce0c3c02d822b046210bc218855d244a0dfc2d683f1064201d420983330da2058c0c1925b07aa224459f8b9717061cc424f82ab17550c864c98321131d0dfe1f88a6f14d60d0e13b920a866729c45d38b8506430f54444430f80b610bc016426784ce2fd209bc137176d099e20b8bf100b608ac11884130b5a10c44d08a7f00ea2f0c1f88bb517262d3c1ea827701da220c2a5967484171afc9b586d320b906a60d080ed288a1d743af93a90e6e071424694bc83330f54512418387ae496a09bca81172a2d4421383d528e61d749d487b327be5a6202dc05b0306066409b84352b02105420b8053197a2abc5b4977f181106660c1805b0332103c0d4826704150bfe4dd977f1429099e20a8053166629840398df503ca5dfc388420b8352060c0cc805b082a00b4824812b0b32082c0bc826700ea0bfc2d486d5286a4bb42ae946f0aee1ac49a4819f025a11dc38442ffa996323a133c1790a9e298c4df946f25f6294435894ef0eb506a60cc818300b606a40d9c05317e506a62078435082a0cec54089a316a22e545e2807517e607ac46e849f17b61ea45f44199882e060e0cc80530922060c0d9819905fe06a41f39049025605e451380751c5e50d426693e31c3506a617f8267036606641ea842504ee0c3c0d48a62861f16a4976855d0a8e462a17fc1b300b62be413381830366066402985a900b62cd44c3843525da157421285772bfe09dc029830f1645099e0c181b30332016c13382ff209204ac208859902f220bc62b42ff80b606640d9818305fe099e208820b930e2a7456e82111645060e0d98bb700b606cc54089a3084e060a0d9c19900b6106420990490256082c2cc826702f20bfc1908075036616a436892ed286a1574aca85770af61ac49bd93490e12067c23b41b39bfa06cc2784321a99626b217fc05307aa46a2133c41904ce2a2c4bc82cb95960844578426780a6104c20c82cb0da24bb4a1a855d0f9e15ec912937b29061c249e587a904ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae0f38c9325f501a65d08bc114fa1bec5d9405da98e005a02dcb33105e3232021c34509690076a9495190645005e02d835100d2007400b825d00b9005e02d835100d2005c00e840f2b1e010ca3786450daa01acb46836920b6017412f82a9194901ae0218069003a016c31d8351021a3eca021c069003a563c02d8351002e103c2a985a109f2014c2d4805d04be010c1b496c100d5010e12f804325d101ae95888f5063e174c16c4043816e138cafe401d80b60d4403480170086105412e801d00a65604118841700d60a241ed808d0c621d8405e823f2a8a031432a8c1a818b016c9588912817b016c1a8806900a6005c021825d2b0208c4035801d011a0a2420a841707b618c43b0863b02560d941e295ab0222031448980c9017a067458294cb18c502f6034801d0086016c00b805306a20974ac0823100d602341e295ab0c76105420b806f0179031632a81a2817b2d4419089a2811b016c1a8825d2bc257343a0406b84ca096c1be83c9078e0f1401f8d0e80870074095801700d2014c02d8351082e105421a8231032e06aca37855d07321ac436485c50d5202340218ae9242a371a021c70d02fa1a548b5401d881e005e034805b06a2010c12e805d00b6010c12e801d00d20d44ac0823100d6005caa1835111aa18eca2a401786a25604118825d05f2003c00b835102762352035c0690086007402d825d06a2560411881092a86235401f805b04ba0d440e495d32b9a0cc2021c06900b60d4402984350456007403580430856016c1a88053086a08c432285a10c6208ac2d480312b2a520c31d91e1017a3eccb46891c817b4ba40299155079605b2021c01d00d601a402d835100a610d411582310256010c05e808d15d2532c62340bd8d6602340c1977f242a346462440438256016c035806906a2014c21a822b04620074aca863b0d625b5c3e78043017a115c90a8ae103a62a2205ec0bd1321010e0cb870d018a05f402140c5888e010c1a3828e80d701a402d835100a610d4115801d08560074034805b06a200c406285a100d60e0407a8fb30e0a17842f3816da5d21a14271810da65a0172035c03100a6016c1a88435045608c412194f725d213e42d4806b293e57ac14585c30572305c2c0847680d716842a984f900a616a481c95852a4205b42c8870b2bea01aa062c06900b60d440298435046204ac11580c503522e8a062c1970d8a04ac20486b32c5629fa05ecb3d14da2e645c0844b173902de2d0855309f2014c2d480f52072179c35395d3018a01ae4ad831e80bb16842a98053016e00341f2401d80d2016c1a8805d094608c400e825d0c76014c08681c2803b02f4034805d00b618c41a884a3045608c42ae8053082616a41ed801d09f21684974827b138a1bbc98f84ed2de607c435d92e30be6097c245860d0a350076034805300b60d44209805d094608ac1ed80bd046215740958197003a070c43c808d00d61acc0e0817d03ce453c81d908f153a048435241c38c6e0f0a00ec6312ea604343b396f304c2097c17e81f525c603841fe801d1a2e0dec36786e2838334fc4128451152102f602e863b00b501ae50c8c471ada08446f2405d80d201ac05e805b04ba0d440e081c30aa6168422d836f0c42189402e82b88387016c1a8825d0212550ca2a88d48383016c12e83510ab6070422d80b78b42014c2d4831b016e1d8a0e0c05b00a60d4412e81090c72551495883c283532b9ca658c44821b5d4c3d040bd838201a40d4822b00d6016c20994a1021a098431e86210c4602f40d5410d838201a4035805300b60d44af7810d29b2002cba988d4838301a40d4822b00d6104c0e085a12c5e2fd46478b3503ce5dfc23941c180d206a4115806b00a6104c5fa840906e106ae0958bf5191e532c59a41a980d2014c30a805a826f046c97f410dabde0ea205ed521207205ac977406b80d601a203cc08b0f3501ae029805b06a208c421a406980d21054035807900d2016c1a88237082e56042cf8df516665b0c646406b80d604dc034805b0aca1b5401680d3085e06b4a4c9379055e4132035c40f00d30f04035806900f206a420c8b331c5a395c46d8df480d701a403c81a9026e4df420c81731c5a395c4798df480d306a403c813700b60d4405e82370856538c01886d1086a520c31d81ab00d2091c130831110f2257c109810d0982278427e827b0b46503ca254069835608dc2cf81c111aa584c15c8069048601ac4af837704d203240e18db72baa186a0e1c1c7038607fc62141c1835608dc0378a210382070c0f2cc532efe2bd20e1c80f038d07066b481c3188506ae17f8982817b06a409b805b06a200b421781e50856538c123825f062218c40189013290621e40ed92c10356069c0cd85152efa009c41d80bd12be07020f2c05b026e0d4431d8079035215940dc842b06f200c43689013142653341e6806f038207946298d710e62383a0f2c1e518be310c6198367076907962cf81e725721d6c3a7820102e607949cc96090c35079635781c38e6237620e0ca23137628c49cc8a14835310040164137878204da0d1d50f063104de75a8417026e3ad20ccc59f02fa1acc77941639c5639546f981f3038d04de20980fd883203f471540ef83ce1142046c9a316a22e9454081a10ae101e65f9841717e610645f98b4d17e2016c31d8413133e) (ReplayFast.packedGroup 6 0x3b602980e9801a3a02072c3830722433206fc391071648da067c3eb285903160098d0b0cde17ac32787ec801b003400b8502801b004c21780c5013201cc00c8053002e033c6a694f503be0034007804107b2037c20980ec81bf031400b80cf29ea01cc2fd80cb01324c242168017025e192c06f40cf81d2039421780cb002e01cc062809900a6033c98284171d6a3d5406980edabc62cca074c0e5019602641f580ce81cb004c06280730032014c00b934704d64adc2ec8f6501d2027206fc64901ca0e1406f40cf819e03b493d838d253503b60678393070a4a2a072d25721960b7c91d40df8c9a4522067d17722b60e1c8b140c5818a032e00b812f05e2104c03980531be9031604e8413002e04bc0628251085a02640298dad067a0bac8ec40c5813a0fb4029809d018233d4216809900e6006400b812f05c603940628015881e0052062c42d0132005c09782e300a62fcc03993a505ba05dc59940c18826027205ec5150b4502de156802e813b005c1134099802e19ca011c03f2d21006604c8247049a24f447c8053013a008c05e80c10132225445b81e710aa23e42f78247003e177412680190d86167c48692b90eb61d3c10088e7020e05cc07683888047026402988f9048e008c008824d0326544c05e8234813b026449e80c5013224f447c80b7045e0272062c8b7017b026447c8023002202741128193112a014c114822510aa21cc0bb8011003e24c407080cd211d02de04c889511f25dfc43940a581c21bca04ed04900a6091c0118011049a066c8fd85ef0bba1b2204cc09900a62414052809d0132005c12380230022007c124824d2de602dc06f844d0296064c89d869f0c3502de1238017025e17ac12585dd0cde0b8a052c0a5013a005c09780b7014a234420c841311524e6446540b78bd6092c12385dd07a219d42e840a58132005c052840f044d029604c8053122d02762168099805a02642f782470bba093404e8431198e030204ec017025e17ac12582470bba19d452c40998132005c09785eb0496091c2ee866f14b21bcc2188151121250d4482409991c2027404c841111ed0276427801f003222bc08380ed002e04bc2f585dd0cde199c88b4099802e04bc15e884f002e04bc125888d2a92032c85b40858baa549a03ac0131ec9009623081012b3d0056116801706ae1ca404a8015004a235414585d527710056009801503990096b4f82b880430cc417a93ef04dd006e067866b0ce6039486b40138036005c09786670bd2176c3378d510026178c01080990c7900866a88021002e04bc02980132dfe218c06790d68043004c4a9401b9286004e6a88013010a17a42ed805309ce15744a481450e3e19b436889df286a252c09a81412ae61c1a009c021014a21d401088570026225c0b9843902f205dc49d893711f5004e00d8013014a02dc04e80210bd217b42f885e30bb6233403a8024816f0294009801b027600842f485ed0be2178c2ed8859004b21fc01080a5010a10e400980250c8a591c0ca892f1fe240f2010c5db002e17a433780b70bb6005c2f4802105aa004c06f827300e602f41ed8955025e086cbb440b78bd2005c01082d50bb619bc00b80130042037c09780b7018a10cc13a40bd8042005c20982d10026037c2f485db0cde02dc11380c505660d7205bc017025e004c2ed870705c601cc13940a5816e029405e80f5002e02142f485e30bb6014c25186750f52087406240f5817a005c45180b701ea00b4113841307b503d62f485db002e19bc097841110c2089c065866721ad02f605b85e90bb6215c44b8d5100a624cc33694b2814b029405e82311aa102f605e823a818b17a401082d50de502f605b8565010a10f42f4843b0042178c2ed801b00a6041c48884cb259216c434186d106d61c2445f866d017a087412e82d50e0d02f621e84fb01861bca05bc01300420382052c5ed044a353a034c24b29ad017685391f7093647d202dd5551f1a2962021c609021d005e021805d00e6014c6fa805d00a6010c05b8017166605dc2cf80bd00b5005e021805d00a63ad4034801705f606b4116805d0802029205ec41500d102969c281050daa06b4577904d01a501a600b806900860174200807300a602dc75a8df51c5a395c472836703d21b9cb9782c30f7e33d43d587b316da2ccc1e9817716de0e5c36680a4816f010c0d9805c80d30174200842b0087105c05b805d00e600c42008053017a1b44a418419008618ec03480c5188624144838d6915ca370c6db8dd9034a532c435812b0c6e0efc6f340c580a602940f280530802167c07a86e727761efc3dd87ab106e1bf4062817707c503160298665163d01a631d80310832520c5e08b4d00d22e445d988a111462f5c0d2812b10d609ec67e8be4814b1ac435980a48087017403980bd00621064a4180b70802014c00b835508d63b4406280fd1ad22b946db87cb008503f62cf80f503d20954b61847481eb2c04b618c5e818b2f045a68b9117662e8437381eb058502f605b841900ba1004039805302c62fc205bc05d00e600c4200801706aa08b405b94830aca284c809887b0c3e11b40ed81e30a8a069c33b80bd10560e9466684850f9e139418e80850d0a17acad240bd8aca014c31d89290622587c2758164816f0174200807300a6105c07e405d802e0174046c2330059)) (q (ReplayFast.packedGroup 6 0xc7ea82e12001048e86792910246419a08ccbcb09ae2f1a036c06d004d04260cb8b9b1416373c6e58dc915821dac26e916e814302840fb8109023240d20adc20f114d02860d780a0821304242e581f6828f3f9c1c28f488267107c40841098b9604ca034c61f00d1041e00681e4820b12dc24740e582a6051c1ee40d781be01cc00c81a9004e0f740a080c681ab45841d1973a81235dfc5874013802e18ec009892501ca014c318821d0122032c06a84f30b05035600b81048027005c082809100e6005c00980d503b6521443c82da81ab0244370801300f20354318863700e600640298017020e083c06b86b70a2a081c740807502ae068c07a410781221b84009807901aa18ec31886df0c6e01cc00c80cb00a6005c1038e8102ae16b420e9483079a09540bd80e504c612ec2c140d7841e21e40cd816b2581004e06a86310dc218dc06f80730032014c00b80d7032e1adc28a820700ea055c00982892d823a0407ac5ad25be520a06bc053002e035431d86310c6e024406f80730032032c083820901ae1adc10381571d0216b4a41818307de0424a0885111cd613ac0ad40d781960ecc2ba40d58c6e01cca664091802e014c04880f5040d02a606a86310515024600b80531d020244039801700a608e431882070476249404a8565003216b401886d129060fbc3428075000a1adc1e6820905aa1ec40b0409180e6005c02982390c62081c1f0823b124a024404a856501be006406585d70bce191c37881f5299a1b2416685ad03661b441f7867d0c760f340b68109031201fc10485150a2213aca4880270152362473582e5058e0b8c994927122a249b406b90c485cb493485c849d24950b8e06f80cb058e0c94994922b228a42bc06b922685bb1b6451b84411471046608f8119205506be08e81ae8143421409380a085b7032c029823b020d039602980e485af59344be42d58da216b40398053040e168c01883ef28165afa168c0170a0e39e20c6c5ab2cb501460c68050859b014c165c0171d010426029810881bf037c06542c980a62f3a065c07300a6032c6e8409d813a081a0d7c5cb210a045486240ff835e03fc01342c394e62e6c1e98ba8857f077c103401b85b6006a087c2db021d008616d8020825f0b6c15f40c585b6031200ec01d025d0246048812e8027004c09742bd875204ba00bc017025d094e16d8252855f0b6c68542ad85b63472155c2db1e950a8e16d8f7c85370b6c9dc429185b65172147c2a3025d0a264a6812e8507205c0974279901604ba13ac2db0bf509ce16d864a84df40a4097426b85b609aa136c2db194509a616d956a836b0b6c0da426785b60dca132c2db04d9098616d908684bf0b6c32e425d85b65b7212dc2db0cbd0956494812e835306a4097425185b63d52124c2db1f05090e16d88d2846f0b6ca9b422d85b63c62115c2db29e9089e16d862c84470b6c9854217862a04ba109c309025d083e12f812e84170c140974209862204ba102c307025d0806179812e83ff0bdc09741f5859a04ba0f9c2db04dd07c616d835a83d70b6c1ae41e985b60b420f2c2db041d036e06d812e81bb037409741e38aba014c2d484e32c5e1ea4a4b92cb08b215dc10b970f0f5a0e74aac863b26d20d84383401b8226006c09741df883e3a020e9c6250b7d0736935829105da45a49508507255101a632d813a8027004c03441c98026253a04fc013013d071e00983de8387004c17241c1802632920d9c0130fd906c60098c9e835f004c0d741ab802615020d4c0132b49069600981b08347004c0fa419d802618ca0c1c01313c105be009876082db004c41d416580264f020b1c013274d055e00992e2828b004c972413b802617ca013c013004d044600b86730466014c00b8ca6811f08cc2514015845a023c1ab8017025e00541788434802b023c04a83572de608b421a80730029023e09d808f028a2da400b867300a60b5cba481510221051609d808f19e904ee047822d002e003433984190826105c23588c110ce5c14251812b2e92277c2bd8157065a054438281db022219e40b98b6116be1cd45b1411191820d5c0478643156e005c097866721ae0344676408f8132023c09d802c811f023c09d8111045a005c097974902a2223a047c111051a005c1b98609011e09ba09dc42d022308b4006843480b7005c02d812e821f3c64379410d8e7e0f441eb8aec8213398426a8e7281bf03b400980df0c16042403980190d6e0434327861f0be5043600680531d020034b52820681bf037c006820f062605bc1034109801a081c1f5800d041e0c4c06f880900e60822083c1070a4e0eda083d12722520e0c891410587d6081a080c00d083e081a076c00d027d037e84d80de81cb5aec51f40df801a081c03980df12c25afc07640df81be003410380531d020fac9ca40df8c0619b4323807301fa4ad4006820707c2083c1898301061a0c5c16d805307de03b42d6810105d2041499c85a30a26037c08380e507060e4414d923d25124a3412b80af06520b22083c10923ca041c8e34109870e473c083920281bf0ba402980df2392041c8f740df85d2014c084838b01be041c93e410985d2014c921929d020f0ca46c44105820a3e047fc838b1fb9041608286171f2d04161c183911fd50406039820515fe442207ec00d040e014c07ac41d1d01) (q (ReplayFast.packedGroup 6 0x16e4016400b886232ba001c4f909fe000c00584f900024cac01b8c311a2e000a01bc00300e60c0a005c04b073e066a001c0031fea3f9c00580cb0416051c1c3822b2041002e8008003925600dc152931b000601b400582a52daa00e2005d31b00060a94036800b0082022477d4041a6360a9400080410146054cad04089802e13e4000932b2e4e3fec2db8c9a80db032c105826b1a4a0b9c16f403789f213fc01b804b00da01cc0cd406d811224ac0368efb0402000c0578fa71db2027c1dd8fee813f0004803809b85663662036c0370a7614f41e784f900024cac4958fa71fc23fbc11583b91df63fec806849d070e01b46da4089925609440fc84f900024cac044403789f20004995892b013607e415880370c260aac044409b9256026c1058efb125613e4000932b0136082c01b86b10a7614f41e7809f015a3d1476e81bf1fe502b600b849d056613e45e489cd02f2380c9cb8cd8813f005cb9384f900024cac64d8ffa8137026c039826681375c9c29d853d079e3e9c7f08fef077216dc27c8001265629bc57889cf01a23bfa01cc6f9201900de27c8001265603fc800403588861b62005d00105ce3bea000c037001601cc04d8fd5001601cc7f7800105420a547d3862505023b62000c001001600e412c80170cca3362000c039006a000c056800b000214ec29e839f01620f3c12c81b7203a074c04d8039006a000c0568fd9001600047fa839f016214ec29e83cf04b2005c31789c305023ca476f832f054232aa01ac00b013601cc7ea8fef001600041cf8073016200e412c804b08ca091c8008217057614ec29e83cf0b12161427f803b0c4a4d34063809f006902c6005803900e6038c00180b1042e4002071c09b001600e412c801700020e7c0568fd91fea3f9c77281ed1f5d02c6123800b000200e412c809b1dca02c201acffb1df63b648038f27006a02bc150839b1eb60122058c2bb103a00ec058848300e63f5480386971ff902c60398fd51df63e9c76c9007015e0a5c1fd409b801600e41228259002e00041cf804b00e6091c10282010426026c0449000813713e427f85390a6218947d28fdb06c23b94242815929320652044c0170a7614f41e78ffb1fde3f8477d8fa7093a0ee47014039801600041cf83ab007201b630481b48073002c039803905a2000c000804b048e13f427c84ff0a7214f429882510c1201a424281f30c760aa40ce8089032a026c0368231005901b616880030b0e39fc2718071131a01b41679090811313e427f84e91cfe00540ca40398002012c0058073048e00e4495816126ca02e40448139029601b415482488073000412f82b30002097c005839f075601cc12384fd1ff640347ea8fe1086e17f43518251007606741548ed9200e191c7d3877b01610006071800b0a7a00e496e85310a72121400080731faa096c0ac8f6281c7002c01c85310a7212140008073002e09647ea82611ec500e600080ed0c26002c039803904d23f5201cc001001601cc12c80171faa3d8c0a983608003002c0398465048e038c0008003021a44dc16384831e823fec79390011ffa00e42fc8865092e2dc43c2410d80160cec09b400181c6002c00080ed0c26039c08692851e09043627e80690d223c22071c00b0676038c073813681c7002c29e92dd0a6214e42428001067601cc1238efb0b6e04340b080990076038c1c78ace821b01cc76c8fef054216dc29e92dd002e096455440ed821a24ac076410d801604340398fd4821b03b4005807318620434044814f1ec5022612384ff0a7214c424282510111043627c86d901ce002c039810d02c20cfc04c8d86821b002c27c801704b20432044c089035104361a68cdc81db002c09b80ed09f2002c03985310a720434242818502d23d8c0ac86d9019a158a0b4d5db01fe3c12086c00b021a2f8c09bc07306c503fe27c80ff18620612086c00b00e613e40768185200203fe77d849d1ff503b600580731861002e43c800b01da0432005c1bb001603fc02982cd0c12533207fc609299a06ec00581dd01fd043630481bb05aa04dc27e84f904da0b4431d80030d8e552c0e685fe80171824a6681bb0a7a4b7400580ff89f230c42db8288801714c429c8609090a06ec09b805301da005c0b480ff04e2002c065853b0a7a4b74181820f021a1c9c1e7420f89f20ecc79f40ff802e091c2c4858509fe14e429e820f05524b7411c823d01fe050c06340ed84da18ec07642df9dd63c341c68ef885ab14e42988879090a099c159820b1ec6005c130c15906c104de49594e5008e091c29c853110f21214b708609055218ec1308209026e04e406d806c826f54b427c84fd0d8e3f5434d84f920423ca409b8ede85a33bec16f8fd4859b13e47b38f7105a23cca163c251042d0a260958b0c850b199caf1406d8a7a14e427f806c80830a14ade80410de5097e307804b03e509562d484f90b42095212dd4c51df616dc4bf425584b6097c99b81e8849b347c86b41c9839227c46b481111ac50886a70943b0d3907260e480171ac50726065801b1ac903d637580f4810f08840e44069849601a2012c0870049038e02380e2840f0934354813a836b0eb40da41c380e6070a0fbc95914aa26f40798a0283eb15ec39d41af8b42014c7d9890b2bfa4cb4aaa801c8313397403b8b0a82f7360403b8ace82c3) (ReplayFast.packedGroup 6 0x86410a80850fde340c0019695299a01a401d823f21c61bca00fc001003a0d8415b805309da2914836817b031203c40339114800b0074000863b06c1000600e95950022014c2d680570f9e00042bb857b0afa1684a4180050d721af40c180371a2e0eac01a8ce700fe1c1c1fe8047298a2b44070825900c60b142109719003e16c407b406388461ab411a971901ed00de45a81fb01725af4958823e806b16b4673807f0e0e2b4401b4005800215eca4185a10aee1f3c02b801d2b2a1b442ae80530b5a187c002804f10f200d4132961b00c609e201ac55d0da2001443c80010b42013c3e7857b2906187c2bb8057003a014c2d680350e0e018e9758063259601ac05085b112bd01ae51c82dd0cca4a82031c4c3017e018a01cc66528f900d600282a90c7600042d0801d000a011c0708619016a565468b857b00a615f49b283fd0192164c02b86b1007227a401a870d17362b7c6e48a0b1b961ce46e7403596ee00d43b582d707fe1ffc3ab803728360d1c6bb403988461ab411a919d16ee00d43b582d700d62eea002c7cf000215eca4185a10c3e0074aca8053116a07ec04480b90c22543c3b387f925d61074b23828b0c0a0ae441540018f9e157402985b50002001445a81fb017200e408280c280731f3c029800503f622d405c86d12d7e520c37582d8800b565430980010aba16d43e7801d0022014c2d680050c6206cc0b180390e0e011c05d80e08073339c25b80c2800b0014aca8613002215742da87cf0da2014c1208265050617840d9870919ce02049654005ab2a004430986b900a6157400e80570f9e4bb42da80010756001409d937b0dda187c01c85ad010653b2002c5df0dd603d40d98215179a01a43838047046a06ac0f040018f9e5654008805309fa09f4302800500d25334044816104b200046cc40839a0208d2030c57b2136520a02bc01700ae180c0624057802e104c129801d00a6012ea628706803b015c00e808f009500762ae87cf00ae565402985ad0b424ba435f93af2e16020c273803105de06bc3839483003a196c0eb404b8aba1f3c02b959500a616b4030841f2e1a27a4114810325da16f42bb857b29061fbc04286c916ae0eac673807f00962f34383825902720a141938ace81071574976814f0b6901862ae87cf00ae565400886d100a6020c4ef84e70b6a15e42bd857d2a2a520c33f867d02de065c04984230ff2345c0308707008e09d406d8027034a05c2030c7f9199a14dcab9815f098e15140304093883a0044041855d09ce16d42bd94830cfe565433e816f0aee50d43e780570da2014c16096ab03ea024c45a80b9037a04d41e692cb0e11024eaca80110106157427385b50af6520c33f867d02de1b444ef85930aee015c35885ad009e039c43c964702be130c2a4819f01260b0c5cd8a7328be158a049c08313be00442ae84e70b6a15eca41867f2b2a19f40b781970f9e024c143861d164a1dac8b84093a96a1d6c96c8093117604a2049c289160e066456f40838f9e015caca80110da2014c041870f2e16108c2be96bf0fde021430f806903f6345c0a240838aba1f3c02b95950d62004402985ad0136027c2bd85870dca1bb4375803125da16d4127816f029e04b4383819f01060aec04981e7296a1d6c45d87bd07d238da049c09318cd027e04d87cf00ae5654358805329061fbc04286c9013e319c5478c69050e1874049848909a205e42a794e909d245cc06483ab1169027eaca86b1013e06143fb8b08813f079c368809f25f61d7c45d87f11b0e56c4738409f959e14ac585409b8aba1b4404f85b50af6026a04fc4e92b2a1ac464440578f9e565400886d10aba014c2d6809f25d250d42da82330282053411485770af215ec2be948300ae16343f780850d9218ec017806903e2031c3798d1706b207046de4057813e4ba42ae92e70b6a15eca419435029a054cba4811300a60b0430f882b2ede087449286f3045a2ad4aa28667244245a483791f72542180402b409f80a605440ac84e909ce4bb42bd94830fde021430f8069043a1bca041c28916122c1c0418b0a81372d0c5e48a73170e2f2c0d0848901e61344a3140898cb6193c0fd406d973607246e58a0b042230f2025c053290620ac5a98d990bae1fe2020c219046900e62d682190ff253b430481b2806f0c9c4fb401f803e32fc01a82d7165619940bc9168803f482c1068a1b139609dc4fb401180a6091c125801f0f9e1bcc0fd8011029a541200fc24b048e014c00f87cf03f5007e02980370023092c1238011003e1f3c052403780a6157400c8037125a092c12380110bba1f3c227819112621bcc49c866509b611040a892aa806f00642f5824b048e007c2f285dd0da2005c9f880c50e12070c3798357052100264c38009083225f2004c00912de25f4209897512f6080c3e19373082e25b495e89788013005c4be400389f2000c0958008805305245bc4009925613e4000932b000600dc298857700520614004803909da05642dc4039805213e4000932b000600dc15981850012139c1b0402989f200049958003006e16140c280090afe14e429d853d0a6213cc27580290136132a004c0091dfe3c1424b8f02806f084c00082af0439000e01b800300e6099c1094037806e15dc29885b5005900de01c80370006084c0ac8cae807310c401bc5770a62)))) (q (q (ReplayFast.packedGroup 6 0x1b44029947b00430024165401d8aca014c371809d003a0024010401d803a18dc2b286e300e601e4a17947900260a6c46a401d803a037c04e807310f20fb4401401d80e6006404e80df0aca1b8c022801d03aa022c0e888790346008c05c80b5043e1a3c0094023803a1594371809d012a014c1488021802e007e0ef8012803b18dc03980190c6202742b286e3003a04ec35b9487034e4b04004820900260ae420d80a8803b011431b8073003218c404e81570aca1b8ca6688310a2a06ac9608009002616bc00e80bb256100760398019010d006eadf845909ca00640118193004a009a008c0dd02b5002621781e4800f3a04004800714863a0c2ae80110036194c589970d18e2068473e8179275e15dc2748e6f0b521a1c695801d0ca201bc01880c901a2057c492801f087e013c46288470fea291ca2280210bee5a6c14f913e804315742748031019203440af892528de18d47728020803f05fc032801e8063079c2a781792e9e20643a8843f270e05fc4b18543282500860d0817902be07c400f843f009e53c442390e7227e163c820401f8342007cb4d80310042211c914829920ed00c638990b1053240c2010c49d09324abc916907b04260a4c900401fa242447424c9088803b05e42cc80eb03b1006ea828053292e4b2c09a81410c7e330c38340119d0615740038a431cde002473e80531cca1534220801113be139c0818b130b6a31c40bc88c50af2079c0d087f50ffe2064523871901920344a2281c501d601bc263815f0992117c10e826e8023002473e8e6f0882136c2a685990cb239da003c0091cfa001c589854f02f2044c2cc8e830aba014c008823518e216f49ce81e7034213343588c991cde008423f9775225601bc73295c10b9d004673780091cfa001c58981790226166474184df019a199400f8e6503c607f406c8e76800f002473e80111cca001c0b98030800f002473e80111cca001c00e80531cde006c01a86b1051d00d606680388023001c31d8e82800f044c741855d19c6001c01a82c518e200dc73280111cde15e4bba8e772592138c22c970f06c2547201bc0091cfa063c7374035801239f400e8e8302e6062c01a8c71006e00c47324037801239f400e818b02e63a0c2ae8e6f09a639dc3d484e308b2075444f40358aba08944e887cd28f22f542ae822513a2120ca3c401d9baa00d47328e6f09be05f43598665006e31c40f3801c806f39bc06684df0b32044c74187cd03c603ac73b848929d2129429084b10fbd00d60be803184fe39ba010c0cd0b3a2144a7084410941007e06687390d360882004ce830aba1684004851d0a3201349ba92e880131684004970b14864f0c35892e9099a31c40f38e6f003b167c0668130802358bc73b97751cdd002674186bf1baa4ba426685a1162605dc2cf80091cee00449d78e6f1486033424486651a61004674186bf1baa167c5899049002208a4b618c70802339940048e771626290c1de8d8c80133a0c35f8b1325d21684029962f09ce399452186ef138a01dc81680cd1cdd001e1a68a428007026420980110012000c2a18419002e0004029805b000e088c12e8717046e132c0fb8d28800f005c02980068023104c00180170012531436b800100a60074118801f0e0e097411181e904e609541fb8010803f10c400ec00900a610d41598017298a014c12197688007000c004c08f118200043a34003803e10c400480530006175c00e80172ed2531400b401f8012014c00185d7003a012c00b401d88260b4c00b40098c06000e209801700a60024001808f003a08dc025401d80a60ab40254011aa8a03ea004d335025e1bac38240038006026402980111136005a001c009000500462098017046e0ab2004c01705460d5ca6240038006154c20980170002002438284170dd21b0401882b30041002620984310011000e2188413002e16e42de857b0e0a000c004c053002e08dc04c976880070544a62400180a600740008003002e104c0f5825305660b040628007a98a1bca002c7ef0d91000e2ae86d1000200741b082b30022000c01a94830cfa565433f816f0f9e0adc02985ad0582060c10394cd0c7609ec9738009286a001c2a48455003e00140cb8225000a1864958806b000a05cc01b8bc71792158c26f9596806f048c01b8c6701de061201bc0cd15d6017200fc109044a01b2004c6d10aba004400e800106c200d4a4180030582060c13d863b25ce565433e867f02de1f3ca66820705660adc3588053099a063425f800700122e6c5058dcb1b92373c066856a8013014c0028619256204f40354007843201040e7806d000b34ecb0c40038aba004400e800106c200d4a4187ef010a32bcaca86d100a616b400f8067000e00243e68003043200142bb85a100c2152430f86c904c64bac12c87670de500261b082b7084608d4a0a81ad006d001e004801d00020d840088035290602143f786790676014c20f863b0c620acc03480070de603245e589971686046467f4009803a00041b0801f00ce014c004841f0a5a18ec2768a45222900263689595003a00041b0801f056e00241128d0108464c5c01bd6a32099007e2ae85bd0c7613b2004c011003a00041b080352b2a1ac411a80050006168400f86d91452485400440358dd21bac03a40038aba0004210959500221b4402985ad2906) (ReplayFast.packedGroup 6 0x4c273801717a2004463781e72e922c4400c8d410eb5006600192fb17a1005e0018e7b0006001c520801309ce4ba2008c003000e29040818e7e800f00340018bd11b16001c00a85c7001d001e0018d8b17a2001c6378211001d001e0018bd1000e005c008821b2595005e0018017002a1ea40024017801e000c5e885c71b1500560018e748027000c73f401180060034000800594ba57bc002400f800639b2005c003001a00240008e628007026400b8667000500160068005001e000c00580011485002e00780031482001600280130016499c00892a7001e0054837811b0242445c86b84bf15a10056002801300160044953800f002a00f4a628bcd0579005600280130016499c00892a721ae1c1c08b810b222d004e002800b24ce4a8c09290d7023e445c093906f17de46c2005c003000a33bc002800b21ae045400c906e801700140078013003241bc0058005002a4884949829900224a9c6019247040a47dc00d800517ba04749509155254500660078180802b000c00796a28023001400c80150566004200dc067222d00560028019002a00143eb4015802a001400c4015800a006c88b91f7002a41bc00e81ff248e1e0c3c287750d264a8c00f805f2441007e0028d671dd90076002801520de000c00d82b700510056002801b222e47dc00794c5000a07fc92380b3066a1e0c3c287890ed21cbc00a82572542455495184ad1809005600280148037001488b90d7116a006c8378003000a045400796a324420cdc4fb401b800a22d400782b700060d82008c00306c2003e002801f23ee003c8378011002b0a7c9494011800a008400880150036007c007906f0c0e4a842fa90d723ee00cc88b801d08d2126439196d28043001400d801f0de600448009003016e4884011828d124a00849538cc30c3e043c97595bf004a18f2010c005002a445c00d90d7015600440898020804700140088023000a005488b90032002004405b9221003e47dc00d90d70156044c1498027254e0086010801c804f001400f801b0de6330c4138025800200b2010c059066e1de200fc01100420a9400f4021800a004400e800524420044012892500410096002800f0022005400d84cd02ba023415981f0801f001400780108043001400180210022005488b81f1195608046ab4021800a00440108023801e41ba010c005051a007c6ef9220803f00143049001200600ba00eccf12545006e00287030023001400892a700331a549334011800a40048018011244201fc0028011244207ec45a822701ba50c4222808923ee499c6678015222e044c800900311b241bc02a829d0026053c951801b1e2a4a8430384530f6a059401795c9038e0fe2008c0052362001430f8015222e499c1958059022600640a790d70e0e02ac32d80110e361cb407c84ab0d09004600280110032053c38388b50c1201a486b815520de00ac93382970cb6005488b8059199e044c024807d08ca010c0d89293037e45a4115829b06ea08da008c0050032053c86b815520de00ac9338297002a445c05588b506560164089801d009201f423281b91b3209640089293037e45a41a7879502ea059c0c9401d8e421e741a7401b800a304a00cc005003500560028015000a006400dccad24cd006600283f4802b050c8d84013800a46c2007c1532361000e0028017005a000c088800f13465314126400f800a005c1a5876524cd0036016800580a603a40608101027e001402982c918da032c02980908013001c5e9400581fa00240098073000a458400795d12dae0fcc006801503ca037c8b081a70746159406a80e503c100360048073000a45840d383a3014e00240398005001a014c11d80d4801b00240398005001a45841d180cf2dad003620d809c800b003400e809d002a002430280730026107477286ed26f60fb4320846d000a4cfc69288ed06da04cc06580531b12382466f827707a21cf49024005803a1b440048605001a0274376937b08da004c320801503ca037c03983ed07de5afc2d680051006037400f8019106207bc3424005803a1b440048605001a0274376937b08da004c320801503ca01cc20e8ee52d7e15941858021001e009400280230036076a012c44900a1008e00681590042003c00e86d1013a1bb49bd80090c0a004c32080df00e6107477296bf0aca032c002801b08ce478a010c01d0da20024302800d013a1bb49bd846d0026190400a81e500e60fbcb5f85ad003e00640f7800480330074368809d0dda4dec039801900120fb41f796bf0b5a00340c3816d08ba15e406b401f801201cc00c805325b6076c0b580bd02da066a00ec00d002a01ea006c00d003a0024009856500a60e84b6a809d00f6107c20e8361244a08ec4248cde803b041c00b80730012004c62e8053003a027402981df05b50076740803f03a2002400980730b5a1814a668ca88013004c065807300a6007400b8015202609b400f800914c20d2421682e8801300749fb86cf27b2005c0698073256a00249cf401f8026404c0298cf4803b159402993f11d01004e2b2801d00264fc49fb948b00a60082009c053001a079415f8012803b00742168023013a014c0f2801e804700742b2805327e24f6415b92c108663a0200ec01d0d9e01cc36a92b50da2008c36f80950196014c15a82e914c20d1c6d64023803a)) (q (ReplayFast.packedGroup 2 0x4c0088c6f04524c0c73d800f0016005c0018013000e2904008970d18dd00460018b11002200546c58bd10396003a00bc003000e290400b822f0019005e00680031c16001c52093031cf6003c0058097002e01c463740178006004400a8d8b2dd62f42005c003002200546c582a70015004600180071482) (q (ReplayFast.packedGroup 1 0x1600180071482002c73f84e90009002e00180071482002cba48e7e8017000c0058b1100264ba473d8e8300062f4421086708017000c0038a41002e) (ReplayFast.packedGroup 0 0xa003400080030011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34692 : (runProg 6 (evenMask 217) (s34692,get4 s34692 0) p34692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s34692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R Z6586 u30 30),(R u1 Z3 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4821 u48 48) u87 87),Z7476,(R (R Z694 u16 16) u30 30)⟩,⟨Z1547,(R Z5198 u32 32),Z1547,Z1547⟩,⟨(R u49 Z2532 49),(R Z5663 u32 32),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,(R Z4112 u60 60),Z6889,Z165⟩,⟨Z970,(R (R Z4920 u63 63) u78 78),(R Z7701 u30 30),Z970⟩,⟨(R u116 Z1880 116),(R Z5295 u60 60),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R Z2834 u120 120),(R (R (R Z5782 u32 32) u48 48) u63 63),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z333,Z4444,(R Z7098 u30 30),Z333⟩,⟨Z1130,(R Z5007 u48 48),Z1130,Z1130⟩,⟨Z2155,(R Z5422 u87 87),Z2155,Z2155⟩,⟨(R u95 Z3252 95),Z6076,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z484,Z4745,(R (R Z7298 u16 16) u30 30),Z484⟩,⟨Z1307,(R (R Z5102 u78 78) u87 87),Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R (R Z5542 u32 32) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3517,(R Z6310 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,Z6694,(R u65 Z30 65)⟩,⟨Z808,Z4843,(R Z7535 u30 30),Z808⟩,⟨(R u95 Z1617 95),(R Z5219 u60 60),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z5690 u60 60),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z190,(R (R Z4170 u48 48) u78 78),(R Z6930 u16 16),Z190⟩,⟨Z1006,(R Z4938 u87 87),(R Z7778 u30 30),Z1006⟩,⟨Z1965,(R Z5324 u60 60),Z1965,Z1965⟩,⟨(R u56 (R Z2863 u52 52) 56),(R (R Z5827 u63 63) u102 102),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z365,(R Z4516 u32 32),Z7160,Z365⟩,⟨Z1146,(R (R Z5033 u60 60) u102 102),Z1146,Z1146⟩,⟨(R u43 Z2212 43),(R Z5449 u48 48),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3357,Z6124,Z3357,Z3357⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4765 u60 60) u78 78),(R Z7340 u16 16),(R u43 Z519 43)⟩,⟨Z1342,(R (R Z5122 u48 48) u78 78),Z1342,Z1342⟩,⟨(R u109 Z2356 109),(R (R Z5569 u60 60) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3555,Z6358,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z6761,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4865 u32 32) u60 60),(R Z7593 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z5239 u102 102),Z1742,Z1742⟩,⟨(R (R u116 Z2677 116) u120 120),(R Z5722 u60 60),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R Z6972 u92 92),(R u65 Z233 65)⟩,⟨Z1063,Z4960,Z1063,Z1063⟩,⟨Z2038,(R Z5351 u63 63),Z2038,Z2038⟩,⟨(R Z2993 u126 126),Z5962,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z387,(R (R Z4578 u32 32) u60 60),Z7200,Z387⟩,⟨(R u56 Z1205 56),(R Z5062 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u107 Z2237 107),(R Z5478 u60 60),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3420,(R Z6198 u30 30),Z3420,Z3420⟩⟩,⟨⟨Z581,Z4784,(R Z7402 u30 30),Z581⟩,⟨(R Z1383 u31 31),(R (R Z5143 u48 48) u78 78),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u49 Z2491 49),Z5602,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3594,Z6426,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u48 48),Z6823,(R u65 Z118 65)⟩,⟨Z922,(R (R Z4897 u48 48) u63 63),(R Z7650 u92 92),Z922⟩,⟨(R u107 Z1828 107),(R Z5265 u60 60),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R (R Z5756 u32 32) u48 48),Z2731,Z2731⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4370 u87 87),Z7032,(R (R Z295 u78 78) u102 102)⟩,⟨Z1099,(R Z4983 u102 102),Z1099,Z1099⟩,⟨(R u56 Z2068 56),(R (R Z5379 u32 32) u60 60),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u116 Z3092 116),Z6016,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z403,(R Z4684 u60 60),(R Z7251 u92 92),Z403⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5080 u78 78) u102 102),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2276 107),(R Z5510 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3465,(R (R Z6257 u16 16) u30 30),Z3465,Z3465⟩⟩,⟨⟨(R Z615 u92 92),(R Z4803 u32 32),Z7438,(R Z615 u92 92)⟩,⟨Z1466,(R (R (R Z5171 u63 63) u78 78) u102 102),Z1466,Z1466⟩,⟨(R u113 Z2512 113),(R (R Z5627 u48 48) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,(R Z6498 u30 30),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z6592 u30 30),(R u1 Z18 1)⟩,⟨Z724,Z4827,(R Z7502 u92 92),Z724⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5203 u48 48),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z5667 u32 32) u48 48),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z174,(R Z4126 u78 78),Z6898,Z174⟩,⟨Z986,Z4924,Z7716,Z986⟩,⟨(R u45 Z1892 45),(R Z5302 u63 63),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z5791 u48 48) u102 102),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z348,(R Z4458 u60 60),Z7112,Z348⟩,⟨Z1134,(R (R Z5013 u32 32) u102 102),Z1134,Z1134⟩,⟨Z2176,(R (R Z5426 u48 48) u87 87),Z2176,Z2176⟩,⟨Z3318,Z6090,Z3318,Z3318⟩⟩,⟨⟨Z495,(R Z4751 u78 78),(R Z7308 u16 16),Z495⟩,⟨Z1315,(R (R Z5106 u78 78) u87 87),Z1315,Z1315⟩,⟨(R u109 Z2324 109),(R (R (R Z5546 u32 32) u48 48) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3524,(R Z6316 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3845,(R Z6715 u16 16),Z35⟩,⟨Z812,(R Z4849 u32 32),Z7549,Z812⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R Z5225 u32 32) u87 87),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u113 Z2614 113),(R Z5697 u63 63),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z4190,Z6942,Z194⟩,⟨(R u116 Z1019 116),(R Z4942 u32 32),(R Z7792 u30 30),(R u116 Z1019 116)⟩,⟨Z1969,(R Z5329 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R Z5840 u60 60),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4544 u60 60),(R (R Z7178 u16 16) u92 92),(R Z375 u16 16)⟩,⟨Z1152,(R Z5041 u63 63),Z1152,Z1152⟩,⟨(R u43 Z2222 43),(R Z5456 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3375,Z6154,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z545 107),(R Z4770 u87 87),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z545 107)⟩,⟨Z1352,(R (R Z5128 u32 32) u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5576 u63 63) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3561,(R Z6368 u30 30),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R Z6773 u16 16),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4875 u63 63),(R Z7602 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z5247,Z1772,Z1772⟩,⟨(R u49 Z2688 49),(R (R Z5731 u63 63) u102 102),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,(R Z4252 u63 63),(R Z6983 u30 30),Z247⟩,⟨Z1068,(R Z4966 u87 87),Z1068,Z1068⟩,⟨Z2046,Z5357,Z2046,Z2046⟩,⟨(R Z2997 u126 126),Z5972,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z391,(R Z4620 u63 63),Z7223,Z391⟩,⟨Z1213,(R Z5066 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2241 107),(R (R Z5485 u60 60) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3437,Z6218,Z3437,Z3437⟩⟩,⟨⟨Z589,Z4788,(R Z7413 u92 92),Z589⟩,⟨(R u95 Z1399 95),(R (R (R Z5149 u32 32) u78 78) u102 102),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u49 Z2496 49),(R Z5608 u32 32),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3620,Z6440,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R Z6842 u92 92),(R u65 Z128 65)⟩,⟨Z927,(R Z4906 u78 78),(R Z7657 u30 30),Z927⟩,⟨Z1850,(R Z5270 u32 32),Z1850,Z1850⟩,⟨(R u56 Z2750 56),(R (R Z5762 u32 32) u102 102),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4383 u32 32) u87 87),(R Z7054 u16 16),(R (R Z299 u78 78) u102 102)⟩,⟨Z1107,(R Z4990 u63 63),Z1107,Z1107⟩,⟨Z2093,(R (R Z5392 u48 48) u102 102),Z2093,Z2093⟩,⟨(R u109 Z3143 109),Z6032,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4708 u48 48) u63 63),(R Z7261 u30 30),(R u1 Z414 1)⟩,⟨Z1275,(R (R Z5087 u63 63) u78 78),Z1275,Z1275⟩,⟨(R u45 Z2300 45),(R (R Z5516 u48 48) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3491,(R Z6270 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u45 Z628 45),Z4807,(R (R Z7444 u30 30) u92 92),(R u45 Z628 45)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z5177 u63 63) u78 78),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u113 Z2516 113),(R Z5635 u60 60),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3679,Z6522,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z6638,(R u65 Z22 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z4831,(R Z7512 u92 92),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1601 95),Z5209,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u113 Z2556 113),(R Z5677 u60 60),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z179,(R Z4142 u78 78),Z6911,Z179⟩,⟨Z991,Z4928,(R (R Z7735 u30 30) u92 92),Z991⟩,⟨Z1944,Z5314,Z1944,Z1944⟩,⟨(R u56 Z2844 56),(R Z5804 u60 60),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4484 u102 102),(R (R Z7128 u30 30) u92 92),(R Z352 u87 87)⟩,⟨Z1138,(R (R Z5018 u32 32) u60 60),Z1138,Z1138⟩,⟨Z2198,Z5434,Z2198,Z2198⟩,⟨Z3323,Z6102,Z3323,Z3323⟩⟩,⟨⟨Z505,(R Z4755 u78 78),(R Z7320 u16 16),Z505⟩,⟨Z1322,(R (R (R Z5110 u48 48) u78 78) u87 87),Z1322,Z1322⟩,⟨(R u109 Z2328 109),(R (R Z5554 u48 48) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3533,Z6336,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z6728,(R u1 Z40 1)⟩,⟨Z822,(R Z4854 u48 48),(R Z7569 u30 30),Z822⟩,⟨(R u95 Z1659 95),(R Z5229 u87 87),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u116 Z2663 116),(R Z5708 u32 32),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4204,Z6956,(R u1 Z201 1)⟩,⟨Z1027,(R Z4949 u60 60),Z1027,Z1027⟩,⟨Z2018,(R (R Z5335 u48 48) u87 87),Z2018,Z2018⟩,⟨Z2946,(R (R Z5856 u48 48) u63 63),Z2946,Z2946⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4558 u32 32) u102 102),Z7189,(R Z379 u16 16)⟩,⟨Z1160,(R (R Z5048 u48 48) u60 60),Z1160,Z1160⟩,⟨(R u107 Z2226 107),(R Z5464 u32 32),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3392,Z6162,Z3392,Z3392⟩⟩,⟨⟨(R u107 Z554 107),(R Z4774 u32 32),(R (R Z7366 u16 16) u30 30),(R u107 Z554 107)⟩,⟨(R Z1356 u92 92),(R Z5132 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2476,Z5587,Z2476,Z2476⟩,⟨Z3574,Z6390,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z4002,Z6794,Z87⟩,⟨Z894,(R (R Z4882 u63 63) u102 102),(R Z7633 u92 92),Z894⟩,⟨Z1781,Z5252,Z1781,Z1781⟩,⟨(R u113 Z2712 113),(R Z5740 u60 60),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z267,(R Z4310 u63 63),(R Z6997 u92 92),Z267⟩,⟨(R Z1089 u87 87),(R Z4970 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u56 Z2052 56),(R Z5365 u102 102),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3031 107),Z5984,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z395,(R (R Z4632 u48 48) u102 102),Z7232,Z395⟩,⟨Z1238,(R (R Z5072 u63 63) u78 78),Z1238,Z1238⟩,⟨(R u43 Z2251 43),(R Z5493 u63 63),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3454,(R Z6234 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z593,Z4793,Z7423,Z593⟩,⟨Z1415,(R (R (R Z5154 u32 32) u60 60) u78 78),Z1415,Z1415⟩,⟨(R u49 Z2502 49),(R (R Z5612 u32 32) u48 48),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3639,(R Z6456 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,Z4074,(R Z6853 u30 30),Z149⟩,⟨Z933,(R Z4910 u78 78),Z7674,Z933⟩,⟨(R Z1862 u52 52),(R (R Z5276 u32 32) u63 63),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5768 u32 32),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z310,(R (R Z4404 u48 48) u87 87),(R Z7065 u16 16),Z310⟩,⟨(R Z1119 u30 30),(R Z4994 u102 102),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2100 u120 120),(R Z5405 u60 60),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 Z3151 109),Z6044,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z455,Z4735,Z7274,Z455⟩,⟨Z1281,(R (R Z5092 u32 32) u78 78),Z1281,Z1281⟩,⟨(R u45 Z2310 45),(R (R Z5527 u48 48) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3498,(R Z6286 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u109 Z659 109),(R Z4813 u87 87),(R Z7451 u92 92),(R u109 Z659 109)⟩,⟨(R u95 Z1496 95),(R (R (R Z5184 u48 48) u60 60) u78 78),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u113 Z2520 113),(R Z5642 u63 63),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3684,(R (R Z6536 u30 30) u92 92),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z6662,(R u65 Z26 65)⟩,⟨(R u95 Z756 95),(R Z4837 u63 63),(R Z7525 u92 92),(R u95 Z756 95)⟩,⟨(R u95 Z1608 95),(R Z5214 u102 102),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u49 Z2588 49),(R (R Z5684 u60 60) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z186,(R (R Z4160 u78 78) u102 102),(R (R Z6923 u16 16) u30 30),Z186⟩,⟨Z997,(R Z4932 u48 48),(R Z7755 u92 92),Z997⟩,⟨Z1956,Z5318,Z1956,Z1956⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z5820 u60 60) u102 102),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z357,(R Z4496 u48 48),(R Z7142 u30 30),Z357⟩,⟨Z1142,(R Z5026 u60 60),Z1142,Z1142⟩,⟨Z2202,Z5443,Z2202,Z2202⟩,⟨Z3339,Z6116,Z3339,Z3339⟩⟩,⟨⟨Z509,(R (R Z4760 u78 78) u102 102),(R Z7332 u16 16),Z509⟩,⟨Z1338,(R Z5116 u78 78),Z1338,Z1338⟩,⟨(R u45 Z2336 45),(R (R Z5560 u87 87) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3547,Z6350,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z6742,(R u1 Z44 1)⟩,⟨(R Z826 u78 78),(R (R Z4860 u32 32) u102 102),(R Z7579 u30 30),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5235,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u116 Z2670 116),(R (R Z5712 u32 32) u48 48),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4216 u32 32),Z6965,(R u65 Z226 65)⟩,⟨(R Z1036 u92 92),Z4954,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2026,(R Z5344 u102 102),Z2026,Z2026⟩,⟨Z2976,Z5943,Z2976,Z2976⟩⟩,⟨⟨Z383,(R Z4566 u32 32),(R Z7193 u30 30),Z383⟩,⟨(R Z1173 u31 31),(R Z5058 u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u107 Z2232 107),(R (R Z5468 u32 32) u48 48),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3399,Z6182,Z3399,Z3399⟩⟩,⟨⟨Z565,Z4778,(R Z7379 u16 16),Z565⟩,⟨Z1362,(R (R Z5138 u32 32) u78 78),Z1362,Z1362⟩,⟨(R Z2484 u128 128),(R Z5595 u60 60),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3585,Z6406,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4020 u102 102),(R Z6809 u30 30),(R u1 Z100 1)⟩,⟨Z907,(R Z4889 u48 48),Z7641,Z907⟩,⟨(R u107 Z1815 107),(R Z5258 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),(R (R Z5751 u60 60) u63 63),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z273,Z4344,(R Z7006 u30 30),Z273⟩,⟨(R Z1094 u87 87),(R (R Z4974 u48 48) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u56 Z2059 56),(R (R Z5374 u32 32) u102 102),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3042 107),(R Z5994 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z399,(R Z4656 u48 48),Z7242,Z399⟩,⟨(R Z1248 u87 87),(R Z5076 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2272 107),(R (R Z5500 u48 48) u60 60),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3460,(R Z6244 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z609,(R Z4799 u87 87),Z7430,Z609⟩,⟨(R Z1434 u32 32),(R (R Z5162 u60 60) u78 78),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2508 113),(R Z5620 u48 48),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3654,Z6478,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,Z4096,Z6870,Z160⟩,⟨Z957,(R Z4914 u78 78),(R Z7691 u92 92),Z957⟩,⟨(R u116 Z1873 116),(R Z5286 u102 102),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨Z2787,(R (R Z5774 u32 32) u48 48),Z2787,Z2787⟩⟩,⟨⟨Z323,(R Z4430 u32 32),(R Z7085 u92 92),Z323⟩,⟨Z1125,(R Z5001 u63 63),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5418 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6058,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z472,Z4739,(R Z7293 u16 16),Z472⟩,⟨Z1302,(R Z5096 u78 78),Z1302,Z1302⟩,⟨(R u109 Z2315 109),(R Z5536 u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3505,Z6298,Z3505,Z3505⟩⟩,⟨⟨(R Z665 u78 78),(R Z4817 u87 87),(R Z7458 u30 30),(R Z665 u78 78)⟩,⟨(R u95 Z1506 95),(R Z5194 u87 87),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u49 Z2528 49),(R Z5653 u32 32),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,(R Z6562 u92 92),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z6588 u30 30),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4823 u60 60) u87 87),Z7486,(R (R Z695 u16 16) u30 30)⟩,⟨Z1550,Z5199,Z1550,Z1550⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z5664 u32 32) u102 102),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z166,(R Z4120 u63 63),(R Z6892 u30 30),Z166⟩,⟨(R Z983 u87 87),Z4921,(R Z7702 u30 30),(R Z983 u87 87)⟩,⟨(R u116 Z1882 116),(R Z5297 u63 63),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R (R Z5787 u32 32) u60 60) u63 63),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z335,Z4446,Z7107,Z335⟩,⟨Z1131,(R Z5009 u60 60),Z1131,Z1131⟩,⟨Z2172,(R (R Z5423 u87 87) u102 102),Z2172,Z2172⟩,⟨(R u95 Z3255 95),Z6078,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z485,(R Z4746 u48 48),(R Z7301 u16 16),Z485⟩,⟨Z1309,(R (R Z5103 u78 78) u87 87),Z1309,Z1309⟩,⟨(R u109 Z2321 109),(R (R (R Z5543 u32 32) u87 87) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3519,(R Z6312 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z6696,(R u65 Z31 65)⟩,⟨Z809,(R Z4844 u48 48),(R Z7536 u30 30),Z809⟩,⟨(R u95 (R Z1619 u87 87) 95),(R Z5221 u63 63),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z5692 u63 63),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z191,(R (R Z4172 u48 48) u78 78),Z6933,Z191⟩,⟨(R Z1014 u52 52),Z4939,(R Z7783 u30 30),(R Z1014 u52 52)⟩,⟨Z1966,(R Z5326 u63 63),Z1966,Z1966⟩,⟨(R u49 Z2902 49),(R (R (R Z5829 u48 48) u60 60) u102 102),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,Z4528,(R Z7173 u16 16),Z366⟩,⟨Z1147,(R (R Z5035 u63 63) u102 102),Z1147,Z1147⟩,⟨(R u43 Z2213 43),(R Z5451 u60 60),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3359,Z6126,Z3359,Z3359⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4767 u63 63) u78 78),(R (R Z7343 u16 16) u92 92),(R u43 Z522 43)⟩,⟨Z1343,(R (R Z5124 u60 60) u78 78),Z1343,Z1343⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R Z5571 u63 63) u87 87),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,⟨Z3557,(R Z6362 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z6767 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4867 u32 32) u63 63),(R Z7595 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5242 u48 48),Z1754,Z1754⟩,⟨(R (R u116 Z2679 116) u120 120),(R Z5724 u63 63),(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4234 u48 48),(R Z6973 u30 30),(R u65 Z237 65)⟩,⟨Z1064,(R Z4961 u48 48),Z1064,Z1064⟩,⟨Z2041,Z5352,Z2041,Z2041⟩,⟨(R Z2994 u126 126),(R Z5966 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z388,(R (R Z4580 u32 32) u60 60),(R Z7206 u30 30),Z388⟩,⟨Z1207,(R (R Z5063 u32 32) u78 78),Z1207,Z1207⟩,⟨(R u107 Z2238 107),(R Z5480 u63 63),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3432,(R Z6199 u30 30),Z3432,Z3432⟩⟩,⟨⟨(R Z586 u16 16),(R Z4785 u87 87),Z7405,(R Z586 u16 16)⟩,⟨(R Z1385 u31 31),(R (R Z5145 u60 60) u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u49 Z2492 49),(R Z5603 u48 48),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3595,Z6434,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4040 u60 60),Z6825,(R u65 Z125 65)⟩,⟨Z923,(R (R Z4902 u60 60) u63 63),(R Z7653 u30 30),Z923⟩,⟨Z1833,(R Z5267 u63 63),Z1833,Z1833⟩,⟨Z2734,(R (R Z5758 u32 32) u60 60),Z2734,Z2734⟩⟩,⟨⟨(R Z296 u102 102),(R Z4374 u87 87),(R Z7037 u16 16),(R Z296 u102 102)⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨Z2080,(R (R Z5381 u32 32) u63 63),Z2080,Z2080⟩,⟨(R (R Z3101 u92 92) u128 128),Z6018,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z404,(R Z4692 u63 63),(R Z7253 u92 92),Z404⟩,⟨(R Z1253 u120 120),(R Z5081 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2277 107),(R (R Z5511 u32 32) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3467,(R (R Z6258 u16 16) u30 30),Z3467,Z3467⟩⟩,⟨⟨(R Z616 u92 92),Z4804,Z7440,(R Z616 u92 92)⟩,⟨Z1483,(R Z5172 u78 78),Z1483,Z1483⟩,⟨(R u113 Z2513 113),(R (R Z5629 u60 60) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3674,Z6506,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z6593 u30 30),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4828 u32 32),(R Z7503 u30 30),(R Z746 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5205 u60 60),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2553 113),(R (R Z5669 u32 32) u60 60),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,(R Z4128 u78 78),(R Z6901 u16 16),Z175⟩,⟨(R Z988 u87 87),Z4925,Z7728,(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5304 u48 48) u60 60),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2839 u87 87),(R (R Z5793 u60 60) u102 102),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4468 u63 63),Z7114,(R Z349 u87 87)⟩,⟨Z1135,(R Z5014 u32 32),Z1135,Z1135⟩,⟨Z2177,(R (R Z5428 u60 60) u87 87),Z2177,Z2177⟩,⟨Z3320,Z6092,Z3320,Z3320⟩⟩,⟨⟨Z499,(R Z4752 u78 78),(R (R Z7310 u16 16) u92 92),Z499⟩,⟨Z1316,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2325 109),(R (R (R Z5548 u32 32) u60 60) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3525,Z6322,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z6719,(R u1 Z36 1)⟩,⟨Z813,Z4850,Z7553,Z813⟩,⟨(R u95 (R Z1624 u87 87) 95),(R Z5226 u87 87),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u113 Z2616 113),(R (R Z5699 u48 48) u60 60),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,Z6947,(R u1 Z195 1)⟩,⟨Z1021,(R Z4944 u102 102),Z7819,Z1021⟩,⟨Z1996,(R (R Z5330 u32 32) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2934 113),(R Z5842 u63 63),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z376,(R Z4552 u63 63),(R (R Z7179 u16 16) u30 30),Z376⟩,⟨Z1154,(R Z5042 u48 48),Z1154,Z1154⟩,⟨(R u43 Z2223 43),Z5458,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3378,Z6156,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z547 107),Z4771,(R (R Z7356 u16 16) u92 92),(R u107 Z547 107)⟩,⟨Z1353,(R Z5129 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5578 u48 48) u60 60) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3566,Z6374,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R Z6775 u16 16),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4876 u102 102),Z7612,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1778 u102 102),(R Z5248 u32 32),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2694 49),(R Z5735 u60 60),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z261,Z4270,Z6988,Z261⟩,⟨Z1076,(R Z4967 u87 87),Z1076,Z1076⟩,⟨Z2048,(R Z5358 u48 48),Z2048,Z2048⟩,⟨(R Z2998 u126 126),Z5974,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z392,(R Z4624 u102 102),Z7227,Z392⟩,⟨(R u56 Z1217 56),(R Z5067 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2242,(R (R Z5487 u63 63) u102 102),Z2242,Z2242⟩,⟨Z3439,Z6220,Z3439,Z3439⟩⟩,⟨⟨(R Z590 u16 16),(R Z4789 u32 32),(R Z7414 u30 30),(R Z590 u16 16)⟩,⟨Z1401,(R (R Z5150 u32 32) u78 78),Z1401,Z1401⟩,⟨(R u49 Z2497 49),(R (R Z5609 u32 32) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3632,Z6442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R Z6849 u30 30),(R u65 Z130 65)⟩,⟨Z930,(R (R Z4907 u78 78) u87 87),(R Z7658 u30 30),Z930⟩,⟨Z1852,(R Z5271 u32 32),Z1852,Z1852⟩,⟨(R u62 Z2754 62),(R (R (R Z5763 u32 32) u48 48) u102 102),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z300,(R Z4398 u87 87),(R Z7056 u16 16),Z300⟩,⟨Z1108,Z4991,Z1108,Z1108⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5394 u60 60) u102 102),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u109 Z3145 109),Z6034,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4728 u60 60) u63 63),(R Z7262 u30 30),(R u65 Z434 65)⟩,⟨Z1276,(R (R Z5088 u78 78) u87 87),Z1276,Z1276⟩,⟨(R u45 Z2301 45),(R (R Z5518 u60 60) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3493,(R Z6278 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u45 Z634 45),(R Z4808 u48 48),(R Z7447 u92 92),(R u45 Z634 45)⟩,⟨(R u95 Z1493 95),(R (R Z5178 u48 48) u78 78),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u113 Z2517 113),(R Z5637 u63 63),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,Z6526,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z6640,(R u65 Z23 65)⟩,⟨Z752,Z4832,(R Z7513 u30 30),Z752⟩,⟨(R u95 Z1602 95),Z5211,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u113 Z2557 113),(R Z5679 u63 63),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,(R Z4144 u78 78),Z6913,Z181⟩,⟨Z992,(R Z4929 u102 102),(R (R Z7737 u30 30) u92 92),Z992⟩,⟨Z1949,Z5315,Z1949,Z1949⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z5806 u63 63),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z353,Z4488,(R Z7134 u92 92),Z353⟩,⟨Z1139,(R (R Z5020 u32 32) u63 63),Z1139,Z1139⟩,⟨Z2199,Z5436,Z2199,Z2199⟩,⟨Z3324,Z6110,Z3324,Z3324⟩⟩,⟨⟨(R Z506 u78 78),(R Z4756 u78 78),(R (R Z7323 u16 16) u30 30),(R Z506 u78 78)⟩,⟨Z1323,(R (R (R Z5112 u60 60) u78 78) u87 87),Z1323,Z1323⟩,⟨Z2329,(R (R Z5556 u60 60) u87 87),Z2329,Z2329⟩,⟨Z3540,Z6338,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z6732 u16 16),(R u1 Z41 1)⟩,⟨Z823,(R Z4856 u60 60),Z7574,Z823⟩,⟨Z1665,(R (R Z5230 u48 48) u87 87),Z1665,Z1665⟩,⟨(R u116 Z2664 116),(R (R Z5709 u32 32) u102 102),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R u1 Z206 1),Z4206,Z6959,(R u1 Z206 1)⟩,⟨(R u116 Z1028 116),(R Z4951 u63 63),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2020,(R (R Z5337 u60 60) u87 87),Z2020,Z2020⟩,⟨(R u62 Z2965 62),(R (R Z5861 u60 60) u63 63),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z380,(R (R Z4560 u32 32) u102 102),Z7190,Z380⟩,⟨Z1161,(R (R Z5050 u48 48) u63 63),Z1161,Z1161⟩,⟨(R u107 Z2228 107),(R (R Z5465 u32 32) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3393,(R Z6170 u16 16),Z3393,Z3393⟩⟩,⟨⟨(R u107 Z556 107),Z4775,(R (R Z7367 u16 16) u30 30),(R u107 Z556 107)⟩,⟨(R Z1357 u92 92),(R (R Z5133 u48 48) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2479,(R Z5588 u32 32),Z2479,Z2479⟩,⟨Z3575,Z6392,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z4004,(R Z6796 u92 92),Z88⟩,⟨Z904,Z4883,(R Z7634 u30 30),Z904⟩,⟨(R Z1782 u102 102),(R Z5253 u48 48),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2713 113),(R Z5742 u63 63),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z268,(R Z4330 u32 32),(R Z7002 u30 30),Z268⟩,⟨(R Z1090 u87 87),(R (R Z4971 u87 87) u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2053,Z5367,Z2053,Z2053⟩,⟨(R u107 Z3033 107),Z5986,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z396,(R (R Z4640 u60 60) u102 102),Z7234,Z396⟩,⟨Z1239,(R Z5073 u78 78),Z1239,Z1239⟩,⟨(R u107 Z2269 107),(R Z5494 u48 48),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3455,(R Z6238 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z596,(R Z4794 u48 48),(R Z7424 u92 92),Z596⟩,⟨Z1416,(R (R (R Z5156 u32 32) u63 63) u78 78),Z1416,Z1416⟩,⟨(R u49 Z2505 49),(R (R Z5614 u32 32) u60 60),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3641,(R Z6457 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z151,(R Z4082 u32 32),Z6863,Z151⟩,⟨Z934,(R (R Z4911 u32 32) u78 78),Z7682,Z934⟩,⟨(R Z1863 u52 52),(R Z5282 u60 60),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5769 u32 32) u48 48),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z320,(R (R Z4418 u63 63) u87 87),Z7070,Z320⟩,⟨Z1122,Z4996,Z1122,Z1122⟩,⟨(R (R Z2101 u102 102) u120 120),(R (R Z5409 u48 48) u60 60),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R Z3153 u126 126),Z6048,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z459,Z4736,Z7279,Z459⟩,⟨Z1284,(R Z5093 u78 78),Z1284,Z1284⟩,⟨(R u45 Z2311 45),(R (R Z5529 u60 60) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3500,(R Z6287 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u109 Z660 109),(R Z4814 u87 87),(R Z7454 u30 30),(R u109 Z660 109)⟩,⟨Z1497,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1497,Z1497⟩,⟨(R u113 Z2521 113),(R (R Z5644 u48 48) u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3688,(R Z6542 u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,Z6664,(R u65 Z27 65)⟩,⟨(R u95 Z758 95),(R Z4839 u32 32),(R Z7527 u92 92),(R u95 Z758 95)⟩,⟨(R u95 Z1610 95),Z5215,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u49 Z2590 49),(R (R Z5686 u63 63) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z187,(R Z4164 u78 78),(R Z6925 u16 16),Z187⟩,⟨Z1000,(R Z4934 u60 60),(R Z7764 u92 92),Z1000⟩,⟨Z1959,(R Z5319 u102 102),Z1959,Z1959⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z5822 u63 63) u102 102),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z359,(R Z4504 u60 60),Z7154,Z359⟩,⟨Z1143,(R Z5028 u63 63),Z1143,Z1143⟩,⟨Z2203,Z5445,Z2203,Z2203⟩,⟨Z3351,Z6118,Z3351,Z3351⟩⟩,⟨⟨(R Z510 u78 78),(R Z4761 u78 78),(R (R Z7333 u16 16) u92 92),(R Z510 u78 78)⟩,⟨Z1339,(R (R Z5117 u32 32) u78 78),Z1339,Z1339⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z5561 u48 48) u87 87) u102 102),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3548,Z6352,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z6755 u30 30),(R u1 Z45 1)⟩,⟨(R Z827 u78 78),(R Z4861 u32 32),Z7584,(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5236,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u116 Z2674 116),(R (R Z5714 u32 32) u60 60),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z227 65),Z4220,Z6967,(R u65 Z227 65)⟩,⟨Z1042,Z4955,Z1042,Z1042⟩,⟨Z2028,Z5346,Z2028,Z2028⟩,⟨Z2986,Z5956,Z2986,Z2986⟩⟩,⟨⟨Z384,(R Z4568 u32 32),Z7196,Z384⟩,⟨Z1201,(R (R Z5059 u78 78) u87 87),Z1201,Z1201⟩,⟨(R u107 Z2233 107),(R (R Z5470 u32 32) u60 60),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,Z6186,Z3412,Z3412⟩⟩,⟨⟨Z568,(R Z4779 u48 48),(R Z7381 u16 16),Z568⟩,⟨Z1364,(R Z5139 u78 78),Z1364,Z1364⟩,⟨(R Z2485 u128 128),(R Z5597 u63 63),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3589,(R Z6410 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,Z6812,(R u65 Z115 65)⟩,⟨Z908,(R Z4891 u60 60),(R (R Z7643 u30 30) u92 92),Z908⟩,⟨(R u107 Z1818 107),(R Z5260 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R (R Z5753 u32 32) u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,(R Z4350 u48 48),(R Z7007 u30 30),Z276⟩,⟨Z1095,(R (R Z4976 u60 60) u87 87),Z1095,Z1095⟩,⟨(R u56 Z2061 56),(R Z5375 u32 32),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3044 107),(R Z5996 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z400,(R Z4664 u60 60),Z7244,Z400⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5077 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2273 107),(R (R Z5502 u48 48) u63 63),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3462,(R Z6248 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R Z612 u92 92),Z4800,Z7432,(R Z612 u92 92)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5164 u63 63) u78 78),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u113 Z2509 113),(R Z5622 u60 60),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,Z6484,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z6871,Z161⟩,⟨Z958,(R Z4915 u78 78),(R Z7693 u92 92),Z958⟩,⟨(R u116 Z1875 116),(R (R Z5289 u60 60) u102 102),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u56 Z2797 56),(R (R Z5776 u32 32) u60 60),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z328,(R Z4432 u32 32),(R Z7086 u30 30),Z328⟩,⟨Z1126,(R Z5002 u32 32),Z1126,Z1126⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5419 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 (R u62 Z3172 62) 64),(R Z6066 u30 30),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z475,Z4740,(R Z7295 u16 16),Z475⟩,⟨Z1304,(R (R Z5097 u48 48) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2316 109),(R (R Z5537 u48 48) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3506,Z6300,Z3506,Z3506⟩⟩,⟨⟨Z676,(R (R Z4818 u87 87) u102 102),(R Z7459 u30 30),Z676⟩,⟨(R u95 Z1507 95),Z5195,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u49 Z2529 49),(R Z5658 u48 48),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3712,(R Z6574 u30 30),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z6589 u30 30),(R u1 Z9 1)⟩,⟨(R Z696 u30 30),(R (R Z4825 u63 63) u87 87),(R Z7491 u92 92),(R Z696 u30 30)⟩,⟨Z1556,(R Z5200 u102 102),Z1556,Z1556⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z5665 u32 32),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z167,(R Z4122 u78 78),Z6895,Z167⟩,⟨(R Z984 u87 87),Z4922,(R Z7703 u30 30),(R Z984 u87 87)⟩,⟨Z1885,(R Z5298 u48 48),Z1885,Z1885⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z5789 u102 102),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z341,(R Z4450 u48 48),(R Z7108 u92 92),Z341⟩,⟨Z1132,(R Z5011 u63 63),Z1132,Z1132⟩,⟨Z2174,(R Z5424 u87 87),Z2174,Z2174⟩,⟨(R Z3258 u128 128),Z6086,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z488,(R Z4748 u60 60),(R Z7303 u16 16),Z488⟩,⟨Z1310,(R (R Z5104 u78 78) u87 87),Z1310,Z1310⟩,⟨(R u109 Z2322 109),(R (R Z5544 u32 32) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3521,(R Z6313 u30 30),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z6702,(R u65 Z32 65)⟩,⟨Z810,(R Z4846 u60 60),(R Z7537 u30 30),Z810⟩,⟨(R u95 (R Z1620 u87 87) 95),(R Z5222 u87 87),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z5693 u48 48),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z192,(R (R Z4180 u60 60) u78 78),Z6934,Z192⟩,⟨Z1016,Z4940,(R Z7784 u30 30),Z1016⟩,⟨Z1967,(R Z5327 u87 87),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R (R Z5831 u48 48) u63 63) u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z369,(R Z4534 u48 48),(R Z7176 u16 16),Z369⟩,⟨Z1149,Z5036,Z1149,Z1149⟩,⟨(R u43 Z2214 43),(R Z5453 u63 63),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3372,(R Z6130 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u43 Z531 43),Z4768,(R (R Z7344 u16 16) u30 30),(R u43 Z531 43)⟩,⟨Z1350,(R (R Z5126 u63 63) u78 78),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5572 u48 48) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3559,(R Z6364 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R (R Z6769 u16 16) u92 92),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4868 u102 102),(R Z7599 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z5244 u60 60),Z1755,Z1755⟩,⟨(R (R u116 Z2680 116) u120 120),(R Z5726 u102 102),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4236 u48 48),Z6976,(R u65 Z239 65)⟩,⟨Z1065,(R Z4963 u60 60),Z1065,Z1065⟩,⟨Z2043,(R Z5353 u32 32),Z2043,Z2043⟩,⟨(R Z2995 u126 126),(R Z5968 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z389,(R (R Z4586 u32 32) u63 63),Z7209,Z389⟩,⟨(R u56 Z1208 56),(R Z5064 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u107 Z2239 107),(R Z5482 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3433,Z6206,Z3433,Z3433⟩⟩,⟨⟨(R Z587 u16 16),Z4786,Z7411,(R Z587 u16 16)⟩,⟨(R u95 Z1397 95),(R (R Z5147 u63 63) u78 78),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u49 Z2493 49),(R Z5605 u60 60),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3596,Z6436,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4048 u63 63),Z6833,(R u65 Z126 65)⟩,⟨Z924,(R Z4904 u78 78),(R Z7654 u30 30),Z924⟩,⟨Z1837,(R Z5268 u32 32),Z1837,Z1837⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z5760 u32 32) u63 63),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4380 u87 87),(R Z7044 u30 30),(R (R Z297 u78 78) u102 102)⟩,⟨Z1102,(R Z4986 u48 48),Z1102,Z1102⟩,⟨Z2082,(R Z5387 u60 60),Z2082,Z2082⟩,⟨Z3105,Z6020,Z3105,Z3105⟩⟩,⟨⟨Z405,(R (R Z4700 u48 48) u60 60),(R Z7254 u92 92),Z405⟩,⟨Z1254,(R (R Z5083 u48 48) u78 78),Z1254,Z1254⟩,⟨(R u107 Z2278 107),(R (R Z5513 u87 87) u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3488,(R (R Z6260 u16 16) u30 30),Z3488,Z3488⟩⟩,⟨⟨(R Z617 u92 92),(R Z4805 u102 102),Z7441,(R Z617 u92 92)⟩,⟨Z1484,(R (R Z5173 u48 48) u78 78),Z1484,Z1484⟩,⟨(R u113 Z2514 113),(R (R Z5631 u63 63) u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3675,Z6510,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z6594 u30 30),(R u65 Z20 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4829,Z7506,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5207 u63 63),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2554 113),(R (R Z5671 u32 32) u63 63),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,(R Z4138 u78 78),Z6905,Z176⟩,⟨Z989,Z4926,Z7730,Z989⟩,⟨(R u109 Z1931 109),(R (R Z5306 u48 48) u63 63),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z5795 u63 63) u102 102),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4474 u32 32),(R Z7119 u30 30),(R Z350 u87 87)⟩,⟨Z1136,(R Z5015 u32 32),Z1136,Z1136⟩,⟨Z2178,(R (R Z5430 u63 63) u87 87),Z2178,Z2178⟩,⟨Z3321,Z6094,Z3321,Z3321⟩⟩,⟨⟨Z500,(R Z4753 u78 78),(R (R Z7311 u16 16) u30 30),Z500⟩,⟨Z1317,(R (R Z5108 u78 78) u87 87),Z1317,Z1317⟩,⟨(R u109 Z2326 109),(R (R (R Z5550 u32 32) u63 63) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,Z6328,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R Z6722 u30 30),(R u1 Z38 1)⟩,⟨Z820,(R Z4851 u102 102),Z7554,Z820⟩,⟨(R u95 Z1653 95),(R (R Z5227 u87 87) u102 102),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2617 113),(R (R Z5701 u48 48) u63 63),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4198 u87 87),(R Z6950 u30 30),(R u1 Z199 1)⟩,⟨(R u116 Z1022 116),Z4946,Z7827,(R u116 Z1022 116)⟩,⟨Z2006,(R Z5331 u87 87),Z2006,Z2006⟩,⟨(R u113 Z2937 113),(R (R Z5851 u60 60) u63 63),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4554 u32 32),(R Z7184 u16 16),(R Z377 u16 16)⟩,⟨Z1155,(R Z5044 u60 60),Z1155,Z1155⟩,⟨(R u43 Z2224 43),(R Z5459 u48 48),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3382,Z6158,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z548 107),Z4772,(R (R Z7358 u16 16) u92 92),(R u107 Z548 107)⟩,⟨(R Z1354 u92 92),(R (R Z5130 u78 78) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z5580 u48 48) u63 63) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3569,Z6378,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R Z6783 u92 92),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4877 u102 102),Z7619,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1779 u102 102),(R Z5250 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2700 49),(R Z5737 u63 63),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z262,(R Z4276 u32 32),Z6990,Z262⟩,⟨Z1077,(R Z4968 u87 87),Z1077,Z1077⟩,⟨Z2049,(R Z5360 u60 60),Z2049,Z2049⟩,⟨Z2999,Z5978,Z2999,Z2999⟩⟩,⟨⟨Z393,(R Z4626 u102 102),(R Z7228 u92 92),Z393⟩,⟨(R u56 Z1220 56),(R (R Z5068 u48 48) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2244 43),(R Z5489 u48 48),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3451,Z6222,Z3451,Z3451⟩⟩,⟨⟨(R Z591 u16 16),Z4790,Z7419,(R Z591 u16 16)⟩,⟨(R u95 Z1403 95),(R (R Z5151 u32 32) u78 78),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u49 Z2499 49),(R Z5610 u32 32),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3635,Z6450,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z4059,(R Z6850 u30 30),Z139⟩,⟨Z931,(R Z4908 u78 78),Z7667,Z931⟩,⟨(R Z1858 u52 52),(R (R Z5272 u32 32) u48 48),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z5765 u32 32) u60 60) u102 102),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z308,(R Z4400 u87 87),(R (R Z7059 u16 16) u30 30),Z308⟩,⟨Z1111,(R Z4992 u32 32),Z1111,Z1111⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5396 u63 63) u102 102),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u109 Z3147 109),Z6036,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4733 u78 78),(R Z7263 u30 30),(R u65 Z437 65)⟩,⟨Z1278,(R Z5090 u78 78),Z1278,Z1278⟩,⟨(R u45 Z2303 45),(R (R Z5520 u63 63) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3495,(R Z6282 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u45 Z637 45),(R Z4810 u60 60),(R Z7449 u92 92),(R u45 Z637 45)⟩,⟨(R u95 Z1494 95),(R (R Z5180 u60 60) u78 78),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u113 Z2518 113),(R Z5638 u48 48),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3682,(R (R Z6533 u30 30) u92 92),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z6642,(R u65 Z24 65)⟩,⟨(R u95 Z753 95),(R Z4833 u48 48),Z7518,(R u95 Z753 95)⟩,⟨(R u95 Z1604 95),(R Z5212 u32 32),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2558 113),(R Z5681 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z184,(R (R Z4150 u32 32) u78 78),Z6914,Z184⟩,⟨Z994,Z4930,(R (R Z7738 u30 30) u92 92),Z994⟩,⟨Z1950,Z5316,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R Z5815 u60 60) u63 63),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z354,Z4490,(R Z7139 u30 30),Z354⟩,⟨Z1140,(R Z5021 u102 102),Z1140,Z1140⟩,⟨Z2200,(R Z5438 u48 48),Z2200,Z2200⟩,⟨Z3325,Z6112,Z3325,Z3325⟩⟩,⟨⟨(R Z507 u78 78),(R Z4757 u78 78),(R Z7328 u16 16),(R Z507 u78 78)⟩,⟨Z1327,(R (R (R Z5114 u63 63) u78 78) u87 87),Z1327,Z1327⟩,⟨(R u45 Z2334 45),(R (R Z5558 u63 63) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,Z6340,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z6736,(R u1 Z42 1)⟩,⟨(R Z824 u78 78),(R Z4858 u63 63),Z7576,(R Z824 u78 78)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5232 u60 60) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u116 Z2668 116),(R Z5710 u32 32),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R Z6961 u92 92),(R u65 Z221 65)⟩,⟨(R u116 Z1031 116),(R Z4952 u87 87),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2021,(R (R Z5339 u63 63) u87 87),Z2021,Z2021⟩,⟨(R Z2970 u60 60),(R (R (R Z5867 u48 48) u60 60) u63 63),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z381,(R Z4562 u32 32),Z7191,Z381⟩,⟨Z1164,(R (R Z5055 u60 60) u63 63),Z1164,Z1164⟩,⟨(R u107 Z2229 107),(R Z5466 u32 32),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3394,Z6174,Z3394,Z3394⟩⟩,⟨⟨(R u107 Z558 107),(R Z4776 u102 102),(R (R Z7368 u16 16) u30 30),(R u107 Z558 107)⟩,⟨(R Z1359 u92 92),(R (R Z5135 u60 60) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2482 u128 128),(R Z5590 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3581,Z6394,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4010 u32 32),(R Z6797 u30 30),(R u1 Z89 1)⟩,⟨Z905,(R Z4886 u60 60),Z7636,Z905⟩,⟨Z1784,(R Z5255 u60 60),Z1784,Z1784⟩,⟨(R u113 Z2714 113),(R (R Z5744 u48 48) u60 60),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,(R Z4332 u32 32),(R Z7003 u30 30),Z270⟩,⟨(R Z1091 u87 87),(R Z4972 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u56 Z2055 56),(R Z5368 u48 48),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3035 107),(R Z5990 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z397,(R (R Z4648 u63 63) u102 102),(R Z7238 u92 92),Z397⟩,⟨Z1241,(R (R Z5074 u78 78) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2270 107),(R Z5496 u60 60),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3456,(R Z6240 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z602,(R Z4796 u60 60),(R Z7425 u30 30),Z602⟩,⟨Z1421,(R Z5159 u78 78),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R (R Z5616 u32 32) u63 63),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3652,(R Z6458 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z158,(R Z4084 u32 32),Z6865,Z158⟩,⟨Z936,(R Z4912 u78 78),Z7683,Z936⟩,⟨Z1864,(R Z5284 u63 63),Z1864,Z1864⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z5771 u32 32) u60 60),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z321,(R (R Z4420 u63 63) u87 87),(R Z7073 u30 30),Z321⟩,⟨Z1123,(R Z4997 u48 48),Z1123,Z1123⟩,⟨Z2102,(R (R Z5411 u48 48) u63 63),Z2102,Z2102⟩,⟨(R u64 (R u62 Z3159 62) 64),Z6050,(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩,⟨⟨Z460,(R Z4737 u87 87),Z7287,Z460⟩,⟨Z1287,(R (R Z5094 u78 78) u102 102),Z1287,Z1287⟩,⟨(R u45 Z2312 45),(R (R Z5531 u63 63) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3501,Z6294,Z3501,Z3501⟩⟩,⟨⟨(R u109 Z663 109),(R Z4815 u87 87),(R Z7455 u30 30),(R u109 Z663 109)⟩,⟨(R u95 Z1503 95),(R (R (R Z5191 u60 60) u63 63) u78 78),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨Z2522,(R (R Z5646 u48 48) u63 63),Z2522,Z2522⟩,⟨Z3707,(R Z6554 u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z6690,(R u65 Z28 65)⟩,⟨(R u95 Z767 95),(R Z4841 u102 102),(R Z7529 u92 92),(R u95 Z767 95)⟩,⟨(R u95 Z1611 95),Z5216,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u49 Z2591 49),Z5687,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z188,(R Z4166 u78 78),(R Z6926 u16 16),Z188⟩,⟨Z1001,(R Z4936 u63 63),(R Z7766 u92 92),Z1001⟩,⟨Z1962,Z5321,Z1962,Z1962⟩,⟨(R u56 Z2856 56),(R (R Z5823 u48 48) u102 102),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z360,(R Z4512 u63 63),Z7155,Z360⟩,⟨Z1144,(R Z5030 u102 102),Z1144,Z1144⟩,⟨Z2204,(R Z5446 u102 102),Z2204,Z2204⟩,⟨Z3352,Z6120,Z3352,Z3352⟩⟩,⟨⟨(R Z511 u78 78),(R Z4762 u78 78),(R (R Z7334 u16 16) u30 30),(R Z511 u78 78)⟩,⟨Z1340,(R Z5118 u78 78),Z1340,Z1340⟩,⟨(R u45 Z2338 45),(R (R (R Z5563 u60 60) u87 87) u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3550,Z6354,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z6757,(R u65 Z62 65)⟩,⟨(R Z829 u78 78),(R Z4862 u32 32),Z7586,(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5237 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R u116 Z2675 116) u120 120),(R (R Z5716 u32 32) u63 63),(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4224 u102 102),Z6969,(R u65 Z231 65)⟩,⟨Z1044,(R Z4956 u32 32),Z1044,Z1044⟩,⟨Z2029,(R Z5347 u48 48),Z2029,Z2029⟩,⟨Z2987,Z5958,Z2987,Z2987⟩⟩,⟨⟨Z385,(R (R Z4570 u32 32) u48 48),Z7198,Z385⟩,⟨Z1202,(R Z5060 u78 78),Z1202,Z1202⟩,⟨(R u107 Z2234 107),(R (R Z5472 u32 32) u63 63),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3415,Z6190,Z3415,Z3415⟩⟩,⟨⟨Z573,(R Z4781 u60 60),(R Z7384 u16 16),Z573⟩,⟨(R Z1381 u31 31),(R (R Z5140 u78 78) u102 102),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R Z2486 u128 128),(R Z5598 u32 32),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3591,(R Z6414 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R Z6819 u92 92),(R u65 Z116 65)⟩,⟨Z920,(R Z4893 u63 63),(R Z7646 u92 92),Z920⟩,⟨(R u107 Z1819 107),Z5262,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z5754 u32 32),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,(R Z4352 u48 48),Z7018,Z285⟩,⟨Z1096,(R (R Z4978 u63 63) u87 87),Z1096,Z1096⟩,⟨Z2062,(R Z5376 u32 32),Z2062,Z2062⟩,⟨Z3047,Z6002,Z3047,Z3047⟩⟩,⟨⟨Z401,(R Z4672 u63 63),Z7246,Z401⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5078 u32 32) u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2274 107),(R (R Z5507 u60 60) u63 63),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3463,(R Z6250 u16 16),Z3463,Z3463⟩⟩,⟨⟨Z613,Z4801,(R Z7434 u92 92),Z613⟩,⟨(R Z1437 u60 60),(R (R Z5166 u78 78) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2510 113),(R Z5624 u63 63),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3658,(R Z6494 u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z162,(R Z4102 u48 48),Z6872,Z162⟩,⟨Z959,(R (R Z4916 u48 48) u78 78),(R Z7694 u92 92),Z959⟩,⟨Z1876,(R (R Z5291 u63 63) u102 102),Z1876,Z1876⟩,⟨Z2827,(R (R Z5778 u32 32) u63 63),Z2827,Z2827⟩⟩,⟨⟨Z330,Z4434,Z7091,Z330⟩,⟨Z1127,(R Z5004 u102 102),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5420 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z6068 u30 30),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z478,(R Z4741 u32 32),(R Z7296 u16 16),Z478⟩,⟨Z1305,(R (R Z5099 u60 60) u78 78),Z1305,Z1305⟩,⟨(R u109 Z2317 109),(R (R Z5539 u60 60) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3508,Z6304,Z3508,Z3508⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4819 u87 87),Z7468,(R (R Z692 u16 16) u30 30)⟩,⟨Z1517,Z5196,Z1517,Z1517⟩,⟨(R u49 Z2530 49),(R Z5660 u60 60),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3713,(R Z6578 u30 30),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z6590 u30 30),(R u1 Z12 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4826,(R Z7492 u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5202,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z5666 u32 32),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z172,(R Z4124 u78 78),Z6897,Z172⟩,⟨(R Z985 u87 87),(R Z4923 u87 87),Z7714,(R Z985 u87 87)⟩,⟨Z1890,(R Z5300 u60 60),Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z5790 u102 102),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4452 u48 48),(R Z7109 u30 30),(R Z347 u87 87)⟩,⟨Z1133,(R Z5012 u32 32),Z1133,Z1133⟩,⟨Z2175,(R Z5425 u87 87),Z2175,Z2175⟩,⟨Z3317,Z6088,Z3317,Z3317⟩⟩,⟨⟨Z489,(R Z4750 u63 63),(R Z7307 u16 16),Z489⟩,⟨Z1311,(R (R (R Z5105 u32 32) u78 78) u87 87),Z1311,Z1311⟩,⟨(R u109 Z2323 109),(R (R Z5545 u32 32) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3522,(R Z6314 u30 30),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,Z6713,(R u65 Z34 65)⟩,⟨Z811,(R Z4848 u63 63),Z7546,Z811⟩,⟨(R u95 (R Z1622 u87 87) 95),(R Z5224 u87 87),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R u113 Z2613 113),(R Z5695 u60 60),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z193,(R (R Z4188 u63 63) u78 78),(R Z6937 u30 30),Z193⟩,⟨Z1018,Z4941,(R Z7791 u30 30),Z1018⟩,⟨Z1968,(R Z5328 u87 87),Z1968,Z1968⟩,⟨(R u113 Z2924 113),(R (R (R Z5836 u60 60) u63 63) u102 102),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z372,(R Z4536 u48 48),(R Z7177 u16 16),Z372⟩,⟨Z1151,(R Z5039 u60 60),Z1151,Z1151⟩,⟨(R u43 Z2216 43),Z5455,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3373,(R Z6134 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z542 107),Z4769,(R Z7347 u16 16),(R u107 Z542 107)⟩,⟨Z1351,(R Z5127 u78 78),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5574 u60 60) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3560,(R Z6366 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3976,(R (R Z6770 u16 16) u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4869,(R Z7601 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z5246 u63 63),Z1756,Z1756⟩,⟨Z2681,(R (R Z5729 u60 60) u102 102),Z2681,Z2681⟩⟩,⟨⟨Z244,(R Z4244 u60 60),Z6978,Z244⟩,⟨Z1067,(R Z4965 u63 63),Z1067,Z1067⟩,⟨Z2044,(R Z5355 u102 102),Z2044,Z2044⟩,⟨Z2996,Z5970,Z2996,Z2996⟩⟩,⟨⟨Z390,(R (R Z4588 u32 32) u63 63),Z7215,Z390⟩,⟨(R u56 Z1211 56),(R (R Z5065 u78 78) u102 102),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u107 Z2240 107),(R (R Z5483 u48 48) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3434,Z6210,Z3434,Z3434⟩⟩,⟨⟨(R Z588 u16 16),Z4787,Z7412,(R Z588 u16 16)⟩,⟨(R u95 Z1398 95),(R (R Z5148 u32 32) u78 78),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u49 Z2495 49),(R Z5607 u63 63),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3613,Z6438,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u78 78),(R (R Z6839 u30 30) u92 92),(R u65 Z127 65)⟩,⟨Z926,(R Z4905 u78 78),(R Z7656 u30 30),Z926⟩,⟨Z1841,(R (R Z5269 u32 32) u102 102),Z1841,Z1841⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z5761 u32 32) u102 102),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4382 u32 32) u87 87),Z7050,(R (R Z298 u78 78) u102 102)⟩,⟨Z1105,(R Z4988 u60 60),Z1105,Z1105⟩,⟨Z2084,(R Z5391 u102 102),Z2084,Z2084⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6022,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z406,(R (R Z4706 u48 48) u63 63),(R Z7255 u92 92),Z406⟩,⟨Z1255,(R (R Z5085 u60 60) u78 78),Z1255,Z1255⟩,⟨(R u45 Z2299 45),(R Z5515 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3489,(R Z6266 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u45 Z622 45),Z4806,Z7442,(R u45 Z622 45)⟩,⟨(R (R Z1489 u30 30) u31 31),(R (R Z5175 u60 60) u78 78),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u113 Z2515 113),(R Z5633 u48 48),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,Z6518,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z6630,(R u65 Z21 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4830 u102 102),Z7508,(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1599 95),(R Z5208 u87 87),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u113 Z2555 113),(R Z5675 u48 48),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,(R Z4140 u78 78),(R Z6908 u30 30),Z178⟩,⟨Z990,(R Z4927 u32 32),(R (R Z7734 u30 30) u92 92),Z990⟩,⟨(R Z1939 u102 102),(R (R Z5311 u60 60) u63 63),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2843 56),(R Z5801 u63 63),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4476 u32 32),Z7125,(R Z351 u87 87)⟩,⟨Z1137,(R (R Z5016 u32 32) u48 48),Z1137,Z1137⟩,⟨Z2180,(R Z5433 u32 32),Z2180,Z2180⟩,⟨Z3322,Z6096,Z3322,Z3322⟩⟩,⟨⟨Z501,(R (R Z4754 u78 78) u87 87),(R Z7317 u16 16),Z501⟩,⟨Z1321,(R (R Z5109 u78 78) u87 87),Z1321,Z1321⟩,⟨(R u109 Z2327 109),(R Z5553 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3531,Z6334,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z6725,(R u1 Z39 1)⟩,⟨Z821,Z4853,(R Z7568 u92 92),Z821⟩,⟨(R u95 Z1654 95),(R Z5228 u87 87),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u116 Z2662 116),(R (R Z5706 u60 60) u63 63),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R u1 Z200 1),Z4202,Z6953,(R u1 Z200 1)⟩,⟨(R u116 Z1025 116),(R Z4947 u48 48),Z7837,(R u116 Z1025 116)⟩,⟨Z2017,(R Z5333 u87 87),Z2017,Z2017⟩,⟨Z2942,(R (R Z5854 u48 48) u60 60),Z2942,Z2942⟩⟩,⟨⟨(R Z378 u16 16),(R Z4556 u32 32),(R Z7186 u16 16),(R Z378 u16 16)⟩,⟨Z1158,(R Z5046 u63 63),Z1158,Z1158⟩,⟨(R u43 Z2225 43),(R Z5461 u60 60),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3388,Z6160,Z3388,Z3388⟩⟩,⟨⟨(R u107 Z551 107),Z4773,(R (R Z7364 u16 16) u30 30),(R u107 Z551 107)⟩,⟨(R Z1355 u92 92),(R Z5131 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5585 u60 60) u63 63) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3572,Z6386,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R Z6784 u30 30),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4880 u60 60) u102 102),Z7628,Z883⟩,⟨(R Z1780 u102 102),Z5251,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2708 113),(R Z5738 u48 48),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,(R Z4296 u48 48),(R (R Z6992 u30 30) u92 92),Z263⟩,⟨Z1088,(R (R Z4969 u32 32) u87 87),Z1088,Z1088⟩,⟨Z2050,(R Z5363 u32 32),Z2050,Z2050⟩,⟨(R u107 Z3028 107),Z5982,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z394,(R Z4628 u102 102),(R Z7229 u30 30),Z394⟩,⟨(R Z1222 u32 32),(R (R Z5070 u60 60) u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2246 43),(R Z5491 u60 60),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3452,Z6226,Z3452,Z3452⟩⟩,⟨⟨Z592,(R Z4791 u102 102),Z7421,Z592⟩,⟨(R Z1410 u92 92),(R (R (R Z5152 u32 32) u48 48) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2500 49),(R Z5611 u32 32),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3637,(R Z6454 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z4070,(R Z6852 u30 30),Z141⟩,⟨Z932,(R Z4909 u78 78),Z7669,Z932⟩,⟨(R Z1861 u52 52),(R (R Z5274 u32 32) u60 60),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z5767 u32 32) u63 63) u102 102),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z309,(R (R Z4402 u48 48) u87 87),(R Z7064 u16 16),Z309⟩,⟨Z1114,Z4993,Z1114,Z1114⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z5403 u48 48),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u109 Z3150 109),(R Z6038 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4734,Z7272,(R u65 Z440 65)⟩,⟨Z1279,(R Z5091 u78 78),Z1279,Z1279⟩,⟨(R u45 Z2309 45),(R Z5526 u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3496,(R Z6284 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u109 Z657 109),(R Z4812 u63 63),(R Z7450 u92 92),(R u109 Z657 109)⟩,⟨(R u95 Z1495 95),(R (R Z5182 u63 63) u78 78),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u113 Z2519 113),(R Z5640 u60 60),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3683,(R (R Z6534 u30 30) u92 92),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z6658,(R u65 Z25 65)⟩,⟨Z755,(R Z4835 u60 60),(R (R Z7522 u30 30) u92 92),Z755⟩,⟨(R u95 Z1605 95),Z5213,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2575,(R (R Z5682 u48 48) u102 102),Z2575,Z2575⟩⟩,⟨⟨Z185,(R (R Z4152 u32 32) u78 78),(R Z6920 u16 16),Z185⟩,⟨Z995,Z4931,(R (R Z7739 u30 30) u92 92),Z995⟩,⟨Z1955,(R Z5317 u32 32),Z1955,Z1955⟩,⟨(R u56 Z2850 56),(R Z5817 u102 102),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z356,(R Z4494 u48 48),(R Z7141 u30 30),Z356⟩,⟨Z1141,Z5023,Z1141,Z1141⟩,⟨Z2201,(R Z5442 u63 63),Z2201,Z2201⟩,⟨Z3328,Z6114,Z3328,Z3328⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4758 u32 32) u78 78),(R Z7329 u16 16),(R Z508 u78 78)⟩,⟨(R Z1330 u30 30),(R Z5115 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5559 u87 87) u102 102),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3546,Z6342,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z6739 u30 30),(R u1 Z43 1)⟩,⟨(R Z825 u78 78),(R Z4859 u32 32),(R Z7578 u92 92),(R Z825 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5234 u63 63) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u116 Z2669 116),(R Z5711 u32 32),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4214 u32 32),(R Z6962 u30 30),(R u65 Z225 65)⟩,⟨(R u116 Z1034 116),Z4953,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2025,Z5341,Z2025,Z2025⟩,⟨Z2975,Z5903,Z2975,Z2975⟩⟩,⟨⟨Z382,(R Z4564 u32 32),(R Z7192 u92 92),Z382⟩,⟨Z1167,(R Z5057 u78 78),Z1167,Z1167⟩,⟨(R u107 Z2230 107),(R Z5467 u32 32),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3395,Z6178,Z3395,Z3395⟩⟩,⟨⟨Z559,Z4777,(R Z7377 u16 16),Z559⟩,⟨Z1360,(R (R Z5137 u63 63) u78 78),Z1360,Z1360⟩,⟨Z2483,(R Z5593 u48 48),Z2483,Z2483⟩,⟨Z3582,Z6402,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u32 32),Z6800,(R u1 Z91 1)⟩,⟨Z906,(R Z4888 u63 63),Z7639,Z906⟩,⟨(R u43 Z1789 43),(R Z5257 u63 63),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2718 113),(R (R Z5746 u48 48) u63 63),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z272,(R Z4340 u102 102),(R Z7005 u30 30),Z272⟩,⟨Z1093,(R Z4973 u87 87),Z1093,Z1093⟩,⟨Z2056,(R Z5370 u60 60),Z2056,Z2056⟩,⟨(R u107 Z3037 107),(R Z5992 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z398,Z4652,(R Z7239 u30 30),Z398⟩,⟨Z1244,(R Z5075 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2271 107),(R Z5498 u63 63),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3458,(R Z6242 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z606,(R Z4798 u63 63),Z7428,Z606⟩,⟨Z1427,(R (R Z5160 u48 48) u78 78),Z1427,Z1427⟩,⟨(R u113 Z2507 113),(R Z5617 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,(R Z6460 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z159,(R Z4092 u102 102),Z6866,Z159⟩,⟨Z941,(R (R Z4913 u78 78) u102 102),(R (R Z7688 u30 30) u92 92),Z941⟩,⟨(R u116 Z1869 116),(R Z5285 u102 102),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5773 u32 32) u63 63),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z322,Z4426,Z7083,Z322⟩,⟨Z1124,(R Z4999 u60 60),Z1124,Z1124⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5416 u60 60) u63 63),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6052,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z471,Z4738,Z7288,Z471⟩,⟨Z1301,(R Z5095 u78 78),Z1301,Z1301⟩,⟨(R u109 Z2314 109),(R (R Z5532 u32 32) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3503,Z6296,Z3503,Z3503⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4816 u32 32) u87 87),(R Z7457 u30 30),(R u109 Z664 109)⟩,⟨(R u95 Z1504 95),Z5193,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u49 Z2527 49),(R (R Z5651 u60 60) u63 63),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3708,(R Z6558 u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,Z6692,(R u65 Z29 65)⟩,⟨Z772,Z4842,(R Z7533 u30 30),Z772⟩,⟨(R u95 Z1614 95),(R Z5217 u48 48),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z5688 u48 48),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z189,(R Z4168 u78 78),(R Z6928 u16 16),Z189⟩,⟨Z1003,Z4937,(R Z7776 u30 30),Z1003⟩,⟨Z1964,(R Z5322 u48 48),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R Z5825 u60 60) u102 102),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z363,(R Z4514 u32 32),Z7159,Z363⟩,⟨Z1145,(R (R Z5031 u48 48) u102 102),Z1145,Z1145⟩,⟨Z2205,Z5448,Z2205,Z2205⟩,⟨Z3353,Z6122,Z3353,Z3353⟩⟩,⟨⟨Z512,(R (R Z4763 u48 48) u78 78),(R Z7339 u16 16),Z512⟩,⟨Z1341,(R (R Z5119 u78 78) u102 102),Z1341,Z1341⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z5565 u63 63) u87 87) u102 102),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3553,Z6356,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z6758,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4863 u32 32) u48 48),(R (R Z7588 u30 30) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5238,Z1731,Z1731⟩,⟨(R (R u116 Z2676 116) u120 120),(R Z5720 u48 48),(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4228,Z6971,(R u65 Z232 65)⟩,⟨Z1062,(R Z4958 u102 102),Z1062,Z1062⟩,⟨Z2032,(R Z5349 u60 60),Z2032,Z2032⟩,⟨Z2988,Z5960,Z2988,Z2988⟩⟩,⟨⟨Z386,(R (R Z4572 u32 32) u48 48),Z7199,Z386⟩,⟨Z1204,(R Z5061 u78 78),Z1204,Z1204⟩,⟨(R u107 Z2236 107),(R Z5476 u48 48),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3417,(R Z6194 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z579,(R Z4783 u63 63),(R Z7393 u16 16),Z579⟩,⟨(R Z1382 u31 31),(R Z5142 u78 78),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u49 Z2490 49),(R Z5600 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3593,Z6422,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R Z6820 u30 30),(R u65 Z117 65)⟩,⟨Z921,(R (R Z4895 u48 48) u60 60),(R Z7648 u92 92),Z921⟩,⟨(R u107 Z1827 107),(R Z5263 u48 48),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z5755 u32 32),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4368 u63 63),Z7023,(R Z294 u78 78)⟩,⟨Z1098,(R Z4981 u32 32),Z1098,Z1098⟩,⟨(R u56 Z2065 56),(R (R Z5377 u32 32) u48 48),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u116 Z3080 116),Z6014,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z402,(R Z4676 u48 48),(R (R Z7248 u30 30) u92 92),Z402⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5079 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2275 107),(R Z5509 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3464,(R (R Z6254 u16 16) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z614 u92 92),Z4802,(R Z7435 u30 30),(R Z614 u92 92)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R (R Z5169 u60 60) u78 78) u102 102),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u113 Z2511 113),(R Z5626 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,(R Z6497 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,(R Z4104 u48 48),(R Z6885 u16 16),Z164⟩,⟨Z960,(R (R Z4918 u60 60) u78 78),(R Z7695 u92 92),Z960⟩,⟨(R u116 Z1879 116),Z5292,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2830,(R (R (R Z5780 u32 32) u48 48) u60 60),Z2830,Z2830⟩⟩,⟨⟨Z331,(R Z4440 u102 102),Z7092,Z331⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5421 u32 32) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u95 Z3250 95),Z6074,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨Z483,(R Z4743 u102 102),(R (R Z7297 u16 16) u92 92),Z483⟩,⟨Z1306,(R (R Z5101 u63 63) u78 78),Z1306,Z1306⟩,⟨(R u109 Z2318 109),(R (R Z5541 u63 63) u87 87),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3514,Z6306,Z3514,Z3514⟩⟩,⟨⟨(R Z693 u16 16),(R Z4820 u87 87),Z7475,(R Z693 u16 16)⟩,⟨Z1546,Z5197,Z1546,Z1546⟩,⟨(R u49 Z2531 49),(R Z5662 u63 63),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3715,(R Z6585 u30 30),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34692 ok34692)
