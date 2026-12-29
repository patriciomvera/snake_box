import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32692 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209221) (lf 3589) (lf 3589)) (node (lf 30249665183) (lf 6555171302161432) (lf 30249665183) (lf 30249665183)) (node (lf 13578312261) (lf 8951425916250184) (lf 13578312261) (lf 13578312261)) (node (lf 118467) (lf 11291507836948) (lf 118467) (lf 118467))) (node (node (lf 27022135941) (lf 199041) (lf 27022135941) (lf 27022135941)) (node (lf 31317118601) (lf 24979724316) (lf 31317118601) (lf 31317118601)) (node (lf 14651005453) (lf 14523743364132) (lf 14651005453) (lf 14651005453)) (node (lf 29153899) (lf 11704633152550) (lf 29153899) (lf 29153899))) (node (node (lf 6581132809) (lf 15419383005238) (lf 6581132809) (lf 6581132809)) (node (lf 20899323727888) (lf 33327476766) (lf 20899323727888) (lf 20899323727888)) (node (lf 15421268400272) (lf 12116138418184) (lf 15421268400272) (lf 15421268400272)) (node (lf 64868023) (lf 8315628480913444) (lf 64868023) (lf 64868023))) (node (node (lf 8138259) (lf 17061789054992) (lf 8138259) (lf 8138259)) (node (lf 8202774059) (lf 7190830493237302) (lf 8202774059) (lf 8202774059)) (node (lf 65385113) (lf 5851894561392652) (lf 65385113) (lf 65385113)) (node (lf 203659) (lf 8597242509288496) (lf 203659) (lf 203659)))) (node (node (node (lf 99987) (lf 206161) (lf 99987) (lf 99987)) (node (lf 87715) (lf 24467500056) (lf 87715) (lf 87715)) (node (lf 8036632797480068) (lf 30118821966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722629) (lf 7329639273875476) (lf 30722629) (lf 30722629))) (node (node (lf 40704651) (lf 14044985595928) (lf 40704651) (lf 40704651)) (node (lf 61691531) (lf 17069305270300) (lf 61691531) (lf 61691531)) (node (lf 29715958413) (lf 14523744937002) (lf 29715958413) (lf 29715958413)) (node (lf 25028547102796) (lf 12255731147824) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 21647138441) (lf 48842298) (lf 21647138441) (lf 21647138441)) (node (lf 8527424342803602) (lf 8950871865464872) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32939281045) (lf 6626087655197704) (lf 32939281045) (lf 32939281045)) (node (lf 33484820696) (lf 8597928093448228) (lf 33484820696) (lf 33484820696))) (node (node (lf 21649239701) (lf 17061789063184) (lf 21649239701) (lf 21649239701)) (node (lf 8809037429298330) (lf 8952248134058038) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114331) (lf 6626363069977612) (lf 114331) (lf 114331)) (node (lf 214291) (lf 8597929972496434) (lf 214291) (lf 214291)))) (node (node (node (lf 51714693) (lf 213345) (lf 51714693) (lf 51714693)) (node (lf 60641959) (lf 7473126079240216) (lf 60641959) (lf 60641959)) (node (lf 5911824443228325896) (lf 14527762571272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31252071) (lf 8597101312237588) (lf 31252071) (lf 31252071))) (node (node (lf 4830535840238408708) (lf 26222821404) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14645748269) (lf 22590017566) (lf 14645748269) (lf 14645748269)) (node (lf 28105870991) (lf 16795918460976) (lf 28105870991) (lf 28105870991)) (node (lf 62770895) (lf 16243071440956) (lf 62770895) (lf 62770895))) (node (node (lf 7330463521249416) (lf 15420594372684) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 14444071) (lf 15417615608876) (lf 14444071) (lf 14444071)) (node (lf 126681) (lf 14311925775368) (lf 126681) (lf 126681)) (node (lf 65919677) (lf 7331290957248550) (lf 65919677) (lf 65919677))) (node (node (lf 15482395) (lf 7190825392963600) (lf 15482395) (lf 15482395)) (node (lf 8740695583) (lf 7473268081597498) (lf 8740695583) (lf 8740695583)) (node (lf 115421) (lf 8315762698642444) (lf 115421) (lf 115421)) (node (lf 220447) (lf 8317006091683900) (lf 220447) (lf 220447)))) (node (node (node (lf 3359904261) (lf 203119) (lf 3359904261) (lf 3359904261)) (node (lf 14103629321) (lf 12528165338140) (lf 14103629321) (lf 14103629321)) (node (lf 8177644761352328) (lf 14521860114452) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12673603213496360) (lf 16787446987796) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 21378702983) (lf 17480961031198) (lf 21378702983) (lf 21378702983)) (node (lf 62740111) (lf 7190827272011806) (lf 62740111) (lf 62740111)) (node (lf 13040392721) (lf 5779876012365832) (lf 13040392721) (lf 13040392721)) (node (lf 33484557013) (lf 8174203796737060) (lf 33484557013) (lf 33484557013))) (node (node (lf 22295061) (lf 10464695169040) (lf 22295061) (lf 22295061)) (node (lf 14438937) (lf 54041644) (lf 14438937) (lf 14438937)) (node (lf 23374361) (lf 7328538688497676) (lf 23374361) (lf 23374361)) (node (lf 17077956207) (lf 8597241703982122) (lf 17077956207) (lf 17077956207))) (node (node (lf 10069198377858070) (lf 34129116176) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33329) (lf 26893914176) (lf 33329) (lf 33329)) (node (lf 30255981217) (lf 11703823127566) (lf 30255981217) (lf 30255981217)) (lf 198961)))) (node (node (node (node (lf 71301) (lf 216393) (lf 71301) (lf 71301)) (node (lf 30249665169) (lf 21246262296) (lf 30249665169) (lf 30249665169)) (node (lf 5840189336398889988) (lf 8953899817431112) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 12253580518420) (lf 124611) (lf 124611))) (node (node (lf 27022144137) (lf 13425300239376) (lf 27022144137) (lf 27022144137)) (node (lf 31319216777) (lf 34124355612) (lf 31319216777) (lf 31319216777)) (node (lf 5984586550283113484) (lf 28362964004) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29152811) (lf 13491339560998) (lf 29152811) (lf 29152811))) (node (node (lf 10876099081) (lf 51211318) (lf 10876099081) (lf 10876099081)) (node (lf 50684561) (lf 44062760) (lf 50684561) (lf 50684561)) (node (lf 42515) (lf 15964429144072) (lf 42515) (lf 42515)) (node (lf 62071) (lf 12254094844964) (lf 62071) (lf 62071))) (node (node (lf 41759383) (lf 6766276462525456) (lf 41759383) (lf 41759383)) (node (lf 5660817894048293914) (lf 26891292726) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 42571) (lf 6625950753114124) (lf 42571) (lf 42571)) (node (lf 198921) (lf 8175717235849264) (lf 198921) (lf 198921)))) (node (node (node (lf 5509637) (lf 217429) (lf 5509637) (lf 5509637)) (node (lf 5263725831013024772) (lf 7190414149841944) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 60658375) (lf 8952252160589908) (lf 60658375) (lf 60658375)) (node (lf 61196997) (lf 6626089265810452) (lf 61196997) (lf 61196997))) (node (node (lf 44899979) (lf 51195928) (lf 44899979) (lf 44899979)) (node (lf 6588487181) (lf 14596199980060) (lf 6588487181) (lf 6588487181)) (node (lf 7754883078391948) (lf 14526160865322) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62245581) (lf 14317315465264) (lf 62245581) (lf 62245581))) (node (node (lf 21647137417) (lf 17480968371258) (lf 21647137417) (lf 21647137417)) (node (lf 59955) (lf 28498241576) (lf 59955) (lf 59955)) (node (lf 8599858840176788) (lf 6626362533106696) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 13308367842366522) (lf 8390120394250276) (lf 13308367842366522) (lf 13308367842366522))) (node (node (lf 29165431433) (lf 7190138198191120) (lf 29165431433) (lf 29165431433)) (node (lf 8740173341) (lf 7050093540704314) (lf 8740173341) (lf 8740173341)) (node (lf 128715) (lf 8315212942824460) (lf 128715) (lf 128715)) (node (lf 220441) (lf 8319478650687538) (lf 220441) (lf 220441)))) (node (node (node (lf 6907426824589445) (lf 220075) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31052353159) (lf 27688737816) (lf 31052353159) (lf 31052353159)) (node (lf 31327621831) (lf 15346491738124) (lf 31327621831) (lf 31327621831)) (node (lf 61198023) (lf 8175026282980372) (lf 61198023) (lf 61198023))) (node (node (lf 14038137640068) (lf 28496930844) (lf 14038137640068) (lf 14038137640068)) (node (lf 14641547789) (lf 41441310) (lf 14641547789) (lf 14641547789)) (node (lf 8389164252632206) (lf 16247773780018) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 30729779) (lf 14319999819844) (lf 30729779) (lf 30729779))) (node (node (lf 13380115) (lf 15421668114516) (lf 13380115) (lf 13380115)) (node (lf 33199842983) (lf 15418152481836) (lf 33199842983) (lf 33199842983)) (node (lf 108183) (lf 8388192490790920) (lf 108183) (lf 108183)) (node (lf 62241469) (lf 6274935689863210) (lf 62241469) (lf 62241469))) (node (node (lf 49100435) (lf 8950044010512400) (lf 49100435) (lf 49100435)) (node (lf 17062196791) (lf 28502960186) (lf 17062196791) (lf 17062196791)) (node (lf 49759) (lf 7331287467587596) (lf 49759) (lf 49759)) (node (lf 207141) (lf 8388199470112828) (lf 207141) (lf 207141)))) (node (node (node (lf 9808654857) (lf 201079) (lf 9808654857) (lf 9808654857)) (node (lf 10766857) (lf 41434140) (lf 10766857) (lf 10766857)) (node (lf 20748875) (lf 14523470733332) (lf 20748875) (lf 20748875)) (node (lf 33481412297) (lf 11429486808100) (lf 33481412297) (lf 33481412297))) (node (node (lf 27824824975) (lf 51204136) (lf 27824824975) (lf 27824824975)) (node (lf 16378902432910) (lf 26885001246) (lf 16378902432910) (lf 16378902432910)) (node (lf 30253883085) (lf 8313150821636104) (lf 30253883085) (lf 30253883085)) (node (lf 33354359) (lf 6626366291203108) (lf 33354359) (lf 33354359))) (node (node (lf 28628560517) (lf 6414020422152208) (lf 28628560517) (lf 28628560517)) (node (lf 33305) (lf 55617580) (lf 33305) (lf 33305)) (node (lf 31765065) (lf 11428944694284) (lf 31765065) (lf 31765065)) (node (lf 34291178718) (lf 8175716430542890) (lf 34291178718) (lf 34291178718))) (node (node (lf 21650814607) (lf 20412643352) (lf 21650814607) (lf 21650814607)) (node (lf 50690208) (lf 27699223616) (lf 50690208) (lf 50690208)) (node (lf 15491736379552) (lf 6203738553337870) (lf 15491736379552) (lf 15491736379552)) (lf 205113)))) (node (node (node (node (lf 71303) (lf 212301) (lf 71303) (lf 71303)) (node (lf 15418974878864) (lf 22588444696) (lf 15418974878864) (lf 15418974878864)) (node (lf 27567426181) (lf 8951426453121100) (lf 27567426181) (lf 27567426181)) (node (lf 117349) (lf 16239310198804) (lf 117349) (lf 117349))) (node (node (lf 7048439726935172) (lf 15419373043728) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 15966585310344) (lf 17066889341980) (lf 15966585310344) (lf 15966585310344)) (node (lf 31863445189) (lf 16246159497252) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 12117486886954) (lf 62248619) (lf 62248619))) (node (node (lf 9575649051678728) (lf 17480967322678) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 15494707) (lf 7894103744345128) (lf 15494707) (lf 15494707)) (node (lf 108179) (lf 6203737748031496) (lf 108179) (lf 108179)) (node (lf 31779433) (lf 8386134664569892) (lf 31779433) (lf 31779433))) (node (node (lf 48049811) (lf 7470651104317456) (lf 48049811) (lf 48049811)) (node (lf 25416263323) (lf 8950873744513078) (lf 25416263323) (lf 25416263323)) (node (lf 63003) (lf 8314800625960972) (lf 63003) (lf 63003)) (node (lf 198925) (lf 16241447173168) (lf 198925) (lf 198925)))) (node (node (node (lf 18098693) (lf 214359) (lf 18098693) (lf 18098693)) (node (lf 30644978820) (lf 8738526533284888) (lf 30644978820) (lf 30644978820)) (node (lf 8106588688450694) (lf 33344778336) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245541) (lf 11702191543316) (lf 62245541) (lf 62245541))) (node (node (lf 72205) (lf 22591328284) (lf 72205) (lf 72205)) (node (lf 14641550885) (lf 17070915889180) (lf 14641550885) (lf 14641550885)) (node (lf 106063) (lf 16795916888106) (lf 106063) (lf 106063)) (node (lf 25166254492750) (lf 23932730418) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 28093784717) (lf 14182024780864) (lf 28093784717) (lf 28093784717)) (node (lf 31253) (lf 8741140020903976) (lf 31253) (lf 31253)) (node (lf 42567) (lf 12250336748552) (lf 42567) (lf 42567)) (node (lf 128699) (lf 6626366559638566) (lf 128699) (lf 128699))) (node (node (lf 14863981684872) (lf 8949356815739920) (lf 14863981684872) (lf 14863981684872)) (node (lf 17070621) (lf 8738943413551162) (lf 17070621) (lf 17070621)) (node (lf 25475669) (lf 12113434664972) (lf 25475669) (lf 25475669)) (node (lf 217373) (lf 8601365946358834) (lf 217373) (lf 217373)))) (node (node (node (lf 37556871) (lf 199017) (lf 37556871) (lf 37556871)) (node (lf 10767909) (lf 8951419473799192) (lf 10767909) (lf 10767909)) (node (lf 28104297097) (lf 28356672524) (lf 28104297097) (lf 28104297097)) (node (lf 62770855) (lf 12939142133780) (lf 62770855) (lf 62770855))) (node (node (lf 27418237572) (lf 99868) (lf 27418237572) (lf 27418237572)) (node (lf 46487207) (lf 7471615056047134) (lf 46487207) (lf 46487207)) (node (lf 10892384841) (lf 15972898492476) (lf 10892384841) (lf 10892384841)) (node (lf 8813030826419378) (lf 16248977021032) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 47000211) (lf 17483252431956) (lf 47000211) (lf 47000211)) (node (lf 16929599868054) (lf 17480549957676) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 11015017211916) (lf 126663) (lf 126663)) (node (lf 33616410812) (lf 7330466860392490) (lf 33616410812) (lf 33616410812))) (node (node (lf 9996488740972556) (lf 8739762410133520) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 98881) (lf 8741142436823098) (lf 98881) (lf 98881)) (node (lf 115423) (lf 8597924872222732) (lf 115423) (lf 115423)) (node (lf 204071) (lf 8390123615475772) (lf 204071) (lf 204071)))) (node (node (node (lf 4758337233296296964) (lf 200059) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 27550249) (lf 12804386476060) (lf 27550249) (lf 27550249)) (node (lf 61709003) (lf 29973626916) (lf 61709003) (lf 61709003)) (node (lf 31332864681) (lf 12941315307556) (lf 31332864681) (lf 31332864681))) (node (node (lf 41754247) (lf 30115938348) (lf 41754247) (lf 41754247)) (node (lf 90673) (lf 27690310686) (lf 90673) (lf 90673)) (node (lf 30253883025) (lf 11015016163336) (lf 30253883025) (lf 30253883025)) (node (lf 65400563) (lf 8385584908751908) (lf 65400563) (lf 65400563))) (node (node (lf 14588969297028) (lf 8736188997316624) (lf 14588969297028) (lf 14588969297028)) (node (lf 61977) (lf 17484844941356) (lf 61977) (lf 61977)) (node (lf 56994505) (lf 12940773193740) (lf 56994505) (lf 56994505)) (node (lf 33342017) (lf 16240641866794) (lf 33342017) (lf 33342017))) (node (node (lf 15277240431758) (lf 14039194286104) (lf 15277240431758) (lf 15277240431758)) (node (lf 35395) (lf 30115151936) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 6626775655276558) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 220475)))) (node (node (node (node (lf 75403) (lf 213327) (lf 75403) (lf 75403)) (node (lf 22051) (lf 15413589071896) (lf 22051) (lf 22051)) (node (lf 8036632798268098) (lf 8953900354302028) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576869) (lf 6274108103346196) (lf 27576869) (lf 27576869))) (node (node (lf 11278859) (lf 26212317208) (lf 11278859) (lf 11278859)) (node (lf 10492234943190562) (lf 17067426214940) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 28105345677) (lf 16795915315236) (lf 28105345677) (lf 28105345677)) (node (lf 65918635) (lf 14316510158890) (lf 65918635) (lf 65918635))) (node (node (lf 19499129481) (lf 14044994508858) (lf 19499129481) (lf 19499129481)) (node (lf 12806297306258) (lf 26887622696) (lf 12806297306258) (lf 12806297306258)) (node (lf 6128138514200037396) (lf 7329637663262728) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17144231350488) (lf 7331290688813092) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 78361) (lf 8948394743058448) (lf 78361) (lf 78361)) (node (lf 12944407090330) (lf 8740317266225206) (lf 12944407090330) (lf 12944407090330)) (node (lf 128733) (lf 6626088192068620) (lf 128733) (lf 128733)) (node (lf 213265) (lf 8601228238968880) (lf 213265) (lf 213265)))) (node (node (node (lf 43324037) (lf 215387) (lf 43324037) (lf 43324037)) (node (lf 5299825683971458054) (lf 25809682456) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 10890807817) (lf 28361953288) (lf 10890807817) (lf 10890807817)) (node (lf 8601235784829092) (lf 6626776460582932) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 6047408653) (lf 24470383644) (lf 6047408653) (lf 6047408653)) (node (lf 8200149541) (lf 66649116) (lf 8200149541) (lf 8200149541)) (node (lf 6020685853485732934) (lf 14525088692272) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66969323) (lf 25274907708) (lf 66969323) (lf 66969323))) (node (node (lf 28097979017) (lf 51216448) (lf 28097979017) (lf 28097979017)) (node (lf 59925) (lf 8953895522463784) (lf 59925) (lf 59925)) (node (lf 6165082517612825622) (lf 7331286930716680) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65922747) (lf 7330603762476070) (lf 65922747) (lf 65922747))) (node (node (lf 8141339) (lf 25002275856) (lf 8141339) (lf 8141339)) (node (lf 50428602) (lf 26892341306) (lf 50428602) (lf 50428602)) (node (lf 24422941) (lf 8597100238495756) (lf 24422941) (lf 24422941)) (node (lf 213279) (lf 16243057785916) (lf 213279) (lf 213279)))) (node (node (node (lf 43855495) (lf 209257) (lf 43855495) (lf 43855495)) (node (lf 6587436553) (lf 33325903896) (lf 6587436553) (lf 6587436553)) (node (lf 31327621769) (lf 14522663851022) (lf 31327621769) (lf 31327621769)) (node (lf 119401) (lf 8386819711858708) (lf 119401) (lf 119401))) (node (node (lf 9505142734590982) (lf 13426109218846) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62743207) (lf 7471889933956126) (lf 62743207) (lf 62743207)) (node (lf 10892382737) (lf 32807643198) (lf 10892382737) (lf 10892382737)) (node (lf 33484564181) (lf 6203878945082404) (lf 33484564181) (lf 33484564181))) (node (node (lf 76309) (lf 65095288) (lf 76309) (lf 76309)) (node (lf 28185) (lf 53516332) (lf 28185) (lf 28185)) (node (lf 111193) (lf 6273007517968396) (lf 111193) (lf 111193)) (node (lf 33355375) (lf 12254900151338) (lf 33355375) (lf 33355375))) (node (node (lf 5119330265992800268) (lf 30102568976) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17071665) (lf 8953897938382906) (lf 17071665) (lf 17071665)) (node (lf 115297) (lf 8601223407130636) (lf 115297) (lf 115297)) (lf 199979))) (node (node (node (lf 27015844487) (lf 211867) (lf 27015844487) (lf 27015844487)) (node (lf 22726658697) (lf 44060700) (lf 22726658697) (lf 22726658697)) (node (lf 105037) (lf 14522669618212) (lf 105037) (lf 105037)) (node (lf 16042568028328) (lf 15964972306468) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 74257) (lf 34142485548) (lf 74257) (lf 74257)) (node (lf 8737018385) (lf 8951420279105566) (lf 8737018385) (lf 8737018385)) (node (lf 30253879953) (lf 7328538151626760) (lf 30253879953) (lf 30253879953)) (node (lf 66973427) (lf 12116655890468) (lf 66973427) (lf 66973427))) (node (node (lf 6565395) (lf 12801165244432) (lf 6565395) (lf 6565395)) (node (lf 10985779033034776) (lf 7894105623393334) (lf 10985779033034776) (lf 10985779033034776)) (node (lf 65389273) (lf 15964430192652) (lf 65389273) (lf 65389273)) (node (lf 199555) (lf 8601227433662506) (lf 199555) (lf 199555))) (node (node (lf 25946308249) (lf 17475181230104) (lf 25946308249) (lf 25946308249)) (node (lf 104131) (lf 8739769926326344) (lf 104131) (lf 104131)) (node (lf 117443) (lf 8175712672446478) (lf 117443) (lf 117443)) (lf 198981))))) (node (node (node (node (node (lf 5639) (lf 211273) (lf 5639) (lf 5639)) (node (lf 25946305169) (lf 6766277536267288) (lf 25946305169) (lf 25946305169)) (node (lf 11428727301) (lf 30117249096) (lf 11428727301) (lf 11428727301)) (node (lf 124651) (lf 11428946791444) (lf 124651) (lf 124651))) (node (node (lf 22722978441) (lf 13420736819216) (lf 22722978441) (lf 22722978441)) (node (lf 23800924809) (lf 30089959452) (lf 23800924809) (lf 23800924809)) (node (lf 14649952781) (lf 15348377084964) (lf 14649952781) (lf 14649952781)) (node (lf 28628523) (lf 12116950016038) (lf 28628523) (lf 28628523))) (node (node (lf 10876100105) (lf 47737891) (lf 10876100105) (lf 10876100105)) (node (lf 10700453749739536) (lf 34132786206) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15421268398224) (lf 12940772145160) (lf 15421268398224) (lf 15421268398224)) (node (lf 8953906156129462) (lf 8385997225615396) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 8138247) (lf 5921851526102032) (lf 8138247) (lf 8138247)) (node (lf 16524801587) (lf 7894517940256822) (lf 16524801587) (lf 16524801587)) (node (lf 47699) (lf 5992632050796556) (lf 47699) (lf 47699)) (node (lf 206083) (lf 12942900230192) (lf 206083) (lf 206083)))) (node (node (node (lf 6836920372497540) (lf 211285) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 91811) (lf 8738251655375896) (lf 91811) (lf 91811)) (node (lf 101959) (lf 33340059726) (lf 101959) (lf 101959)) (node (lf 26511909) (lf 8314801699702804) (lf 26511909) (lf 26511909))) (node (node (lf 44898955) (lf 14594741413912) (lf 44898955) (lf 44898955)) (node (lf 16105366963338) (lf 14595931543580) (lf 16105366963338) (lf 16105366963338)) (node (lf 31863442061) (lf 15348378657834) (lf 31863442061) (lf 31863442061)) (node (lf 12814616116631596) (lf 12942925920304) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23794622089) (lf 51213370) (lf 23794622089) (lf 23794622089)) (node (lf 31283) (lf 27692932136) (lf 31283) (lf 31283)) (node (lf 8600134121530564) (lf 11425703021576) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484296408) (lf 16239836560420) (lf 33484296408) (lf 33484296408))) (node (node (lf 21649239689) (lf 17474107496464) (lf 21649239689) (lf 21649239689)) (node (lf 17205014647962) (lf 33333768246) (lf 17205014647962) (lf 17205014647962)) (node (lf 108235) (lf 11701117801484) (lf 108235) (lf 108235)) (node (lf 211225) (lf 16241715608626) (lf 211225) (lf 211225)))) (node (node (node (lf 43330181) (lf 215393) (lf 43330181) (lf 43330181)) (node (lf 24606232199) (lf 27420301336) (lf 24606232199) (lf 24606232199)) (node (lf 5912387943877872648) (lf 15352396292104) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150759) (lf 6626913899537428) (lf 29150759) (lf 29150759))) (node (node (lf 27552717451) (lf 26894700572) (lf 27552717451) (lf 27552717451)) (node (lf 14642600461) (lf 8737290388000798) (lf 14642600461) (lf 14642600461)) (node (lf 32132931215) (lf 16797529073712) (lf 32132931215) (lf 32132931215)) (node (lf 66969295) (lf 16380510395452) (lf 66969295) (lf 66969295))) (node (node (lf 7330465535302796) (lf 53577292) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 16543271) (lf 47737900) (lf 16543271) (lf 16543271)) (node (lf 111255) (lf 7331836686534664) (lf 111255) (lf 111255)) (node (lf 64346845) (lf 8175715893671974) (lf 64346845) (lf 64346845))) (node (node (lf 41760403) (lf 7261194137665552) (lf 41760403) (lf 41760403)) (node (lf 17062723127) (lf 7895480549809210) (lf 17062723127) (lf 17062723127)) (node (lf 58043085) (lf 8597237677450252) (lf 58043085) (lf 58043085)) (node (lf 198949) (lf 8387374836385852) (lf 198949) (lf 198949)))) (node (node (node (lf 5509489161) (lf 205711) (lf 5509489161) (lf 5509489161)) (node (lf 12866085) (lf 14039999593500) (lf 12866085) (lf 12866085)) (node (lf 8177645701663880) (lf 11289883330580) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489412817325690920) (lf 8600949602963476) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 38084231) (lf 12529536101416) (lf 38084231) (lf 38084231)) (node (lf 62738063) (lf 7472302250819614) (lf 62738063) (lf 62738063)) (node (lf 13040390673) (lf 6624300948789256) (lf 13040390673) (lf 13040390673)) (node (lf 64342741) (lf 8314941286140964) (lf 64342741) (lf 64342741))) (node (node (lf 7612933) (lf 5569595485728784) (lf 7612933) (lf 7612933)) (node (lf 31747625) (lf 17070110579756) (lf 31747625) (lf 31747625)) (node (lf 25473609) (lf 8313701114325004) (lf 25473609) (lf 25473609)) (node (lf 6885977045520137278) (lf 12942094923818) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10069198377858062) (lf 8953892301238288) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25953657505) (lf 8739493974675520) (lf 25953657505) (lf 25953657505)) (node (lf 15491736383696) (lf 12116139991054) (lf 15491736383696) (lf 15491736383696)) (lf 201009)))) (node (node (node (node (lf 75397) (lf 221513) (lf 75397) (lf 75397)) (node (lf 13215790084240) (lf 8736602387921944) (lf 13215790084240) (lf 13215790084240)) (node (lf 5840189336935760900) (lf 27702369356) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 12940775290900) (lf 124579) (lf 124579))) (node (node (lf 5921439234722948) (lf 13216054804496) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 12117354301576) (lf 12806265531420) (lf 12117354301576) (lf 12117354301576)) (node (lf 5984586550283110412) (lf 29973576740) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62773995) (lf 15965240741926) (lf 62773995) (lf 62773995))) (node (node (lf 10884489741) (lf 17066900647990) (lf 10884489741) (lf 10884489741)) (node (lf 25950507665) (lf 7893828866436136) (lf 25950507665) (lf 25950507665)) (node (lf 109267) (lf 16239307053064) (lf 109267) (lf 109267)) (node (lf 31780457) (lf 7330603494040612) (lf 31780457) (lf 31780457))) (node (node (lf 40185479) (lf 21244165136) (lf 40185479) (lf 40185479)) (node (lf 5660817894048289818) (lf 8950598866604086) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42523) (lf 11288800937996) (lf 42523) (lf 42523)) (node (lf 201993) (lf 8316454725253168) (lf 201993) (lf 201993)))) (node (node (node (lf 9703941) (lf 221525) (lf 9703941) (lf 9703941)) (node (lf 22591915140) (lf 7471889128649752) (lf 22591915140) (lf 22591915140)) (node (lf 52792967) (lf 33341632596) (lf 52792967) (lf 52792967)) (node (lf 61196965) (lf 6204151675507732) (lf 61196965) (lf 61196965))) (node (node (lf 44906123) (lf 17480959458328) (lf 44906123) (lf 44906123)) (node (lf 14642600491) (lf 54041628) (lf 14642600491) (lf 14642600491)) (node (lf 8318658068976780) (lf 15971283161130) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 31871060172) (lf 15966582919216) (lf 31871060172) (lf 31871060172))) (node (node (lf 23794621065) (lf 13770118172736) (lf 23794621065) (lf 23794621065)) (node (lf 30696997) (lf 8740315387177000) (lf 30696997) (lf 30696997)) (node (lf 8600133718083732) (lf 7330049980126216) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 130811) (lf 8601226628356132) (lf 130811) (lf 130811))) (node (node (lf 29167530633) (lf 7893825645210640) (lf 29167530633) (lf 29167530633)) (node (lf 16021037) (lf 7472306008916026) (lf 16021037) (lf 16021037)) (node (lf 104091) (lf 8596687921632268) (lf 104091) (lf 104091)) (node (lf 211229) (lf 8600953629495346) (lf 211229) (lf 211229)))) (node (node (node (lf 3936775) (lf 221537) (lf 3936775) (lf 3936775)) (node (lf 8104935117636742) (lf 7895888303269912) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 28104298121) (lf 14522663326732) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 8315763772384276) (lf 61197991) (lf 61197991))) (node (node (lf 14038137640068) (lf 28505319452) (lf 14038137640068) (lf 14038137640068)) (node (lf 14645746189) (lf 17063668111390) (lf 14645746189) (lf 14645746189)) (node (lf 8389164252630158) (lf 14527776202812) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349875) (lf 15969267273796) (lf 64349875) (lf 64349875))) (node (node (lf 4938833749578622995) (lf 55658068) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 24608590998) (lf 48788524) (lf 24608590998) (lf 24608590998)) (node (lf 114375) (lf 8599298724896776) (lf 114375) (lf 114375)) (node (lf 33618516188) (lf 6626779413372970) (lf 33618516188) (lf 33618516188))) (node (node (lf 49100427) (lf 26881331216) (lf 49100427) (lf 49100427)) (node (lf 17062196767) (lf 8740317803096122) (lf 17062196767) (lf 17062196767)) (node (lf 48719) (lf 8175712404011020) (lf 48719) (lf 48719)) (node (lf 197927) (lf 8319479992864828) (lf 197927) (lf 197927)))) (node (node (node (lf 4757210232804084740) (lf 203659) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 27546149) (lf 17063668104220) (lf 27546149) (lf 27546149)) (node (lf 20747787) (lf 15348104454164) (lf 20747787) (lf 20747787)) (node (lf 33481412265) (lf 11704364717092) (lf 33481412265) (lf 33481412265))) (node (node (lf 54338191) (lf 17477338463272) (lf 54338191) (lf 54338191)) (node (lf 31990043790) (lf 7473126884546590) (lf 31990043790) (lf 31990043790)) (node (lf 28105874065) (lf 11014210853896) (lf 28105874065) (lf 28105874065)) (node (lf 31780407) (lf 11704339026980) (lf 31780407) (lf 31780407))) (node (node (lf 20440228996) (lf 6554757911556112) (lf 20440228996) (lf 20440228996)) (node (lf 62017) (lf 17483234322476) (lf 62017) (lf 62017)) (node (lf 23368217) (lf 11703822603276) (lf 23368217) (lf 23368217)) (node (lf 34290130142) (lf 8316453919946794) (lf 34290130142) (lf 34290130142))) (node (node (lf 21650812559) (lf 12527360030744) (lf 21650812559) (lf 21650812559)) (node (lf 25953394848) (lf 8739906291539008) (lf 25953394848) (lf 25953394848)) (node (lf 15491735330976) (lf 6625951021549582) (lf 15491735330976) (lf 15491735330976)) (lf 210235)))) (node (node (node (node (lf 75399) (lf 215373) (lf 75399) (lf 75399)) (node (lf 15418974875792) (lf 8948395816800280) (lf 15418974875792) (lf 15418974875792)) (node (lf 30791799493) (lf 30118297676) (lf 30791799493) (lf 30791799493)) (node (lf 28627557) (lf 16789066016788) (lf 28627557) (lf 28627557))) (node (node (lf 7048439728771718) (lf 42803216) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15966585309320) (lf 17479207775260) (lf 15966585309320) (lf 15966585309320)) (node (lf 27567950477) (lf 16247770109988) (lf 27567950477) (lf 27567950477)) (node (lf 65920747) (lf 12254925841450) (lf 65920747) (lf 65920747))) (node (node (lf 9575653213215756) (lf 13219146793018) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25146779283) (lf 25008567336) (lf 25146779283) (lf 25146779283)) (node (lf 109141) (lf 6274106492733448) (lf 109141) (lf 109141)) (node (lf 62057) (lf 8597240898675748) (lf 62057) (lf 62057))) (node (node (lf 41758343) (lf 7892863572529168) (lf 41758343) (lf 41758343)) (node (lf 33738290867) (lf 27696602166) (lf 33738290867) (lf 33738290867)) (node (lf 6237280849675981850) (lf 8385169370662924) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 203023) (lf 16791205084208) (lf 203023) (lf 203023)))) (node (node (node (lf 18106885) (lf 221527) (lf 18106885) (lf 18106885)) (node (lf 10347921624810502) (lf 8949632767390744) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 102985) (lf 34150087776) (lf 102985) (lf 102985)) (node (lf 64342725) (lf 8315214016566292) (lf 64342725) (lf 64342725))) (node (node (lf 3896777227) (lf 26216517660) (lf 3896777227) (lf 3896777227)) (node (lf 8199099917) (lf 58769436) (lf 8199099917) (lf 8199099917)) (node (lf 14919441995) (lf 16797527500842) (lf 14919441995) (lf 14919441995)) (node (lf 25168269071438) (lf 14317583900722) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 28097979021) (lf 14594751899712) (lf 28097979021) (lf 28097979021)) (node (lf 59965) (lf 8952246255009832) (lf 59965) (lf 59965)) (node (lf 42519) (lf 7330599735944200) (lf 42519) (lf 42519)) (node (lf 66975475) (lf 6274935152992294) (lf 66975475) (lf 66975475))) (node (node (lf 14864921996424) (lf 6768200607888400) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740166173) (lf 8950049647657018) (lf 8740166173) (lf 8740166173)) (node (lf 25475661) (lf 6908250365648908) (lf 25475661) (lf 25475661)) (node (lf 218397) (lf 13494268230716) (lf 218397) (lf 218397)))) (node (node (node (lf 43848327) (lf 201065) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 30104666136) (lf 5513169417) (lf 5513169417)) (node (lf 31329718981) (lf 29967285260) (lf 31329718981) (lf 31329718981)) (node (lf 64868007) (lf 6909076073117716) (lf 64868007) (lf 64868007))) (node (node (lf 73231) (lf 34142485532) (lf 73231) (lf 73231)) (node (lf 46487183) (lf 7893827524258846) (lf 46487183) (lf 46487183)) (node (lf 13040393805) (lf 16247776401468) (lf 13040393805) (lf 13040393805)) (node (lf 125557) (lf 16798732839016) (lf 125557) (lf 125557))) (node (node (lf 47001235) (lf 58803808) (lf 47001235) (lf 47001235)) (node (lf 33065618582) (lf 52465708) (lf 33065618582) (lf 33065618582)) (node (lf 102039) (lf 5780426305054732) (lf 102039) (lf 102039)) (node (lf 17212680288444) (lf 8315629286219818) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 9998687764228108) (lf 8950868644239376) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17071677) (lf 8952248670928954) (lf 17071677) (lf 17071677)) (node (lf 114383) (lf 14312462646284) (lf 114383) (lf 114383)) (node (lf 207143) (lf 16799258171454) (lf 207143) (lf 207143)))) (node (node (node (lf 4758337233298133510) (lf 201607) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14105727497) (lf 13216704909340) (lf 14105727497) (lf 14105727497)) (node (lf 53843595) (lf 28364587050) (lf 53843595) (lf 53843595)) (node (lf 33481396905) (lf 22053682212) (lf 33481396905) (lf 33481396905))) (node (node (lf 27824823943) (lf 83500) (lf 27824823943) (lf 27824823943)) (node (lf 8737020457) (lf 7895889108576286) (lf 8737020457) (lf 8737020457)) (node (lf 30253882057) (lf 5780425768183816) (lf 30253882057) (lf 30253882057)) (node (lf 66974455) (lf 8596691142857764) (lf 66974455) (lf 66974455))) (node (node (lf 28493292676) (lf 10877012555792) (lf 28493292676) (lf 28493292676)) (node (lf 17060377) (lf 65073196) (lf 17060377) (lf 17060377)) (node (lf 65385173) (lf 21511568396) (lf 65385173) (lf 65385173)) (node (lf 31769153) (lf 16790399777834) (lf 31769153) (lf 31769153))) (node (node (lf 15277240429710) (lf 15413589063704) (lf 15277240429710) (lf 15277240429710)) (node (lf 38467) (lf 33336389696) (lf 38467) (lf 38467)) (node (lf 118501) (lf 12938336827406) (lf 118501) (lf 118501)) (lf 197951)))) (node (node (node (node (lf 83595) (lf 215375) (lf 83595) (lf 83595)) (node (lf 26147) (lf 39868440) (lf 26147) (lf 26147)) (node (lf 7473132551373956) (lf 28508203086) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30726757) (lf 6625951826855956) (lf 30726757) (lf 30726757))) (node (node (lf 7085579) (lf 13421544225816) (lf 7085579) (lf 7085579)) (node (lf 10492233063875594) (lf 14594320924700) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 29717011085) (lf 16797525927972) (lf 29717011085) (lf 29717011085)) (node (lf 61707947) (lf 15965777612842) (lf 61707947) (lf 61707947))) (node (node (lf 21647138445) (lf 14594750326842) (lf 21647138445) (lf 21647138445)) (node (lf 16655125669538) (lf 8739490753450024) (lf 16655125669538) (lf 16655125669538)) (node (lf 6128983214411523092) (lf 8314800089090056) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484826856) (lf 8175715625236516) (lf 33484826856) (lf 33484826856))) (node (node (lf 6565385) (lf 12526286297104) (lf 6565385) (lf 6565385)) (node (lf 17205151229098) (lf 8951423500331062) (lf 17205151229098) (lf 17205151229098)) (node (lf 113307) (lf 11426239892492) (lf 113307) (lf 113307)) (node (lf 215313) (lf 12943168665650) (lf 215313) (lf 215313)))) (node (node (node (lf 51712645) (lf 221531) (lf 51712645) (lf 51712645)) (node (lf 10351222038742022) (lf 8738938850148376) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14112033289) (lf 15346490689544) (lf 14112033289) (lf 14112033289)) (node (lf 118375) (lf 12114508406804) (lf 118375) (lf 118375))) (node (node (lf 10342375949) (lf 26220194844) (lf 10342375949) (lf 10342375949)) (node (lf 6588484109) (lf 6415121812836382) (lf 6588484109) (lf 6588484109)) (node (lf 6020121941324106766) (lf 15349722413104) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772943) (lf 13494292351036) (lf 62772943) (lf 62772943))) (node (node (lf 28097987217) (lf 52528712) (lf 28097987217) (lf 28097987217)) (node (lf 10844766128850964) (lf 13768341875756) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 111315) (lf 8175711867140104) (lf 111315) (lf 111315)) (node (lf 65918651) (lf 8175028698899494) (lf 65918651) (lf 65918651))) (node (node (lf 7616019) (lf 8738525459543056) (lf 7616019) (lf 7616019)) (node (lf 8740697655) (lf 8739493169369146) (lf 8740697655) (lf 8740697655)) (node (lf 24418845) (lf 6626912825795596) (lf 24418845) (lf 24418845)) (node (lf 215327) (lf 16792815696956) (lf 215327) (lf 215327)))) (node (node (node (lf 52252295) (lf 200045) (lf 52252295) (lf 52252295)) (node (lf 14105727527) (lf 34131213336) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663940) (lf 15349713500174) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16267907625) (lf 8597925945964564) (lf 16267907625) (lf 16267907625))) (node (node (lf 21378702987) (lf 14044987168798) (lf 21378702987) (lf 21378702987)) (node (lf 62743183) (lf 7894102402167838) (lf 62743183) (lf 62743183)) (node (lf 13040393745) (lf 16799554660462) (lf 13040393745) (lf 13040393745)) (node (lf 64349909) (lf 6274247689784356) (lf 64349909) (lf 64349909))) (node (node (lf 22293011) (lf 65111672) (lf 22293011) (lf 22293011)) (node (lf 62007) (lf 17069842143276) (lf 62007) (lf 62007)) (node (lf 25473621) (lf 6624851241478156) (lf 25473621) (lf 25473621)) (node (lf 33355327) (lf 6908391831135274) (lf 33355327) (lf 33355327))) (node (node (lf 9998691925764108) (lf 8741136799678480) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17070641) (lf 7191381591232576) (lf 17070641) (lf 17070641)) (node (lf 25475665) (lf 5780426573490190) (lf 25475665) (lf 25475665)) (lf 203051))) (node (node (node (lf 27017941639) (lf 213375) (lf 27017941639) (lf 27017941639)) (node (lf 31317118629) (lf 17065010286620) (lf 31317118629) (lf 31317118629)) (node (lf 10891859525) (lf 15347303339044) (lf 10891859525) (lf 10891859525)) (node (lf 17073763356840) (lf 16239850215460) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 2285640201) (lf 12806293058614) (lf 2285640201) (lf 2285640201)) (node (lf 10700453749739536) (lf 30106239006) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15421268400328) (lf 11291504691208) (lf 15421268400328) (lf 15421268400328)) (node (lf 64874167) (lf 6908253586874404) (lf 64874167) (lf 64874167))) (node (node (lf 8139287) (lf 13763241588752) (lf 8139287) (lf 8139287)) (node (lf 95803) (lf 25012237366) (lf 95803) (lf 95803)) (node (lf 59093657) (lf 16239308101644) (lf 59093657) (lf 59093657)) (node (lf 199939) (lf 12255705457712) (lf 199939) (lf 199939))) (node (node (lf 30241275545) (lf 5921852599843864) (lf 30241275545) (lf 30241275545)) (node (lf 100933) (lf 27701320776) (lf 100933) (lf 100933)) (node (lf 117411) (lf 8316450161850382) (lf 117411) (lf 117411)) (lf 200005))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213321) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30241272465) (lf 7469964983286808) (lf 30241272465) (lf 30241272465)) (node (lf 5840189336936548930) (lf 33338486856) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 120515) (lf 11703824700436) (lf 120515) (lf 120515))) (node (node (lf 27017945737) (lf 26210220048) (lf 27017945737) (lf 27017945737)) (node (lf 31319216805) (lf 22556) (lf 31319216805) (lf 31319216805)) (node (lf 5984022775292528652) (lf 14525085546532) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32300651) (lf 12254388970534) (lf 32300651) (lf 32300651))) (node (node (lf 10884489743) (lf 47793718) (lf 10884489743) (lf 10884489743)) (node (lf 50684585) (lf 8953894180286494) (lf 50684585) (lf 50684585)) (node (lf 15421267873936) (lf 13490527963144) (lf 15421267873936) (lf 15421267873936)) (node (lf 127609) (lf 8597103459721252) (lf 127609) (lf 127609))) (node (node (lf 14433815) (lf 6414432739015696) (lf 14433815) (lf 14433815)) (node (lf 8471209515) (lf 25817546806) (lf 8471209515) (lf 8471209515)) (node (lf 47691) (lf 6203738284902412) (lf 47691) (lf 47691)) (node (lf 208131) (lf 6909079831214128) (lf 208131) (lf 208131)))) (node (node (node (lf 68101) (lf 212309) (lf 68101) (lf 68101)) (node (lf 84517) (lf 8949357889481752) (lf 84517) (lf 84517)) (node (lf 20746823) (lf 34145369166) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 8385170444404756) (lf 62247653) (lf 62247653))) (node (node (lf 53287563) (lf 15419375140888) (lf 53287563) (lf 53287563)) (node (lf 6588487205) (lf 53516316) (lf 6588487205) (lf 6588487205)) (node (lf 31867640461) (lf 14525087119402) (lf 31867640461) (lf 31867640461)) (node (lf 12814616116631596) (lf 23664294960) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23798817423) (lf 17067437518906) (lf 23798817423) (lf 23798817423)) (node (lf 26149) (lf 8951009304419368) (lf 26149) (lf 26149)) (node (lf 7755433910044820) (lf 7329775102217224) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128635) (lf 16789594471460) (lf 128635) (lf 128635))) (node (node (lf 21649238665) (lf 6556819495873552) (lf 21649238665) (lf 21649238665)) (node (lf 96829) (lf 34139077686) (lf 96829) (lf 96829)) (node (lf 128723) (lf 6907838048785420) (lf 128723) (lf 128723)) (node (lf 213273) (lf 16791473519666) (lf 213273) (lf 213273)))) (node (node (node (lf 51718789) (lf 217441) (lf 51718789) (lf 51718789)) (node (lf 31052354215) (lf 8739763483875352) (lf 31052354215) (lf 31052354215)) (node (lf 5912387943877871624) (lf 15344344246284) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62771943) (lf 12251947361300) (lf 62771943) (lf 62771943))) (node (node (lf 27552717445) (lf 27423184924) (lf 27552717445) (lf 27552717445)) (node (lf 8199096845) (lf 8948396622106654) (lf 8199096845) (lf 8199096845)) (node (lf 8389164252632262) (lf 29977246770) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17486886587598) (lf 31717382206) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7330465535301768) (lf 17482178690124) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8470160935) (lf 17066889341996) (lf 8470160935) (lf 8470160935)) (node (lf 108231) (lf 8177086256685064) (lf 108231) (lf 108231)) (node (lf 64346813) (lf 8316453383075878) (lf 64346813) (lf 64346813))) (node (node (lf 41760395) (lf 25807585296) (lf 41760395) (lf 41760395)) (node (lf 17062723103) (lf 8739905486232634) (lf 17062723103) (lf 17062723103)) (node (lf 113365) (lf 12938068391948) (lf 113365) (lf 113365)) (node (lf 199973) (lf 8177093236006972) (lf 199973) (lf 199973)))) (node (node (node (lf 9804456457) (lf 209263) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 14589757504540) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701662856) (lf 15346493835284) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12674634408824872) (lf 8601224480872468) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 27821153927) (lf 15415754145832) (lf 27821153927) (lf 27821153927)) (node (lf 23666969742) (lf 25811255326) (lf 23666969742) (lf 23666969742)) (node (lf 11827525788405776) (lf 6905775927597064) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 17075377129684) (lf 6204153822991396) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 22297109) (lf 5921439209238544) (lf 22297109) (lf 22297109)) (node (lf 31747609) (lf 17482429013036) (lf 31747609) (lf 31747609)) (node (lf 31769177) (lf 8595176093132812) (lf 31769177) (lf 31769177)) (node (lf 17557085609182) (lf 6909079025907754) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10069198377856014) (lf 10878086297624) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25953394848) (lf 27430787136) (lf 25953394848) (lf 25953394848)) (node (lf 7931769028452512) (lf 12940773718030) (lf 7931769028452512) (lf 7931769028452512)) (lf 203057)))) (node (node (node (node (lf 83589) (lf 209227) (lf 83589) (lf 83589)) (node (lf 15414813339792) (lf 7470652178059288) (lf 15414813339792) (lf 15414813339792)) (node (lf 28642218693) (lf 28507678796) (lf 28642218693) (lf 28642218693)) (node (lf 100003) (lf 13490531108884) (lf 100003) (lf 100003))) (node (node (lf 7047339141565572) (lf 13426105548816) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15966585310372) (lf 15417615608860) (lf 15966585310372) (lf 15966585310372)) (node (lf 31864494795) (lf 15350793013284) (lf 31864494795) (lf 31864494795)) (node (lf 65919723) (lf 16240118650918) (lf 65919723) (lf 65919723))) (node (node (lf 10884489737) (lf 17068650459190) (lf 10884489737) (lf 10884489737)) (node (lf 25816289424) (lf 24471694376) (lf 25816289424) (lf 25816289424)) (node (lf 108227) (lf 16789062871048) (lf 108227) (lf 108227)) (node (lf 31779433) (lf 8175028430464036) (lf 31779433) (lf 31779433))) (node (node (lf 48050839) (lf 8736601314180112) (lf 48050839) (lf 48050839)) (node (lf 5660817756472759322) (lf 27428165686) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 63051) (lf 7329638200133644) (lf 63051) (lf 63051)) (node (lf 206089) (lf 8386823469955120) (lf 206089) (lf 206089)))) (node (node (node (lf 18092549) (lf 210263) (lf 18092549) (lf 18092549)) (node (lf 30645766818) (lf 7894101596861464) (lf 30645766818) (lf 30645766818)) (node (lf 60661447) (lf 34146942036) (lf 60661447) (lf 60661447)) (node (lf 64346853) (lf 6274520420209684) (lf 64346853) (lf 64346853))) (node (node (lf 53302923) (lf 21918923804) (lf 53302923) (lf 53302923)) (node (lf 8199099941) (lf 15421642156060) (lf 8199099941) (lf 8199099941)) (node (lf 8318657665534092) (lf 16246161070122) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122479) (lf 16241460828208) (lf 122479) (lf 122479))) (node (node (lf 28089588361) (lf 14044585826368) (lf 28089588361) (lf 28089588361)) (node (lf 30696981) (lf 8951421621282856) (lf 30696981) (lf 30696981)) (node (lf 45639) (lf 6626774849970184) (lf 45639) (lf 45639)) (node (lf 128755) (lf 8601364067310628) (lf 128755) (lf 128755))) (node (node (lf 11015690987656) (lf 24465402896) (lf 11015690987656) (lf 11015690987656)) (node (lf 16021021) (lf 7894518477127738) (lf 16021021) (lf 16021021)) (node (lf 128667) (lf 6274931663331340) (lf 128667) (lf 128667)) (node (lf 212253) (lf 8390122273298482) (lf 212253) (lf 212253)))) (node (node (node (lf 10228231) (lf 197987) (lf 10228231) (lf 10228231)) (node (lf 86569) (lf 28494047256) (lf 86569) (lf 86569)) (node (lf 31325523593) (lf 14525079255052) (lf 31325523593) (lf 31325523593)) (node (lf 64872167) (lf 8386132517086228) (lf 64872167) (lf 64872167))) (node (node (lf 27418237578) (lf 30115938332) (lf 27418237578) (lf 27418237578)) (node (lf 5408123594249619468) (lf 17475986544670) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 8389164117101710) (lf 15352409923644) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64874163) (lf 16244145182788) (lf 64874163) (lf 64874163))) (node (node (lf 39660179) (lf 55674452) (lf 39660179) (lf 39660179)) (node (lf 33065624742) (lf 17067426214956) (lf 33065624742) (lf 33065624742)) (node (lf 126687) (lf 5780013988191244) (lf 126687) (lf 126687)) (node (lf 33618516156) (lf 12117461196842) (lf 33618516156) (lf 33618516156))) (node (node (lf 12803069781130) (lf 8739487532224528) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062194719) (lf 8951424037201978) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 8316449893414924) (lf 65119) (lf 65119)) (node (lf 200999) (lf 8389848737566780) (lf 200999) (lf 200999)))) (node (node (node (lf 4758336132710927364) (lf 215971) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14103628297) (lf 17475986537500) (lf 14103628297) (lf 14103628297)) (node (lf 5948486421909898250) (lf 28358769684) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 31333388969) (lf 12116681580580) (lf 31333388969) (lf 31333388969))) (node (node (lf 41754251) (lf 24470383660) (lf 41754251) (lf 41754251)) (node (lf 31990041742) (lf 27421874206) (lf 31990041742) (lf 31990041742)) (node (lf 30253883081) (lf 6624438387743752) (lf 30253883081) (lf 30253883081)) (node (lf 33353271) (lf 7330053738222628) (lf 33353271) (lf 33353271))) (node (node (lf 14588969297028) (lf 7188076613873680) (lf 14588969297028) (lf 14588969297028)) (node (lf 21017) (lf 58769452) (lf 21017) (lf 21017)) (node (lf 31765017) (lf 12116139466764) (lf 31765017) (lf 31765017)) (node (lf 33354337) (lf 8386822664648746) (lf 33354337) (lf 33354337))) (node (node (lf 7821947101064334) (lf 12802238986264) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50684064) (lf 28504533056) (lf 50684064) (lf 50684064)) (node (lf 52837) (lf 6626088460504078) (lf 52837) (lf 52837)) (lf 212283)))) (node (node (node (node (lf 83591) (lf 216397) (lf 83591) (lf 83591)) (node (lf 18979) (lf 12802238994456) (lf 18979) (lf 18979)) (node (lf 28641168005) (lf 33339535436) (lf 28641168005) (lf 28641168005)) (node (lf 30724709) (lf 5992633124538388) (lf 30724709) (lf 30724709))) (node (node (lf 7048439728771716) (lf 51191824) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 87595) (lf 14043757704220) (lf 87595) (lf 87595)) (node (lf 31863445133) (lf 16383598451748) (lf 31863445133) (lf 31863445133)) (node (lf 62772939) (lf 12942120613930) (lf 62772939) (lf 62772939))) (node (node (lf 9575653213215752) (lf 13426116558906) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32664022707) (lf 8738528680768552) (lf 32664022707) (lf 32664022707)) (node (lf 15725791765) (lf 6625950216243208) (lf 15725791765) (lf 15725791765)) (node (lf 33485089513) (lf 12941289617444) (lf 33485089513) (lf 33485089513))) (node (node (lf 48053911) (lf 22586347536) (lf 48053911) (lf 48053911)) (node (lf 25416259227) (lf 7895892329801782) (lf 25416259227) (lf 25416259227)) (node (lf 113363) (lf 8596275604768780) (lf 113363) (lf 113363)) (node (lf 206095) (lf 8317004481071152) (lf 206095) (lf 206095)))) (node (node (node (lf 37032581) (lf 210267) (lf 37032581) (lf 37032581)) (node (lf 10351222039006754) (lf 7050088977301528) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 10890808841) (lf 8953903038656608) (lf 10890808841) (lf 10890808841)) (node (lf 64342693) (lf 8596688995374100) (lf 64342693) (lf 64342693))) (node (node (lf 6047406603) (lf 42752028) (lf 6047406603) (lf 6047406603)) (node (lf 14645746219) (lf 17072526508060) (lf 14645746219) (lf 14645746219)) (node (lf 14919441935) (lf 14523746509872) (lf 14919441935) (lf 14919441935)) (node (lf 25168269069390) (lf 15966851354674) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 23798817417) (lf 15419385626688) (lf 23798817417) (lf 23798817417)) (node (lf 18965) (lf 33330098216) (lf 18965) (lf 18965)) (node (lf 36375) (lf 12937531521032) (lf 36375) (lf 36375)) (node (lf 66975467) (lf 6626778876502054) (lf 66975467) (lf 66975467))) (node (node (lf 14864921995400) (lf 7190413076100112) (lf 14864921995400) (lf 14864921995400)) (node (lf 16013853) (lf 7472855764734010) (lf 16013853) (lf 16013853)) (node (lf 25475613) (lf 8174887770284044) (lf 25475613) (lf 25475613)) (node (lf 220445) (lf 14318905097276) (lf 220445) (lf 220445)))) (node (node (node (lf 52236935) (lf 202089) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 8741137873420312) (lf 14103629349) (lf 14103629349)) (node (lf 31325522569) (lf 16247763818508) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 8175713477752852) (lf 60657319) (lf 60657319))) (node (node (lf 10611335695) (lf 12528863702046) (lf 10611335695) (lf 10611335695)) (node (lf 62743211) (lf 24469072926) (lf 62743211) (lf 62743211)) (node (lf 10892384785) (lf 16385215355964) (lf 10892384785) (lf 10892384785)) (node (lf 31779413) (lf 16799269709932) (lf 31779413) (lf 31779413))) (node (node (lf 47003283) (lf 58820192) (lf 47003283) (lf 47003283)) (node (lf 33335) (lf 17069305270316) (lf 33335) (lf 33335)) (node (lf 126615) (lf 5991532539160588) (lf 126615) (lf 126615)) (node (lf 32811104444) (lf 8597104265027626) (lf 32811104444) (lf 32811104444))) (node (node (lf 9998691925767188) (lf 27686640656) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17071665) (lf 33334816826) (lf 17071665) (lf 17071665)) (node (lf 130783) (lf 16236615334924) (lf 130783) (lf 130783)) (node (lf 208167) (lf 8601235755161704) (lf 208167) (lf 208167)))) (node (node (node (lf 4758337233298133508) (lf 213919) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 27546121) (lf 14591099686940) (lf 27546121) (lf 27546121)) (node (lf 61710027) (lf 29975199786) (lf 61710027) (lf 61710027)) (node (lf 17073763371208) (lf 13491071125540) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 54345359) (lf 99884) (lf 54345359) (lf 54345359)) (node (lf 6588486161) (lf 28495620126) (lf 6588486161) (lf 6588486161)) (node (lf 28105347729) (lf 6624850704607240) (lf 28105347729) (lf 28105347729)) (node (lf 65400551) (lf 6274934884556836) (lf 65400551) (lf 65400551))) (node (node (lf 28494080644) (lf 11564209944592) (lf 28494080644) (lf 28494080644)) (node (lf 31752729) (lf 66649132) (lf 31752729) (lf 31752729)) (node (lf 56994457) (lf 13490529011724) (lf 56994457) (lf 56994457)) (node (lf 51572699200) (lf 8317003675764778) (lf 51572699200) (lf 51572699200))) (node (node (lf 15277104901262) (lf 39860248) (lf 15277104901262) (lf 15277104901262)) (node (lf 101059) (lf 34141699136) (lf 101059) (lf 101059)) (node (lf 120549) (lf 6909075267811342) (lf 120549) (lf 120549)) (lf 209815)))) (node (node (node (node (lf 99979) (lf 216399) (lf 99979) (lf 99979)) (node (lf 84643) (lf 17062862805016) (lf 84643) (lf 84643)) (node (lf 8036082504795268) (lf 8740320487450702) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625477) (lf 11289874679828) (lf 28625477) (lf 28625477))) (node (node (lf 11279883) (lf 13424765463576) (lf 11279883) (lf 11279883)) (node (lf 10492234942923786) (lf 50364444) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31864494733) (lf 14522670142502) (lf 31864494733) (lf 31864494733)) (node (lf 8812479994762410) (lf 16240655521834) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23794622093) (lf 15418170064954) (lf 23794622093) (lf 23794622093)) (node (lf 16654588003474) (lf 8950596987555880) (lf 16654588003474) (lf 16654588003474)) (node (lf 32940337813) (lf 8596275067897864) (lf 32940337813) (lf 32940337813)) (node (lf 33484826840) (lf 8316453114640420) (lf 33484826840) (lf 33484826840))) (node (node (lf 6564361) (lf 12801165252624) (lf 6564361) (lf 6564361)) (node (lf 17205151229082) (lf 30112530486) (lf 17205151229082) (lf 17205151229082)) (node (lf 114379) (lf 6204150601765900) (lf 114379) (lf 114379)) (node (lf 216337) (lf 8175717504284722) (lf 216337) (lf 216337)))) (node (node (node (lf 39131781) (lf 207763) (lf 39131781) (lf 39131781)) (node (lf 48059047) (lf 26883428376) (lf 48059047) (lf 48059047)) (node (lf 14114132489) (lf 14522662278152) (lf 14114132489) (lf 14114132489)) (node (lf 29151847) (lf 8315626333429780) (lf 29151847) (lf 29151847))) (node (node (lf 10346570253) (lf 25007256604) (lf 10346570253) (lf 10346570253)) (node (lf 14642600485) (lf 7470652983365662) (lf 14642600485) (lf 14642600485)) (node (lf 6020685853485732878) (lf 28366109744) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 14318926078012) (lf 34288291535) (lf 34288291535))) (node (node (lf 6203464102779016) (lf 14595952257100) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 93751) (lf 14043220831276) (lf 93751) (lf 93751)) (node (lf 114393) (lf 8316449356544008) (lf 114393) (lf 114393)) (node (lf 65923821) (lf 12941558052902) (lf 65923821) (lf 65923821))) (node (node (lf 7616011) (lf 8949631693648912) (lf 7616011) (lf 7616011)) (node (lf 8740697631) (lf 27429214266) (lf 8740697631) (lf 8740697631)) (node (lf 59095765) (lf 12250873619468) (lf 59095765) (lf 59095765)) (node (lf 217375) (lf 7331843665856572) (lf 217375) (lf 217375)))) (node (node (node (lf 70153) (lf 203117) (lf 70153) (lf 70153)) (node (lf 10767881) (lf 8953893374980120) (lf 10767881) (lf 10767881)) (node (lf 7614145052117128) (lf 28361959444) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12674634408839240) (lf 13488899521556) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 38084235) (lf 14594742986782) (lf 38084235) (lf 38084235)) (node (lf 44912271) (lf 25005945886) (lf 44912271) (lf 44912271)) (node (lf 13040392777) (lf 5216926054750216) (lf 13040392777) (lf 13040392777)) (node (lf 65399525) (lf 6626091413294116) (lf 65399525) (lf 65399525))) (node (node (lf 7614997) (lf 66668158) (lf 7614997) (lf 7614997)) (node (lf 17067545) (lf 17482160576556) (lf 17067545) (lf 17067545)) (node (lf 23374409) (lf 10189289302028) (lf 23374409) (lf 23374409)) (node (lf 33353279) (lf 8175029235770410) (lf 33353279) (lf 33353279))) (node (node (lf 81439) (lf 8952243033784336) (lf 81439) (lf 81439)) (node (lf 33341) (lf 7261750335934528) (lf 33341) (lf 33341)) (node (lf 12391577405141072) (lf 11291506264078) (lf 12391577405141072) (lf 12391577405141072)) (lf 207147))) (node (node (node (lf 20573393541) (lf 219519) (lf 20573393541) (lf 20573393541)) (node (lf 23800925833) (lf 17477328719900) (lf 23800925833) (lf 23800925833)) (node (lf 14651005509) (lf 14523474927652) (lf 14651005509) (lf 14651005509)) (node (lf 17073762832552) (lf 16377289169956) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 6581132813) (lf 13425310200886) (lf 6581132813) (lf 6581132813)) (node (lf 20899323729960) (lf 8741138678726686) (lf 20899323729960) (lf 20899323729960)) (node (lf 7895689420968080) (lf 11428943645704) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 66973415) (lf 7330466055086116) (lf 66973415) (lf 66973415))) (node (node (lf 6565383) (lf 15412515321872) (lf 6565383) (lf 6565383)) (node (lf 8471737907) (lf 8738530559816758) (lf 8471737907) (lf 8471737907)) (node (lf 65385161) (lf 16376747056140) (lf 65385161) (lf 65385161)) (node (lf 201607) (lf 8315767530480688) (lf 201607) (lf 201607))) (node (node (lf 25946308241) (lf 10878089968664) (lf 25946308241) (lf 25946308241)) (node (lf 11428729413) (lf 8739907365280840) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 8386818906552334) (lf 120551) (lf 120551)) (lf 202053))))) (node (node (node (node (node (lf 69253) (lf 214345) (lf 69253) (lf 69253)) (node (lf 30249665177) (lf 7892177451498520) (lf 30249665177) (lf 30249665177)) (node (lf 5840188786643076100) (lf 34143796296) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 12116141563924) (lf 120483) (lf 120483))) (node (node (lf 27022140041) (lf 13421542128656) (lf 27022140041) (lf 27022140041)) (node (lf 31317117577) (lf 33317476380) (lf 31317117577) (lf 31317117577)) (node (lf 5984585725245949964) (lf 15349719267364) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29152843) (lf 12941583743014) (lf 29152843) (lf 29152843))) (node (node (lf 6581131785) (lf 47744566) (lf 6581131785) (lf 6581131785)) (node (lf 46486161) (lf 13216704911400) (lf 46486161) (lf 46486161)) (node (lf 43603) (lf 14315161690120) (lf 43603) (lf 43603)) (node (lf 31780469) (lf 6626916047021092) (lf 31780469) (lf 31780469))) (node (node (lf 40185491) (lf 6555170228419600) (lf 40185491) (lf 40185491)) (node (lf 16525325867) (lf 8738942876680246) (lf 16525325867) (lf 16525325867)) (node (lf 47643) (lf 6274107029604364) (lf 47643) (lf 47643)) (node (lf 222127) (lf 7331292299425840) (lf 222127) (lf 222127)))) (node (node (node (lf 3412485) (lf 214357) (lf 3412485) (lf 3412485)) (node (lf 11817509) (lf 7049676660438040) (lf 11817509) (lf 11817509)) (node (lf 54366919) (lf 30120394836) (lf 54366919) (lf 54366919)) (node (lf 64344805) (lf 8596276678510612) (lf 64344805) (lf 64344805))) (node (node (lf 40705675) (lf 42807320) (lf 40705675) (lf 40705675)) (node (lf 8200149547) (lf 17069842143260) (lf 8200149547) (lf 8200149547)) (node (lf 8318658068976836) (lf 15349720840234) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62248653) (lf 13492681738288) (lf 62248653) (lf 62248653))) (node (node (lf 28093784719) (lf 17068651507770) (lf 28093784719) (lf 28093784719)) (node (lf 26133) (lf 7895890450753576) (lf 26133) (lf 26133)) (node (lf 8600134121530516) (lf 6274518809596936) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33355323) (lf 8600951750447140) (lf 33355323) (lf 33355323))) (node (node (lf 29167530645) (lf 6767925729979408) (lf 29167530645) (lf 29167530645)) (node (lf 17070651) (lf 8953897401511990) (lf 17070651) (lf 17070651)) (node (lf 108187) (lf 7330050516997132) (lf 108187) (lf 108187)) (node (lf 214297) (lf 8177091893829682) (lf 214297) (lf 214297)))) (node (node (node (lf 51726981) (lf 218465) (lf 51726981) (lf 51726981)) (node (lf 60649127) (lf 8950869717981208) (lf 60649127) (lf 60649127)) (node (lf 31325523653) (lf 14521858017292) (lf 31325523653) (lf 31325523653)) (node (lf 64869095) (lf 7330601346556948) (lf 64869095) (lf 64869095))) (node (node (lf 19364385924) (lf 27431573532) (lf 19364385924) (lf 19364385924)) (node (lf 14645746213) (lf 12528165345310) (lf 14645746213) (lf 14645746213)) (node (lf 7825252091006094) (lf 16246163167282) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32303731) (lf 32791128126) (lf 32303731) (lf 32303731))) (node (node (lf 75283) (lf 54101582) (lf 75283) (lf 75283)) (node (lf 24608853655) (lf 13768878748716) (lf 24608853655) (lf 24608853655)) (node (lf 126675) (lf 8317823746088968) (lf 126675) (lf 126675)) (node (lf 64338621) (lf 8386822127777830) (lf 64338621) (lf 64338621))) (node (node (lf 49102491) (lf 8738937776406544) (lf 49102491) (lf 49102491)) (node (lf 8471211551) (lf 7895892866672698) (lf 8471211551) (lf 8471211551)) (node (lf 113357) (lf 6909074999375884) (lf 113357) (lf 113357)) (node (lf 202021) (lf 8317830725410876) (lf 202021) (lf 202021)))) (node (node (node (lf 9808650761) (lf 218023) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 15414394371100) (lf 14105727525) (lf 14105727525)) (node (lf 104011) (lf 14522665423892) (lf 104011) (lf 104011)) (node (lf 12674634408300584) (lf 8601361919826964) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 41755279) (lf 15419379335208) (lf 41755279) (lf 41755279)) (node (lf 31990043814) (lf 8738939655454750) (lf 31990043814) (lf 31990043814)) (node (lf 28105874121) (lf 7327988395808776) (lf 28105874121) (lf 28105874121)) (node (lf 126583) (lf 6274522567693348) (lf 126583) (lf 126583))) (node (node (lf 28628560531) (lf 10464699363344) (lf 28628560531) (lf 28628560531)) (node (lf 33321) (lf 15421642156076) (lf 33321) (lf 33321)) (node (lf 25473561) (lf 11291505739788) (lf 25473561) (lf 25473561)) (node (lf 34291182814) (lf 7331291494119466) (lf 34291182814) (lf 34291182814))) (node (node (lf 5155429569463331854) (lf 11565283686424) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50690224) (lf 7473268886903872) (lf 50690224) (lf 50690224)) (node (lf 15491736383648) (lf 5992632319232014) (lf 15491736383648) (lf 15491736383648)) (lf 214325)))) (node (node (node (node (lf 99973) (lf 211277) (lf 99973) (lf 99973)) (node (lf 15418974878872) (lf 7892864646271000) (lf 15418974878872) (lf 15418974878872)) (node (lf 30789702341) (lf 8740320219015244) (lf 30789702341) (lf 30789702341)) (node (lf 8530729332999330) (lf 15964432289812) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7048438653193348) (lf 14044983498768) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15965644998792) (lf 47737884) (lf 15965644998792) (lf 15965644998792)) (node (lf 28105348749) (lf 15972892200996) (lf 28105348749) (lf 28105348749)) (node (lf 62248651) (lf 16789874468902) (lf 62248651) (lf 62248651))) (node (node (lf 9573450028423176) (lf 17479217511478) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 91699) (lf 8949360036965416) (lf 91699) (lf 91699)) (node (lf 124627) (lf 5851894024521736) (lf 124627) (lf 124627)) (node (lf 62069) (lf 8315765919867940) (lf 62069) (lf 62069))) (node (node (lf 41758355) (lf 8947707548285968) (lf 41758355) (lf 41758355)) (node (lf 25416263339) (lf 8739767510407222) (lf 25416263339) (lf 25416263339)) (node (lf 38427) (lf 8174063136557068) (lf 38427) (lf 38427)) (node (lf 208137) (lf 8597929704060976) (lf 208137) (lf 208137)))) (node (node (node (lf 9710085) (lf 213335) (lf 9710085) (lf 9710085)) (node (lf 15690632610948) (lf 25004373016) (lf 15690632610948) (lf 15690632610948)) (node (lf 54365831) (lf 8953901428043860) (lf 54365831) (lf 54365831)) (node (lf 62245573) (lf 6626364143719444) (lf 62245573) (lf 62245573))) (node (node (lf 7118946179815563) (lf 26213891100) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6051088909) (lf 55617564) (lf 6051088909) (lf 6051088909)) (node (lf 8318658068973708) (lf 16247771682858) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 25168269071462) (lf 16791216646192) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 23798817421) (lf 14044996081728) (lf 23798817421) (lf 23798817421)) (node (lf 31269) (lf 30108860456) (lf 31269) (lf 31269)) (node (lf 45591) (lf 7330462296989704) (lf 45591) (lf 45591)) (node (lf 128747) (lf 6274522836128806) (lf 128747) (lf 128747))) (node (node (lf 14864921996436) (lf 8738250581634064) (lf 14864921996436) (lf 14864921996436)) (node (lf 8202770973) (lf 25818595386) (lf 8202770973) (lf 8202770973)) (node (lf 8811378329097370) (lf 6626775386841100) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 215325) (lf 8601228507404338) (lf 215325) (lf 215325)))) (node (node (node (lf 10231303) (lf 207203) (lf 10231303) (lf 10231303)) (node (lf 6587436581) (lf 8740313239693336) (lf 6587436581) (lf 6587436581)) (node (lf 31327621829) (lf 15349712975884) (lf 31327621829) (lf 31327621829)) (node (lf 62770887) (lf 8597238751192084) (lf 62770887) (lf 62770887))) (node (node (lf 27417449604) (lf 83484) (lf 27417449604) (lf 27417449604)) (node (lf 5408123594653059084) (lf 7049402587835422) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 107089) (lf 15971287879740) (lf 107089) (lf 107089)) (node (lf 65922739) (lf 16793901000772) (lf 65922739) (lf 65922739))) (node (node (lf 40708755) (lf 17483244043348) (lf 40708755) (lf 40708755)) (node (lf 33065624726) (lf 50364460) (lf 33065624726) (lf 33065624726)) (node (lf 114327) (lf 6624438924614668) (lf 114327) (lf 114327)) (node (lf 33618507964) (lf 6908254392180778) (lf 33618507964) (lf 33618507964))) (node (node (lf 8194894349) (lf 27418204176) (lf 8194894349) (lf 8194894349)) (node (lf 11197297584794654) (lf 30113579066) (lf 11197297584794654) (lf 11197297584794654)) (node (lf 48671) (lf 8386818638116876) (lf 48671) (lf 48671)) (node (lf 202023) (lf 8600954971672636) (lf 202023) (lf 202023)))) (node (node (node (lf 4758337232222555140) (lf 199555) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 12866057) (lf 12529507520540) (lf 12866057) (lf 12866057)) (node (lf 54368971) (lf 28363014180) (lf 54368971) (lf 54368971)) (node (lf 33481411241) (lf 12254120535076) (lf 33481411241) (lf 33481411241))) (node (node (lf 27824823947) (lf 25007256620) (lf 27824823947) (lf 27824823947)) (node (lf 31988468878) (lf 8739764289181726) (lf 31988468878) (lf 31988468878)) (node (lf 28105872017) (lf 7328125834763272) (lf 28105872017) (lf 28105872017)) (node (lf 6741826535768509494) (lf 8315216164049956) (lf 6741826535768509494) (lf 6741826535768509494))) (node (node (lf 28494080658) (lf 20438855696) (lf 28494080658) (lf 28494080658)) (node (lf 61993) (lf 17072526508076) (lf 61993) (lf 61993)) (node (lf 59093717) (lf 12253578421260) (lf 59093717) (lf 59093717)) (node (lf 33354305) (lf 15965762911274) (lf 33354305) (lf 33354305))) (node (node (lf 15277240431766) (lf 13214557419544) (lf 15277240431766) (lf 15277240431766)) (node (lf 25953394848) (lf 8951424842508352) (lf 25953394848) (lf 25953394848)) (node (lf 54887) (lf 6626363338413070) (lf 54887) (lf 54887)) (lf 219451)))) (node (node (node (node (lf 99975) (lf 210255) (lf 99975) (lf 99975)) (node (lf 20003) (lf 14588952205336) (lf 20003) (lf 20003)) (node (lf 30791801541) (lf 34144844876) (lf 30791801541) (lf 30791801541)) (node (lf 27576901) (lf 6203739358644244) (lf 27576901) (lf 27576901))) (node (node (lf 3938827) (lf 17480957361168) (lf 3938827) (lf 3938827)) (node (lf 10488934528992266) (lf 48788508) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31864494789) (lf 16385209064484) (lf 31864494789) (lf 31864494789)) (node (lf 62772907) (lf 13491876431914) (lf 62772907) (lf 62772907))) (node (node (lf 9575653213214728) (lf 13770116599866) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32662972051) (lf 25813876776) (lf 32662972051) (lf 32662972051)) (node (lf 6128983214411523140) (lf 11288264067080) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484559065) (lf 6909078220601380) (lf 33484559065) (lf 33484559065))) (node (node (lf 48049799) (lf 8737288508952592) (lf 48049799) (lf 48049799)) (node (lf 25145726619) (lf 28501911606) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 6274244468558860) (lf 113355) (lf 113355)) (node (lf 211217) (lf 8600953361059888) (lf 211217) (lf 211217)))) (node (node (node (lf 39129733) (lf 212315) (lf 39129733) (lf 39129733)) (node (lf 10351220159693830) (lf 7472301445513240) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14114132549) (lf 34156379256) (lf 14114132549) (lf 14114132549)) (node (lf 60132005) (lf 6274932737073172) (lf 60132005) (lf 60132005))) (node (node (lf 3896777221) (lf 51140636) (lf 3896777221) (lf 3896777221)) (node (lf 14641550861) (lf 65073180) (lf 14641550861) (lf 14641550861)) (node (lf 14918915655) (lf 15348380230704) (lf 14918915655) (lf 14918915655)) (node (lf 34288293583) (lf 16241729263666) (lf 34288293583) (lf 34288293583))) (node (node (lf 28093784713) (lf 50415168) (lf 28093784713) (lf 28093784713)) (node (lf 59941) (lf 34135407656) (lf 59941) (lf 59941)) (node (lf 60951) (lf 6909074462504968) (lf 60951) (lf 60951)) (node (lf 66975419) (lf 8174891259944998) (lf 66975419) (lf 66975419))) (node (node (lf 79387) (lf 7894100523119632) (lf 79387) (lf 79387)) (node (lf 50690747) (lf 7895068232945722) (lf 50690747) (lf 50690747)) (node (lf 24422989) (lf 8315625259687948) (lf 24422989) (lf 24422989)) (node (lf 210207) (lf 15968178830396) (lf 210207) (lf 210207)))) (node (node (node (lf 43851399) (lf 207209) (lf 43851399) (lf 43851399)) (node (lf 12866087) (lf 8952244107526168) (lf 12866087) (lf 12866087)) (node (lf 31329723081) (lf 16795909023756) (lf 31329723081) (lf 31329723081)) (node (lf 8671741968485542) (lf 8316450967156756) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9501844199707654) (lf 13216058474526) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 46485135) (lf 8738252460682270) (lf 46485135) (lf 46485135)) (node (lf 13040393801) (lf 31733897278) (lf 13040393801) (lf 13040393801)) (node (lf 65399539) (lf 5992772710976548) (lf 65399539) (lf 65399539))) (node (node (lf 7400970914441363) (lf 17484863044704) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 28201) (lf 17481623703596) (lf 28201) (lf 28201)) (node (lf 8670640303869078) (lf 6202638773266444) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 130687) (lf 6626916852327466) (lf 130687) (lf 130687))) (node (node (lf 9998691925767180) (lf 28491950096) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 33343) (lf 34140126266) (lf 33343) (lf 33343)) (node (lf 114335) (lf 16786373245964) (lf 114335) (lf 114335)) (lf 197931))) (node (node (node (lf 20573393543) (lf 210303) (lf 20573393543) (lf 20573393543)) (node (lf 23800925861) (lf 15415736553500) (lf 23800925861) (lf 23800925861)) (node (lf 54367883) (lf 31730778220) (lf 54367883) (lf 54367883)) (node (lf 17073763371176) (lf 14315704852516) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 7258857692533894) (lf 34134096940) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737020433) (lf 8740314044999710) (lf 8737020433) (lf 8737020433)) (node (lf 30253882001) (lf 10188752431112) (lf 30253882001) (lf 30253882001)) (node (lf 65400503) (lf 6626778608066596) (lf 65400503) (lf 65400503))) (node (node (lf 77335) (lf 12526286288912) (lf 77335) (lf 77335)) (node (lf 31740441) (lf 7471893155181622) (lf 31740441) (lf 31740441)) (node (lf 59093705) (lf 14315162738700) (lf 59093705) (lf 59093705)) (node (lf 197891) (lf 8600952555753514) (lf 197891) (lf 197891))) (node (node (lf 21650813585) (lf 17062862796824) (lf 21650813585) (lf 21650813585)) (node (lf 102083) (lf 27432884296) (lf 102083) (lf 102083)) (node (lf 124645) (lf 7331287736023054) (lf 124645) (lf 124645)) (lf 222127)))) (node (node (node (node (lf 83603) (lf 221519) (lf 83603) (lf 83603)) (node (lf 85667) (lf 6556820569615384) (lf 85667) (lf 85667)) (node (lf 8036632260609156) (lf 8951426721556558) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625445) (lf 6907426805663764) (lf 28625445) (lf 28625445))) (node (node (lf 37558923) (lf 13425302336536) (lf 37558923) (lf 37558923)) (node (lf 61699755) (lf 52465692) (lf 61699755) (lf 61699755)) (node (lf 31867640517) (lf 14523476500522) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 16790411339818) (lf 121453) (lf 121453))) (node (node (lf 28089589389) (lf 15419384053818) (lf 28089589389) (lf 28089589389)) (node (lf 16655124874386) (lf 27424495656) (lf 16655124874386) (lf 16655124874386)) (node (lf 32941386389) (lf 6274243931687944) (lf 32941386389) (lf 32941386389)) (node (lf 17144231350488) (lf 8386821859342372) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857674860046344) (lf 37771280) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205151224986) (lf 8741141899952182) (lf 17205151224986) (lf 17205151224986)) (node (lf 128735) (lf 6274519346467852) (lf 128735) (lf 128735)) (node (lf 220433) (lf 8316454993688626) (lf 220433) (lf 220433)))) (node (node (node (lf 43326085) (lf 211297) (lf 43326085) (lf 43326085)) (node (lf 44387975) (lf 8739488605966360) (lf 44387975) (lf 44387975)) (node (lf 5912387943877872708) (lf 15348101308424) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577895) (lf 8385995078131732) (lf 27577895) (lf 27577895))) (node (node (lf 10346576397) (lf 26221245468) (lf 10346576397) (lf 10346576397)) (node (lf 8200149517) (lf 7892865451577374) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485730830) (lf 15972895346736) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66969319) (lf 15968193531964) (lf 66969319) (lf 66969319))) (node (node (lf 7329364009621640) (lf 14595960645708) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 16543283) (lf 14180660309036) (lf 16543283) (lf 16543283)) (node (lf 111303) (lf 8386818101245960) (lf 111303) (lf 111303)) (node (lf 65923773) (lf 6909078489036838) (lf 65923773) (lf 65923773))) (node (node (lf 15481371) (lf 7050087903559696) (lf 15481371) (lf 15481371)) (node (lf 17062723131) (lf 8739768047278138) (lf 17062723131) (lf 17062723131)) (node (lf 59095757) (lf 7330600272815116) (lf 59095757) (lf 59095757)) (node (lf 218399) (lf 8176268602279996) (lf 218399) (lf 218399)))) (node (node (node (lf 3359904263) (lf 197999) (lf 3359904263) (lf 3359904263)) (node (lf 27546151) (lf 11566088993820) (lf 27546151) (lf 27546151)) (node (lf 8177095005538440) (lf 11289880184852) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674634408839208) (lf 16237689076756) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27821153931) (lf 51199006) (lf 27821153931) (lf 27821153931)) (node (lf 62740135) (lf 8738527338591262) (lf 62740135) (lf 62740135)) (node (lf 10891858449) (lf 11013942417416) (lf 10891858449) (lf 10891858449)) (node (lf 65399509) (lf 11429461117988) (lf 65399509) (lf 65399509))) (node (node (lf 11416121877) (lf 66684542) (lf 11416121877) (lf 11416121877)) (node (lf 31752759) (lf 14596199980076) (lf 31752759) (lf 31752759)) (node (lf 31765077) (lf 6906326220285964) (lf 31765077) (lf 31765077)) (node (lf 33349183) (lf 8315766725174314) (lf 33349183) (lf 33349183))) (node (node (lf 10069194215795726) (lf 33323806736) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17070641) (lf 7472856570040384) (lf 17070641) (lf 17070641)) (node (lf 30257029793) (lf 11428945218574) (lf 30257029793) (lf 30257029793)) (lf 216365))) (node (node (node (lf 27017941637) (lf 221567) (lf 27017941637) (lf 27017941637)) (node (lf 31319216807) (lf 24441804828) (lf 31319216807) (lf 31319216807)) (node (lf 10891856397) (lf 15348108648484) (lf 10891856397) (lf 10891856397)) (node (lf 120427) (lf 16789606033444) (lf 120427) (lf 120427))) (node (node (lf 10876100109) (lf 15417633194038) (lf 10876100109) (lf 10876100109)) (node (lf 20897309151248) (lf 8952244912832542) (lf 20897309151248) (lf 20897309151248)) (node (lf 14390073069712) (lf 11703821554696) (lf 14390073069712) (lf 14390073069712)) (node (lf 66973367) (lf 8174890991509540) (lf 66973367) (lf 66973367))) (node (node (lf 14430743) (lf 37763088) (lf 14430743) (lf 14430743)) (node (lf 8471737899) (lf 8949636793922614) (lf 8471737899) (lf 8471737899)) (node (lf 56988313) (lf 16789063919628) (lf 56988313) (lf 56988313)) (node (lf 201987) (lf 8386136275182640) (lf 201987) (lf 201987))) (node (node (lf 30241275537) (lf 6414433812757528) (lf 30241275537) (lf 30241275537)) (node (lf 11427678725) (lf 28506630216) (lf 11427678725) (lf 11427678725)) (node (lf 124647) (lf 8388193296097294) (lf 124647) (lf 124647)) (lf 206149))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c18268c80068349a55001c0065839a71001c6f61c987220019a5e0609a3215284c610a866a19b99f26a5805e5a884523e190de3eb9a8a82756a30609a3262098866a1560f060865e68c4e470558b5d068cc5a3a74007832800681d99ce0609a3262098860689a721c787261c89a561589a8e252a07e06641a3001818268c855a8359a55066c19a00481a1001c18268c8006197a0ce69c46932be8aad001c00611181823919a31001e0ca0019a820609a32621865e69c87261eb960e1289a4a1a48ece5a88ebe16c9a91001e0ca1bd818268c842a6209886126a0d6695a0da69280064378f8619a866e19799f26a59a7201787261c884526a1cc4630f9a866a3808a248a02d836c4460609a3211e8e4719a866e67c8e466a560d7832818268ca0d31c7865e69c60cf1f19a0d14bc446366869214b8495832c18268c866a19b99f26a5a073111a071831cb7a29360c337b8afa3398e3d249cb5e7ef89260674fff41e8ffd81dc18268c855e162a07582fc19e252c92a2528b5d82ec07a0b5608f051a08d82dcc8e30760b3215804514cc7e228a881114bc026190405f0609a3201280660179a8667c8a420a882e5001cfae3e5853214b8bde001846d82bcc4e33c60ab060864a68c40b702d849542ac08a80b4e473659fb138dce362a08e453bccef23eb4fc343590a90e5c3960e480453bccef23f085f97edcc5682650bb2e38e9d3bbceee0024ef73bd80093d4d0d642e4f0f3a48e827ef48431fa8946210493f10e9fb5248c93e2488b5d3aacf0e3d44e9b3a68b323aa60a71fa8841828c0b62ab4efb11890b511dc43a01f8455118d0e63f1445b10e8459060cefa06086f610e8476699a06e6a58672118606f10ea06d118d9f202182a21188bee18f606b10ea06981cc2a235260074378f953bec4366998432695843a3be99f202182a21188bee31a863e8019a95060c1823ec9a9610e8456021867267c4fb310e8c6a116418306084766994f033c08f9d11dc43a193865267c9a960218c6a118418311d9a5e10e818267c80860a884622fb8c6231a863e6a39a963eca072155858281de076695607312685fa3f08ef23eb9a8a695a0071c7866669c5a8b34185313ecc47669787aa6a04d1b3468d1e2d74f233e590de3f0449330780461248c1e0118e020cbc32e1a941830609a563bec43a81c4183060867a11a86726a5446b10e8c6a36584620058639060c6726a5849a11d9a5e10e8c6a3658462005801e012807e023863a6739a8604c855214b8fae3ec8ef23be8f9a060847a69241831f8846a2f68c7632181823079a922418d166a3447710ea00667c864e3c8866219c84766999a5669c9a9612684ee1428d9610c8c6a6929a8a1188c7e005807e352863a67386f619e846a8288f9a4398fb111de07a6a1843a116847611560a304c853a341a09f3a29a8d826c43a11860971fa808e31b8839824c7ea0238c6e20f608f3488545822c43a3158459821d0de3eb60833488d55801c08610e98821188c6e31a9a961949a660a882e60b58aea2e2a00581fc25e683495f2e3895d677cb8a293509b4358ff9352cd9618f447702199f201f99ce01280161f8843a2fb8c223158c6231a9a8a6a39a962418a2a2058ff23fe8ef23c08f9642690ba11d9a56341856e352447716a85a61689a926779a4a3408c7a027842e2f88476364867a18e9a6581ec43a0238c6e1174f8f42e8d374358f8d056cd3605685453c8cf2281c99f181dc71e69c6073198864e19c9a726999a961c7a06f31a8d9618f80161184f2302184622fb8c6a6a586661949a72699871e0a8863d060cf223fc81820b2881581ac63218d80162fb8461819c432027846d818d0f23db605f3178e95816ca723dd90da418605758093be06a9845814cd96372604f814a04e4e789a24ea60534e597ee26a97f5813c9be26c9815812c09a31f846d33eccfa57450134339011811cba22bb89f22f24cfb5608cb65804cf733e8be633d60432e88a162b78aad80fcba22bc8bcd80ecba227488de2635ffb2e99ff976bc42e10a843276b48a7051818d223c8a62238aad628d8a26298aad80dcd2a362603339d8e7230748cb0e2804522fc8ca29f88bd80bc7ea2908c662104d2b34a8d262d7602b2bf8361809cafe0d94ccf43a9049332ccce2f68cc9808cb7228ca01f0e9a01b413a0174368f5d804cb6a0e98bba803cf5a43a9081802c8d2242600710e84620b98c6a291600337a8de23978c1d7ffcba621388de273898d7fec84e2655ff72139ff32e889da2635fef39b8ed1279cba22798b7e2f15feb3988ea543ecb020d947373df909243e436b0df875a1c4435b0da8a860d6472b1ca815615147331cd8b5a1cc5fe731e8d123585fe33138ce97f7cd4e7f6cd523075fd72e783727f25fd30e383dd7f3caa22a081122305fcb1e09fc5511d4461b486b25c3544751d86aa5115fc70c283c17f0cb6627089097efc1420528b5d7eecc0e2fa9fb702184617ecc2a218e5faf10a8451) (ReplayFast.packedGroup 6 0x43c8fd5236cfea236506f3fa90c941acfea42c50033fa9001410d07a4104f2b41e8f293c6d07a3c64fd34318fd13bbd0de3bb506743790bd3f9d0de3f94e534388e51377d0d23774be34278be12c9d0762c9506341c8b25417d06a2c9501b41b8b2529cd06629c4f434188a713c2d05e29c48db40688d90a5cf420a5400b3c280093bfcefe002447310b84718a4c30a0f0cb9e0f0628f2b38bbb2e48bb98a2c03218f5d4b2b88b8675262470c483dd7f2cb9e7f261e32e2a1e181fcbaa81f61672e8a16584ccb028915a5f2eb9a5d6a5c44684c4ca72ea9a9514bcca614b605331aa051352c4463525fef2ea9fed20cc7ea20c483f1fa883d368ca1e368472b11087290abca220ab445f10e845d115c43a115449710f84952f4cba22f44bcf2e88bcd2f2cba22f24bc72e88bc5295ca162954a4b2858a49294ca1629448371fa883520ec7ea20e498f2e9898d2f5cba22f548631fb8861151c44215149932e98991262cba626249972e98995266cba62664ecb2ea8ec93b4cbaa3b45a330609a3118fc44618f4643111864118ec44618e4633111863118dc44618d5fb31119fb10f9cbae0f943db2eb83d90f7cbae0f743e32eb83e13b5cbaa3b5608f110a08d056c44205649e72bb89e58a1ccb238d43eb2eb83e9896cae689662830ef8b1e25d627f21389de231627b01a811589dcbfe33b61e32858dc6878607f37ea07d89ccba62138aad89bd9c66cc84c26e5626b3f68f71899c35e0d982ce03b60ff2eba0fd898c89a2ab4ffb3798e413d4cf523fe4ecf3158cf121fcbaa39b8ecd070d04a21f41b706d81c2011625f0c49fd16a1cba20fd9a85896cdbe38e62572e782f60f062532dc82be84b624f50d82be5b448972ab8896049622f88b96e9892ce5e3968c1d403d0da4034f6b3fb8f69891cdee390624339387920da5aef05d9aed851cbae21389de851623f1dc8e9d621cbae6214a332838a31291c1760eb48272919d4a2098d5588ec0ce08b623758486ce5a76233345a19188bcede5b9622b32d96a5889c84a22161bf2dda1bd677cae667760ab2dca0a9888cb0238e621f3908c922ab621b0b2a0a9885cde638e62130b283a93c1c00a41e8f05293ca162e28a4d883d346882c1765ae567b4cd817659e5fc72e7879a7f159cf2ea99cd881cf5a3cc4f3f3fb8f3d40bd0f240b620317c933d87fcb82866cba20fda19987ecee25ba59df28599dd422c9b62da8b92234a1f23cb8f3a43c90ce40b908a25d8a5a2ee61f72838abe0b28daa2dc8a35752ca1675261f305d89aa0895a572859a5587bccb62b480ce21289b222161eb2a18aaa38e61e72e38e95878c82629159df36f99dd877c38e874873d876cdee1a961d70738425874cdee872832a16e86a5873cb8e3a860170af83a93d3c33e2dd81763d3a0160e961cb2eb832a0e383e9871c37e1d682ba0ea61c32a98aa21a761bf05d83a586ec8de2d7469b0b28b7236aa0a91a5c6962aa869986dc31a2ba835d86ccb322cd873983bcbae83b61af2e8a19986ac10a80940ef03e80ee01161a72ea8e5662161a32bf835d3f6d0ea3f6619f28387fa28b619b2bd8bcd865cd72864505b43c905a29c619337c8dfa3074a4f2ba8a4d40ed0ce40e618f2e89a950dac6220da60f380ca0f1862c6720cf60f31ce873e18aa0f1861cc9633c61837ef804585fcdee38e61571dba15585ec6121f3617729a833d85cc0ca0cf5fd32eb9fd185bc386011616b2b189c62ee60c7285a0c53e0cfee3e061672df89ee2f261630428cf1857d0da3d3615b37a8de230761573988e9d854ca723d190f241661072ea83de2d68ecd3dbe1063db614f39a8e66307614b01e82d600c819d851c1d226361432858b86293613f2858a4d752c81a29147b71ed9d4984eca16291508f424908d84dcd163e761330a8863184bc37e1d483a984acf5a3d2412b0dc82f66a383c1049c1260038129849cb823a761233228c4a33c611f32c8e41846c0ca22061170afa0ab283a0a9844cde6843cbaa3958ecd842cb020d7610743c907d840cbae0ca83dd81dcb0281d60ff0e281b60f650ef43c90ed83ec1f60e960f7198833d83cc53e30760ef0ca9fd1832cba283260eb2e7877a0e083c1839c6121f660e3222904b41290ea402609f2c0a09d413d0da41360df41290ea3d260db39ba0d7379a0d32ea8ecd833d04a43a8f71832caf26a560ab28d904e4368f5e0ea609f0fc83120d7607f3228ec981dc31a0d7602f36b8dba3074f7f4248f7d7f5e00e0ea4f5b43a8f596a5cb822f35a930dc9fd66a3c3aa6a2cf6e43c8f556a1c3127f45a832b98e39699c84a2205a5f0e283dd114c0661145a572e1881a2925a4b23b9ff53e5c0de3e590de3c459f332a8ca62ab59cf39b988737f8ecd02dc43e32a80b5620cc0630382aa18f56a301e819d583cc4a33b4faf3138ced3e7cc4a35544631108461001c00682a9a653e2cebe3574f8708e818d17dcf9e3af90d64308d5d001c00683244630518545017c5f61188f89)) (q (ReplayFast.packedGroup 6 0x1dba43e85556772bca17d566c2f60dc8ac20af8b728378a3641190568188f6a83e83bd563cda68ae53371009336563959a84486ca56553372b082be2e08b7210482f65ad8e0a4cd86ca59e96760328e1e837567b0bd83722bb8bc659e89da0e9a2da59f56b70bd8ac20af8b822dca476883968a5ad96aa032a0de0cf8da63d1a156818a38a5a656b70dc8aee2798bc65ad89da05da2d65b162db06aa2d9883c2f60dc8ac20af8b822dc84122bca2ea844a47a88396ba0e990921fe8f565aba062276a41e0ef60cf0f0a0ce28d64771049342844934559ed67a2df89e62f1967626789d2032a47659f647b2df89e62f196ae26789d203296ca91dc84a8d6645305d8166830c80e002d002002568f01f818d4cdd3361b293414cecc4a3a6488b2dc90823d68cce222933a369942b0b28a354cec32a37b86a62dc8e3638ea4762be942a91e837e1d2a211222d086857900e4208cce3d6832a37b86a62dc82be28d8da638d8e3a32c8afa91da47a1d283aa0df933a914968e830888991ecc963a687ce31284fe33c64771dba1ca16b87cd91cc76e3a687ce1a98c4a185a185830c0c60329612830968d83dcfda857833e83d864e1c450e342090e2421646f333a15e41f833e28c8872915646b3b696e5919c0a689e64631fc8b5d917d06a002645b0338229915cb622ee64535a389c65a44e6b369a155399e0d23b5a2163908e6a3998c8a3138c1d913c6da584644b01fa099911c60a910c47a1464ce302e8515336ccda3388c1d11fc47e145643f3a88c5a843a2323b4643b3168dc990de06250b643318287cd90bc73650b638306aa38225e642b3398e41909cb1e244642306a8221907c1aa5b2636306a83bd50bc3828d84d7b35e942e2b396cd35ecac22ad943135bcd7a35b8c1d906e13e84e8e960b4a4173178839904c7fa0b29091903c2ca070640b0dc9fc58b7c3720f048632188aad8b5c1aa8b74a2f28ba2d624564072dba00a8b58a2d900cf56818902e8e4e3920ef63ff31988318fec09600263f704f818d8fcc31a0d963ef21389898fadfde8f9e24a3a563e30dc83a98f7caaa0d763db06a83c58a1c84a8a163d70fa81db07681e201163d33db8bb98f3c1060d663cb395a3c73798ec98f0c1060d963bf34f8e958eec62a36848db23680098edccde30763b331ba0a58ebc9c22ee63ab2a68e4a2d763a72aa83658e8c3120d9639b8e68a358e7ca328e6ccce8e5d0822ee639329a89758e3c9a68a1638b1e383828a4638737886358e0cb1e0ef637f2138a018decd7e35ca02d8ddcd1635563733d683a58dbcb7e80f636b3988ea18d9caa2266633305da3318d2c8468d260e31fe8b6e8388a318d8c796895635f02088398d6c2f606a833e85790358d5caaa0f7617721281aa85d9035837e0de28d61774038885222c88a2218a2a85d63532bb8bcd8d3cad63698a561fd8e22222634b02e88c18d1d02a3d850bf0bd81aa42f634340e8f798cfe24a2d7633b3a88e9e2d78c5a3478d558cde11623063332dd8f5a40883a62c789098cbc07a063632b7ef8195040c10220a88b98c9cd023098cc2351a32341790a58c7c38e0fa631b01b81198c5c0320b550373dd903642f63132b999de36f82b284e833e1fda30f29a88818c2c84e26363078928e9d8c0c8e625462ff21289758bec07620d62f743381198bccc5a38f62ef04f819d8bacaf22f162e70bd83720ef62e33a08b5d8b7c3a68b6da8a0ef627f0438afa339a27d8b5d02a41441c32db87fa0708a318b4cade86362cf0c780458b2cc6620e50e3333900e8578a360cf8da629a90e18b1cb822f4405f0179fad8b0c84a23489758afcb1e25d42af0c782ad412d04a2204d3734d9fad8aecd3e3a64f073958ed12f8cf062f862b72e0a2b32bb8bc58abcc5220e62ab0db8b5d837e0de0cf62a711e85d9121c47a1a9432f121832d8a8cb7a2b78bc58a7ce1e28d629b34b85458a5c08e31ba0998a1c8d225c628313d86a1899cb6a8a3621b36fa2032b98e3684ea13e337a04985acce638d61172a88e41812c08a20e60232e2a139804c1ce87250f3237898d43acdbe38d50e711e8695438e28622150df2be8ce62308aa238f50db2df8bc5435cce622f50d33148831433c06e01d8a49432c0aa2ab50c720ba13942fcb968a050b72baa265209ca1620950b32dca21904acb9e04a509f2dca115424ca0e808507b2e4a0113e2cc7a3e25077179a20141ccb9285a445331184513fbc4c281243c72e783c5119c42e119446f10b846d14dc43214d453b10c8539203c7e220348131f88811202c7e220248171f8881525dcb9625d4a372838a3528bca0e28b43cf2e783cd0efcb9e0ef43cb2e783c93b1cb9a3b1497f2e5897d25ccb9625c497b2e589793f8cfee3f84f674248f653bfd0d63bf4f174358f15394d0e63944ef74398ef53fdd0e63fd505f43990b540ad0ce40a4fbf4338fbd3ced0ce3ce4f434368f410a5d0da0a54fcf4368fcd406d0ea406502343a90213fad0f24174fd7) (ReplayFast.packedGroup 6 0x7e82168f483bd966c1724dc65971558552952a5826e065930668b8e7ef818e01a807a0d8658f963854a15585526c5a5826ea658f7b99b463a285867b865871ada395960cd16318a52e82665272a08e562e2a05e949657f7efa32d817cb8a371a05e84e65537c9870a7c0639700aa396844a1a65d1973a103a581949e55200ea5258e5e1a65a1a57e2b2876e1d28e563b4a1a6961951e2da81725bd837e36183ae5c98f5a26da395962e00e0eb6587869935a00aa1a6101a5831b8944195fe112869974595ccf5a8e5402b958a57200aa1a61b79619795dde67958556782657b6ca9e561619e0995dc15a34b872a2d765532e28e568648dc69548e9595cc6b600a656f1589c2100ae1121dba1a66b7802995ac3ae959e206089655f54c862254864bf1929ce57d4c5061155adf5d186225ea568b92f95ad3ebd7a2188973d00ace563b4802a16a87d900ae10e869876e9408aaa3958ed28448fae1f6802a5a285b60f9402b869876e940802a9589add79dde767d485621579b817d4de1e15b9b0d6b7dd6e749856215b9cde11d9add79ddebe77385926cf5c937249e767be854a7875e77155856277a5e1b00c82e5724debe7a4857a7734faf3958ed23eb85b21f64faf724a56200aa10e2a0a1a61dba50237e8aaa84483660d7a5667868e263879f523eb9f5d786c06e115a55e786856258484d61289e75786ce26786655f01b845633d8cee042a1e20b98032063a55e15b85626c3655f58486c65a15c93958a55e869876e940a1120b7a10e37e8df295aa56e3138c6a724656f7d58c56955656b3728cee7d565673898e1e7ae8fae7b0655f958802a3958b8a3a58dc6116a112869a10e1dba50237e8ed235c8cee94ba5420b59c933899e1a19a9c91949ca8294ba542864802e9495b7f7efa4ee063402b869876e00aa502749402b3a48e8a3958ed2345a10e2a0a18e869876e9408dfa2aaa1121f6a56294d960e7d5861216d8d860f9968a6dfa52e355a542955a55e0b582e600a8366209811d6dfcaa22a08c5e354819a28088b68139b7e1579e15958c60a1f6655f3458dfa37c8a823549fda95087ea956e13a0b965579559e2619c9c31955c66e19a9c9d7d5ce263879f55954ca8293da13a317a541952e54a6c3854a6d6654f2af86995a2d69a5a2a41e565654b157855277a6547252818e8d58399950c03e010a19194fdb3e7a4a53b15d9dcd94dcc62116653301e82e594bc01a007a1912c3cb7605f83b10edd69205c936d0e8c3a22c383b5381cc8e381652b4b789c252165270b580461fa8a49948c97a947cb0a2ee651b6e88e1a6e5651704f8191944c146064650f0218a55942c0860238a4983ee0fa4204b133de903a3dd8b9e06a884a3d08b1225d65073619fed8dccf7205d8b768dc64f784ea4f684f650318d8d9e366a0d193fc38e10664fb84fa13a0a8a4f702282d593ccb322cd873d695cae269564ef01e808229241b70c781b593ae24a3a841b706d88cb0c783e60f8832623241c78648ed506ec1ba0718045939c07e83764e3853a4df834a1978658ed1936c3fa1f564d70e383e1934ca862a988c1933d08689941cb21781ca26364cb15e9dd54fcceda4fc64c789a87110c7c3860c783dd930cb8e85564bf18895bd0abc3860ab5fdb3459fd9563cab62dc89c205d8bba41e90822c7902233389125638a35914c16e91464bb15d859271e4d373c690ad181c60630f8d363f264b73b6978d92cc98628064af3b6973592aceda52d64a72d48ed1928cb8290e649f0e4863990ee10e3958df23a7a43a3a8556392795620b093ed927c2ba0b2949d8b3c3268b3649b07383e1922cb7e922649705d9aa1924c9e22f4635707383e5841e3562f38a822a1a1058d5cb362cca3568344bd72bb89f22f5648f0dca255922c9ee2f464873018d5528bcb6e1fe8a2d920c84a8d6647f91a9b721579ea991eca862f3646f91ba47e91e9e961629b3991fc54a15d85726d0647b156855e6d7646f91b9dee6c28566772646f91b9b0615f9dd191dc54a15e85727b5647315685627c5646f154854e6c4646b15285766d5644f021a43f31aa099907c78e758540f3b6940d8d6c0ca8d662db2db8a35224c8ae2248aad8b5cc923238aad8aecb6228d620f4cea24983ed022244533b3139339837cc6282656b71fe8a31222c88a5b4567f1db87cd222c88a50d53373d683ad222d69e222950a2b082be10084122dc933e56483720bd959a3698b8285596964cd942e3dc8f763d6a15e0e9833e05d80ca5ac89e65a953375baa1a64cd488b2229435438c3aa3d98fdd0bacf6e91542df0ba80160b74d7b270817641e488b5ad950a35e969e5b6a46a5b686b25a182be2dc967e0fe888a4cf8bba43889b627096a65b096b25b1c1ea7ff567f5b686b25a182be2dc841a56496c6369967e185a44d5b1c2f637b8e3638e8a862be96a691c969650b8f723dda06291b56b75baa1a65a1a1121b296e5438c0ca41c89c6438567f0dc909e1d287cd59ece56))) (q (q (ReplayFast.packedGroup 6 0x1a2ce562ea91fa37e87f28438a8e2d78bf23b4868a565872e4d0468b00a91fa37e801e2fc868a90c845d1a2c02a47e8dfa007803a1a287d2063825e1f3468b00a91fa37ea10e010868a37ca1a688a863a6dd622b47e91ea37e5fdb2e28b8e82951fb7f691e6110802a1118732303843a00f801a00d8bf61a2a10e2a38aaa3958baa6dda22a3a88d5647e825e951622b00680362e3819d7f6c44210e84461a2802a7d39b764795f4f00680360634dfb00a8dfa1f35e733178c663a65b6b782858a6dc569b5a69e366e585767c4569b5a69b6a15c9b1d5a6c58a15f9dfd3ebd32a53c965e594963e27082ca4764dfb395802a865956237e8fad558cb8e3548ea137ee19637e8e568438a82817802a79987d14cdd61288a96e53ebcfae8658dfa4cd802a395a10e2a0a05e4ce868a2a88ed2844a4a25a68c6631a95615a6ce568438a82817a11200aa4a24ce868a2a88ed23a68c623179563361860a280961222da04e79c9f4e12a9e154cdd69a00aa10e37ca1a6558a4f218d4dfb865a10e37e8df23958ed24cd9fda88ca397184819988cce5600a93363168e9e318969a93c868a869a5026dde2326dd9eae1629b3d6ddc55a1579b7588cddce78385666c361b386c9e321579b9186cc5661569b196d3dece6d3858a77653371a2802a3958ed28698ea23a68c6a4cd85aa93ca50279d53371849335865e10e395a195485e1b24859b421589b11485c56e48561b36e69e3a1579ed57b7dede159858a7775edf6d4855a6c85e671e884062224faf3958ed216c8fad797c4aa12d9ded6cdc70a77255971108d2e56585456cbc34a0455adf318a52e1175a636989ade791858278a5adf15c857a7dc5a6377c9f221639f055c7cc62117568b3098d41565c03a86451db2ada3991a2c02a18791da86c8b8e2e08b8a869868a1f38616565468b1a2802a5a2a1128438dfa4d4971e18791da86ca1a63899add5c7d71e1c286fa7b4571f7db87027b7468b00a861e476a1b21a296955b7c3f20f7568b00a969a1f355975a286225c6951e4d6973a565972d0bacab60ba569b39585aa3b4524f1d690b1477c17608b51db3958ed247685aa3eb51db187802a1cca10e3958ed23a88d162a0a11290ea05e9508a8e2ea91da558a52600e87f22d7839a0fc87d1476c61e00a87321a2a1a647686224774faf00a87cd1a2c61e00aa10e2a38a823958ed28448baa4d0868a90e8ea28178d16960a52e950969a3eb861247ec7d691b83fa7ef839a82f4faf18793421a2969a8438e563b4802a3a8a5824cd8fae47e924e5aac64a774569b3958ed200a8ea23458442151803a55851fb1be870247e85721629b6216a9b4547edb16775857e16a9df13ebcfae18793421a2a1a647e95621ad91f554ac9d22f151fb18793423eba1a61ad91f94dac40e863524b492817e05c93691a2d52a1a28b8e2e08b8a187934200a968b54b979e5e493725de95970b2958d54ac02a85e53534ce8ced4bbc2be563524b4bc817a54a468b00a87ce2e38b8200a8e563b4a10e86985aa18493361d58d8616d85b2280924a4939ec61a29e61493c70a6e2856e1579f729609e29492d24e1c29b8a6f9924a7da524f6d09bde7b3924b48681fe4bb521b05f81724d452171649dd13ebc61e4d0802a844a1a63eb921648695629578b8a2e08b8e5cc973e5c782ca563a17a4d74faf187934200aa1128698622492924e54c95622e28b822e397963eb977e0b2958e85e9375558c02a8438a823958ed2844a43a3a8a05e88c534300a8e563b4873216a87cd4cdc02a8438a8e2a08e568448baa0668b8e6dfa43935cd3363dc402b844876e8e5a5864d095621a0867e35c802a8438a8e2aa8a823958ed22eaa5a61948622101a2929649b3616fa58d558c6225a65343961a396844934255886b250e55634d08d72961a39600a87c6869876e940a10e37e8df22a38aaa3958ed28448baa558868696c83fa968968a965819a2e39fbe565801a063568b37e8df22aa9e5e10f85c60fa838a5659b3e15d8586773a5827af5597066818e007807e7f69c91558ca8e3958baa56595629679eb1565c54a1559e129609f454d0cd72961a39600a87c6869876e940a10e2a38aaa2a08e563b4a1122ea83f2101840e964934296595621a1a5aa6cf85be6cb55636de9eb2161a5763a49f454d0d69a54395964d096de1ab837e0c2878e2da96126de820e8f49a622b181125aa4d73961a39600a87c6869876e940a11235c969a1ac862250e9ef60fc878e5654d73961a39600a87c61dba10e844a1a65a283f2969a5027bd8686799843e3958ed28448d7294982de5589c6d5a2e5868e5802a1f1a1a61dba5028438a8e2aa8a82395a1122ea968a7bda5ae96cc6b2518878e50565af101a5926d6a5ab8a4878e53581724c6629354c81724dd568b961a39600a876e1d2a112869a55e19f968a0dca2923dc8f5a96a840e3eb8b6a193a3e196ae396844876e961a5a718886b251865a334b872a17083e9967cd2e11863d3) (ReplayFast.packedGroup 6 0x33a674b06985c93e5c42e0268f959d1c9de7fe674337d8da19cfd9f2125673b2fc8c0233b67372fc8c0233a67338b58ce99cbc31a1a9672b1a9869637d863d9c9dcc219a9e499c8c8a222785268ecc08e8ec483720d8832825807631485259c7c7fa51550633d090619c6de7220c671781f93519c4c086117670f22c8cf59c2c086837670731285259c0c2a218f66ff2fd8c0e35566fb8e2961d921cbee92166f70568b5d245cd22151490f2438b0a24566f39bc87961e397419bcd7a61e696f18abc89e8ab66ef31b893d627ca822a1869d4d2d89e1e5879a4d266eb028811566bcc6a66b66e7708833a68560a71a586a60c8863d319cc66020a0a59b8c64a72566df37f8ed59b6ca7a2d766d711e85c99b4cc5a3178a559b3cc6a11766cb3958ea19b1c15217666c318a8dc99afd20a48480458dfc8c28df88bd23dc8f63fa41bf21381bd9aec0a604766b7264899a2138a098d0c0ca8d360434ca80ca58c5f3f18487c9209cae22095ee341d85ee584470323481aa0efa34225d46ff380885a81046fb1be9ee27d187027dc46fb1bf9ed61be9ebd1bfc70a1bf9f3d9acc5462faa0999abc7ee2868aad9aacbaa2858b8a3959fbd7ead60e312a5f57cbc5a21a95e577959f2e15e854a7bc5f2f7cc85627aa5eef7cb9faa1559eed7badb7228a9aad7a7de9e16185527ba5e9f7ca856e7a766a729d8a920d763df2a0a3dd9a8dac66a9857a6ab46a3111843e1a851972a38a1e18f86a1464df0a7c388fa7c551772838b6e40640eb464919601140e745d91720114003039800203a647b0f883e62cda4798c2c9de8c2669f395a0d29378a82817669b37f8df218e65f30ca83e52f2c9e22f28a7e2a1898e2d583d95adcb6e5ad4a472dd8a45838caba83841c32ae81c191cc27297c5b2f01b9b2d476cb62476597f19c997d8f8c54a91c41032b88101284cb6a8f84297284829599fcbaa99f662b319a629919c4fa9196697322960d54acb7e54a56df0c496dd1a2c1461a25f5301c9f519a4c3fa8d544532bca21510ac42a114639f2ad8b628e7668b0c4a68998bcade98b536b2bd9369841c402841668f2e0a2e9878cae2878668b0fc9fd125cc9ae21289719a1c38e2eb8e622e38b5d03bc3ee0c4836683f80ed9a0c8d249f667f28687ee2c08de62ab47b71e987b599ec99a27d66773b692bd99ccade2dea13999bc7f21fb89e2075898d99acde67eb6667955864a7136663141845d997cb5a3a861b31fa87ee2bf88c16d3e1b26d3643790d9045996c44a485858e7b743b33da83b1995caba42c60cf2dca0cd994ce622d763db1e5a3d983ecb6626988d283ea455993c7ea1fba64b0428afe22e66472d8a58a915660b142a609990cb0228687ee37b831a2ab663f0c4a10998ec75a0df83a9803e266803a1c598dc2c20ae91950bac2ea0f060cf0b283728335a931d89a9198cc7ea8e65a930b28b726a448ef1db87d106fc1be23b898d98bcb7a292662b290883d8edccd68ed509f2b0909d989cc8a3498c1d988caf23798e65987caf632965eb0d2a5e9210c0823178841986c47a1a859a706a9589657d082915589f4de878e4d85767157989d5d6d7665d68eda5d84fef3fb994e15899a53fbc55a163995d3c8c09e3c8442f10b8fed919c25691966170298115984c4421518c0a011660f01f971d982cc5666bc07e11758a36458a962a68a9e29e99ae6286607315850e980c07211765d7140a5d597fd0664284f933c68f9197eccf297dcbfa35559af16499ad97cc51218665ef25a93a997acba22eb825210665e7029a5e3328849561fe5e263f84d261f65e313784c661d65df22c811d976cc9612565d732580a612565d355c95663b6956d973ceda6115fe725a9fe5972c06e04765c702580dd950c1522e98bae16e8516090a541970cac65ef65bf53b8ee253e65bb026a59114dc13a14d65b7026847196bcba62eb813e96b65b322c8a0596bc23295065ab027a591969c7921e59575968c09e11b65973228ba62ea8d163626593321846d963c3722da83a5961c9b6591658341fa4572ada455957ccc2951d06a3ea654302881ed7ebcb02390597f198866a790591f647997e13598fd647c4c6138991d048cafa2c081213e3c0567eb4d473e38d453c8c5fe3c8846d2f6cbda2f78d4594bc0de949d0023c761672bd840a859527f21289ae25d527b49f927a011649b0fea499945c1ea872650318484061f264a32aaa0d190ecd9618e43d70f587d98f4c06a08ca5155fbe3d25fb89ae6055e1719a864e77a5c8f90e9c8e19a9e1590ec64a1939c41908c66a1939e1d8f4c9a626e97f58e6cae62e28dbe84e633f20b894d8bccb8e8cf623322a8c5201d883d88ac9aa908559728da01a86f4a2f2ae8a2d4d0cc4a8bc414f0a7814e0114f6f2968a6a2ee8f6e0f051fb6d79dee1649f1537ec07631488aa20e472f3488c62355468b01f819d00ae112395a10e37c802a47e8dfa2fc868a3a88e9a2e28dc91a2c68a2e391fa37e8c0a2fc8d55)) (q (ReplayFast.packedGroup 6 0x12e9db9a51de821289e319c5ce569c56943194866e783693f142a0897e7ce1e7e75d732979d723d562132dca211897c3ee897693b2c0a429a4dc05230a887628a8812a4ce816331692f1c7863da4ac4020f8692737b869da48e8c20f9691f100a0c9a46c9d2a0a637b379a37a3b54c8f3a78e3638e8c8e89240f70c580f680969173538ea1a44c2ba6ad690f433a2c9875cc4a38d47b70f7a1d60fa47ab1ea87b59b4e6d2295a13e2518ae28d745373418535a42c8fa21c880da41c96aa3f49cb25a89c9a40c26606668ff5f498423b89849a37e8daa3740b302d849602c8aada3ec022004811da3ddd461279d0d7b7c0220048115485d2167b7859615a9b053eec2563cac06a229442b016842a03741b306c8f2a3ee68f32d683e9a3bc78a04a62b30ff8bd527cc9f28ac68eb102a1ada39c40e86b680f40ba0620dca80d8d1cb76831a6720ac87f68d183a12f2c9e22f263030428afe2e1881a69589ea02488ba0b3a0b2061a3018dfe8e28df8a09214c85223068e32be8af228248eb23a8999a37d7e66188ee261b68dba3697ea3b697e1a36cede3b998650ecc3b241568d70a78399a32e8ca59a4f9310e843e145442b3e4842995ccaca2daa57228468d359aa8cf597a8cb3b6966da27c3fe811689ba26a89da31cc2e21d8002949880da30cb02a2fc3660d780a201b814d9eac43a9ea845da2ec3f21f668b72888a160b962e33a4a2e1a2cc5ae1f668af3658635a2acc2631f887a33068a730b842ea28c80ea14cff63e666c787d82ca4158f6a0e851fb47ea851221e6c615143372b58a6a0cd888590dcac22dc8e1e90da7fd34ccd321515f43a289e261979f41a28c6461929e41a27dcda1389cf150ec6da1b7943947ee89e47e857215d9b9947ee89e6db858a47e689f163859215e9b5da14e89ea149b0a16591f9a14c582a14689f7809b2215f9e39a26c4c61359d55218d9f221868971e886d651168930ae8129a23d02e818a391a22cb8a3958e95a21c29e0b56813271a811a20ca6225b90192f2c1d22f283fe2cb8b362638aa60f6687f00580121c78546301863da1ec04e3098906a1dc876203683307ca8325f868730b2876a6ad686f2e28dbe855524f0df924d948c2be04a651f0e0877a0f146a30c68dee1a8638340ba0628e0645b17ca459296cf7a948903a296897d431cdc22b990c52f2c3fe2f262bb2ada2b95adcaba5ad63132e2a311565cb725655b7f2859b7d906cb8a9064b1326c8b11903caba90364132aea4118d9e3663b563db11ea0a53dbc7960e081aa26da3da3dba51da1ac8e234e686736f9d49a18cae636fa17d845ca7e845685f4e2a85b3b893c13a9cd8235da02e3a9658326d903fa16a58125ec1aa40f8979a11e8461ce685b26da839a15c2c247662f7001885e8bd68531619b11a13cdea390684b315893d7b8e43e7b8a09939dce7239da3b680c8dea38f532f4cb80ca58d68472888a1e18e684302e90dda0fdffe16da3ed9fae7ea5f061432b9a141a0ed02e81881aa8afc3ca0f18a6a8af681ba06a0f106fc9de06f6463286a461a0dc5ee08966c39b08739a0ce8325f0661b0c6a619a0cc9c64e2682f07589d6a0ac8de264679f237a79e266682717b9685a08c9b65c9681f02e836186ecba686e681b12385d9a05cff6429638306aa38229a897d8fbc8de273a3eda04c0ca08a651f3dea06240e907e94789758ebcb668eb680f234a39306aa391948cf7a818903a41fa521207c81e25361832a48316860485b2168aada02c76a2c347371cd83cda01cb8a84f8e9ea00c2b21d28a118e9ca828e967ff0af8a359fec1620e8428b05882899fdc01a00f82d59fcc75e9eb67ef84f8a562b8a0959fac9ae5f467e7005a7e32fb863d9f7c56274a67db02182e598ac08a98a67d71649d5920fcc6e20f506f11ea7293ead06e3ea62cb292a2ca84f67d302184553a9dfde3a9671f1fe9485514e71e51463bf369a3bd1e0c30a1e083c9024cafe0b480910a2c27a0a281a62678975843cca62a0a10d8eecdb68ee67cf12ca5b91eac7a61ea9d4575ce06283a47b71ed9d719f2cf6a2c367c721289a222067c302b8495317cc5e316a13940fd03e3e083bd43cc9d643c67bf34887299eee07a256626b89a87159edc0a201167b305d87fa4244b0b2c283ad9ebcb7605f83ad9eacbf20115ee320b8a5541dd0767b893299e9c3828f667a305c83ad20ae4ee064409320a90ce93ba50a0246287268a2858d1c8d28d189099e7ca8a2d7679b20ba671900c1aa234a4020eb67972af8daa0dca7930b2876282a678f1e096f59e2c7fa5dc678727697c19e0cba62138a1e37d8aad167cfbe167677f43383619decaee9d3677726aa0099dcdf7a2419b918d2c7f68d2676f26a89753b2ca8e3b260c72b7a0c59dacaee21389da22e60b31fba0b19d9ce621cf853e355611b26fa1199d8cdb6368675f27697d19d6c47a14567532e7a7519d5cdfe3b2675323481aa26a87020ef8a624068f719d3c9da2f14ceb0438c4a) (ReplayFast.packedGroup 6 0x6e951e2b194422da8ace2ee9086857900e3698e665c2a3425bd8b8a987971a7529712032a34e8c497458d3e34e0ac833e3888335987d51e2b194422da8ace2ee90823d6837e86f82b200a99de9876343399970a5cea31e2aaa341a6ac2ee2a1951e2b1944284ea13e1fd82b20cfa332032a8c35c69d4a5c467932e28b5d8d0c87e842d74a3b6a86e5d14e675ce935a06e951e2b194422da8ace2ee908640390823d687a21098e6693596f5399cda65478ac6510837e1d4a12e29182b25c69d4a8508b865c4a3425d14ac70428e665d28ac63b88ede9e497392b1c10a399974a84283f62b1610b042951e842935a1d887a2399974a482921256a84221e283722bd8b823b78bc65d1899e8f9972e2dc82ca8848f563d7a062a0e904e0f09726297952a2768a325c687fa5c463e72bd8b822f18dbe8e699de0b4a22238d8dea8ab8c5224ba3e5842c10a399974a842a3022b1679f818a2dd8c0c40a832610b0428e668c09749800cb8e9e74ac73b8973906ee10a2719711042d70aa6a80f7042970a399974a03d8f5a06e8ac680096f610188ed800d51e2daa0025a1875e0ea82b267782ca5cb623b17aa239a27d35a547a80705c968506ec1ba4d6427f0c483f20f941bb03d8f5a5a1951e2daa00205c876a0eb40f75478b6a399974a3dc908203d95aa3b6974606e935a41c9712842827e2ee610b270a8227ff971906ece665d2951e2da90823b697462c080f656a8f72101827e2ee899e84281ba86a83665c4810626e89ae5c6972623789922638aa23279fae9e5ce3a36e8cf1842c7961f4876e5bd427f5478a5e2ada2de5cb8796a1b96f503dd082399974a48292120c483f20f683860e280f64d68ac62c080ed03dd51e2da920a484907209f97125d18afe842836603d806e011600354783720df95aa9a296f5042d51e5c2810a4d681a62da8e665d2920a484a7965bd837ea2795aa3b687965d183c62c08f728188f5a41f90725c4a0025cba456270a8225c6a83e1f3951e1d2a211800e1e236f9a82800a805a27ce665d2920a48483120fc96dea308ac5a00c0720d667975c28e621db87ce169873293c873e3a7839290e661f2b1974995ac2b286f410b399974a0428ac73b69745042c10a0698ac607395a92b1c4065478b6a95a8bba9158ac65cb971236fa1ea86a656b54783722c0840641f90828188f5a0ef82ee0d7a802940410b267810a5c489ae075972506ed51e0bba1ea3698dbe833972d042c40648292122bf810a86a835a2a9830e22e808a06e427f09f8e67a278e665ce8ee68449745399ce660fda61d399ce665cea56aa6d935995ace665ce8af695a899ea56656ba6c970a547a7965bd875256a8e56547837248292123b4a69e361972e5c98b7206aa5699e5d51e56aa9b25c28e665ce8af6482921239b887e9378de681797469e5972d95ad51e5a1a82605ca569900c37205d89aa90069bfa038f55a6ec9e65c669b7102a61da6cce66a6ad36a5ce4e6700a8e65a68cab642c4e67a68970a48292123b997462c08e65a68cde65d18ee6a27c02a5c2679383297459e3cee25d263033b797458b3c1ce93560472be8cf1215cafa39043173148e3109fceda5d240f3a6889ea482921203c94429e4827d03cd212482a3025cba9a227a82be2b080f25ce831656a838a8b3a0b103ccac20af8b720db8b364829212811a89e2bb841256a970a9e3839603c885622e87f628c9046415a0623daa2561e983a99e3cb725bda78e1d4a5210c5d20a8c083165cb6303a689a568c0a8850c5e9a227aa9aa0af831651069ab2ad8b6a27aa9aa51082f6a6c8f5e857904e0cfa7fe28c80ba3698e1e1fd97462be8e3a2a888b9a6ccb6a0db83aa1da9685a6bcee63b897468449749a6ae9a227a83170c5a793482a3025cba1665ce8afe101951e5c28ab60db8ee63b897465d2a216860cda69e44317482921209fcafe0428b5a2d08b360d6831686aa18209f69a32d58b3627a8822a6a60b35478b6a0e396f60e283862d58b4e0db8b362eb920a8519726a688bba26789a65c6a9a63d7904e9a4970a3b98ee25d1974a2bea866379972e2ab8a3282c87f6a6ac18a25469a7a6683a9a68c38e5bd951e4208f5a84ba6925c2699f3d68a12a66c75e5a168bf2be88c50c5c14e0c5a8bd9c4cc6a9c4489b2ab889a0d96997111843e1a5687730ba8752a5ca9629f8aa62a2a2d6144889a33c699311ba54632f698f2e1881a253698b26ea455909c1769099079391c15a3488e4615169872809d4a28169831929f5da5fc4461108745a5eca1e18f6977029a5c9a5cc3120f6696f375830a1e38ad206a83820f3cb120f3507741d969e58b85ea4e2678f1dea78da5ad0023c780d9432c3164326963a589cd9a59c56e7726963748855e6b6695f10f844217461830c3a181a56cb822f164772e0a1ad1a4ccf233b8dee1a463e3a56a4768f89e95a56ddee78e855677469572b082f6a24866683369532b98b8a323694f0668b8e7ef5f9f3899f9da52c4d2)))) (q (q (q (ReplayFast.packedGroup 6 0x857900e2b380ca0cf82ee29a82f20be83368c7888230b81a602f816e0598eee3fc88153d1cac61b4944125fc7ca5c68ac6510951e5cea266421a15e41fa0622b3935a56a82f60dca3620ef97260699ffe5c480ca217c2ba0cf47cb0018ac6510951e5ce8b6a2b3a2664208cce9ff972e3d6935a1f296f60dfa61e29187525c247cb2b19442547973a2da8ace89990824d681764088f5a030a4260e88d3e1d2a36a5478ac6510973a89990822b38b6a0018cce9ff8b8a5cb40c32b194420ae951d001d51e2b194424d68da603095aa0bd837225f800603297121f2973a2daa26641f90828188f5a0ef81f60de83a65cb82b22b88b8a84f47cb4d68ac65108006032971202e897e03095aa369a9ba54783722b1944205d87a65cb82be2b090920de87f63d5a76aa0397251e9d51e05d8b760dc8ac651082f699ca0c61fd82b28cca1be3dc8f6269983be40a9726069890a2339ff5001c97e54780c256a83722b194420bd8da64d698725cb80065c68b7605d87a699ca0c61fd82b28cca1be3dc900a3d28f6269983be0cf902a5c981a62b5890a84697122339ff11e9d35a54780065c681762dd897e03095aa0dc8ac6510973a106a26641f9082425a0623d68f3e89583ae477874a1e985e21f29709001d35a03095aa25f98725cb8ac651082f6369951e75297122b580060cf82b2831a1425ce900e93340074d680c256a897e61c972e3699d4a54783722b194420bd8f46857a062421a3620efa2665c981a65cea03a274a0c6217a31a001587354783722b194420bd8b720af8ac20cf8f463d2a15e8188f5a33390868d8837a86f8a328999726058971a1fd973a237958f2df89d2254497f54780c256a83722b194420bd8da64d6958e25f972e0af8ac20cf8f463d2a0623d683be07f837925fd35a369899e25fa2a25ce558f54783722b194420bd80ca08482065c483be3dc8f5a0de972e25f9d4a5ce971a95aa0c50decb720af83a5030d35a2b19442030837a02e80ca031961a5c4899e563a2b65ce558f5c4899ea08884e39997463b98eda41ed70a00a9749399cce6a2f437b030899e399935a0de970a41e973a2e084022f4507b07aa821235cafa885437b030899e2b19442235972e2b0951e0af8b7239981a64d6920e481837a5bda12e3d78f621baa15e4138f3a5d1833e28ca68e0bc82fa310973a271a4521f0821d0dec7a2030951e2b19442235972e0af8e664d6837a5ce8426270a8225c681de07988de9a18a2262e987201ba6bd0dec99e9a3a311030d51e2b19442235972e0af8e66069935a030973a0dea9b25c287625479686a09817208a8aef88183a10dec0c25ce935a2b1944203297122bba25a4d68da62b19442031961a03297121baa16a5d140c32b19442235972e2b0951e0af8e66069935a4839206915a39e4258c423cf958ea0180bf088907a03080ca02f83760dea0c1563d51e2b194424d688d65cba4564208f5a0af8eab05d83a21d2958d235ce660698eaa07a88d525fc9c6270a8c1235cac6510973a2b38da6547935a48392065c9a822a61a26641f9086425902e403a15e3cfa3460aca6525c69d4a2e19712032927e212a226a0482220cfa34e235897e1388c2a31e8cbe05b82f20bea45d994cac6510951e89990963cf9082408907e40b8176234a7769dba68208887f6211971202e8ae222e63472b19442547a8228999086857900e420902241f902e5c98ace369a1425c6a7769a087f65c48ae229461433698ac65109d4a2e1a1425c49746032a34d3aacade3aaa9b6896ce765c24eab369a67283182b21fd8e66547935aa2783a269981ea5c94e77100a18d399cda64d68e6639d8eaa5d18ac6510a25a5bd838ea4a86ea5c2625b99ca0c60228b7a2b7951e405970a1d48ede5d2a88a2f1892e905899e5c689da05da3465c95017100a2d13aad35a3aa96f699ca0c602287f62de8ade4059a665c9952a2f1a2ae38d5017547837e99ca0c60ac8b7a482921286f971a9a3a79a24b8e968928dea8964eab83182b299c87f62de951e2b194424d6920a484838ea4a970a994a9b60e881765c69d4aa4697125c98ad603289b2212888240290163aaa9aa8c769b71d8951d994c38e99c87f62de8a162eb935a48292123d8902a6999726a46971a994899e8a8665354781762dd890a233a651846cac6510884621397122b5a119a46cb7a285a79aa46a1ba80e8c9e80c5a673d8902a3d7900e2b19442547a7765c69d4a5c48ad603289b269967772dd81769dd4e773998b82399972ea6c970a369935aa6d97462bc8ac65108ac254782be2eb920a4848bc626786e638e8e365868a8e3788cb23398cde8ed9712032a0e25c689d22389726889900a3d6a2525bd838e39d8b5da6dcdaa5cb69b31008b8280fa31336a9745399d35a5ce8e6606e972e8c496f65478ac651082be8e787f62da8ace2ee90868578da68c782ee0cf80ba03280c65c4961a437a34338797458c4d51e2b194420af8ace0dfa80641e4e675ce935a) (ReplayFast.packedGroup 6 0xbee1022d698850a5c1ce97c428b1098422072c3128c741bb2dc82be1de875204a41b703289b208841af37b8b029e5a131062c84a234828a80241870c28dda1e683cd04dc2be28c40f32e28a166778dbe8e68e96022892290540c32b1944254782ba001951e030973a2e08f465c2841202f89f2863a2d22f4a48a5d197122ac972e26789e25c68b725c996b61fe88d2212904641481c240b901240a8cb625da7c6802961a06980ba058861609e40c303c970a030972e3b8974a3b9974604bcdbe2b9a21503cc0c25cb8ac65108006482921203c8f56818812e5bd802a5d2942e3b695aa5d183fa677a39a02281b503cd51e2da8ac651080f2030972e04bcb8a484920a59ea109030cac65108ace5478b6a0308f4a8578f5a33390868ae8a328998da604b95aa963a9ae23f970aa67971a93096f504bc0c23d28cce8ae8da6001a9ae5c283fa04b96f6855876e936838e0f885a693c412f5478b6a0308f4a3d687c9030cac6510951e2da800604b8f5e03082ee0bd95aaa6b970a0fe9fd203ce1c65bd40c32b1944204b90862b3833e02e813606195aa0308ac6510951e899972626b971200189a65c680f292641872b194425479086899899e3d78f76001837296383bea6b8162069970a184828104dcac6510951e2b3833e04b90868998f762838b9204d9712061a98a21a8cce5c68f0a3738e125d1818a56a83720f0a9ae3ae9079062c8de2b19442547a2662678ace00181d22638a7e2a28e3a9a18da649396f504dcac6510812e001813656a81d28518b56062970a1ba86e65d1a27e586418b0fe83e104dc84e2e98ac6510951e421a2662678f5e3dd83720ef8a12069874a2639ffe2cb8b462d48b568ce412f2b194422b3951e2da8006413a2ba28c87f604b972604d833e02e81865c4884e27788ba2bea341061d51e2da8ac65108ace28c87f6001920a48496b621c971a8998b8e27588de42081ca2548f5a058818a06183a696380460df95aa288a6865bd41372e9951e2da8ac65108ace28c87f6001920a48482f656a81d204d97125ad971a2e389d6237899226381ca254894e3278a8a0628186354a24a85b8b5d04dc0062b194420bd95aa07482ee2b3a0b20fa412f2b1944200181365c2812e0bb82f69a495a904bc12e5c4904e8ae951e2da8ac65108ace28c87f6369833e02ea3422b1944243786da58641379e3812e5c4904e8ae8da638788d65d1412f5478b6a2b19442413a2ba36996b626b971a8998b8e4208f5a04b8b1e0ea96861d9875e5c2a1565bd412f2b1944254789ae89990823d6907e40b884a2da8ace4138a321ffa2ba3108a0e2e4897249f81ba04b81ae0dd82f20a583aa3fa8f4236487063b08d0a3838c823948ddd04bc12e04d837906bca0e5478b6a2e4800607c8ac6510920e4818efe3c982fa2068be236381ad206cb6a2e48d0a06bcfea0dc81ad0becace2e48c8206b82f63d041bb02582fa0cf4103411902e8a140bf104a03d001d35a02f899e001a2a25ce81ba27189c2a0897125c688de213881a2b88b8622e8952433a3f5001c0be4d6972e040973a270971aa0888de5478ac6510800656695aa0af885e5bd838e9a182de1e9842662e485f2b194422b080065478b720af8a364158f6a1f2c37ea6947a7398a6861dba845040cac65108ac2001951e2dc82be28d90563da80be267a68e2e081025d18bc65c28ede2a0a2525d2887e5bd43372dca7fd040cb8202f899e0cd40bf2b1944202f80c31b4970902fc0be5478ac6510935a03096f60df81022df8f3e1e9972627983365c480ca1f284022f095aa0bda3622c4a1763738cb23858e425d147cb547837e0018ac6510a2d25cba99a42747a72df89d20cdc0064d68ac6510951e8a88bd25cb840256695a9040d51e03096f60df80be0018ac6510935a5c6817605b972e04083363d58f628188f3a088901606995aa1f2942e5c9974a361a4a68d943375478b762b1a1c651041035478ac651082ba02f935a2b194420329712547800603096f60df971a05b972e40595aa0cd810105bc2be2b09595030c0c202f951e2b1944205b95aa0bd8f3e25f87a63dda15e217497f4d68ac651080ca25f4f3f2b194422b5897f27997111e9c0be547935a2b19442001959a5cb8b7a2b783720bda3620ef972606989d27ffa2f680e40c3547935a2b1944205b95aa0dc82f65c687a65c48ad603280c23d347a705b95aa4d6971a5478ac65108006566972e02f8b7a2b787a61f2a74e5c947cb05da80e3cba2291e9c16e56a833603081032b194424d680c658680ba5c6951e001959a5cb80be1e981760dca1be3d5a80e5c989da692a76a21381020648a426b043374d6951e5c681762b194420dc82f606983be3dc8f7a3d68f3a86f833a088416f02f81671009fd22a18e7502fc0065478ac6510935a48392065ce8b6a2b3a2664208f5a333a7fe5cb87ca5c6897e0aea00e5bd838e02f97127529a56059a8060e841671d28db63989fb21ce40bf89990963cf9086)) (q (ReplayFast.packedGroup 6 0x4008f1e0ce829221d9d3641acc56912502301481327358d3e248886a01fa43e74f8c3614c88767ed9d353d4c1327358d3e01ca60674d8c263d4892221aa43e74f8f8612684f27408c7e3888cbe428a0069689bc2405c2328fd4f8701c84553d4c1327d49cd53d2c51222aa8f93d1c11a3cfc0220634f270958eff01aa8fa0634e1723c880d384ce7e3a39fbe063413334f813225fc66a25f48d72e3894d04cc57a1589d221649ad604c99fe095806a63a8d3e384858e066818e00c82e60b58b862ba9fbe235893239fa139235c5621649ad604c99fe01a857a748825634f818e0668b868fd9bc22398c3e253a98e290a8fa385849a14484fa2359d0234dce2228fcc7e0c3c09ea64413315885926b5857a7488c3e34f844a02e80560c38132134866a702807a3bf9d3221c8d36066818e00c88e619b82e62538a3e74f4eff01e8266066818e24d80320b982d62ba836684e831a90e864a7494ddf13fa185350cf523504d3707c823a0999bc274c809694ba9090c3c5621649ad602e8d3e19a9c0a0c3866e385430f0208a4298a82e60b7830e8094d0b04f8f850a4c0e2000809607ca3f66f0413334d9ce9023cfb29138c6a90fa44a126804a02380723bf8922342a93e13b8f2674e9c227668dde768a6e6746843204c87e231f809a0388f128018eee96d829219e846a75b4f2715b9c0a74b9d367408876a1e833a0268f0b4008f1e0384eff1269aa221a9af66ba99bea4f84ee30e9af26b4887631f809a0ce80e23c7906a3304ae32b89ae26b5856a6bd4e537359cf615a9ce1385dd3e1589da9384d8e615898ed34ddd9a1589d2d25fe56e70248d774d8562768458f235858e9f748d774e855a760439f31fa9910ddc37625f855e162859274e8e8a19b9d3d0ddc39e0dd88d67d48d0b685856e67f48d70e783763188c2e116850a23583763188c2e0e799fe1598e8a68148d76848e262354c2f01ca66125fc39e0dd858a67d9cd663798e215b9cf625f9cf23128512355861a3a48d1a1db98824929ce61c29cdd25fccb215b8c2e73d439f0e7858a25f856e1579cf63429cf230bce8a30b9cfd342c0ba3a29cfe3878d0a2f8a1ea34d9cee0848d934e7817e4bf4d37832a8e22828366227a39a0b74d0b02e8e127004cb71c8988125fc39e735859274e858a3a2897d30bce1a235497f74f839e19b9cd5235ce362f8458b2359cd61629d29235c5661579ce10e7c8d62b8a70a0e7856623580ba3849c15235c39e2358cb68ec83762f0897e3a2a93e38d497f15b8e0a8ec804e02e9d9a25fa93e3eca6e67688dde12684ee30b9d1a31f809a320ccc634d80e125fc56e708a3b2766897e76a439f32da3b20dd839e2f0e44e24f8c223188c810e7c39e32da3b274b88d638280ba0dd9c0a0d6833a2f08e8a3649d3d2f0e3b274b9d3a3428c3aa4f8fb212684ee383439f2b8a70a74a80ba0e748d732d80ba0dd8bc23858efe74a8e5274fa44e0e7dc0a0d6839e0ce88d5394c3762f08e163949d363888be13bfe3b274b8e5274d8c6202e893e3a29c0a0d69d3e28a833a388949d385cbc21598e160dd8e523a28be23899d7d385cbc29c28e153b0e5463314e173859c263878be1394c50a7ea4e1702e8e130d6833a384817a05f92c1384d2da05c93e1364ca2a4eb817a5204d0b02e835a74e9c0a74f9d2e0ce890628a94812f0c37632d8d0aa4f8d923088c6e2f08c83a4f804e0218c82115849a13b8e0e15b9da27668dde7468c7e0268cc642990ae3fd8f1a203817a0374e0f74e9d3674b9d02a1e887631fa9312f0c0ba2f04d93a4f80ba24fa09a0238bc32f0856e363dc0a19c9d3d2f0c35a2f09daa9b99d9a7088a2a5274d0b913a052342856e708864e75b4d0b702864e7494cb70dd8cb636f8be2342a93e363856e3899d35363ce267684d0b3a2a93e3898d8d2f8cbe205c817a5534cb732d8d0a3648be1377dda221d9d99364cae62e28d91342c17a3424d939fba6ee84e4d0b2e2a7ee24f8c6e878a13a8e697f22ba80ca5224cb732d8c833208d09363dd361599d7d342c93e3158c622f04c8315b9d3e24f8c563204cb72e2a7ed2f0ddaa3889da12b8cae274e85667604ae3165856e74a4ac73878e26769437725c819a2ac8ae22c28c622b1893e02380722f085527029d2e67f820e3a29d3e28a83764eb4c833889d352f8d3a205f93012f0c19a2ac8ae225c8bc23a29afd2f0c19a2ac8b0a25c8c6224f86726a843773a483752c2cb0a6b5854a6b34b0b15d85527354ae32b8857e1549d292b8dae21539ad52b1e0de25c4ab306689727489ada1599d463a49ada1579cda1599d463a28c6224f9c0e8379d5e0dd808e753897f28a93ae05c817a5514973248819a21a47271c98d9e18f4923248858615b9d21248dd3a1549d59235d2c205e93e121adada6bd85566b5485f04190f9206c1aa0dc817217b82263cb8f32a238f5a2c247ff0ff82951f2c31a121470740c8f728af46e72bea3350f3cafa37ba429040c1025ad4377023a50d) (ReplayFast.packedGroup 6 0xce8052038428f099893206640db428a00610b406331f84c2330a5468194023020819a1dc818e2508e627ef400b01880ba00888120a4855604c83527369cf20029c020d6833a0369cd213f85b27399cfa3af94b6508a3ca1b794b108ec0960168c3a21ca90a081a969036dc020ce856e6b38556736805a30e809a12e80da73b88723c2a909036dc0263898de099864e737868e066891e24d8e7e3848b5e0058722352400b04c83520a4856e6b385567368062204807a3429bba025800a638805a30e87f614c83320b98a262ba823a4008f1e2e2a13a39f9b7e07c8266036887273b423b0168c3aa428e16205400b0168c3a1f8843200c828e063823a0999bba73b813a025800aa42453301e805a1f884320b7a14a0b58a2623c80320a38816063900208e9bba04ea3f90d4c06202e80220a4856e15583527559af201fa43e769853224f8bee11d84ee21a865275a486b0a89fb20b5a3a69cb453301fa43e769867270743530a4856e34f906aa4f8869018c0220a4856e15580620d49a0266fa60a68443539819f52755406304c99f604c802273c82921559cda15b9ace01888b201a82561fd8d3e066818e023c14a23540631448f25008c8121fd829215b855604c8062219887621b808e25c98de6389cda6b399f673b853201e819a063893600880320468352384a55925cc08691389726b69a02754825a066818e24d802200c811a0b9835284e497391380867d499be6838532248c19a063893600c82e60b58aea84e408f01888760a4855604c808e70099e27d49c0d023c1320a4856e0239ace018887667d806a21b8556736853263898de2048e121a3c67273f408f01888760a4855634f808e19c9d5e7d49a1914cc2560999a0d018c29215b855604c868e0189cda11d9ad9018c68e018847614c483f09580a69198496047831a86845330a4868e0188c3a15b8d0634f808e1159f526bf808666f9aa214c8ff2801906610b9ad216c9ae63e29af9018c29215b81326b3883e734806225c85b27399cfa24888fa363492330e8922203497301699f6202c256066406304c829215b9ace20f9cd230e88f216c9ce673e8922203880a012805a0188a2667d9c020959e1a06349233418ff24198f8920fc13224899f6130883d248c1320a4856e6b3825615b9ace01a8c7e12f8c6e819a3f66ee468f30e829215b8132126868e012805a01889223d48c7e25c9ace67d9c02095819a063a3f623c80326eea0663e68ff62028a260b949732488f5231f849a30e856e155850690f8972686a0663888ec1248c49a30e856e1559cda680a43e13c8ae27579d063888c7e3b0a0651a3c29215b855604c8ab231f89227369ada741807e13ca43e7578672194a44a7039d422fb82a27ec868e0b982d62ba8365248cab231f829215b8132383892213b9ad201fa43e7478672194a44a7019d0a2fb82a27ec82e60b58aea8fc492304c8292155856e2ac892231f8f52025813a1268c3a10c9ace30d880ea428e1723c8d8fa409ced30dc7e23fc90023bb8f1e0a380e20cc833a82e9c01248cc7e30d902231f84ee6b489226ef4c3731f9cda6b69bc6741843a01f813e02ba43e7578672194a44a7039d422fc82a20114ab31268c3a0a4856e15581322ac8c367369ada2b8807e25ca43e7578e22a4d8cc63639c0d30dcab230d849a30e829215b907a13b90166b49bbe331807e04f823a42981963fd8e1541ec1322ac8c36408dbba16b9cd12acc49a31b8c3a0a4856e04ca06640890a642b8ff63c6880e23c8ab23d4809603781f241e84ee0669acd41ec19a6b44ab3126829215581327369d062ac84f207ca5c668050231268c3a330501713b9ad2388807e90f9d1d3d4ce0e67e84ee67d4e0f13e85067344c6f30ea55d30dc49a20f829215b855604c89722b885066b39bba2f0c06a095a3f52b8dcda6b69bc601c901525cd9f668099be675892301f8d09204c292155856a04c8d3e3949d46204849a141850a13b9a0675f9d0e20fcc7e21d8c3a957842d204cd3e04c8812394429304c9cd634f82920239d3e115808620f481311d8ae10a4c49a2f09d2e30e829221981327358d3e204808ea4f9f5213b9d3e74d99fe7408e2231f8e0e331a9366b590a6702807e31b481304c9cd62f09d2e30e8292219849a34f892221a807e90f9d3e9128c5674d8e2233290a63fd8532702881267f810e044897275282dd14cc06214c4bc304ca296735429304c9cd60a4a29674b429334f81327358f520a48c36126850a74d8c2613b9d0231f99fe21d87f60239d3e20f8e220218bc23319ad6363d0a631bcff62044c3704c9cd69f481327358fb2363483f19c9c090a4c1327358d3e248886a01f845604c9cd634f892221a807e90f9d3e30d8f5267f849a0a4893e3158c6e74d9d2e21d88123ff90ae3888cc9204c05a21d8812a1d8a2623c82e600c96a10a4c1327358d3e248886a01f8f5267f9c0a0a49d2e825883e2509ee10a4c05212681327358d3e248886a01f9022))) (q (q (ReplayFast.packedGroup 6 0x333888a2988cb1333c0223828ae288b4b170088e0a2b88b162678cb288b888932ce2c60364b172278021298c0da5ac89ee4cf489f0af8b722b4889e389a225227d00a333a29d042cb722b5904a04d402304280225b9445336fa39a38d889e8804023114969e036a1fe50da23600884870ca8dee1214453a4780d9042d6e6042959106cc1aa061410b04281b21148b9a0368af250d96b20bd8b7e279952a2f196a65b0899e27b8ad6212933e25ec0ca06aa17640d8cb23908dce1eecb123d08b168d841b311480da2bc81b24da969e47991ea4cf96b2542a3e6279952a0dc96d25a996c22ae81aa061968637ba18238e41b38c080d9042c8f206c810a11480da1e8933e2e0a30227c950a50d87ba88da21a5b441b306c833207c80da832806242547032dd83722e688d226a87028d8897a2988f723ac901906cc452036906a41e899e27681b204247bf0dca9be86f41b307c88f21e296c2a0e81aa3cb950a1ef81b1425c4161e8888941ad06a5a9507b9a380d941ad50a05d943647991ea0dc80da8f9a4125b4410b042969d410c5e21f350232b5a1711eecb720af87baa3b50172dfa8e53c7ce265b94ae33c78ae13fee50a90f4f53036a2a22228bd132ec0da5a9a77a5b047833758cba1e04f1f3ab84525b9a1a61af80c13a9cb728054a732838a7135ccb7605d837235c9fc932ec30a2c447bf1efa1f125dc7ba0a44453036897632e845245b916a8de4cbb5448977042969e0368af22e88cba84491f247b96ba2df89e65ab897638d8e423698dbe36e8dae2a38dea5b58c1e8928aba0b28762238a2aa82a497784480da32e96ba2bc8b7e2f189ee4d1810a5a7a236267952a5b289e65ab91ee47c8cb23378cd6892897638e8e963789fdd25dc84a3698dbe5b58b722ae82ca1d88a3682a904641490562c7902e4048f6a25da22607d83a1218e0a22184cbb04280da2bca68e88d899e5ba84528f28ffa36f8dba36b8cb233996d247991ea5a9a40e35b884a5b04c6f0dc909d042c0da1e8a0ca4da806222240db3c78c6e32e80da3a9a22237a8dee87a8e365428b025b68ee25a784062aca1aa0428cf2314933a8e6876e5b4886a5a54c6f5b6950a32e80da3a9a22237b8b6a31b8f1e3b8969e5b48006a1b99de5a582b23bbc75a0df90e28904c6f31b96ea28996da5428cba0368ea68888de237a8dee3b8969e001886a5a5876e9a28eee3a64ea731b96ea3d48cba36b8dbe369950a5b68ee25a7933e47991ea5b48ab60b2924e476969626d89c22718e621db96c25ac96a62e38ea68fb50030c4a6913edc3722849a8a0f04f535b68f1e3b8969e3d4876e5b68cba36f8da654296d25a58ab64934f5303696da3b8a5025a74f271d290b13c7cc6e5ba4f0b0dc81769028f723d6a58e1988a453bbc0f654296d247991ea564933e7f7879a0c283725ac89c20ba4ec322c8a09385dd161359cd1384caaa7f3811242aa029383c2f6284a12a0cf40db5b680da5a78c6e87e40632e28a168e68dbe6778e366a087ea314808a9fd8a9a37a8de2a218c1e8928061036c0da1ac943525cce5a42ea485036c0c225c80da5644d8f18f869d036cc6e363a8620364d8f0ca87a222288ee0c787da0f985ae9ca497325c96821e88cbaa18888a50c96ce31b96e223b96921e587d21d282925414cbb31b80d925cc0c225c8cb9341c796a244cbb31b80daa1896d125cc7a231b8a2622288ee5a594361f4874a5ba8b621e5897131bcae25b68ee684496e530dc05aa1d4ae300a969d2acc4068f049cb0b58a4925ce5225424943a529a41249c3be41f8a5e2ee491f3dfa38921bc03a010839a918469b1d6869921ae2420df875a3f78f66884481394d8fb23a64533100959110cc41292442932dca52106cd50a4cf96b25b081332dda401036d6e65b68eda5ba40633468e95008c6ba5a1400b24ca2ad000c1320a4856e0369ace0029cea1559cda34f8e52000802201889428e5406302098e26379fbe184818d008dce61db886a39686120a39cee0208d0a6ee87ea341818e14c803200d9cf218f8c523d2a62673799f673e870a025820606c400304c829215b80da6b3800a73a85567368d3e394808263898de3418d0a00887726ee81f209582661bd8e6267d9cee02581b273e881200083927f68c5201843930208925000dbba1bd809604e87220e49cde739867e14e8fb63c08f161199cd221b80de00080520cc82d6700406373c8c2621e80627348e8e73f891e42890667f98431248cc528d7481312e8811247ce2221e84ea33241b304e896a06c853921bc86621e9cf23148ddd21ace7e3879cfd14ccc260208d0a066818e6ee853267d830e3d48812a3e9cfa2198c7a32ea5fe7f9430f31f84be0c3481316c9cd114cc8f2309887a13a82060188cca73490ae41089ca10cc5b273e40db002829215b85568a59d4e6ba80da764807e90f9d9e099842e19c9c1910bc07e90f8921036c56e6ba847615b9aea1559d4e9829d96126850613b9a0a74480daa2a4353) (ReplayFast.packedGroup 6 0x1fa801e0108b8a272418706180e629cd27226bd2b63b992a9061c0e649c89ae1bd92b606186ea45449af03992721d3d2b60b8cede4af429798ba44e99c41872ea8b82395a1fe21b40eb0df8b6a89981721d7a589039c0421bd8c1218f874e26b801e2fc80e645291f22898ac20b082e2466837e1ac875a82a92023698dee093a1ea38da28211740e74a3818626d89ae1faa39a03991462d891320df82ca1d68b95039d28e061874e44389b61faa39a03a80421bd8c1218f89b6007804200e802e803a636a1582960bb82fea4980e50a5cda68a390868578ace1fa86da408a18a459a84246140eb007804200e802e80380e9061c18646d92bd093d0de194a555061c18649c8a72093912a46f82960304b977f5a45529cc6b2363496f0fea0e5093cd8e1d3928e09380c229c910e37682f61e583823938b9647c8a0e2b0942e3dc8f763e0901a3d090fe25b8ec529ccdda0bd87960e08e4e1d3928e2e58ace8958f723e0910e43f8ec6a208a7249f424f093a0e644a424f36383ba1d389ae106861250b8f723f68dee1e583823938eae1fa87ee3008bf21f3874a1c5871214a861e1a786962a1847a3908e52175824209388ba33c4e533028c023624d8f45489af44d89ae0fc8e5298f4ccf8e682e526bd1be36391b644e874e333830a4aa89ae49f51b700a9135463c0229969215429d0a677c9dd61549b1545dca9a38e515f7d08666a50513b1e3879247051370619271447c112339a1b1363c74e4aa81861bd80f630480420c68dee36349af26b82e9443d10e4668b7247c510f2da8b6247b4ccf0e0837e4574bbf10187ea0078c022fca39a333a3ce8f7835a8589fad1d3c18649c936a2bc81861d392724798bbe39d91b92efd28e1d3818649c911e44d88d223c801e47980420b68ba21bd8b9600e8a0e2dba0ca10084124578192443837e0af89aa05da1be6b08f562ef8fea392886d44dcaf239d9135447c74e06192724478b7e80f840246f511f2bc8e7646d51070ffa0c91d3c1864a3874e49ca0ca2e087ea8e683820ee8ba21bd841221b8e4a395910644791ee4eb8b76442511f23483822e58b6e45d910a3dc942e44b510723483822e59146441915645d8f729e9510b0bda7511d3c3ba2e881861bd87ea8e6a0ca2e0a68e1d3911e27b91064eb886e4428e562dc912e1e5a955447d25e104911d1d3c7ea8e683824a3801e010803a00b874e450927a0bda3624638f722dc90cf3d6a1c51d3c38245482f68d88f76857920e49f90220af91a1061c7ea1b4930246f83824cf81864cd913a8e690ce45182ee83a874e3dc8f5a88491314cdc1864cf8ba299080c1061d28e1b4930246f933e4548ba20e086f64d18b8221b8e564cd81aa4a1927e4af920e2ae81854d1d1a249fa3021d48b7290091294cfd2da4aa53034b686d245493024aa533744aa1664a14a630fb8a614c0c3f683249af4a3899e26b89b649da64e44a52db3b8a1124af52cf0c4a67d49fc7ea8e69299483c9e649d52071faa39a4a851f31faa39a4a451ef1fa801e010803a00ba39a03a51e71fa801e01082d698b50cf37b90cd45ace6245a516f03299c945acbae0e3a46143ec76e39887ea0078c120108bf23a782d698b8dc9438e106395886d437e556193a665433cba22bca6ad42fc32aa494e5398c801e333458f1638e510a5c3fa0a550bb0fe88ed42ac3728dca2dd429d0a615d855e7a650a76d8854a6d150974f0960606a984935ac75e9e84d672cda65d1a4c47a1a44bdf3598bde35a50932daa00d41ee20e3a8506b1de97ad412c6de1b89425402c17e05c93a53d4c2620664f1f1c7a6b13acc37e2b587fa05d82be4244dcf01882dd333c0420b94cbb4138a352c5da2a12c9db92b8c3fa073a2ce926861217285da0e2a299298c31221747bf857902114ccd2a86443db4d1a20a54441c392f9d61042d01e24440db0c481ce0f640230368b8204280223ac8ede5a7936a32e96a650d89e68d489f25ac933e54281c20bd8701042c0223828ae288b80da2e08b160cc87be5a78f52104853204296c22c582f603689d25ac950a4cf8372220c2ba86fa12a40847bf03687be2e080da86b94351efc0da2e080da2f4802226780da8b4810a382950a5b496c20af89e2274933e5ac80ca3c7a0e1062c0ca2b482f6389a175042c84a0088ad21ef8b1606289b20328882401a06240b90be0088e0a2b880da542810a5b4a2d233381c314c80d9062cae25ba80223b7969e2c583321ef884a2198e0a0368b823d4899e5428a624cf8b76104a2d289396d207096b60429336411905202e861640b902a0624cb32e0a8e92c5ccb250d47bf00880da1fd8b168b48b7a8a8a62e26782b23738eb23b7969e104a8e614c900a4f487be4b3500b1b880213accae25ba4dcf03687f62c5a62e0aca2a28b48ae25ba80220368ede5a7840232c899e21280222b49436298a35a5644b1732c8b165424cb303680223828ae232c840e333e22e5a74cb391d80d92c5d4365b487fa2c580ca)) (q (ReplayFast.packedGroup 6 0x39ba4dd44fcb72a555133016a8a544bc05aa3141372b0813543ecc3aa42503f28890f914dc55614d4f1fa1f8f1d0cdcac20cd4e7339c903d448e66e03950c72e190c5447e95ea064493a658491444caea90648379c8883543eca92465503f37da3b93e3da8a2914d430ac8fb534acdea3259fad33bc48e1a94cb70c28fb52b8c06a8fd47b347e80211c8c06a051825a06345fb1ec85f90f7c33a03843d71c882aa352432732d8d29078c57a1619acd03adef678485766de40071f681e200180ea05685aa05485462b885a6348a5f209fa47a066a6b60f59d1a73483266b443d728083d62a986c203043d71289ced0c9c59200841e303a849a29640070018b360f883de16983d501dc07612884ae12f9dfd01dc07613184d679b407776c84e2770400700184420c78152984802e07888c9001c32603a849a05680121518ae23018d22256a07a01d80050c9c0ea05184623018ae2063806a01f800700183260f940070c7832a1908cee12884d268f80066914cef33b9db676f800719f800533bc4ba68986820304ca770b9aa671185860084bbf26993a92a9e52a5294153110801200e81522324a5b11684562fa89fb0048545253daca1949ab11cacc3e3e3438b30e8d4220540eb03a832716987d903ac31e0568bae0f883e62cd836e2d38b5a0e2a7be1ca8a862a983120c9a5762fa8bfa266a6121768612182a47a58489fa93b819a020806a253899e281a4d233ba1ea369874a03a92ca4ba909e4c840eb53c965e50880ea58949fb0568aa626689fa280932a53c965e58fa5866bb49fb2558a0620889591afc32a9ca42e32fba275092cb020fca3a1061cb822f4a95a2bd8415039c18603982e200a824a4aa42e3039818699d92a9039ca5a06180e60b88b8238292724da90f9039e10e29689fa673921203986be06147671d9802127ec0e60b8c2e206140e70399271092cee649c40e706190e2296876e39880e64aa8b824da84123a791e645491a244a8da65669299039c0e649189fa3298bbe45291be0618e0a0078c120108bf24668e6a4a482da0af903e49a911283ba1ca109824a3728daa73087b27205113444914940fc18627e8ca62ef914a46f801e0108e6a0b6919a4a482be40f91131b2920140fce6a4a487f2286a6864a0919a382801e304803a2fca0ee0fe8dca448819236a81766b24bbf2ef91bd329d1be32989fa6a192a9329d1be27e80e648f8af60fd8ca60399252061903e3b7922940fd6de2cda8e527ec9fa46f501f37582fe4164e6b2e2916927ec1863b992720618eda03989fa00a925127ec1863b687f2286a68a00a91a6455a68642e916a1db928a44b8b8a4bb92a1249d36a479418706191be2498b8227e4bd71048bd527ece6a27e927139ac926a3991e64a691a224992b602f912a2dc89264ada8e62bc8bc6267903e4a381aa4448e6a234a80e05da4023cb901e0898912160802139ad14239a9599444d28e24991522b082be920920d40fc9fa4ad89262bc8ba206180e64a3922a45f83724da913e47992362b08b720af8b8202f886e2f19112392899e442a48248c89e648b49fb03989fa447903e869925140fd11e40f92bd447d2b62498ba227ea6421e881861e2927e454a68e44789ee46892862dda955447c41683249fb007804200e802e27ea6bd40fe0da4ad4b670dc83c527ed2b646887ea8e69a924a6473b0088766206418706192b6039928e00787f2286803a2fc8bae1ce8b6640f923e448913245292ce99092ae4808786466a6864a0819226a81766e991e227e911e473845e44ec44e6c55133061873a40f80e648f8b661e892b60cc84264668332448801e1fc8a1a010803a47c8a260afa6860b69282064a49540fc0e64918bbf2e091692d9d2b62498af239d9271249c1864aa473b4ad873a832873a03981868b3923d1cec1860ff92a90decb7e0ffa03d061d2b61ce81864a192b6249837a039a0da491437b4a391be4af8ee249c837a2ef91510dec9a62d9a28e4208f5a468837247a817e0de927d249c1864ad892603992462ec8a0200b803a07b928e44a8c0a300a0da362903e06a91bd40fc9b66ff91be40f92bd249d2b61ceca5a2498e620e3876e1cf873a30480428748639249c92649c428b0a2a4d5249d2da4ad41874ad892644a92b6296a0da4af91324a3818640fc9b63af903e49f418706191a144cd13246f51370aca81d44cc7f2286a68629649272498a5b0399245249e0da2498a5a184908646f91a245483722b3927e2e3a15647a8da61da90b1296d2be3b89271249c7f2286a685061cb6a0dc89b606a8a5a8e08925039c0e606192b5443c4128b4489f104a489061c186438889d43fcafe1fa87ee22d88ba044a739438ceda00a92bd227c186039928e4aa936a45491a21bd87ea00780424798b8243882da4a692be90d91be1008bd28d4899e9cd92760af9c1a707887622750e32e08ba243850df2a1a691421c4061f64e5305e8021363dece7a885727764b970fb83128d549cb) (ReplayFast.packedGroup 4 0x31f8c2a388a936654a0922198c81057c11661e833a47a98f2285a07a6548a2a526411747a98f210e8b462858a8e2ca8a761418116479989605798ce30ba60681e8c6231a995638f9952256995a6588e2228a8906607415f47a98f204580a214182466cb98e5045d1ea63c85069f498ce62c91ea63c8072141843a2d38b462868a162888a8a2a38a9229d8c2e981a07a31a9956654996238f8a2a388965612f993a02985b20458046266a6a6057983a09483ea4eb81aa57b50973af9095045ca1a288843e02980462d38b469198116091815d44cc87644c520f31e809aa64520324e8f5147cc87658d51eb197866a19b994a633996247b91ea62551ef01ea8b547ace8a008859265651e32858a2201b91e1479c06a2868a2204fa7b5478c34a0b651cf29da6d9470cc8696a8faa35845971539b9915ad1c21659b3a15a9b5d165c59615b9e95470db6e7a985667c551bf46f8576161855277751bf46e9b221529b5146ec55615e9b0546dc5761619921465e0969c4a139461c66ea60516b2aea19d459d16665f9c3619b9cb5459d97e197866671351576e79e3e1649fa1452cdf682d4b0b7ba9b6520ccb0aa58431720ca3fe0c54d6f35ba3c9451c44e5975143))))) (q (q (ReplayFast.packedGroup 3 0x2888a8e2a486a618e41172d28b4e1cf8115057c07213c8455045ca1e288863e650864665240e32858a229f6405347a98f20388fb2045987a47a98f2038a44e633805212684ee142993a655809a31f815e65488760f78f12801847219e868211a9941057d1ea8a598f1038c11647a98f2658815e2ca849a13b850a64e995630a8e229bb995631f987a0269952016887633190a242ba0063c684721ac80e12cad1ea63c8086658987a2a28a8e29da07a1179952315995638f88c238884ea47c415f045987a633805247a98f22858a9229d833a0d8815e12684ee142993a655809a) (ReplayFast.packedGroup 2 0x625807e90f867265840530f7987a47a98f203898ce0ce8a762a48362014993e2858a8a08381168eca09223189ea4b74117014993e61e820e0f7995647a98f204580e2633833a137995244b890665686723a299610f7d1ea63c80e263383de13d91ea82298f10f7c3de19399410f7ca1e)) (ReplayFast.packedGroup 1 0xf7c05263991e219c98cd045c90644b40e3a058cc1014d1ea63c80e26338052)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,3483441563472314527),(2,16039741299332),(8,44),(10,130753),(20,28364574762),(23,923491852253352173572),(24,65383064),(29,15966584522793),(35,8317833030212235),(36,15146926027397),(44,2273100658525699920039),(45,26757124263),(47,17141406466705),(48,93238),(54,11016497345169),(56,11442150190387240),(57,105667),(58,3212766672976372781),(59,3897947000169374865),(60,8813234024190106),(61,12527505539126),(64,3876132708717076),(66,7425738431041672204),(69,1007241494334344796681),(72,8775843361131652),(73,13766483845257),(74,1659510221278818836),(75,66974421),(76,2784864855931409),(77,11969020128410137),(83,3500503850672786564),(84,22993256075),(86,53310635),(87,43862665),(89,30249678495),(91,2092666194026312209),(96,14315832778760),(97,15489849965712),(98,2182562408059122193),(102,53551245),(104,17211738929340),(107,8776741021372569),(108,1172956300338697876497),(109,4902700979855825932),(110,2995146320525849),(111,27835835019),(112,23933829182),(113,8988401584932002),(114,25140474510),(118,6836922119429764),(120,5781250957926957),(142,3840672102620681),(146,17137095488136),(147,32795871380),(159,25945780878),(162,7894518627901582),(163,28103238285),(164,2994940296313369),(165,30254925989),(171,23932512403),(183,55652501),(184,33349817000),(186,1750392832935080982),(190,34273575071),(195,8260456304143),(197,4494255456309579973),(199,42024595),(201,4313724856513952435),(203,33065620103),(205,23380213643801),(212,9293627407995398),(214,21515020424),(218,11056284949048861),(221,7189315729775117),(222,17141402517137),(226,3842392116464132),(228,4511425704496542861),(229,6838640511356036),(231,4229353627995654),(232,19524392069132),(236,6146150981033273356),(237,4041779467837258253),(239,19657937923086),(240,19662099985430),(241,19662099985422),(242,19662099983374),(243,33472999081),(245,32932980379),(246,8950868644222989),(247,28364565034),(248,21516596366),(249,21516594318),(250,21381065870),(266,665327331016819347974),(267,7367024969064589),(268,15491464528529),(276,8776055578269865),(277,44124804),(278,59855013),(279,30645766788),(280,31455794829),(281,20210784423430),(283,20217226874374),(285,44124813),(287,12117353762951),(289,33468273311),(292,2236279437563089458308),(293,15829951401606),(331,16998722261159),(332,617720801025755427046507674),(333,20493046666767),(334,20492646372874),(337,31455794826),(346,4258024827672092717),(354,6626366317419021),(355,8316453934678061),(357,2180107440857894114828),(359,7659923408338307084),(381,20287171644479),(382,20899189512232),(385,1006502200585045155844),(396,25012299410),(397,32529542323),(398,32528492178),(399,32529540754),(400,16655125669522),(418,27425327757),(419,16789605992469),(420,1102436881185352412122774),(421,48063654),(422,4263367760689690),(424,33468270233),(431,12806428114578),(441,17142341011592),(446,8316455009966139),(447,8143080477519510),(448,2290613471667301393),(449,14642206966562318),(456,28096404105),(457,33738286738),(458,10281332988987913),(459,31863166629),(460,25282045098),(461,13479879285156878),(462,2820187338062353),(467,34156414529),(473,17070621),(480,572219426876885858787854),(489,3700072225611267738),(490,25279152193),(492,16243075664012),(493,7894514868498582),(494,1018473647945519507741355025),(495,14817640532420625),(498,33065620121),(511,30247042705),(514,27426888329),(515,11406618723912196),(516,49369253),(517,11406619798702596),(518,739295191544033458705),(519,4259470415702103241),(521,8601304770390729),(522,3970782161124006538),(524,6204153852401709),(525,7473476685619369),(526,15695473642116),(527,1087779860216296443810436),(528,31865277069),(532,8178677567555720),(533,33484820681),(534,4439684908055109270),(535,8772543756709009),(536,2272956331818542517910),(538,8738797547037),(539,8811378325157022),(543,66972859),(544,1389679140753648657),(545,8389985925420710),(546,14590178000940),(547,4439755275991616150),(548,4439755275993715350),(549,595841864648343361894817929),(550,1163855207281271471420054),(551,30252827281),(553,22989052548),(559,15970888681608),(562,6836922257054852),(565,16245767640260),(566,256661320673644413977103364),(570,16386830994574),(571,50689696),(573,1951464305409727768332826),(579,11688643994617868),(581,31858448010),(583,57594899999),(584,16039071025805),(585,30254925505),(591,59853461),(592,3392558813812904486),(594,4511953607518925965),(595,8597238757468172),(599,16245767637132),(603,50675345),(604,32812948156),(605,2995146723179033),(606,158090122471261836142235707780113),(607,8315215637666341),(610,16383207118022),(611,14321487285390),(612,16383207117966),(613,16383207115918),(614,16383071587470),(619,33344816705),(626,29046965912),(633,59087561),(636,30256763537),(638,31455794821),(644,9999035523676692),(651,2093475991198667276),(652,11969020535539732),(653,11970670340647444),(655,4229353627995663),(657,9997661133616145),(658,15147331848340),(659,32805040788),(660,16796599290004),(661,16797136160916),(662,25009410213),(664,17133874262673),(668,33344816832),(677,16042291978889),(681,7895338560037400),(684,7613109953178769),(689,32810025081),(696,19364911753),(699,18768477825036),(706,2254039801739206746124),(707,5118802502559740948),(708,2649236575264828042257),(709,1736990112672209195556),(713,7786519121491432474),(729,19662099986958),(741,41759377),(750,24202299093072),(751,7257889295342096),(752,23794096777),(753,30256771280),(754,30253334161),(755,30256771232),(756,30256767136),(757,30251778705),(758,25028546304044),(759,49156775502),(760,8739762410117645),(779,30648126089),(781,22279223282185),(791,16317309628629),(793,16864779537037),(795,4087236379032089),(803,2301023187597315897506),(809,4257601787620509716),(812,59060881),(813,1749582217047980564),(814,14820604479842836),(818,24755145314344),(819,17137495516292),(822,4367733621030212258),(824,12117354301449),(826,4475925569089118857),(827,33078210198),(829,33347178664),(830,8739490763428382),(833,2291069704031975961),(834,23794096772),(838,8354875116201114),(842,33480855193),(844,33737496202),(845,4123800511729167),(848,2687562530674194966),(849,10316525698324524),(850,32932193938),(857,61962395),(858,5119330199421596689),(859,4602449189337400482),(860,1389399799974607377),(862,1750498175462418449),(867,1921854294739407362602),(868,14038112411661),(872,17212950832818),(883,65351829),(887,16042292241063),(894,31326309001),(897,8953906156130998),(899,896254467840275654664),(900,4458192573355610777),(901,8174203811418662),(909,65399016),(913,4511953608862430379),(916,20193805),(921,8775229331034760),(922,28639590047),(924,32670840503),(925,30255710879),(934,64084156),(937,9998210889430041),(938,5119507912283400209),(940,1533938094405071377),(944,8213379964543113),(945,13449173917031486),(946,34291178707),(947,16042560671909),(948,66974958),(949,66972910),(955,4474745380420116),(956,20555726346280),(957,7081983121665035268),(958,187185),(959,13766481746569),(960,203559),(961,130798),(962,2291246793586653713),(963,8353980144229003),(965,203529),(966,207625),(967,13012050987658),(968,1839195711235432463),(969,6657829617547802),(970,22989052553),(974,217873),(975,19364384388),(976,7588219999861902358),(977,7047339142615684),(978,8211520227972745),(979,416278973473437990789640),(980,28105065101),(982,213789),(985,219933),(986,221981),(987,1173118888356141088273),(991,219935),(992,221983),(993,44124809),(994,25166254494271),(995,10103214249882641),(996,23666706056),(997,1894047872303763972),(999,31871062732),(1002,188199),(1003,2069861577915615983656),(1004,64311461),(1005,1749582213826227220),(1006,23801436809),(1007,217901),(1008,203625),(1011,215861),(1012,204601),(1013,211771),(1014,213819),(1016,222011),(1017,199487),(1018,7444245549811274778),(1019,8318861533796901),(1021,201541),(1022,16865856432805),(1023,207685),(1024,25945780881),(1026,4582844745842440717),(1027,215881),(1028,217929),(1029,30252827289),(1030,7516303143849202714),(1031,3811435706829984263705),(1032,9856644067895313),(1034,217933),(1035,211791),(1037,7568867561991580686),(1038,217935),(1039,28368793254),(1040,50690097),(1042,17477335579769),(1043,215893),(1046,7444104811786046486),(1047,201581),(1048,295536007888346133676176406),(1049,199535),(1050,8949629261741599),(1051,12806428896402),(1052,24202299085329),(1053,25813917745),(1054,4259611841992947874),(1057,25950237329),(1058,1750181518664540686),(1059,220001),(1060,6676542143001),(1061,4582916079092530703),(1062,203589),(1063,4087236378506265),(1065,6204153847118893),(1066,1389292250501490705),(1068,4087445900507674),(1069,1968078748044876128906),(1070,25953123985),(1071,33468277919),(1073,33480354509),(1074,4439367835569164935),(1075,28668385311257),(1076,16040145817797),(1077,8775229330510472),(1078,30255718605),(1079,29175922321),(1080,26223112801),(1081,48063657),(1082,65392853),(1083,211839),(1084,14252498297486),(1086,11407237869474308),(1087,17070400308889),(1089,33479278225),(1090,1126911498020117295633),(1091,30254924433),(1092,8812889216487577),(1095,1126029653168226392159374),(1096,59082385),(1100,7225763712521),(1101,14863981619721),(1102,5779866082628108),(1103,5849485163033),(1104,17554119161506),(1105,15415736556069),(1106,4457805617201508002),(1109,2199420568770440624173),(1111,32798500004),(1113,32798492820),(1114,11970670339856969),(1115,1810307725115122786828),(1117,33484291800),(1121,16799274424357),(1123,16243074091148),(1124,2180469704667532916784),(1125,2033040466503014632085),(1133,8318033647131149),(1134,3068227619003849228),(1135,8315216172442157),(1136,3912760045882895),(1139,17209454072986),(1142,7984500744212),(1143,4902736442195976712),(1145,14521590422153),(1146,28364526629),(1147,55388813),(1150,8316454739974189),(1152,31864472205),(1153,17488218487892),(1155,2165640515417034249),(1158,3681350754518710797),(1170,7190413071374861),(1171,7983292773917),(1203,17556937981593),(1227,2291005065728112996873),(1230,61196988),(1232,17144229513944),(1234,4582214040905596432),(1236,17073763350696),(1242,59081369),(1276,8947292136814616),(1283,4040794859351850008),(1290,11970670340647453),(1291,19670831480345),(1294,33325865001),(1297,17068247822456),(1300,1959036363857531794456),(1354,30255718093),(1368,33614568124),(1379,7930736219359372),(1411,17074301029544),(1437,33484292791),(1439,50689712),(1442,25028547105356),(1443,22183746186),(1446,4185967232828887085),(1448,27419548298),(1450,6626366291207722),(1453,23376050819604),(1457,27836912287),(1463,25945781401),(1479,31853726340),(1494,4584398364667838522),(1497,4023835158358808101),(1531,14183645102673),(1567,15348108693545),(1569,34291150495),(1575,56979122),(1576,8318858304715821),(1607,15972895377449),(1623,55860046416),(1641,2345768484110763827727),(1643,32927468173),(1651,66942647),(1655,65383060),(1660,8142874722520726),(1676,14311925762056),(1685,28642218644),(1687,21516594315),(1688,8316454739934253),(1696,33484826837),(1697,30248091289),(1698,147229),(1699,10104245042033684),(1700,5849894108701),(1701,25012299413),(1719,8989020464435365),(1739,5922058382938758),(1741,1626381700807334322212),(1747,3753621256284446765),(1754,2253679091003568709677),(1757,3392981442373903405),(1759,4511425705306038413),(1827,14317584984144),(1828,4257672983957496877),(1874,32805067465),(1884,19597013317151),(1899,22860613667),(1925,12255732195349),(1926,28493289092),(1941,4403828865614538797),(1943,3392910653373043239),(1945,14594475369004),(1948,60132028),(1949,4257672570829038637),(1959,4258306302629927437),(1975,11565311006345),(1979,2254762349932603035693),(1995,16929599608470),(1999,25953386641),(2003,42803341),(2004,46484105),(2005,16798737560114),(2023,16798740181564),(2026,17074301016232),(2027,33484820633),(2028,32528492181),(2030,61688469),(2031,8811378329066123),(2032,5984198490590290444),(2033,19670830431770),(2039,8530935485400226),(2040,17075374771400),(2041,12885122160547343),(2042,16799285475515),(2043,66968763),(2046,16383207117454),(2047,27836912270),(2048,4511988791488361614),(2050,5984022775561750540),(2052,25146769041),(2054,174877),(2055,12004196973291532),(2056,32805857988),(2057,13834129845384),(2058,13833189533832),(2059,8777776389260450),(2060,8847113526539938),(2061,2347050046295766572186),(2062,15489719176334),(2064,7048438627709449),(2065,8776951218156200),(2066,15695473642133),(2067,14183645126737),(2068,17075369240229),(2069,8739901734449167),(2070,5174290599591316502),(2071,33614573781),(2072,211743),(2073,10351220562611727),(2074,25012299429),(2075,32932193957),(2076,32932193941),(2077,17135753573012),(2078,51728549),(2079,34291176167),(2080,31869474987),(2081,199467),(2082,61165733),(2083,31858448013),(2085,27432946341),(2086,59853444),(2087,17137095488148),(2089,16937520819878),(2090,2092772301059929108),(2091,16867604926632),(2095,2310120247042841580676),(2097,32808217236),(2098,65389216),(2099,2092772301328890390),(2100,66974966),(2101,66974969),(2102,66974395),(2103,62212740),(2106,19662509981206),(2107,25146769567),(2108,2125489690049353958554),(2109,1019885893777715461288635400),(2110,3806589404092940),(2111,11016496292491),(2112,24603868826),(2116,130809),(2117,65392839),(2119,33484812393),(2120,16455825723560),(2121,33618510524),(2123,9998692604721684),(2124,33481125529),(2125,32140284620),(2126,16797136956100),(2127,16797136956052),(2130,27420338829),(2131,8989294401258658),(2132,5066204208534424598),(2133,32806896315),(2134,8777913827689634),(2135,215833),(2142,50690193),(2143,33484288183),(2147,59093152),(2148,8989020060222626),(2149,34285388962),(2150,30256742041),(2153,130743),(2154,13834129845393),(2155,30256742553),(2157,14661852410516),(2158,8811239547181722),(2159,9997656972077073),(2160,52260530),(2162,25146769038),(2163,33616403132),(2165,33484298981),(2166,33468271766),(2167,8813229453962911),(2169,33618516173),(2170,65398935),(2171,11548799724179985),(2172,4902701257823887886),(2173,45665790493),(2175,59063961),(2177,146193),(2180,19527755643418),(2183,4494256488447059094),(2184,33484826777),(2185,5912387943879447048),(2188,31328406153),(2190,4902736166918562316),(2191,17212676079802),(2192,21594976841245),(2193,21516596377),(2194,17279518606498),(2199,25140474513),(2200,2273154701721233337481),(2202,5174429134292276250),(2203,2143214869714853450252),(2204,8670227180917398),(2206,5921439235773062),(2210,32529540747),(2212,4474125035286059533),(2213,101029),(2216,59091664),(2217,16379843531406),(2219,16039743163012),(2220,30251761297),(2222,23380216818196),(2224,11757088459231758),(2225,59089056),(2226,3970782161138690180),(2228,59091616),(2229,8213862748890262),(2230,11970669802986004),(2231,19662099986966),(2232,8353980147661466),(2233,19657938711054),(2234,33479309520),(2235,27417975428),(2236,1088251226483723187340442),(2238,14595962014345),(2239,11757088458445326),(2240,33479275153),(2241,4403621339513583778),(2242,14252096430734),(2243,5911824443227778568),(2245,20440225412),(2247,25140472974),(2248,187241),(2249,1025761566907089049640),(2250,2309849960703166847620),(2251,20036262538),(2255,4259470416373979850),(2258,8177644727994889),(2260,30256763552),(2264,10068163423644689),(2266,31733151931),(2267,33479301792),(2269,32140282060),(2271,2300806873320189403272),(2272,14538715573272081),(2273,17144350338227),(2274,38401764895),(2275,11759152459979334),(2276,3085761198471752987665),(2277,27431101069),(2278,65383108),(2279,6677218756628),(2280,14864923570824),(2282,8705686429578363),(2283,24202298038801),(2284,28507736741),(2285,4494115958587740834),(2287,33612163693),(2289,34291184366),(2290,66974446),(2291,11635106588817),(2292,27417975433),(2293,3500504126223623300),(2294,16937520819881),(2295,33193800340),(2296,4258024827678390317),(2297,8776399171699865),(2298,2254870369535062803618),(2299,31998188233),(2300,14868010840712),(2301,19364911748),(2303,16864779538629),(2305,1071499419523797518348),(2306,19670830431773),(2308,2995972832769036),(2309,16313948932740),(2311,6273821281379359),(2312,16241730312213),(2315,26336620723737),(2316,50690217),(2319,64309892),(2320,15967526671012),(2321,15968870683300),(2322,59853453),(2323,64309909),(2325,47270111824),(2326,4902736169602916878),(2328,17209723291290),(2329,12185801661065),(2330,4401504215877573157),(2331,6626779440683053),(2332,16039740007049),(2334,30241013390),(2335,4401717386933197349),(2337,63822540),(2338,30252810385),(2339,19662099986969),(2343,16655259887259),(2344,66974871),(2346,17475179954712),(2347,4583128831501838390),(2348,8424486197076111),(2349,4042697151906883642),(2350,4257600674257446925),(2353,5174429134292280346),(2354,3068225482391837226),(2360,17554396513442),(2361,62212749),(2362,4259506151437727906),(2363,15147331820165),(2364,29711496874),(2365,8600134121500818),(2366,8600134121514648),(2367,7894171539812496),(2369,66952891),(2370,15147331832453),(2372,14041762306692),(2373,27832184479),(2374,4403688948722071564),(2375,19662509981198),(2377,166665),(2380,28493292685),(2381,62214309),(2382,1644828443986346923021),(2383,1644936749329871821354),(2384,4023415090858508943),(2386,3212766672973224491),(2387,8326480935450),(2388,4401788164758069291),(2392,50680480),(2393,10033050050370572),(2396,2183160609359280660),(2397,2310156276534584112299),(2398,2254760378779105778212),(2399,4511425704483954829),(2400,3418735867608593),(2401,7259538562764817),(2404,20218434833926),(2405,32140284639),(2406,6554196609612301),(2407,32126883469),(2409,3284542377976165928),(2411,29968112265),(2412,8213379965067401),(2414,20218434833929),(2415,8952246238990364),(2416,3826102565609973824),(2418,7048439326118534),(2419,17070112424526),(2420,34156429340),(2421,31320526473),(2422,16036109831814),(2423,4204719950711295108),(2424,16448426692230),(2425,16448426692233),(2426,15346091498121),(2427,7257891174359055),(2428,24603868814),(2429,31870273740),(2430,8354738478354600),(2432,30645766793),(2433,61164169),(2434,31319214733),(2435,31853726349),(2436,6556063871077508),(2437,5922471102452356),(2438,16929599869593),(2440,17556945863842),(2444,65383107),(2446,19528694905364),(2448,17140997254809),(2449,1750392832666121228),(2450,7332188635869841),(2453,4087238131464730),(2458,34290913433),(2460,32808217284),(2462,2199205137617264938126),(2465,14458657797791),(2466,25953123993),(2467,65389264),(2469,17074570515112),(2470,34290362002),(2471,34281456802),(2472,2179892115261703333900),(2474,34281429643),(2476,12804817228932),(2477,4295322396969738382),(2478,7048441742037636),(2480,1182883438546816758279834),(2481,8326480935436),(2482,34287499452),(2483,32927468164),(2484,8601302889474189),(2485,12599331213966),(2487,66968759),(2488,8315763772377620),(2489,8314526829172761),(2490,5921439236297348),(2492,4583551327031819807),(2493,4511425704493667994),(2494,2642466474879393484831),(2495,62232739),(2496,32529540757),(2497,8354456611932296),(2498,62212757),(2499,17073757835401),(2500,32927468181),(2501,17556813740200),(2502,14595962014396),(2503,7188068694264344),(2505,16789602887742),(2506,12806428109970),(2508,2291601657314299973782),(2511,2051487103507484191878),(2512,17212682104498),(2513,16383071298190),(2514,23666969615),(2517,34291178679),(2518,12599330949256),(2519,7930873118760000),(2520,17212950555314),(2521,8354391655544474),(2524,1921998830070982023740),(2526,30256766665),(2527,3970782154280478853),(2528,8564673660415638),(2529,7930873924063296),(2530,7049667669166650),(2532,8811377389573274),(2535,28389473532438),(2536,5119330268141073425),(2538,5922332856618116),(2539,9997661137811994),(2540,813190677333598021649),(2542,4259152724746128012),(2543,31859234459),(2544,15829951401615),(2546,7802947880472556564),(2547,20218437193225),(2548,44124821),(2549,4257601499295926797),(2552,30784710290),(2553,30784710277),(2554,7261750340919872),(2555,8600133716494996),(2556,9997661003594266),(2557,42807445),(2558,19535271836180),(2560,11360228681861),(2562,9997659120350228),(2563,7442766773364734481),(2568,7260500635446289),(2570,16383207119502),(2571,31998188177),(2572,7895069034315793),(2573,4902735617156455436),(2574,14536653850295825),(2575,27836912305),(2578,61164181),(2579,33481150168),(2580,166695),(2581,7984500744217),(2582,17474099905040),(2583,17480554693136),(2584,65383095),(2585,33476156105),(2586,8812479994763946),(2587,33476149947),(2588,3391923838998821388),(2591,25414162053),(2596,3241230900935193),(2597,33333784641),(2598,15966583996457),(2600,10386271933336068),(2603,32932195507),(2604,25947881615),(2605,55388804),(2606,25950240409),(2610,17488077177384),(2611,17484855964200),(2612,17488091893800),(2613,12803069782666),(2614,34150121593),(2615,34156429504),(2616,17140329846928),(2618,30256738961),(2619,1173027864454951612948),(2620,33730407566),(2621,3392910798193971749),(2622,13766481745545),(2623,17484865962062),(2624,28105073293),(2625,4583552702767473167),(2627,3970782161138690185),(2628,3391923835639181836),(2629,17211468126908),(2631,33479295647),(2632,2300120141372454679190),(2633,33468277910),(2635,16655527532178),(2638,17144220045977),(2639,61170341),(2641,3753620981390800937),(2642,6626091413295625),(2643,8811376969587339),(2644,4494185912330713250),(2646,59093200),(2649,1626381703966952278029),(2651,2182526809497419281),(2652,11016497345166),(2653,7048441743351945),(2654,28368791186),(2655,33603536538),(2661,93859),(2664,4088064375798298)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32692,get4 s32692 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32692 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38286de5848ebe3878e2659d9e5a793a6965bade56967a57959dc66a7319cce720a69615e9cc9478c69200896763b686e21b791e24da93cd59dd4f6535844e1e59c3a19c9e49540cbea2fba28a151469348a8dee87a86a61db86ca5b38a7e29e8e36540863e2fb8c9648a876e1b289ea1a4550348a876e1b29506a18955e4fa922a37ba1ea1a99676540847a1b694ed540c2c21b2844648a8dee87a86a6010862e38d8c961db96ce2be953e5b6954a2e3a3ea337912d48ac6ca1dba8ae48a950653fc0c24f5c6b24fa522b1db86ca18c801600c96ca81a96961f1922a1ad86b254c950e4fb87924298406063522b1db86ca18c801600c96ca81a96961f1951653f952248a818e101968548ad0a61e586e253083f24f546cb5a586ca5ba922a1e480c148ad22a3a28e7e3a387c61db802261e997a5cba44e540587b1f1922a3a28e7e3a3876e61e98b215e98bb644972d62cc76e1f1922a3a2987a61c864a791589715d8586791587b913972661e98837d1864e72f587b1619b7a1939ab9607c38289aa38948ac76e5ba87c65a586ca48a981e1e4983961cde1203a857a1529f468239eb160ec6227d2802219b86727849c8a7eea70a7d185861559b7a1189eb1607c6ca030522b03087921889ef51b2d22a1b2974b4398fb15c6c64e6de550371d864e7bd46cb1db971a54086ca48a8e8a39f8e8e1a596961f1972e5d29e165fc864a3af996e7bfa57672457f31f1802a1db9e0263f8ebe70b9e0695d8ca2772856e6c29fbe4e9974686ea0355d2d73a43994e15cec6da17a93da10192f15cbceca5ce9df26459e46161972e56a815a05197462d7571b48a8e8a39f8e8e5a587c61db90e6008971a5d2973b5ce864a7bd574b3ec86ca77c991679185865cb95aa05681462d78eca5d1e57e0fea8d55cec57a1929f455c6c7965c6973a535571ba49831a0ca94be1b693c9535d4f653583f25c6573b1e597331b786e252f83f24f3572f155a4c95c9cc6a912570b0049fbe90f91bd3b2d6e23b29c895b8c64a1939c3948ad6e248a876e54c96965c2879653590e60fc94f65c6c6da4fb57137c986527bd570b5c29f4a192864e79296f6730570b194866e19c9c8a78496f7439a7d148ac02248a96eb1db952d48ac6961f1922a1a596965ba8e1e7d28ebe16f9f615bad6961db864a194869648b9e4a3af85be796522f4398a5948ad22a48b8e1e954522f152855615496ea194870a7e9922e9399e495badf563879e265b9c4f6822522b48a8e1e7b0522b19286521939de648a893e9c28e263159eed5b8e1eaa4956db1fe89ba8e756cf85fa38638e550722895055b2c63618c8c0600c85455aec15a27aa8ae0f58d965ae56c3112866a192969281c9c915aecb5e2a6a3d95acc66a71596af1589c795a9c3d62d7569700a95715a4dc66715857a70a56871b893e95a0ceda5355637101936a0088e4e00a876e1d282ca2dc837e21a8daa98e8f563d7a0623f58fce41396361e583c21c48a5e194924d58dc3f24da80221db874a5a095a657e96360c68deea49a07288856830fca2ba369960259ecb0258fe17e030563756995fa0c68deea498b0284c86a6888861e0d88da619d8502113957d533d36a0fc94cd36acdaa2af961a493936e4deceda4de561b05ca6c557bd5ee15e858667055ef68d857667455ab6ea857a6c548573798855385ce1612f84a273c559b5669ce219a9c15566c65e1989c01565d32a270963d564dcee1929d65551de2a551866e19a9f7681c9ca1551de2a1929f3554dc2de093551f81094212fed66a00aa8cd071cbe62fe81c5544c4d21379dfd3e3cf8e902550b0fc8312a48a2451cdc98a2638d5a06987363b1550718da8ae366a221520c17288e4eab270a4560b290823d68ea9510caf254a543746f9e027a9855e6db543317c93bd4f4c37295353a77ef96a14d6d35a7c0864a782535b19b865277a53476d686526dc533f0caa3d54cde3b638d532399ca04a83153030b292ef88492eb80696b5159c55e15999094b6cbe697d4f9760187fa61349572e38955013c04e3e55293008928f0009af674e855e73d49532e3895122ecafa22e528b3a88b8e0645283039a4e23624b332d48b328cf527f3f5871949ed1669c0915d494cade93d52471ac80c148dc6b25cc52333d58a5e9e74b132c4a36148bdb866eb870a6d5522b7309c6a1c29c9d287ca1e69052171369ce1484c2ca0ae946d47cc0128c551eb157969d370cae63148dc238c51e355a86de53b512f1b694f13c4c2c254d4cc7331a17d314cc52313a139247c78e24783693b2c66a784469b0df869938fc4060c6a1a9388cb6a41c4dcb07d9a41331cc4e3904cc367c8c1d287ca1e7a14c8327c84152cae46e0084a938f88021247c91e3f74a8b69684c27c44a1f1369db927aca22a5e48c7041860e14948a32c0a17d218c8621a946cb2a38a921a74473228a2f911ac6ca5f943df2d28ec9014d1ea63c805298191ea63c8a1e2858a8e29d83de6588c6a3908dc9) (ReplayFast.packedGroup 6 0x505e9264f1504b10180220df943a412967201882de505543b113904a1b694ba01894a20b7941f0b29c2d4fdc3da101837e4fd802205f91e285293fa505d4260ae86e270b967219b806242796594fec6da52d53f752386da59043db06691e240283d9478db0a192866e19a9b5a6dca0726ab4bb764599121f1876e6c590a62ed98953b2ce9247b8ec9461db7e2b78aea10650bf56a9b610fadc920fa8ebe27ed8727bd43eb0fa857a6649f5a663a5750fad96e65aa5767bf412339387c61db874a0fa82b200881223a2a0721b289fa1929c9214a837e1c68fde3d983a215d85927be49fb1db87c600881223a38e7e3a283ea81c98ba1e5879227e86ca0df874a42f9c9246f870a47b98f695f84060fe91e24fd50bf05687c627e87963af90be64b992a7948b5e16181565d191b942fcd2e16f85461a591f20fc840642f957527ed8fe77c98fa77a8ebe1c29e0695d9dc9048c0220fa87c61db89fa461935a782a7023878d9e4fe81223a553fb1f1876e2e38b8a0b7925210195065a88be26c2518727e83ea00887c61db91862e38e922e282de101819a46fa57a19492521518c0634ba7027888ebe78452530049e19461c9fa0fa80221f1876e0488e963968e5e9c091861949e1e72485861189b0d461de56118a57927ec3ea00887c619b844e494918627e857a15d93fa4c191ee62b53fb2e38e927959bb24f3c1465a849fb46187c61db935a660a7020a88c064c18e922e29e5627e82e54c1d3063a551871f1876e39691869c0857a4d653071f1876e3a08e463b2a47d494cbae2a78a9a66c9986969854a3af86a665985be66d41231f1876e06f812229e8bae2a6991664d8e3a1e58e1e3af958633ed92e965991d06fd93227a865264041233a080220fa87c61db8e463b290a61e583ea3b28e821db8e4600887c600a8ebe048935a7819b0a782a7026a583263878bee2ff8d56362a1ba06fa86254182dd06fd4d69a5817277f81be0fe93bd06fe8d64c681be33e412304885527799de21948e1e3459dce9c08bee355a7022ff9a96362a1ba494a8d647c9506580525315483f20fe81ea0b79bcea1881fa4ef4ecb3a0876e3b241236c19b2a6c9870a9528e1e6a582a204893060b7a8624948bf9048c4e212b84de6c79b02670a696029806e04896cd4c1c3f25419585461c76e3968e829c091853b2cf0e4e997462524bb73a48e82391488b0d2806e0b543eb008888a2ed8e8a39f8e8e1f1876e3b2888a2ed8e8a39f8e8e1f1876e4ff83ea92e8ca5456c9ea5a943eb505876e1f18bb63a38e7e3a2888a4ff87961e4874a4fe83ea4c1922a5cc915a53593cea1882c253a53070ae81724b283f24c154171db87c62ed8e8e39f8e8a22293fe1e587921d28bae4fe83ea4c1817252f53ff9a892d34b4866a62452d319a91bb3af91b90fac76e1f18e8e39f8e8a3b286de1b6844e3298ebe0fa92d262491b94b4c3f211387c64b492e645685ea63f52d30b281724eb8dbe4c6515b39f8e8e0fc876e21b86ca48a94d64b9915a27a83d60c68dee2c0817a2d7a21e53188e280b43eb1138e8a39f8e8e1f1876e4ff8bae46e92d21b2922a53592c20f58d960ca8dee17a83ea82985c678152d30b281724b492e2a1893ad46edb226239b0a6c9a57646e53ff4b193ca05c85ea6c253fb10183fa59d86de1b6844e50593fe4f28ca6a1882ca5024ecb3b290a662889ea595488b2ed8e4e1f1876e1e8874a05893fa3b296e23528032005818e10184120fe8252222943a59d83821c48fde3d98f7e50b93ce5078b6a0eb543b1139df21379a2d222d6122228dbe50e53fb00893fa1db8bb63a287c655e864a19a96ea5a48146967818e0058d4a3af9c995bac52a15296b14fec7962ed874a10183fa59d86da4fe844e55e567752f837e4fd56570f5a6f555ec7961db8bb63a287c63af965655e864e724a59e788557b70c9c4a1c2a59e5a450bf1b786da17a957a0fc92e242f92d155ed2c64c6930a0c6a9254fdcda64fd909e1b8957a36f9585595c76e3528032005818e10183fa56091e31b694112edce4e1f1874a093861e47880225ba8bb655f816249fc37e19b867270b9c460e8855649f8f5555fc66e19c8ca52edd1e25ba80221db824e27a87c63a48e822ed941b19b867270b98ca6a98e461549c292edce823a491e25ba876e1f1837e09389ea3938b9a1d28162480866e19c98be70e9c2e63283a271087963c38f5650686da5958b5e25288ce0668fea10483fa2ed957d595c2aa0e683d20fe9bb60829329506d1e25ba876e1f1802259d8e929b4866e19c9c2e4809c421d281620e88f6a09389ea6328f0e62f8e820df8e4e2e6941a2dc96362c988ce2d782aa0e683d20fe9bb608292dd506d41a13785ea59599e55bac76e1f19676008824e5cb9e4a7138ebe0b282ba79696ea64d87c6782876e27a8e923a08e4677985526caa6d250684de17a9a3a595c2524eb541b5959506506572f19a9c8215d857a1529aca732a08e71a567759d8e1e9c95677)) (q (ReplayFast.packedGroup 6 0xa876e1d281be0fa85ea0c983d210197ae3b695ba2848f563d6a062420a40a292a8620304a4b90293765be8e225dd847a18bc11214543d30c985ea2da83ea06f80761f1802a1db874a01883d2292862e56f8ace28482f6a24879a3d796fa857833e11e8ce1292c76e00a85ea06f80623b683d351986e25ec432717a81be00a876e0ac82ba677832610183d10c9c1be0ac99de17a8bb20fa80222e280761f1802a1db841a2baa13e39f8e8a24c8326252c7c647891be5aea42215e864e6c349330aca13e5239b7e93b8d4a06394be9088146155857a63d45eb00881be2e287c600a876e17a82b20ae894a5e9945a1018aea4db83b684f8a4a39f8e8a2ed948e0669b7e3529a5624c8ba65db9c8e26c97852edd3fe42f494b0ae82b20fa802206f8b8a1f1802a1db8ba24da841283194664b58e7e3a2817246192d242f45eb0fa802206f8b8a01d87c600a876e1d285ea2528ba24da84122b7940251992d605c83a23d5a062902943e439a4fa39f8e8a81c91869a8494b2e28a1648e97a648f945a56d84062ba83b60e88f56818a40a5bc831a439a44611e8c5214586a69ca81120d2a90e2a68e0245282aa238a2f118bc06251845eb0fa802206f8b8a1db874a0cc80621b897a256f84120dc82f68a493760e88f563d7a062857a362408978a9de97750fac1be1db83f210080620fa97a21b894590fac1be0fc806200a876e0d043d35198eda51843435ea8eda5eb432705c937a8a441bf008807600a876e1d283d206f82ca5e694564da83f2101978e56c93ae2da837205c83ae3d58f5a81890829028eda38896ee5e583ce5da41bf00a876e1d281be0b7936a10183260d0979a92d97950d0cdaa5ea43271f1807606f82de0d2852610183f24da876e1d28ce65e795ba2848f5a4209372388977106fc3d200a876e0d0862e0fa85ea4da81be5e9979a2ad832518bc3420f4802a1db862e5e694563b6936a5e3462f2af832517ac3420f4876e0fa97964da83262ad97a10d0c7c60f4802a1db9c3a17a83427128ebe5eb45eb1db8e8a0939c4e38783ea54197a90fac02a1db946606f94610f4c02a1db83320ae82de0f497ad0c9c7c61db874a0c996ea5a4815a0fa98d652f94c63a38e7e45643eb2dc85760e88f5e19b8cb90c9c7c61db8e923a28e8209389ea53185761528326823988a39143d306f876e1b897a90d0c3d270b41bf1f1876e06f9c2e70e8ebe71283420f4cca6711a59e1559c290d0d8ca63080761f1802a1db8e923a28e82345824e7138e365b3941a3358cde8dd8a7e4808f0e362892a252898e0aa83d20e641bf1f1876e06f8e923a28e8209389ea5b38a7a391832615294c50c9c66e71a41bf01d87c61db96ea5a48122093a1ea5b396ca41b8a8218ba3d9048c0761f1876e3a38e7e5ae864a0fa407701d81221db962501dc1221f1876e01d81be008844e1b686de4f6946201882de507945506fc076048876e17a81be13180221b686de137973a51880620b794560b299e60949aa506fc4c605883421f1802215485862ed8ebe06f84ae0c9943506fc3423af807604887c61db8e923a28e821b781be3738cfa3914dcf06f9de61b6941a373946101dc07610185eb04880221db85ea4dc432777185be7944077101834204887c61db802211398fe77c98fa3af86de781834e478924a8a48b8e2c0a59a1b2922a45f917a54183260c6807680b434f1f198fe101876e523834e94c94be70b8d4a19c9e090d3c76e101819a2e383f21f18aea4618e7e396935a9c0a13d0d0c76e00a97ae048c12200a966e0d0904a04896960df802a1db874a0d3936a0fc840600885ea11393ba4c793324eb82ca9538ab670e93c6493934a4fdcb02369a17d4ccc5ea101802a67786de4f1434f048802a4fe434341281221f1802a0d094260a682a2288802613186de12b84de4cc84060d2834e61f9a1e4fd94169cf53330b780624cc54270d0829a0a881225a5802a1d2943a0b38062509543b0df965a0b7a54e88483f259c8f56562a926818a6f90d0c12200a834210182de018943a509d4261b8967150ec2de018802a4ccc6da1b794b90d0d04a048969600a83424cc93c24fdc5ea00853334cc81725844343222904a048802a0d0966e13184de670434304887c600a819a47b807a2e3818e0b982d600d803a2ba834a0d0966e61fa94e39fa13a20ba24a01dd9f28b58075412c1225a587c600a876e1d293f62e3904a008943a4cc8172478948e53582b201e83a28fd82e60b58f563d6936a0fca0624209666562a38a388961e58ea8627ff9672961a571535d4be18f8d4a3678e969b4965a0b29c2e531c66e72054bf52f866a1929c6d52fde1670b548f00c8016063543b1db87c60088b8e11398fe63e943a70b86727859e0a0f58d4a39f8e8a2d780320059e02056818e772856e478543b1f1876e008844e00a969650e8b8e0d2834268884ea544948e4d695060b8a701523c7c611386ae1b798fa63f969600a876e39fa07295f91e205c9362) (ReplayFast.packedGroup 6 0x6f83260df807612687a21d282c60e4816248083a23d58f5e3d88fce3ef867616683c663298c662f9c3a9b49c423c3870e210823a70f863218f8c423048df60cb8046012806a679821a21c86023f2909a2038b7623d43c705580761f1876e0e2439305a8e823a28e921db815627a812201d87c60d3941a0e2c2a26a5888a9d642c705a8e823a28e921db815627a81221f182b20b1941a0d3db2a1549de50b1c67205a8e8a3a0876e05589ea11180761f199363c3823a18c863e3048df60cb804601aa7590aac4064eb423b00582aa82f416b1db815627a844604880761f1816a46f823a0b1830219c9e563a38e7e3658d4a0f5a8ae00c8016010948e067825214585261228c4e30788e22d7992615598f50b1e0720b143035a4855671142c79c082a2367a5322e28e9508ec54a15e866e5b09ef105ac15604887c61db816a5ac866e81c9e5505ac15618781220c981be1f1876e1d29df27809dca15b870e478834e08e816a39f8e5a795a70249f423b055861e048832606f87c61d28b8e3a3a14a49f9e5505ac7c663f9e021db815627a83263a5a07235283d670b948e0e482ba09482360989df66889bd208e9df9055c12206f80761f1876e008815605a82c60c08e8e39f864a62e9b360c098ba1c2805263d970a193969201ea57e4e9974610182522d7a4620b582de9fd8516238829a28e8db63718cc10c0c65279542c71f181be0488022055816a1888e8a0938eca2a78a9a1a780c105ad0a619286521c29dca7798e8a46f415700881221f19c923a2824e4d681563b2a54a94e9b3d055d9461529905053d25209341231db815a01d87c605a82c65b283023a38e7e3a28122051815647c94be008814e46d83c62d7414f1f1894a9a841231db816a0b196ca0c08e8a39f8e8e0c981be1f1802a1518d2e04894be008814e0a7c57a908a6e1053c02262e814e70c8622030414f0b282ba1939e223af94a251280621ad94b9048c76e1518cfe05a82c65b283023a28e7e3a3815a01d87c60ac82de2908a16053829e0e28b5ea3597460fe895a008876e16e816a0b196ca0c08e8a0c987c600a83d2048900a0f683eb15e864a6e043d33a28e7e3a3832606f87c600a876e62e83ea0f49b22787862248643eb3a28e7e3a383261f1802a1db97f20f643d316195ee6c39a9a46e862208093610e2c2de28996ca00883c60f498926499876646a14a01688f20e243d30f4857a19299910f4c64a65b429f5b2815a222829e2d7a5ea00883c6478989215e98a90f1c3c6649858663f43c71928592664414f34b8c0a1108516176806e95080a20538b5d0c0c24e0b791f22e2891634c8e950b1c16a01d87c61db90e6911847a27a80220b183c60c08b8e3a48b8a0b783ea30184620f443eb0b790e618f8032005819e0f4d57e5cba5790f1ce5a8a28d310c0ce963918d2296588850b1c76e3a38e7e5ae416b00883f200a816a581816a101936a06f83260df807600a876e1d282c636aa2123d5a0628e283025d0986a0c1c47a0c6a1d90c0c1be0c9837e1d282c68848f56818a38a3d7904e3f584061db82ca01d87c61e8a2ba03d90e60c6830241b8e920a8948e55f4303056852a1d290e611e831a18789ea41b86a61c682aa8ea42c705a84060c981be01d87c600a82c63d58f5a81890828e283020f18b8a0c143c74eb9736388847a18b98010c1c16a1db815a11080761f1802a2858aea0c1834a0b382d2145852611f848211e8c5298492225b28156150a24a2d78c1e2a6a7610c1caea01d876e1e8a13e39f96ba43980f50c0d36a1db815a11080761f1802a61492ae5d08a162e28aea439847a0c6950241b85161a980160a882aa0448a9a380a2f28b242c705a84064da832606f80761f1802a1db874a0b193ba61481722e28aea0e882b284f8e7e3a2893225242c7101837e00a876e1d28b6a28483ae0ac817240293ae2e38aea677a13e4f18e7e1ad96ba439936105ac4060fc936a14a81be0c9837e01d87c61db874a2e68e4e58d83d21e5981e1c58fde3f68fe24238f663df90f60f1a2de0698a5e2998a6e0c083063b18d5a8a996ca27e843605a935605c864e0e8416b9eb8b6a2848bba0eb8b260b1896a05a87e634388d90f4c37e0f4861e18890e6569930a2da81720eb8f5a4208e223b6959e56b811233985250f4ce4e14a837e1c68fde3d9a7ae0f496ca27e8792569930a2daa7a10f4c15a11090e611e831a27a95021a9a72a2a68e0201082aa892a2f22d78b8a575432701d969648a83260fc83d2533831a11e86a637b96810f4c74a06f96961b2861e48a8e4e01d87c60e087961c48fde3f68f7e43d83c60f081a629b83ea3b1432748a807611e832655b922a1b2876e37b8692365a0a50c9c6ca18781be5a58e4e48a80761f1874a37483260f493ca0e087961c48fde3f68f7e43d83c63b181a60facd5a8a943d30c996961008eda4f943275a58eda0c9840255943271d281be5a586ca18794d239383821e5a4c650b41bf1db952e01d87c6))) (q (q (ReplayFast.packedGroup 6 0x165452b1229ed615f9b51122c58216185566d0403300c801606743030c09c2d11fca169e4443720c80210f5ce8a01d43d30b2a1f6806a8090f1cb0285f831a81da072a4943b7051a6110ecc2ca2dc83b287d43930b282ba51541db07688c90d8c47a1af432f2ba808d0a8e72a1a982a28f741ef8568e39078c00274e41bf06f81e273d85766bd41bf736a7d66b640071688005048c0261f6407746f8075012e09e092806e0c4831e0f9a8ba0b980a2091a39a36f8e3614488aa9724027008832e06f84060fc936a048802619e922a00a876e1d2804a5eb81ee56ea40a0dc8f723d6a2120eb8b6a5e341ef05c83b64eb930e0b28cb5012c32e1db804a009867a81a87c61889ef660e972607b85866de432f06f83f2009876e00a832e5eb878e581432f1db802606f83f20b1c7921e695b90a4c072981823b90f8e3506fc1be048802619e922a1ac823a21a949908ec0261db86b251741bf00a80261ac94b5048c04a0238aea8a5a39a00986b21ad94b1023cb8a8a58291009c022012a29600a876e1d281be5a5802681a96fe0df808e913a84a38d974e953973608ea021023c37e02382c65cda54e884974e3d7904e0488da6427a2ba512936a5d04123488843a38da08a3158ce6335a24a5c596b65c8812287942c78a58b8a8e6815e3fe974e08ecaea1b89449023e2960b282ba5cd944a2e28aea3fe815d009d696012a2961f1876e023a06e0f5815e08e84060b182ca4eb8172009839211f42c71db804a023823a10182c60fc936a8a5a06e0f5815e0f1969600a874a0cb8daa5e6985257c93ae0df8aca95c8d7a2679822009895d0cbc76e01281565a587c600a93c605c832e6aa423b012a2961db808e81b83d605781565a5802a61b86e25288abe528869a519415f2e28a55023d69601287c600a869602384360578362627823a3a38e8a5c98ffa0f4832508ed696012a2961f1802a29483d208e855271b865272043d30b282ba52843630c683d20d844375bd80490f4ca821a7408f1db804a48b83d29399726912838a023840609882de8528b3287943d31db804a48b86965b987c612284f20f482b2913a70a14a83da1949ebe1619e910f4c7c6012848a126a2960f4838a3a284360ae864e7ae9ebe6cf9eb60459a4d0e2c38a71a864e7b0448b3eca7d294d83da0e2c6721949c5906fc04a1db80c206fa06e5d241bf06f81f200983890f4c6ca05c9aaa1939b3d0e2c38a06f81f21db804a1f1847e1b281720f4922e122452b5bd894d122db3e19483d911fc3c60f582c60f6867210ddc6610bdc561619aa90f6deaa6d585867bc438b06f804a1f1876e0e283da05c855215b86ca81b842e19c9f3110bc1be07c80250f6c38a06f81f2009839307c804a1f1876e0e4a06e0b186726dc85566ec439301287c60e483d343984750e4c64e6e085566d6438b06f81f201287c60e486ca05c823a913a70a02393461559b821949bb1023e70a8a5842e5a3808e066423b01287c60e285560f49c966b186525c982390f4ce8a939894d0e4c1f21db804a1f183d60b1832f00983270c9855215b9c790c9daae1559ac5009c04a1dba536837802611e80161afa72a0c684190b1e44a523a7e108edc826b285569399cc906fc04a1db82c606f823a0c9a06e0f186727b9432708e90e6296864e7ac423b08e90e69f48a5a718423b0f183d671841bf01287c61db81be0f4832e0f5823906fc04a1f1876e06fa06e0e487c619c832506fc04a1f190e606f84765c643d724f8bee9c043d3154856e71da70a7c8439315486727c943277c99bae155a4e67e942c70c9876e01281561f1874a0f482c610184120e497a251895be54c82ba1b68a1258a8f56439847a81883c69d2a2e50e4c6e23b694590b1c76e01281568a5874a4bc83924dd837295393ae2e282960b184190f4c1560fe84024dd8eda4db43271db804a055802a1d287960c983d20fe84020caa2964ef86e21b792c24b28daa439847a4eba06e1a98b8a2a0a1390f4c74a1db802a01281561e583260e4960210487961b8940d0f1d502a1fa0990e4c74a1db802a01281560c9931a1b892c50c9e2964da83f2101931a4b98daa0c993ad0e2dc6e6ab86525c99c8108ee44e9c2971215582390cbdc766ae85569399cbd0c9cb8a0b1caea0a4cffa84e423b7d186527e941ef0128e8a913988106fc55215b97123a29f21055c1be5b9869681b815506fcdee38d8e4281b8a86a49416b1e58291055cdee87a86a5009c76e01290e681b847a40f843a1f18ba22e0841210080261c9a72a18f8e962a18bee2ff8c063918bc617385ca2619281009d0e611e802600c83223c786a617385ca2a081ee2618bc5048cd4e7f7a15a368407750d8076164a96501ddb0a1589b39012c022048804a05580761f1876e19b86720e29c2d048c04a05a8e823a28e921db815627a87c678299864c1972d012c16a3a281221f1876e012854a06f99665cb8eca91a41bf19b804b05a8e823a28e9234f876e05589ea1878446) (ReplayFast.packedGroup 6 0x3b7985915ad7da86985471aa80c10efc8de8fb8d76360a7823079fde207418b320a35103dc49e78c40bf55780be03da68a57a818a03d83be00a876e60685464eb856a0308f0a90c8c5515ac18a60683be15193ae27080be03d876e398831a1e98b0237b88a284c967e33186a613f8dde28e819a3eca4f21cf86762d38b4234fa272224810a6d396bd151c0be10188ee03d43bf02f936a61340f702f80f64a5929a4da802a613950a32940f7062981a02f87a232e8eae15193ae5e495ea1e5936a6138ca60ef8f0a03d43bf5e483c684c80261d683bd151ccba3ab80be062981a4da97926138ca634c8d0e3dc8f5a1cd96d102fd55e02f856a0598546526410b05d8b76234a80e0424547062981a15a80be15193ae3988b821db8ea23a78c5a00aa7660db95ea61682f61c098369de88825ff45471db84127cf439301a88c102fc56a02f84022e0a3528b1818a0e48d7a27f43934378e7502fcabe15a8b82062981a02f893251595b25e085460bda77a4eb976a2b580ca0e48f4d24cd49a02f856a062854600a95ea0bd93ae606985a1e582ba42a45472e0843260d40bf5e4949a2af818a60680be4eb802a6168e4e2b240bf062981a15a8b8202f802a151893257a4d7b10081ea91e4d371d68d052b2cb7644295e92afc3720df95b115ad55e15a949925ec76a008456b15a818a606897a42e93ae05d876e008819a0b7876aa44497b15a876e25e841a1f4497b1dba17918be6b6280456b5579792526897a15a818a606862e4918a4a0fe93ae270909118bc18a6068abe18b8aca34d878e00a97352afc18a606a1a62dd95ea1d68d06616497b15a94965e38d8e525818a6068b76579897a5ca8abe8e24b332cb8b523a7497b525818a606a1a6614893350b8f723d68736008456b24c897a00a85692b2cb7618ba48e2afd0ce3dc497b24c8dce525493361387a78698ca51cdc37e9fc43bf330a93e551418b23c89320629016613418b5268daa062a36e1b89855062c18a36a89e65ff418b0ef818a10095e9062c3be06288de1cd88f224c95e60e38e621db8b321e943bf06288de1cd8daa2df841254a93ae29fa03a069949a0bd8e62473836e0ef8f7685790220ae955d062cdaa10095ea36a8b7e062a2ea2678af210493ae526897a60d473736a89e65ff802636a84022af89d2237944254a8a7e00a949a57a82f62b28d7a5e4838239387961cd4d7b37498552b2d85e1bb8d792afcdaa10493ae00984022798b8e23c8932062a2ea2678df656c8abe2b280ca0b7875a0ae99ea90c812537dc4124eba1125268af22b580ca0bd897a554978260f8372393879650b8f7283d8f7525ec2f62b58b9e2128979062d85636a84124eb8402526983606295e9373c6b25ca4dab23c89326134da31848cc1363c6b21b6972a121964d35ee4325964d6b0e8a20608b4d371e487965684acb52584025024abf5568402532493355782ab2af8aca0aa89326064d3310183c524cc02a329893257a804b0fc804924ccca62c086f624c831a1a88dee330a92685f8cc61a98a3a3528d9612385b20109fde307a24aa1a49331d68b6a030878e0c2a38a2478fb63dc8e4e0ac8f5a24c93ae33e802124cc9323154d0f030a38a57a4cfb0df8d692b2cabe0aa981a526909233086124eb8aca271a83e5ff4abf2af8ce384487c9329cca6616456b15a92361aca4ad15ac56a52842ab55782aa5e44cc31f680261f34acb26d98352afcaca5f642ab0aa97da2af8acb3b998552afe0da1f2cabe616462b26680e50aad81a2b28cc20aa831a37b86a612387caa49862aa658b8e59f867606b9fdea0f80e50aac2aa330cca632ec02a6164ca73b698550aae0da0aa9736836929e4a88b8e398876e85586765588dae3539fde8569fae3358c571ab9659310c17200842ab9a28b6a2e38e621dba15619d80c257a92964a695620088dae3539fde0c28372902879a1daa15a3dc8fb67eb8f5a0ac8cd682283ae56681720aa4acb2b297912edd9cea374acb2b2949a29499ce2af86d25f74acb2b294992cce1ca1cf876e16987cd2b2d7921dba4321b696512afcee25f64a5705c83a1294d2465264a4b0ca8dee1a9a8b20f9418b26c818928ec31a7cb49fb94291969b3a7ed257cafa046494b01c971d24fd2123c493dd1c6e02e3a6457f00ca53115cc57e1c6857215d9ba11c6db6a7c7457f7909e0a15f9b29156c372904454f363854e1568719153c54e78c4933101a3cd23de54a94f434f4d6864a194834d238dbb21969b81236e0de90f8e9922ac2521f7488b30a8d351d0ce621d046433968641221da527b6a7ce79847e76719b9e9f39b311c9c4f6325a7c1153cd8e1539df91c6dece1529f0d1c5dce274a854a751470f1fb87f226280e5122c48a00846cb051a08e34c8ea11a6e6f256995b61e495fd1a4e15a39046771dba36918bc6b256845eb2db9169166d45251345972e28e5a36d8e9d15aceda527454761786e252845434fc93ed14acda6493448b15a848a14a8552)) (q (ReplayFast.packedGroup 6 0x44d83a10cac0da1e8832aa3745331fb87f218a432b036810215a92b226ba69d04acb8a14c40db036832a04a873e1514707831a6720228af21c1476736f88a11cfcdbe2288dbe37b8af21e8a0c699c808a1c1e2d28a88e3210589ee8ab46a311e851d04bc10e435412b0ca8af203681029a3899e1cf8dee1a8a3024eb95ea0dc8762869985a1d9812a5e48e4e1c1983654a981a2918f561b38fd604b4707616979239381aa1c18fda1b3812f1c4812e594412b1e881291d9c7a21de878a04a97991cfc32a03681021cfa3024eb95ea03087629a3899e2bc8d72606952a60d881a5b4473f04086a31b49499195dd8e7398656758432b0408546a1887a2338984d089c732927873d04bc61e98640db04080da04b822687f8061089c22684493ae87fa68e2bc8bae2948dee0ca84860b7985a5e4877e52696520ae80c6636889667b42274eba68e267a1fe00885ee05c854687281a60898f323d687660ae94990decfd6890412f040812e3b886aa0de984e36f96790dec0621b494950a2c38ea5fa3d504bc0da040828a0de8dbe04b80621a8967a2da99de0aca85a5eba12e1dd8f563d88f5a3f5902a42090728e687f6603836aa198b1a224982d1a8c37a04b98650dec7a284487ca614428b036810227a93ae844828a61487a21a8973683b837a10946a384486b2528837b2b281ca5b5983e06985ee42240db44180d90a6c3fe8b440db03681020a6837a3b886aa8e687ea2eb94a60c48a620fba0fe1a890b61b391c50dec102036829a0cc80610a6cee261340db441837a04087a2844829a20e8b8a36f89ea01883ee0368b5a88f483b1e887c90a6cbae6148dbe0a68a6222888c10a6d9de8e6808a36f8b8a2b98a1652ba4f61ac829a5d08dee38c8dc2223883927acdbe2e28a162eb838e39880f23a58d1a20946a31a8a64242d475326380e50dec1020de88f22eb87a2844828a4318b8636fa86648180f23208b5a1d489770fb80d91d4ce5e6778dbe2b98a1693da7f60a6a24a856a2d638c40f32eb838e39880f10f0dd4a33c428b0aa985106ec17690441030f089ea0408b7206e8d0e2bda1fea568bba2678cba32797aa58093be1d482ca8848f563d7a062a0e904e28ca0e906ec9ea2e0a8ea0f089ea0408a3a1ff81ba327897652c41bb040828a5ec94ba06e960928ec10228e43c332e89ea0408b722e082ca1d88d0e2bd9a86a3aa95a58093be26783721e2a2123d58f5e818a83a41383c228cd846297952a2768a323299829343c102331c6d252c4cbb040828a61b49eb0a2810227a4ca71fe9809327c77e1e295bd2eec3720df95bd27ac7a2a37471f1c7869d230c6aa1b39615224c1767f046bb0cda3be24445f326f80ce47743d74ba83a10c5cb8e8fa41030a28a261e888c22e8a68e04086aa03089ea04ac8a236b8dba2e8a64284c86a20c68dee8c0a68e0c186a61a7848e18981ae307889222c853e2d3a02a83ca44e94c802218683d5040e0ca2e0a68e2bc8a261e885f2105818a2ee870227886ba0308dee0c587620b28a260b781021e2812a72ea71e51e410357495da04087fa3af9cb91aeda921ae941117cc2ca28982de2e08af22e88b721e8910617c86aa0308dee121832a3278ca60df8752393877e84b98da3d58aae3f58712187a1c1329c6d25174c9f0ca838e94590761869c766348ebe2ab9c7e327a03517cd1060b2a68e26794b64f087621ae80c2121966e17c80c63108d692e5c48603048c30a28b963298cba3b895f61e287622304cbb61996062ad83721d89a9229a90b1329cca63b886aa03084861b3965d329cb966198ab60b2876232997ae4938da62288545329d8661e881ca897802206981ea4f0817217ba8fe0e889b69594b972e58bbb1b494b52e5cee21b494a527ae1320c68dee1a786a627a847a123889206b412b2dc87ae04a4b43369963d230da9229a88c11d9c76629580212b2c1ea0724a6b4fd80c11e9ce3a82b8e4114acdda2e6a40a0c2a0590a2e1a614aa1122b2828a87f96010a2e1120a28b961d88ca60b28a6a39587a258097aa2d087a63698c8129acca6844828a1d88b960b28ab63958aca2dc87a258097aa6a48a121de924e0308f563d78f5a3ed8da69d5902e413908229a8c823568a322ee982a8e387f626789ba611980a213a6492e5e1120a287a25808bb614ada92030428b0a28b963298ab6395a1121e88b425ea852a320428b2e582ca84487a20a2887e37c9fee395988616d85c24ef80221d185ee05ca69a7ec948e6ab4ca784498612e5cb962b24c832e3a23d315caba9ec4b434ef97aa60a837e1d489c205da6452b2e1a62b24aef50c96692b2e112a254abf05c935d25dc97658042fb10982f928ec0c21ae94b124ccb2e34e48df3b58ed22aaa8f11d1c38e1d1410b26a8109040d5da57895d20b28101230c372884923242c4883853a3c5207c4d277b47a70dc8b720ea9d7282a47371fe9b8d074c1d243c470327b90d908ac0ca26c822906dcaee06d456b61580be5f6856a) (ReplayFast.packedGroup 6 0x5c99b5d35dcee28f2957134ed2724af8ee24aa4cdb01ca6151bbcf0a025872255b8d3a5598b824da8ea24fa8e5a3978cda1bb94f1336d1a210e87de38984127c48cda1438d766964d3b3c29f1655b91a2552809610e8eda55c8e563a68ed69b28c6a8648b2e2e28d3a8ec868a7c289066d74f1721d9f09387cb8e3a68e1e3a84f132e3a4e93b3cee23b34f0f3b68ecf55c8e332e3a6c9387cb5266ba7b9363d7ca5f697c25b697e1358cb2e2d48ea1351dcae6ad8906729472354e872255b4caf3b5a8dd321e716a374c3f6719a7a2419a6d060d9c608581812c5c0e693a420308099c607e99d9080c2020839a9d1b1c6c655b492380ba15a3908a7e32b411f04781262c090c91c8cee63b795663589571139c4e612c9e8517ed3b24ef8eda4f045e70869d79037c4e21379a75025c5e602580de1ca87b1179c5e6025c0de77b80961349a59037c0961ec802217e80de37d849e1c885e71ec806a2298a91037c09600885fa03785e632187b22a485ba3ca825a248a82a2c595566f5896a78c40df1ec80ba1798c862a480de0949ce21278b162488df52c5c4ce15e9f95248c7b2094a5d669887d69b78ebe5fa47230949ce1132c4ca68a84e678d44cb13384ca69d45fb02585fa1379a2917ec4c602545f72c584ca1279a41025c0963c29f1a69689221c89f0e17e85f51c8c7b21c88a91248c7b201a8a92944872b0949d4517ec77a1ec419f17e9e79037c022944806a68a857a69e40971ec80960678f0a7c39f1a0379d4608d85f76f8a82a36340df23c9dee7c59f1a34080de1ca9f163408a9216e85f679a472b7c69f0e6f8820638ca82a97b419f3c287b23b38a921ec8f0a77b81468cb866a71c40df30f8d461ca409702580ba14994f1025ca921ec8146387819e1ec8e1e02580220268c869f38fa63c68f0e7e39e3a0868056037886621c89227e04f0f0088d0217d40971ec8e1e2a48146025819f7c39f16067954a02088fa7c240971ec8a92051802237d85ba06780820254f0b1f08efb1f395393b4c21a0809bed3b2c2367434e7308d87dd321dfa215e9e3d17dcc8696e85f66984e1f0028e1e3b280972a4814639c9e2e6f5805a0254df737d9db9035e24a4a2409702582021f086023f28f16035833a5a89c353b3c2627514ecb3d49d4539cc02215e866a5a89cad38cdbe215e9bf5387c23e0664df779a857a7a240e30388c35311cc4601984a60268872a28a5910e5cc4a11080a697585ba01aa08e0e5911d377c8b237045ff0828f2217f8efa2f64dcf02985023734dab22c8da9373c06a096a5dd2efcbbe4e747f79f38faa1fd4c2f3188c2d370cc8a1438ecd36ac2722824d8f25a955535ec17a5524d774bf953e03293e935cc06a9ba4d632e0a6c9357c2c22b0a2d934cc06a8ca4c9f2348c9d1dfc77e34c906a5fa477f57296061df95b934cc78a1e5975d343cc260e74ce36a89aea28a9afd331dc0e700857a7084153054891532ec0da5f943030c0969215296ad32cd62e43980c1329c00270848970328ad6403a15e2254c9f2e7901a3dc90328e44c830009d812e1dcae320857a16185562e39c362e1a871320dcae15e85861559c36a1c9c5e01f97260519fea9ac4a3b01a8f45040c1022b78b7a8a8a2d21c0826209d8a392e1c68a7174b5b47ca32d2bbcf8611580860d641af34a81ad2b8c64a6d64adb36988a24d34a675f087fa5f24a5f036817205f9381294de3e6e7855e7b64a3b47ea46e317a08128cd0c61ce49af009a0c925cda8e8b948c32419f7d0caca160ca489b98ca3e51c1cdee36f8705225e30e408489310087d5223cbf64c848631339ce1176c426743424309085d9216da5a07d9be1151c172151446f321846e3ea8d5d20fc77a04f968e145483b2dc8b76606482ba5b86d78348dfe03040db1b580d9206e05e45047f73218d611f2c9aaa03474739b87451dec2322b841372dc81351ddc05a43e400b02080091d8c06a20f473f2bf88991cecdbea5444532e284511c4cada407461f25c8e9917ccba6800453f31ea3250cadfbe20a429725a91c1040e2960a540db04080da15a832a8a8899e8b48ade18785f20fd853e03680c2580871260a876235c47130ca80da54a8711187c0da0caa2d217c840a4ef453f04080da15a832a2de861e14f832a2de8ade03687a22f1a2d21c0952a2679602105873e1c4c73a61146ff0c68dfe218453f0ca853e2de861f86685f30368cc514fc76203685f2673832a1dd87a28b484161cf96020c6986e036832a2b78e628178e720dc87a21e292b24ad982a04c8a466118f561bfa0623078b6635d853e06985de175847a18645f31d8a1a6036832a1dd87a28b484162de986e036832a1cf96020dc8b9e327982a5ea8b7604c8a4639398463d58f629dea0623f590ee3ce980a947a0ea1c481a62998a6e1878fea3b188ce356899a2a8a61a2bb85f259a47770ca8b7aa3a8762036a1a661b80da60a960252c8b76a3b82ba52c473f32c93bd18acba63808859151c21e)))) (q (q (q (ReplayFast.packedGroup 6 0x11b9ca219a9e290d4da2a40f81468cb866a67a429709c8512142849a0a5809a1638d0a020807a169900a3be90b621c87769498351163c272126850a14482963f585aa4028fa6081860a163825e38a4fd709c849a14285120a5809a1268fd67e4846e7da4fd7026849a3f59bfa11b9be53f5c206182860e38ad2fe03693890a5da7240f85aa69f8d020a585a667644c768a8592671427309c84c638a90f13ebd65e036962e3a68d6636fa3ca36980be59b82ca8ae90464158fd63da8a125608fae0fe90ba840962689080c13ebd65e036962e02f8ab62da8fae2e38676493962543ec0729b3430f309830d436d97665c90d943dce260e750f3131827202580da38bcbfa58b405779a9e8a37d805676e4e2b02580da58b965e3a68dbe36996521f782ca2ad8e2a0fea0aa0dc958138ac0963a68da636f965e2da8e2a0588fae38787b138ace9a36f8da63c39651181e716a34446f3408ebe11b405701586052a2c252760411f38a8e2e04744b71289ded047e26204744b32a284b612c9a75235c25274344df79a84de69044c713188d643c9a4209c9e6a138a6067a150f309c88d61379e69235c4c609c88d612b50db2ab9d4512bc4ae12e9a59131c2724369e6a1319db9436c27212884ae77b489317d889277b48d701ca6ce3a64273235802a09c48d720488d646382720088fbe16a86124558fce3af90d9439c99a28150db59b93c255c81721289b112cecb3a8b550cf60a98263b6982d432dce21289d0d09cc81209c495703693e923ed82e5f28ee260944a73d990c909dc2761294273235861a3d288fa2e38ea22d4827225548fb23e90cb130954941bcc8612a88e5130c0da5f244ab130826a12a42470918941235d06e18488d641b86cb0668b8e19d86c941bc61a097825631190d61294f4b58b80da53c48d708688d53cad7e203695653c3d4f259782ca2dc8ab60e8a01a28d4c472d6a112239c8e63c34b5b3ca88e7036962d235d0d6008819a18688d6239806a2f0818e3e98142a3e9ede43396de2738f7643248e7008903e3ea861a1e889423f88bfa382846702686861198fa23f486f20cc833a2d690b5235c022066861a311806a2f0818e3e9a8fa7b7a83e09f88d641b90c9235cc4601a818e06688e63d288d5311c0224028faa06688f240f809a43682063e9a3f616d8fe225080821a18efa1198c46a148775436c9424ca50d766b8e99038c19a23c877a8fd84c240f808203850cf22ca8f909cc27609c84a537ecd2a3908afa04948fb3dd894236a8dfa23ea945432d6464ca81aa5604fef3fb990d358c5b216b8d6218b50bf095806a9ae50b77179c361589cad429d0a669c44a77439a061299ce142bd2a649b8ee24ae4943250a94a1289a293ffde8e78f84a669f4e678458e6521dd04a3be887630d8ffe42b8e26332501b7e79445038d04a3ea8efa41a8c7e21d80e13ddcf7640684a278d50ab6f584a66f650a778c84a67a0509f78f85627b6508f69c99c607f99d90c3ce260c3508b6909a7a69f99da69a8d023af809e11b503340c9a29311dfa278e8c4669e4efb3be9f81287df967b4856e6e548fb23e9f8223e8a1d41bd01a412506b3098c3278e504b3df9f9512adce274384aa75f421b097821940fda2a69e90331589a51407c64a19a9c85406c4be3dd500f0978c81402cd6e7e34ffb3fe9e3613a9a293fec4d21359a753f8dec678a85627dc4f6723e9f8e3d99b99287c8fe6e644c31308a1d3f7dbf66a785926f54fcf78a9f721649b893efcf527a241c79b781c61254fab3499e893dfde361589ed1130cf7e12a84c268a4fa76fd8f876f585626f74f7f78d9a761299e853ddde861359db93d9c8fe7e04f536cc859276e4f4f6cc81fe6f648fb9dc890223e9b8d3c8de8269082066f64efb78b85627b24d6f7b3856278c4d2776e85627984a3f16f9e6a7978a3d27ecade27e4b171079d45224c4a6696485b2169b5d1a4c2066f840973c780963a68b1635b8b823a88d262248dba2bc91a21a4489335b8b823a88e563988e4a0258d5a54b95721c8956e374936a4fa8892534879690b8ec535bcb163a68f2236f955e36b8dba55991a23698f1e3bea6ca35b8b8e555954a269a66aa1593e93bed56655c8ee23be4f330ba89c654f4f2b96f94e53c6d1a63b891812abc3560d18aad2c5c0963a68b163c68a925c984892c5d33a0258c8a3a68f1e7f88f222e0a77a2c54f23974802a1c84f1f10e84422a44f1b32291a234b4f0f53d94e63b994ed3c2dd8275d88fa75e4db32048a9134bc44234b8719133cdb26a041830838181127c4ce12784b678d44cf76e84ce7a14ed37a088fa79f421b3208021083c21a0839b9131dced269c820a67646ef76e9bd678d888a79040973c29f1a1bb80962df8ea239595723af9f05025c6ee23c8f0a7c59f1a340809610e8f0e38291a22e38e9a36e8dae3a88e1e397a24a126a3b631d9f123098cbe8c896893c3c6ee55b8f0e55946ef3c29f1655286ee0258e9a36fa3b27c28906) (ReplayFast.packedGroup 6 0x28fe23be8ebe30e805a04340b353c8fae181405b0168c96134990a774813a033880e3fca0863f9906614e8bde1bd870a25881aa7838a061e7852e22b867a02c410f11ba3ca4f040e34278f8635ba82a081a5ed003c00e3cf405f01785b2015405f01585ae14c84fe325843e321933a892871a24c8ea1015c0e21f38056382805e7a280e279a8272126810e1ec9b3216181927a1819e3098259064c05e0439b3203887b20159e8a02580da3c7827233984c610a97c9043c0560179e8a0388096036827212681920a58f2a14683ae04384a68f443af23581050a5c296064c05e0388272064850e37d8021064c05e09c80e202580563c7851601f846604f8eca0588e2a0eb8191119c2720388096015805e7a2851603692723378cd63c7849a0438f121a2425b3f28fc63f0905e3328cbe219842a2f6405701580e21f3410f79a9e621559bda3bc8535015c10e015805e7a280e202580da09ca8de3958e9a3a88b8e2e297ca15a8c6679f8ed2299825a04485d9015c056043442b23c89068259e7d015c05e69080e202580da09c849aa378e563a88b8a10a8b8e15a805607c8465017c0e21f3805d080c202216446f38c85f9041c1465a3405f038809609c805e1ec810e11b8f2a1298e9a3ca80da5f28dbe5f6a3b20b28eaa3518e2a04182dd11bc05e04380e20258f1e09c846e14884c703692723358cde3c444a71298e9911bc05e04380e209c852202580da5f287b21228f1e3358ce68258f6630f89f6258809603692723a68dbe34b871a5f68cfe2999f0a1fd9f85043c0e21ec8096a378e563a88b8e2e2a3b203697ca3d9899e3ca856a3a68da6476a8de3958ea22e282ca15a405f11b805e0388096036827212692723ca84c6043823209682521ca97c22a29bca75ea7ea26e97ca17fa82e3208d8234b44c703880960178f2a3a6819a129cda60368dbe2e38ea25f68e622ad924e5d7446f01780e209c85161488cde91243af3ca8b6a03692723358cde33997c238890823d683ae0df975e80ca1cd017c0e202580daa378e563a68ea22e38b8a319846e017825a0948f0a5f2405f0388272148846e038a8de3958ea22e2856a2e38e9a3198b2e09c849a81f9fe2017842b3598e563a88b8e1a28b8a3a6a0521d0809615a8162036839e026d75e0df83b1017cda602581f205880da3ca97ca2ad809a267826227797d290188022019d827389d4615e805d026c162464809a08d8f09026cab621981f28c297d2269a0fa9019a7278c809a15e842911be8de3958ea22e380e20258b8a15a84670368f2a5f28eaa38a433b3899f962309b950c3c0ca6814297038852209c41171a49f0d038c27218282960389e867a28272126830e6cc846607c80223d485066908e9a9139c520ce81168a59e7d119c30e0a580e27a182723a69d0e38984260e79fae3798dea34e90ae36e8dbe8928ea22e38e128ff8a0a129430f03886ca0a580e209c9d0e1098e9a5c99dba147834a19a9c51038c272183827218280e2169830d0e7ccba1c8430f1198f2a38a80e216a80220c39b9a05c872235d95390c3c27203885aa1198296126830e309839e14187750e7ce2a09c849a422809a131839e10888dea36430f6fc809e0c34467038829609c849a16a8146229968e01a85a6422809a1909f960c3df9a11b9f6d038c27218282720a580e27e59d8238984227dc87ae1a18b965f940e309c80e246385060a5849a008830e02684650c3c0222878e2634340e30c3829604f968e03880210c3c29609c830e6fd860a1269ed67e58c7e8198f9a3fd86821419a7a06688f230d9f820a39f8e0818e291a0df96027864341a8bb50c3c272182829609c8872141830e0268cb2141830e066807e0638142052803a523843a6fc99a26678e2a0819d7e7e284261088936072933e2d780c21a086427ce48730a5887209c4cb33098bb7126839e0668e32a3648732ed8c26126802221c8f852edd04a008487302790f51ddc0223f7809e41a90f5119d9c615b9a510c3da760c399d90a5c272142829611980223ef86cb0979d0d119c6ca1dd85a609c850a0a584651b2c2720a5850a0088fbe1b28fa91ddc2720a5877616a9e8e79e87ae3af97ea74388de108477714284677a28d26008429700882721838272142846646382966e6851269e85a61428fde07d860a142918e16a91563f387ae1a18ebe4d3a6de4e4446700882720a5850a78e8466342807a19a9cad119c296119858f0979d81119c272182829609c851269e850a12684667e89d827dc84221eb8ebe23797e90a5c29600844c76b881f66f243530d49b9207d9bed0d4c2120819a9d0a5c2720a5850a46385aa1428512131809a126915611b8fcd0a5c272144850a0a58d0a01e835216d85a6142849a0268fe211b87750d4c5a640f42970a5826609c8512142849a0d4858e182846716a948e3f887ae1a1846632c80c23828bb63528e99163c272126850a1448296099835217781468cb809a163877778f866a72c458f)) (q (ReplayFast.packedGroup 6 0x4fc13e10e846634e81827f78a0904fc07e04f44af11284a68f284ae2d6444b129a3ca112860e127444b1298056127850a8458e36002802230b8c6210e844a93988da8a5801e1b989223538d1e282898a8139a326e49f8a7a09f7a44c817a119413f10e813e065893a1c39fdd131c4b2131426f09b87dd131c4e669044a712985cd12dc6023f28f021f9855222144af12b84dd060c1826969b5e0849f0d129c49e182810d127c056020e536002405712780822ca8056174823214544a31c58021127c08201585d220f8b29020c0561838081122c46e09f40833c18056008860a0208393294839e3af87ae5fa4083015860aa3785de002813e122893a2808a0aa3881962608ce60208391122c5de015848a015877a147449744c9f89122c70e182a8de11b848a002405301485666264467a1793b1068c62e1198b2e2d481a1122ccd609f446f36b861d119cd56347862d0a3d38a4ef8ee64ec427f7d39fde06640570a3827e2ca805639c85d10a3c27e0a3932a2ca800a008819a2ca893a153965e271a5868fb963110ad90a65c854a0144357316a1d509fc056184835609f84290d5c35610ac0560088a520a38bfa8f2839e3af966d0ebde366e5855e7b4439f78a9ec61579b890d5c00a0e783ae0a380562fe83523829f8a0d59a727a09f92308920d0ebc00a31283560e7c93aa4043571c380560a38bfa38287a28f2835269c9f6a7a09e327e4a5ba3af86863e896664758fd21ce866e1bca856596435359795964caa586271a83e58c428f173828e250826b09a90c90a3cf76015828e250a3ca38287a20ce819e3af98663af93c23ba91024198bde25889b696ca9450a3cf76002828e9c589429c38cf60089faa2949b4e8fb85fa0c398663af833b79e84a278a430f26da5ce61242af92a94b10a5e02e323428f250827f2f085dd09ce8f673840570158b5a8f288e5015c0562ca85d20818232091d07612d9e6903ddf0e03d9e81086c49e79a9e5e7c4420722485f679a405731180560918619026c09a3ca41d380ba305026c9c223e405731180566f684a26f540573dd809a01540d73128a96035409b3ca80da3b8809a55c40570158f75067de8e1289e3d035cdaa22c891a43940973729b31015c61a0158ffe78f9eda09591ea6e74057002861a0168022015809691c8275026e1129c5409742982566d3405b312a82e9d1a5f9015c96a5f4400b00287ce016800a02580da01597e203582060268de606784f62158e9a8459fae3908da651c8ae65f682be31b91da36395ca074a7e9067c0d60268de60028056067848a16f8ed5067d0d6081409b08180d6002809603680560e78e9a3598e563a88b8e2e2a3b25f2856a814819e13d833a03681621a28742026419f0818e9a015800a66b819e12242070028a92035805616fa3ca015800a2a4819f16f810d035c00a02580da5f8805a015a8de3a68dbe36997da0b2a2ba4158f6a28495ca035a7fa12285be067849a13d84f229894720b7a85671c9cae72c99ea6ad9caa2e1890221e853d067c00a02580da5f8a8de3a68dbe5f682ca369a2ba4158f6a035a7fa387a71281e8d4623e40d79fe87b1016c00a1f3800a025820601687b23a68c6a036805610f9272865405b00287ce002805a015819e13d84f20818096036938a0358de62159fae5f084260c39471035c00a015819e02580da3a68c6a49c807e081821a328816210f839e035a6aa9b18569067c21a002819e015420700280961f380da4e280da5f88206a37421b09c800a02580da0869389016c05a002805616f8db1037c0de7c484ea696405b435805a09cc00a1f3425b1329dee69684da7c4421b03697e2043a3ca081ce9a1298dbe23e81473aa97d9016c00a02580da49c962e2a48146015843e0168ffaa26991e029806a89e83466cb8422011835628882ae9cf862614ba13232b405b002809603692720158c9610f805a066419f16f8a91045cc760459a59002c0561688009047c35242340e33259351002c00a015918e13b8811002c00a163805616c819a23c80220029ed60159fa2038849a13f84ee13e9f9669e8c7a41a8e2621d8cbe0a380824289f8e34290667f99bf5038d0d6015843e00385ae14c81c60029fa27dc8ebe78e80e27e584d659b40e301585ae10f85320668c96016405f04788a1016cb8e41e400b01585b2086805600284ee435400b015800a017843e008819a42780e240fa46602984fa42f877a8fb85323e1827e0718059038c0223df80224278d0206688f216b8fe20388f8a0a390c23be909a30d405f01585b201740b302c9a05017c05616b805d043cf06a37405f086805604384fa13b80220668c8240c842203888de017419384c8d2a125410f086861902cd21675f405f3caa8de35884a63b39539002c05610f85ae13fa60a01785b214c800a919825602990be373827e0719ffa0088f86427805b4258fe1002c022017a60a01584fe40f80b2403a60a4278d023fb85ae3e187a213f819a23c80e2) (ReplayFast.packedGroup 6 0x25c02a0134067345843a3189281013c096019804e02681f6148409b02680961f3409b07b800a0158c8a01380663128096026850e058409b07b800a015809e3458c8a36281d6013806633980960a08f9227584520268de236ba2223ca820603681f9081c93e36341fb3b8957107bc00a015809e3458c8a025806601381ee094850e0028c4a00882121c541ef3e4846e026409f02587ce0274183307a15a36ba222106409f0258066013800a0158d1611981ee170809e2ca843a318818202880721438e363a1813e3268e427eb895d060cd16060898692c8d8a281892e3228afa21441ef02584660278202019804e00280560d581ee07dc29214641ef3228ce637081630848b2903de02e07b409f015800a013806602580f6345846e0268c1a02740f79398519027c06611b800a013805634590ae8ed409701585b6019804e015860a183809603d802211985aa0028d160d58e368dd8e86027816210e8c2e04f811e3608a05058c00a0d58466345839e1eba8326d38a0636090ae04fcd3a07440f7013860a019846e015800a34590ae026cd3a8ed409701380661838056025800a939860e3458356147a1168dd806a24a893a027898e3628c9a7eb8f45025c46e0028c8a84d893a067827d01fc1f63914067035a8de182804f07e804e01980560028b5a0258c6204f800a9838d163228d8a0758986119a60601f40972d68d160868c8a36281d6091404f002a5360818b5a026806601380ba025826e0a1965e10183fa50894f25608ace0ae8e0d025c2062d6809a01988a9013c09600283560818b5a02580f602681f2019805600280228dd88f2058899e24e892e09e969a8e6840602f826a013857676e9bd62228275013c04e3c59a59058cb5a0028282251a39a02f816238d8da63c3420703d806602a8009026c09a07ec0661f341f793f8b5d04ec00a080811624ea37e43a884103dc00a0158d163228d8a8489ffe84d409b019800a2d6809a02ac21a318820d026c4660198056002809a98382023778081026c00a0158d163228d8a8489ffe1198b5a01982063b0809a03d406701585b60908612002805602582160908d1694d8f764ca80aa00885aa0d49b4e07d80ba0e787a21788e0a0d5a37623c892e019817202781267eb916208e409f2bea83e0c38e41019ddae6cc9b126e59b426a79b8e08b809e31f868630c813a81987e20198f363e68fa28578ff63bd8fd2205880e0ad86f20bc902107dc3568dd88f224b826a07e833a07d9bda44c9be90ceda521579a2909adb326e599c644c9b8d02ac00a02582160158d1694d8f764ca835209a8efe02a880aa0f9fae0c3cdea362426b015800a09a83568dd426b23c894624e9f7a69c84963c840ab7b7806a065894624e80a9090c216002a53618684aa2d6421700280563458c4a322a122362a83e8dd4097002805602580d71f3a8dd025e8de184a8d29a585fa16d80d63dd8c2e89b81fa12f80966f641fb69d81f66fc40d79838f75020c0d607e8081083c21a04fe60204f41ff5a6a46e08681fe15c82163868c2a28f9be102ac12689e8afa02a88b5013c13e79a9b5e7c4804e696420b7da9b8a23f9f6507fc21a0839699067c7ee1fc8751035c20a6a740836f881fe7c340573c180821f380d600280563488442a378d3a067421715d86ed082db5e0829b91083c20e15c408309082161828081090c2161828216015800a16985320358d22110819e1e88f7638b4217015800a16985320358d22110a8de067c356067420f6cc888a6a7419f2488e35035c05600280d606787ce312a8de0848cd694d419fa4f80d709087ce0908612015820e090800a16985323ee8c4a3488f9e1448442035819e11b8c1e33481262c0873a1f4a2320d189522d18b39067c056002820e14485a63488f9e035a82aa3485fa0cea946067830e3af986507ec21607e9bed090e8de083800a31280560848cd63348dea3248b5a09a824241d90da049426ba37800a0158c4a0848cd62d6820e09a861909cd9aa666a90662d4243090827109dd65ea159421083c20e1f3820e08185162d642133488442355846e34e9fdd083c20e0028c4a0158d2211085a63e7853211b8c1e8ed8cd2324821209d891a26686122814277002805618485a6a0a89420d4932a6659f926fb9f6a0478ebe823892a592a686669421301584420028d22083846e16985328ed861a2d6805a3ff8212a418276429421342a99d9083c20e0818516a34420fa37860a250a8d101fc07e0849f0e0839a71084c2120859a5901fdb5e08399c5015c056002807e01ca0dd01fc07e127844a1828521112c49e015850a330807d08ed1d2856407f129805601f844a01c8239112c4a601fa3ca112813e1488b59126c182119413f12c84c679a407f11285d2129a3ca0028056318843a008a60611b84ae1268ce6335813e07c807e07580e61ce9fde8ec89f623e84ca13487c212d44d37c288fe7c344cb27d9b8e6e497ee3e5407f10e807e08f870e7f7a2ed))) (q (q (ReplayFast.packedGroup 6 0x16e843e0028356892805a1498e36025a4e636b8d4e089a29623e877e1b989f6082405b07381d611e85ba1c98ce62ca823e08d87aa03097e25fa95ca9fa879a7da405720da37d014c056013805213e80820168619014c00a0158052020804e16c85320168f06186a8de1208489014c082013805616c8052016800a3c1a8de119811e18685b214c843e120809635381a1020c04e01585b214c8052016860a020809a01390be9198afe002843e066894624e88b632a80b67f7a1c2365861d026c04e01585b210f860a14c808202981c60028c2e00885a201483ae0e78a523af966e389986e3af87a23828eea440844e4199dd23448f89020c05618280520028082983809a3fe8bf9026c00a015860a020a60e0148ffa0208056182804e16c8532014805a10f800a0d4819a3548d4e251893a85688be69c9fae547408300a8056008860a01385b21688052002a53604f83ae0e78a523af84ea59b4057014800a02080aa98380561f388e6026825902ac05a01587ce0a38202020809b002a8de25280e1020c04e02084f21208056016800a1f3a8de0268b2a02a85320858ed502ae8de34580aa29c8bee09f409b16f8f05020c056016800a1f3a8de0a38116080893a2808d860684057013805a014808201580a6026819289e409b002804e01680520208056252809a14c8b2a348843e0d580968568df9026c0a616fa5e284ca27a3368b29020c05201380568458e36002835613c8482016843e1f3808214c809a025a24a3a18dae7f78d2223a80220688b2a09c842a34c40830d5843e34580aa07b40571f38052016a11204e8465014c08201680561868056008804e16c85320028082325960e1688c4a016843e11b88127f781a20378a96975880a37b87d26d381f60148aae0d486da2a940df013805616c8c96020800a3128cf2016843e14c960e11b9fde0689ffa2048022168819a0479b4e02ccbbe4ec405700280820138c965838c4a33c805a10f87ce0378532220846601580b2045839617540df325960e3128d1602a8d3a0844083058804e14084fe016800a03d80820a380de080408314c804e14084fe0028c4a325805a10f8ce62208466020820103dc162013850213f800a3128c96016843e34580aa34ea8de11980f607481162e3a8e1058c04e13f87cd04bc12e69640df04580b324e81a1020c116019c93a282405b01980de09782560028082983861231180b20028066037861201385b23c1826609780820169d7a761a9066f240df0028082019a60e03780e32ea804e00a8e5692880e20f7a6de8f28ed62398c862a0825a029a73d038ce5600a804e0028d1602aa112834933a2398dfe9798259037c04e0208066037800a9838cc206740df002843e3258c4a038846e03785320588c1d037cc4a3258d160378d89067cb5a096872a094886275f40df328843e9a5819e84840670198f0603741fb5fa80da55c40df0378066020804e00281fa083a8dd084c43e3258cf22be80f5083c3561688022116839107ec61203741f7643976665340df0198f061f380822d6a8de0198532013843e002835607d8e360378e8639e90fa2ca991e34880968568d2a3908a762a18022391969a8c784e22c541f70d5853210f8c9633c8afa03d8d225b98b29019c06616c804d019c04e020800a1f385be2ca8c623288d1610f80aa019a8de067a12207bcd3a025419f277a30a2be819e2cb8295020c60e020413f0ce99c504bda521529a29026c3562204083020809a3c140ab328843e3619281026c082026804e328800a345843e11e8d864a080668448c5a4ce88c6406409b00a8083002809a3478d222fa804e1f3a8de120808204fa4e610f853211b9fde008873a21080aa264854e04b81f502ac7ce026804e0208022002848204fa4e634880a9026c04e12080821f3a8de11b853210f809904fe8de04f8b2a0d5821104fc43e14c846e7f78c6213d84f23078282347a29604f416334885d504fc6e6845a679026e02e4cd40831f38d3a01384820028d16362843e16f80822ca87cea37846e008a02e3078b32026898e02ac2621c5409b29f8aa24d0409780b8e35020c4f6318848210f8d161f3a8de38d8e8604f405702088b2080404f026809602a861a002805601380960268e5602a81ee058906d07bcd166b7a0d102ac09a025800a0588c8602a88e5026c05602685b60028056013809a07b81fa0678e560838d7e834821737c827d083c60e02641fb099893a07e42075f980da55b41ef026804e3958096015800a3618d7e844860e16d85aa0a3a0d2019802237f8df20e781ee6d38f4e1eb8686a08970507bc0e62809fde1119b7619f9209026c1ee002804e015a4e6081a112026883d081c206013800a0158d521728d860398442865420700281ee939851a015a13600241ff1ad97e507ecd8628041f75fb980660989a261041ef015804e3618d7e0028d160198b2a11085c24a0933a31681fe0084163844804d027d48e0e6409b14685163228ce9) (ReplayFast.packedGroup 6 0x1d2805206b80f60158bd6104910e02f883a28381062e0876e8b18432008899e05f82ca05887fa5ad9052415902a3daa00a04ba809058d8125fe97762e688d20df8e4e9f28b2504bc37e2ee8bca5e24107013805203d8056443883a10481ae1d2876e4daa18e4378105015c0f6015816204b93ad058c04e06b80564e880f6014874a2e0876e4da80268d4937600892e2058939906bc0520138b8203d876e4da80268b180228b4a35226780be20ea1f6414902a06b817e0f48b1e0dfa78a24241af1b8948503dcb8201481aea3a80f506dc6e251c41b328980da24f41af0158e29058c37e1fe82be04d80838068b0d014d56e014936a5a140530149539015c05604b8081041d83252295de341977d020c0564da8056020810602f804e07c82de009819a0088be20b29aa1041d36a013954e07c8b82009a2c6066950e02f93ee0b7a3522f882c255080ca1fe99ba11c9abd020c0564da8056013874a020876e2e080268b1802202fa352267817a2db86e24faa1f60ec90522c7837e40a859a2424083013874a606810601386e24f8405708180565fa80560208af61d2a1fea5681ae54e816206495ca0dc8a463e38f623ce87720138af62e0a18e06c8a16a56899e2e88e62817969e02397c203094820c6962e9cc86a106cc34aa434163015816106bc08287f8056013874a54e81ae05d81b20dc8a463d7904e87d856906ce6c603441af60693d2570419327695ca04c97d1060c3723e3416301397c9020c16251c8082058c056081404f2df804ea3a90162bd952a039816206b80da0608192445a6224e3419306081ae03681620138af654a80e640581925f592629884193060a11206c818206b80da0588b7e0138af62f1899e54aa19a40589e62e897625f195ce06a81925c3a38a1e38f723de8fda40ea2fe2c6836906cc04e405816206b818239b80da83597e5060c1ae03681622df804e2bd952a405a8ea279874a06d837206080aa4e19392445938e212889a4eb8a0e2aea65614a8ad9060c1ae036804e2bd952a40597d206d81ae0dc80da058804e40589e65f997ea49b97c206080c206c8aba22697d906dc1ae0368b7e013a19a40595c906bc04e405953a058804e40581a308186ce1aa94f20c180c1060cdee0c6830606b86a5058c16206081a201389e62dfa8ea4058af654a8bc626780da3958e2a5f097d206d81aa673819e03041b738a97c25f4882a5d741a305881820138af654a80e62dfa19a405a8ea1d2877239580da46b93125a781729b1881a571416306089e62df804ea3a90168668af654a81620dc80da3828bc62678ba21d28e2a5fa97c25f48dd22b481aa2c481b20bb80c204fa54e4018f2e3d5856a87b962e1dc8a160368e625a7808e81785469cc85e2910418301390160609539067c84a2b48b9e0c28dd61ee9035064cdfe1bf8b4a83441832df804e2bd952a8669016a3a89e60148e5638a94d254f95561b58ad206a8781013c04e92287021048af206081924fb80da51d4193060804e1c08af292283fe10489ee8a8874a06480da15a93d250141934fa818301386e21c08af29228412081416303695c9047c1aa04f8f2e08a404f2df804e2bc8bce009811d04fe3823afa839047c11e04ec95651c411f2df804e2bc8bce10580e21d280da2bc952a2798e2a5f097d20ae8772491a1ca00881a605c81b5038c6d254e404f01394b201392de038812e045811e038412f009a2d1047c0be1d281075868021013c1160388b7e27986e200980222f4a2d20b782ba4ef81726a8893a28e8ca66788106013932e1828cc5045d3ea1b8956d043c31e0d840e303880f70368095038d53a4fa86ea08140df2b082be0cf40d749680da46240d357180da53240b74d980da4bc40af4c480da4b940ab4df80da4bd409b1e59ae5025d472020c6e25f9406b57187965d540670c781d9017c82222e405b056928d015c0da014cede55c404f01380c6033947d013d39a03492e1002c04e01485ae002804e014805617185ba1f3805a2ca810e08c8d7210f91e601aa5ae019831a017a131019c23235c8d2a9f0400b025804e0208056002806698387ce01485c69b78b5a16e802241d881e04b40970028056019a60e013805216e823612840830028056019a60e01380521f380ae10fa7c29768be6300825a8658b59019c04e01485ba2ca805b002a536015c052013843e00285ba1718482016805614084f22ca87ce96b806a479810e8f28e3634e8dae39e8e867f7a329015c05201385c61f3810e0138052171a3ca1f3805a16e800a01585262ca8ce601984661c380821eaa83269c85e67c34083014804e16e8b2a002835601684820208c0609f4083120843e074a02e85681822cda1ea88887b5015c04e13d8e3601485c68f287ce016848210f800a34e8dbe9398dae7f78056126405b013805216e808207580e610f800a016a196318a705016c04e01485ba020805a035408308c84f22ca405b0138052171a3ca1f381d603981ce120847a)) (q (ReplayFast.packedGroup 6 0x4aa40f303c866247641df97482461d6979d072cb4a2cfa2d689241c72dca1f60b2a01d06bc8ee0f141a31b786ae5cf41934579a96459416b335a84d055c6ae546414701387dd04ac3425e740ff00aa5d103ec7961e494c103cc9c255240ef0ab94a5035c0c608840931939cdd01ac0d602480be0128bb200a80ba0dc8236091a54e4ac986e2ec8eaa43382ca01280ba2ad8b6a0918342284816a3bb8f6e3d682ae0309846420806a41c980901ac9ce43f831a2bf806902ec0ba58140d72ec823602480be00a80d60dc80ee03c802202d8f5681880c28e2a40a5eb40f302f8ab62288da625e90b103bc0d60dc80be02481f22ad804a2ec841a0b782ca1f480ee3c940d700a80be01280d636980f2228960608995b903cc0be02480d60b281f20128bb210682de03bcda63308e36a4f80a1035cab6012924e56e409308e809102eceda580409300a80be01280920d093720b297ae56e80ba10183c603080220b1830a1da8fb502ec04a56e80be0b7945e44f80ba0b180c102ec0be2ad8bb202e800a1f4876a79940bb0dc82ca1d2802642c8156028c66e700409302f809236893c1024c0920df8a0e2da8b9239387963b680a209182ca98e80d63ed8f563d681a629b90ee3fa90823b188ce9158d5a259899e2649845028cab6028924e21a8a69028c0922da8d3636892dd024c04a368931501acb8e080404b028804a06b8bae036805e06480fa0e38e6e01a8a162ba8f0621fa05e39a812901ac09201a804a036856a5f9a1f64158f6a02d969d024c1ae03e804a2eca25e01a828d021cbb2a37406b844805f017804a01a405f01280da3b697e606b805e2e28086024804a02883128e699de1fa82ce03b8e620a24087036804a0288eda01797e603c975d017c086017804a051405f3b6804a03697e60aa80ba0218eae028804a06b8bb2036975e49b927223e838e398805e5a7a8fe26d81c602d40bb012808603f80da068a3ae41f902e27080fa06b8eaa0728aca06980b9051c0da05140ff02182aa0128bb2036a83291590825a78f5a02d40fb028804a03bc0da5d740873ab804a036a85e49b808502dc2ca08b408706b804a0288bb289780da5d6808602d405f2138b8e2739ffe86e81e60778a2201180fe01740bb03697ce0aaa2c25ef40a32ec804a1bd8215021cb020fb83128e8835e03e807203b838625d407301087ea333404b00a804a182a8ba06b404b012822a06b83f20c48bae5b7831e0f99a5e2d3808602880ba1f685aea328e1601ca7a902ec24233d408706b83f20c483e60c7804a2ec83660d6a0262ba8cf60b980861f685ae385a8d1012c1ae09280ba82782b201283f20c48b6a5b783e60db81a61f487da1d285e20ea8f623ce8c42087404b2ec804a08f85f9090c2e2381873d08fd00206b404b01281ad08ac1ae0fc83120f9831e9a287da16b86bd06bc1ae491823d06bc2422ec81ae08a82f9090cbb208aa8de08f924608f8bb206b822a10980da83b84665d79092a0c86da0f38b5908fc13a08ac02a08a92462ec823608a8bb208f824200282471d68341090cbb2009831e1b68362a34423f2ec8a4a009823108ac22a08ecbb208dc76e08cc97a002422f1da8a5508ac02a08a80620ab422b51782ae2ec875a00280be0098a4a52d822721a80c1086c76a00241af25b81ae25b80da2eca0125d782171d68772002409f050809d084cb7a27e420f197901d040c04e040420b37884cd080c9ce0ef41ff37aa21d07dc4fa1d841ef3398e65076c46a03041d746680da49a41d320c891606f41cf16ba5f1071cf5a65741b371e9f2a28a9f31068cab6970419311184421d19225034ccf6a26404f034802a01340d3013a112034416307f80c1035c3728849a8a2d940d301380af86980c21ad820502ac9aa55540530bd8ad60dc8b762e688d221290622c98eba3e0a48d013c04e26b8051015c37225c404f015804e01ac0da5fa404f014a68e2678b82015804e058819202aa8ea27884c201a870606b406b2dd80da1d280ae035946e034806aa2440d72dd80da06c95ca0dc92ee51a8d065d440af2dd80da1d28e625a7817e07197d902ac1920588052832804e10580aa2268dbe22340ab01480560588192035874a06880ae4eb80aa0dc9301068c052015816206480d6036817657297c215697d9035e0ca10580da013874a03595c25ed889a0dc981a884a6563d58da681888a29029701064c16201580522e089f238a874a013a68e03681921304163014805687f81a2018816287f910601380da1d2969e29797da03681b20f597c1071c0da06c83d60e8946a5ee8f5e3d888d2413902a1ae41a3015805287f81a206bc0da4919471068c3ce03694721b6962d058c04e130405754e8052015a3021b493e904bc7fa0b09abd015d57254e8e2a01593ea0148e0a068405701480561dca0ca0cc841601389ea06680220b7955e05e85ee0b09aae18684866ae8786030410706aa83a3cb817aa0d40f78ff90d238d40570139549014c04e) (ReplayFast.packedGroup 6 0x43802a03c801a013950a18281a2a344157013869a075817a05f815697492fa21794ed075db7a1929b15063ca7a2eb8a9e063869a0d9817e20298a5043c0220938026075810e066857e2a7a1aa444411b9c2a802837410f008824e07580ff47b93a5039c02a039810e03c80263a292da01380fe5838ac608594a903fce360d5a04685f40e7043a53603980f203580223a2876e921804e18d869a09380fe0b7a14a05f806244e8bf9043c02695840ff013810e4f940e703c802601380e64f980fe292810f1ac9519039c11a1db802604380d6008817e3a28e921dba48618d81e6939a70a03980be0b2894d079c76e92186360468e8a1828022093a14a075411b046802a009804e29281972fe86da03b411b03c80c201386b252940f30098e8a03c811a01380fe38da93e1f6418f2ea8a9a38ea5d1046c11a03c876e921805a18d8e8a3a4804e54d802e093925200aa8d697483568888d562a38a9a346411b3a48e8a3a0802206591122098d2229382b206380e628580f21dba486016863654b80c2188878e7ac9e121578119075c34e23d419703c805a53f418f03c804e534802e01880fd03cc05a0308e923a2806a03980d61dba486016863603c411b6de998a4e99c8903cc026012806a008802a04686221ac80f290782b22939411046c04a5eb82c619540f3012837e188a80a9078f560de9605039e70a9fb40d701380d6609805a03040d75528e8a1db804e1d298265de806a01286b257694860c2878e3508a4d02ac0aa36440b31828a5902ac17235e407301c80b226a89b660940736108bbe270981500fc04e84940377a79b49006c0f249b80aa01c80261f6801e0138c16303803e00680362fd849247f86ae18291c902ac072009876e10e844601680aa47d917201291aa00a921e1e581c102ac07200987da1db92421ab802a02a879218291d502ac02610e8446070407301c844211187324904073008844210e84461d580aa0359b7678385621bea6fe002801a00d8071035c0aa008875611084461cc843a1c2954502ac0221d5844210e84465aa9ead01fc01e3a683562e08af23234043008817a53482f60e0804e55580aa06aa3623de8f3a035a43253c402f00b956e007919e542402f2ec8e0a03f401f01092b601f811a0078ade2de80e62e989ca866802e395a50621b402f00b9271046c926007407f0108a7243892a901cc89e063403b2e0a77900bc0421d3401f00b9286007803a46880da49c806a4aa9122063823900bc8f201c80e61fa801e00e802e4aa929a2e0a77a49d87fa46880da49c802210c936a065817e44a811a45b915101cc0422ec8a7201a91a1010c22a075804203989e29a3404308a801e00e818e1fc8c0a28680422fc802e01f807298482569a1876e355824501cc01e2fca09a3028bf201c807e079a91e0078d5607a802600280421faa39a0b68a1a1fca686304863e08041eb01f8c0a2fc81e600780e635596c607a803a0638c020f98a862aa823618287a5079c01e00e818e0088bf2079407f007803a06380222fc807e09481e7079860a092425301f801e00e818e00880721fa8c0a0108bf2355a39a08e8b8e02f82da1068236182845e23b80e62e987ea1fc8a1a010803a0e6886e8b88e7a1628ce108dc0220078bf2826883101fc01e00e818e00880720398ba61fc8c0a28680422fc802e98482360958252355876e3988b8e1f5823a01f42570078bf28264253007803a0638246013841a06f424b117824608cc7c64a341e7008801e2fca09a01d407301ca0ca08a81d71faa39a07991a101cc0724b383f60fc81d60128f1901cc23210380e62e9a6420078c120108bf2009863a8268072080800908cc2321084247008918e08d91f908cc23208e80e69a389da1faa39a46880da091837246c4247036911a497926606e925508ec0e61fa87f25634233007803a063422b46880da49c41e31fa9e721ce41df2e28dc6314882e31c41af49b80f3036919d034ce020c68ced029c9f610289fd016cbb2008a1a607780f21db802606ba5d20d0806a0cb8aea8fc823201680a61f684faa3485a2184844e0dd9acd029e3f20c6819a2aca8d20958e3e034405b0098aea8fc80a686d82ce2e2831a08a832e1db823a3a2a072290805a0ed80020789d8a1c29d6d016c05a256423b2baa3f286d9d4a1f684fa184a97508cc0261db822103cc1de0c6a1a62ec800a08c806a02fa5d237b81ae84c88a210191a236992fe03c86a62e38dba2c0843e34a81caa45a02d08ce1a62eca86208ca5d1077cbb2077800a009a1a608e80ee1b6a5622fe423b2ec81de0028026a18a56201a8245077c23a86980222ec81dea18806a090423b08e8bb2869a5d2398876e877823a2ec88ee59f841a185824744b93e9090c75654b423f1f684fa088422b2ba822908dc5aa169853108ac2d29df422743183c1088c31a0a88695087c6c61b79521085c6da598420f93da4fa0c8869d03ec0fa549878e536420308386621919c31079c06a))))) (q (q (ReplayFast.packedGroup 6 0x21290164b78ad60ae8022013876a0098ea60ea80be2c1a86214a80c1009d2de0bd93962b58f5e85787ce0cf860a1b6951d005cb7e8ba899e8db840251090160038022013801645394b6504949204f8f5602d822a02f4017013800e27994428db84022dfa2ea267802205c82ba00580ca1da904235a4017008980e57497f604f8f5608b400f051957200392fe4da8b82a47a68e4fa94d22678016552802600e9556010813e54b9046855a86e3698d5e02f4027066802202a954a4fa953e01880f602f82de04b40179a3899ea4794d24da93ea0139442279955654f9042047401310087d1003d36a04540073ca8022559876a0028002048860a3ca4003048801a009800200380120018696168848e03592923a08e8a9d081e9001c0120038612000802a00180261db802201381c21a6801600c844e737867e1949cfe36f806a03e951500cc04e1db802600a8002184800e004801600181c21a6803201a94f1005c1c20088bfa1139cde6b3867e1b78abe087401300380261db801236580166a580a1005c0123658bfe0038612000802a0018026008876e013805a00582220f185a24a4960e2b197a255a95fa4ed986a05c8099005c0123668d96003802a009804e028817e06540130038002009876e008863e9c086360a980a23a28e7e3a3928e056915a2a69f2d003c00200a876e11684569f98035000c61211d80261db948e000807a0288d4a0244003001876e027800e52380d62e384760068026008804e0ed8046052801618c804a00080320b980f2043801100cc03201840030088bfa113800273d404b3a08e8a25191ce093a02294c4017006948e003804605280061db809e0358b8e11d80260058e823a28946473a0220b980a1005c01a523800e011876e0ed80d62e38476009802200591f2000897e73d401711d801a01c822294c848e16c8aea07782023a5a86a36d8191004c24e03f8e7e2d7400700180261db8122006806601e84760728091001c0261db8016001802a00580261db81ca00d80b23a2801203b9dce1949de5004c016009876e072802200a803602c8e8a01d804a03a811a18481ca006806616b806e0049db612e9a25046c55e06340eb00580261db81ca00a803602c8e8a192865273f40b300580261db81ca008802a00d928d01dc24e3a29e7603c864e046403700980221db804e81e8fb202ca536822a7d22bb815e38d838a01d80be15b894e0b282c215093e5005c76e00880ea81ea53611684569f48fb2296815e2fb801602f863e00d81b2055814e238865a15483d903ac76e00980ea008815206f40eb0098435012c026006831e0f882160f98b362d5808a2a183120688e8a25680d5004c142013a7d2008801253894ee53e805a6a594de188879201285a67849b7a1579eb1012c0ea00840130058012050804e9f4802201296664c98172074804e58881ca075879216b86be5854143523807a8cba3f60b58142a5c41cb0c7863207386bd007c01e0724067007806508ac01e28c42270078315085c01e2324203007a24907dc01e80b41eb0079fdd064c01e30740470078045051c612104814500cc32e36fa86e6a0819238d803237a8225079c61242141a30b582de022a021028c0a219a868d024c1a219a8091068dc121929c01028c0a2709418f192866e6e1417f6a0a2220b7417b29e917503bc66e1929ec100dc0ee0f6803628a842d03bc55615b8b09035c0261f68032035876e02c40d70098022000802600c80d69588fb1035c02600c80d605e876e01387da01d9f52a4fa06a0d6a6e638da1a603b417b00987da00c860a9f4407701d86721939f5d055defa6e085527af414f0c99c6501ddcca1949c9500cc76e00c40730d6822212381f500cc07601c80e6035819a00c863e3528d9e3a58b8a15f8612008830219c9e5501dc07203984623018032a4b407303980765b2807201681220138022182914501cc076056804e008812216985aa01c40770358076008411b70a9c4615b9aa5039c0d600880e6046807708c8075046c0e603580228e59c9219286521939e560c0857e5a881420528e7e11f98f6649855663f40f319aa6e2158864a71640e700880d604680f216a80e5046c15a013802204885a616aa39601cc61201c410fa2d98c2193990101ce6b618b807202a9b1903fd90619398c903cc0f24f380fe04385922b8410f1929ef903fc5760fa40f30a794bd039c026056804e16986129ad862e01c9591035c76e3a08e923a280d6348872e9ef815a2458d564739502817814d035c0f203580260088e8a1db8d3e013874a039802a03f88a20468122178810e093a5d25e782b205f837e182a80a2fe8f62113859d043c02603980fe0468e8a00888a2921876e00a80d6013863e9c08032293835a02fa5d208f82ca05f8bfa1139aa503fc76e9218636039802a03c80d600980223a28e923a0804e046824e043818e05e80fe013869a05581d687a817e974417b0078e823a48e8a039876e9218636009811a) (ReplayFast.packedGroup 6 0x398801e00986ae53c40270448ce6a4e81ee38d89ce384401f4bfa5825558b622ad8a0e2ec8b9254f9072271907e0baa06243b905a0db8b220f28ec621181a6356899617c8a09006c006003805a03080164f54013001800e01680164678bb2974820a2b999de8e6a86e0239fb207880120394017008876a001800e2ec800a001800e00680d6017806a01680c22ec876e00480ba04a891e1ad8e4e61b40132858dbe2b990c605ea1ea08281fe089400707e800654e80125d78e4e1d6837e0078bb22da805e572891e34da8de03094722288766369a9a25f64013001953a07e8e6200480c200c805e57283720c29fc61e68eda3dc97e63d680165f68ab6833866688440172e299de36f82b23a7874a32d401300181fa004803237b800654e80162ec805e10795ca0098b8a36f8ae6083402751c953a2da8bb237b82ba5f682de008876a0868c6e01586da36981a638da1ea1c7962e028a93e9b54017001953a0098da60058dbe5f680320b2a2ba01790565728f6a0dc897a884402700c88a20214017a378bb200540135f98eda00c400707e80063b88025001c1fa3b880120014033003801f0018017009801300481fa007953a0ee81f2013818626780365f289d25f4813e3d5904600c803e3a68e6224b975e008a67233e8b72005403307c83ba06189d25f481aa27997c22678b8206b804e00e80168b48dbe16580321058206011819e3a880c203481e900ecda654e8b722ae942900dc1f200483ba061899e2e081fa007953a0dc804e05d8b7600d8da600e8016283804234f8ea23928c9e5f489da90497c1010c176267810a28ba7865f4403b0ee953a0dc8da600e81f20618b8206b804e36f80320118ea234f8042042a75d011c2020348161010c3ba54e8372369803a2e088f286b81f206180a636f82062bd804e2e88e7a0ca8dbe285897a05d818238980c26e5831a18a9fe100ec1f204e841605b803900dc1f20ee818654e804e00f8e9a3988d3e5d7810a5f489da5f0803604e84163ac803b8b4801500dd53a05d8036081803e398975e0138e9a3968b4a2e88af6058927a1d6831a9398c629cca51900dc1ae013807d007c3ba06b81f20368ede1e282068328042105801600d801e55240379a3899e2bc8b82036804e27989d254f955606aa83a3cba45a53c816a01f81f6397a915007e68e2678af22e080da013803654f87fa1aa80c20c6a1322288c4e369801e17a8ea24148d3e40a8e5224340379a3899e1e280da27695560418021004c03603680121b4813900dd53a572803600e8c42013953a2e0a1fe04e804a0af8b720e980463d7404b289836e0df975e3988e9e3a88c5a9b081d9011d53a081904e87d403b00ea1fe51c403b2bc953a00d8b7228381fa2e68ac20af80465f089e65f2803a5f489aa234804a33983ce0308dda0bf8052857904e3d080de8d28135014c1760138f5e409a1be244837e34f975e2e0a369012c9aa54e82be2dc81f23d280c60128f3641d91dd012cac241386c22d08a35011c2be2bc8b7221980465f4952a5f28a6605d8c5626f88962c79026242404703282be2b08a0e26c884a01180c237b8e3a36983364149012847a225011cb9a37682fe854902100dc01600d80438a88b7a01399de36fa39a00f8e9a0228e5e24b882690540372dea19a02540330139e72371a671009c00e001802638a81fa00c8036572829a00540372838b9a00c953a57283fe2f2a2b292297d25f08a662129106081a1fe04e81361ff90461c480c100cc0da3b794d24418205009c1fa38a80322bc8702009801628383ba8c08b829a3813a06289e203880da44f97c25f297d23ad805100cc2062e08edea3a81b5009c102008401755780da5f6401387f94d1003c0060518022013800e00480aa066936a00580326b8840200982ba6ad82de8a886da5608452010402700c800e05180124da8016009819a013802202a9ae2100936a0ae86e208b9ab63d582de818a2e6018804600ea05500cc97a003402705180221da939e449804e2e080324b680362b7802631782023a7403700880aa013819a4da80be0af82de6ad40332e080220138e9a19d8da64dc837e00980be0af80820cd402736f8025005c146004819a00880aa003804e4b7948600c80be2e080165048402059a352517947a9c6875e1cd401752180220dc8016524803a06e947900cd4864b780220138b7a8b484025048016524a77a51ea432508812608480ce11399c1005c7ca042813206a8f2e160a1f1004c1460139016279801600c94b64b7947a52c80122b7a2a254a8e762679492504813e401a43287b9421004c00e4058032005856a52c81460138036004941100dd2de00881720dc81c500cc016279800e008803200d80470bd82ba08b86e23d787be6024037008800e00c801640582ba08b8f5e41380362b78e76010c6e25804037008876a013856a0b7a1f6705840258040330058146009c6e24ef4017003814600593c28db84024c58372279939651093aa)) (q (ReplayFast.packedGroup 1 0x681e600b92fe534830a1e6a5d29609556007800a1db800254b80260e08f31007c1e64bf802e534805a030879a96095560c28dda0088242) (ReplayFast.packedGroup 0 0x802a84480ad000c0060038bb201680c2005957200480be))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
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
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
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
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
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
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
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
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3127:=zl 60 0 [61,62,56,52,28] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3222:=zu 62 0 [60,58,54] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  intro h16 h26 h28 h56 h64 h78 h86 h87 h90 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s32692 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z813,(zp true [11,14,28] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1748,(zp true [35,41,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z183,(zb 63 0 (by decide)),Z183,Z183⟩,⟨Z1025,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1025,Z1025⟩,⟨Z1959,(zp false [17,24] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z359,(zp true [26,47] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z2099 u120 120),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1471,(zp true [26,31,37] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.2.1.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3322,(zp false [23,24,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 39 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1782,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1084 87),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1987,(zp false [20,24] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z384,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨Z1306,(zp true [19,37,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2201,(zp false [3,18,29] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z592,(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),Z592,Z592⟩,⟨Z1517,(zp true [26,47,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.2.1.1.1.2,(zp false [5,20,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3405,(zp false [24,29,57] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z969 87),(zp true [11,37,41] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(zp false [3,39] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z272,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z272,Z272⟩,⟨Z1110,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1110,Z1110⟩,⟨Z2029,(zp false [23,57] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u87 Z2832 87),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z402,(zp true [37,47] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R u28 Z1362 28),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3193 126),(zp false [18,29,39] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,31,37] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1578,(zp true [28,38,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [5,24,53] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3467,(zp false [29,33,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,(zb 54 2 (by decide)),Z152,Z152⟩,⟨Z999,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1887,(zp false [9,17] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2651 u56 56),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,(zp true [14,62] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u87 Z1190 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2064,(zp false [3,5,17] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2986,(zp false [17,18,51] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1421 28),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk43.2.1.2.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3222,(zp false [20,24,57] [] 0 0 (by decide)),Z3222,Z3222⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨Z2479,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z823,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z823,Z823⟩,⟨Z1755,(zp true [35,59,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z187,(zp true [7,28] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1034,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1034,Z1034⟩,⟨Z1967,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),Z1967,Z1967⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z366,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z366,Z366⟩,⟨(R u87 Z1235 87),(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 (R u28 Z3059 28) 64),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),(R u64 (R u28 Z3059 28) 64),(R u64 (R u28 Z3059 28) 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1489,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1489,Z1489⟩,⟨bk45.1.2.2.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3351,(zp false [23,29,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z906,(zp true [11,28,37] [] 0 0 (by decide)),Z906,Z906⟩,⟨bk107.1.1.2.2.1.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1098,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1991,(zp false [20,33] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u126 Z2777 126),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z390,(zp true [28,62] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2205,(zp false [3,20,29] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3127 u62 62),(zp false [17,53,54] [] 0 0 (by decide)),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨Z606,(zp true [7,26,37] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1522,(zp true [28,31,35] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3439,(zp false [24,51,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,(m.conC 10 (by decide)),Z87,Z87⟩,⟨Z982,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z982,Z982⟩,⟨Z1869,(zp false [5,17] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,24,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1114,Z1114⟩,⟨Z2046,(zp false [24,53] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1401,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1401,Z1401⟩,⟨bk107.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u126 Z3204 126),(zp false [20,23,24] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,31,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1585,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3495,(zp false [29,39,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,(zb 58 1 (by decide)),Z161,Z161⟩,⟨(R u28 Z1003 28),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨bk45.1.1.2.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2662,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z335,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨(R u87 Z1197 87),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,(zp false [3,5,53] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(zp true [7,11,26] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3261 u95 95) u128 128),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z752,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z752,Z752⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2485 u128 128),(zp false [6,17,23] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1770,(zp true [37,41,62] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2522,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z191,(zp true [7,47] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R Z1040 u92 92),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1975,(zp false [17,53] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z375 u16 16),(zp true [26,62] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1255 26),(zp true [19,28,47] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u28 Z3067 28),(zp false [17,24,54] [] 0 0 (by decide)),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1498,(zp true [26,37,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3372,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R (R Z934 u86 86) u90 90),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1833,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,20,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z247,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1102,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1996,(zp false [20,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z394,(zp true [31,38] [16] 1 0 (by decide)),Z394,Z394⟩,⟨(R u28 (R u26 Z1319 26) 28),(zp true [19,47,59] [] 0 0 (by decide)),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,24,30] [] 0 0 (by decide)) u95 95),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [18,20,29] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,26,62] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1531 26),(zp true [28,31,59] [] 0 0 (by decide)),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3455,(zp false [24,54,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z991 28),(zp true [11,41,62] [] 0 0 (by decide)),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1876,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1175 87),(zp true [14,26,41] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2050,(zp false [29,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2942,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1410 u92 92),(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R u126 Z3208 126) u128 128),(zp false [20,23,39] [] 0 0 (by decide)),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,37,59] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1625,(zp true [28,47,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3503,(zp false [29,53,54] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z165,(zb 60 1 (by decide)),Z165,Z165⟩,⟨(R u28 Z1007 28),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2670,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1201,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1201,Z1201⟩,⟨Z2084,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,11,59] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3274 64),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z774 u95 95),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(zp false [6,23,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1778,(zp true [37,59,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1064 u23 23),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1982,(zp false [17,57] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z380,(zp true [28,37] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R Z1301 u90 90),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,(zp false [3,17,39] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3099 u128 128),(zp false [17,29,39] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z565,(zp true [7,19,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1513 u95 95),(zp true [26,41,59] [] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk109.2.1.1.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3393,(zp false [23,53,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 44 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z960,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z960,Z960⟩,⟨Z1850,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨Z2574,(zp false [9,23,29] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z261,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1106,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1106,Z1106⟩,⟨Z2017,(zp false [23,29] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u87 Z2828 87),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z398,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨(R u28 (R u26 Z1323 26) 28),(zp true [19,59,62] [] 0 0 (by decide)),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2225 43),(zp false [3,29,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,24,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3462,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z995,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨Z1882,(zp false [6,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2628,(zp false [9,29,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u23 23),(zp true [14,31] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1181 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),Z2056,Z2056⟩,⟨Z2975,(zp false [17,18,23] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z459,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2242,(zp false [5,9,24] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3213 64),(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z696,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z696,Z696⟩,⟨(R u64 Z1634 64),(zp true [28,59,62] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2435,(zp false [5,53,57] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 6 (by decide)),Z174,Z174⟩,⟨Z1018,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1018,Z1018⟩,⟨Z1943,(zp false [17,20] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z353,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z353,Z353⟩,⟨Z1218,(zp true [14,41,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2093,(zp false [3,9,39] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u28 Z1438 28),(zp true [26,28,47] [] 0 0 (by decide)),(R u28 Z1438 28),(R u28 Z1438 28)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3318,(zp false [20,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z809,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [35,37,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z820,(zp true [11,14,31] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1749,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1749,Z1749⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z184,(zp true [7,11] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1027,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1027,Z1027⟩,⟨Z1962,(zp false [17,24] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z360,Z360⟩,⟨(R Z1227 u56 56),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2100 u120 120),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3047,(zp false [17,23,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [7,14,19] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1473,(zp true [26,31,47] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3325,(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,26,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1784,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1784,Z1784⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1093 u86 86),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1988,(zp false [20,24] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z385,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2202,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),Z2202,Z2202⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z596,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z596,Z596⟩,⟨(R Z1518 u95 95),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3432,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z970,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨Z1862,(zp false [3,39] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z277,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z277,Z277⟩,⟨Z1111,(zp true [14,19,59] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2032,(zp false [23,57] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u87 Z2833 87),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z403,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z403,Z403⟩,⟨(R u28 Z1365 28),(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3201 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,31,38] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1579,(zp true [28,38,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.2.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3488,(zp false [29,33,54] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,(m.conC 3 (by decide)),Z158,Z158⟩,⟨(R u28 Z1000 28),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1888,(zp false [9,17] [46] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2652,(zp false [9,51,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z332 87),(zp true [19,26] [16] 1 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,(zp false [3,5,29] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u126 Z2989 126),(zp false [17,18,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u26 Z476 26),(zp true [7,11,14] [] 0 0 (by decide)),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u28 Z1422 28),(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3237,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,59,62] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1665,(zp true [31,35,59] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨(R Z2482 u128 128),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z824 u78 78),(zp true [11,14,59] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1756,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z188,(zp true [7,31] [16] 1 0 (by decide)),Z188,Z188⟩,⟨(R Z1036 u92 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z1969,Z1969⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z369,(zp true [26,59] [16] 1 0 (by decide)),Z369,Z369⟩,⟨Z1244,(zp true [19,26,47] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u28 Z3061 28),(zp false [17,24,39] [] 0 0 (by decide)),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1490,(zp true [26,35,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3353,(zp false [23,29,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z930 u86 86) u90 90),(zp true [11,28,41] [] 0 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1099,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1099,Z1099⟩,⟨Z1993,(zp false [20,51] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2783 u86 86) u120 120),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z391,(zp true [31,35] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R u26 Z1316 26),(zp true [19,41,59] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,(zp false [3,20,39] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [17,53,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z609,(zp true [7,26,47] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u26 Z1524 26),(zp true [28,31,41] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.1.2.1.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3451,(zp false [24,51,57] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z986,(zp true [11,41,47] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1870,(zp false [5,20] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z296 u86 86),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1115,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1115,Z1115⟩,⟨Z2047,(zp false [29,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z429,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z429,Z429⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [20,23,29] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1588,(zp true [28,41,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3498,(zp false [29,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,(m.conC 2 (by decide)),Z162,Z162⟩,⟨(R u28 Z1004 28),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨bk45.1.2.1.1.1,(zp false [9,23] [46] 0 1 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2663,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u87 Z336 87),(zp true [19,62] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1198 87) u95 95),(zp true [14,37,41] [] 0 0 (by decide)),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2079,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [7,11,28] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R Z3262 u95 95) u128 128),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z755,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨(R (R Z1675 u95 95) u128 128),(zp true [31,38,59] [] 0 0 (by decide)),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R Z2486 u128 128),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z829 u78 78),(zp true [11,19,62] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1771,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z192,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z192,Z192⟩,⟨(R Z1041 u92 92),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1976,(zp false [17,53] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [28,31] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1292,Z1292⟩,⟨Z2155,(zp false [3,17,24] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 (R u28 Z3070 28) 64),(zp false [17,24,57] [] 0 0 (by decide)),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,19,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1499,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2312 45),(zp false [5,17,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z957 u23 23),(zp true [11,28,62] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨bk113.2.1.1.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z249,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z249,Z249⟩,⟨Z1103,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1103,Z1103⟩,⟨Z1999,(zp false [20,57] [46] 0 1 (by decide)),Z1999,Z1999⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z395,(zp true [31,41] [32] 0 1 (by decide)),Z395,Z395⟩,⟨(R u28 (R u26 Z1320 26) 28),(zp true [19,47,62] [] 0 0 (by decide)),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨bk43.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,23,24] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,28,31] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1533,(zp true [28,31,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk45.2.2.1.1.1,(zp false [5,23,33] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3456,(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1877,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),Z1877,Z1877⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z300,Z300⟩,⟨(R u87 Z1177 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2051,(zp false [29,53] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2946,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 Z3209 126),(zp false [20,23,53] [] 0 0 (by decide)),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,37,62] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1626 28),(zp true [28,47,62] [] 0 0 (by decide)),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,30,39] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3505,(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z166,(m.conC 1 (by decide)),Z166,Z166⟩,⟨Z1008,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2674,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),Z2674,Z2674⟩⟩,⟨⟨Z344,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),Z344,Z344⟩,⟨Z1212,(zp true [14,41,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2086,(zp false [3,9,17] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u28 Z1430 28),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z775 u95 95),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1779,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨bk49.1.2.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨(R Z1065 u23 23),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,(zp false [17,57] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z381,(zp true [28,41] [32] 0 1 (by decide)),Z381,Z381⟩,⟨(R Z1302 u90 90),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,(zp false [3,17,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [17,29,51] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u28 Z573 28),(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1514 u95 95),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,18,30] [] 0 0 (by decide)) u95 95),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3394,(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 44 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z962 u23 23),(zp true [11,31,59] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1853,(zp false [3,17] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2575,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),Z2575,Z2575⟩⟩,⟨⟨Z262,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨Z1107,(zp true [14,19,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2018,(zp false [23,29] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u87 Z2829 87),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z399,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨(R u26 Z1332 26),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,28,59] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1573,(zp true [28,35,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.2.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3463,(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 53 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z996,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1884,(zp false [6,29] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2648,(zp false [9,29,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z328,(zp true [14,37] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u87 Z1184 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2058,(zp false [54,57] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R u126 Z2978 126),(zp false [17,18,24] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3215 64),(zp false [20,24,33] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,47,59] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1636 28),(zp true [31,35,37] [] 0 0 (by decide)),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u64 Z2449 64),(zp false [6,9,17] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 62 1 (by decide)),Z176,Z176⟩,⟨Z1019,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1944,(zp false [17,20] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨(R Z2679 u120 120),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z354,(zp true [26,28] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R Z1222 u23 23),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2096 u120 120),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1466,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3319,(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),Z3319,Z3319⟩⟩,⟨⟨Z810,(zp true [11,14,19] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1731,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z821,(zp true [11,14,41] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1752,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1752,Z1752⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z185,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1028,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),Z1028,Z1028⟩,⟨Z1965,(zp false [17,29] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk49.2.2.1.2.2.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z363,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨(R u87 Z1232 87),(zp true [14,59,62] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2101 u120 120),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3052,(zp false [17,23,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,14,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1477,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk45.1.2.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3327,(zp false [23,29,33] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,(zb 41 1 (by decide)),Z35,Z35⟩,⟨Z883,(zp true [11,26,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1096,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1096,Z1096⟩,⟨Z1989,(zp false [20,29] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2759 u62 62),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z387,(zp true [28,59] [16] 1 0 (by decide)),Z387,Z387⟩,⟨(R u28 (R u26 Z1309 26) 28),(zp true [19,38,62] [] 0 0 (by decide)),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2203,(zp false [3,18,39] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3105,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z602,(zp true [7,26,28] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1519,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1519,Z1519⟩,⟨bk109.1.2.2.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3433,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z971,(zp true [11,37,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1863,(zp false [5,9] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z286,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z286,Z286⟩,⟨Z1112,(zp true [14,19,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2043,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z405,(zp true [37,62] [32] 0 1 (by decide)),Z405,Z405⟩,⟨Z1371,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u126 Z3202 126),(zp false [18,29,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1582,(zp true [28,38,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,29,30] [] 0 0 (by decide)) u95 95),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3489,(zp false [29,39,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,(zb 54 5 (by decide)),Z159,Z159⟩,⟨Z1001,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1889,(zp false [9,17] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R Z2653 u56 56),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z333,(zp true [19,47] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R Z2072 u56 56),(zp false [3,5,33] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2996 u90 90),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [7,11,19] [] 0 0 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u28 Z1423 28),(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3258 u128 128),(zp false [20,29,33] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨Z2483,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 36 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z825 u78 78),(zp true [11,19,41] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1768,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z189,(zp true [7,31] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R Z1037 u92 92),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1972,(zp false [17,33] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z372,(zp true [26,59] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z3063 64),(zp false [17,24,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1491,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1491,Z1491⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3357,(zp false [23,29,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z931 u86 86) u90 90),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1100,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1994,(zp false [20,53] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨Z2787,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨Z392,(zp true [31,37] [16] 1 0 (by decide)),Z392,Z392⟩,⟨(R u26 Z1317 26),(zp true [19,41,62] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,23,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,54,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1525 26),(zp true [28,31,47] [] 0 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk109.2.1.2.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3452,(zp false [24,53,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z989,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1873,(zp false [5,29] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,24,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1120,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1120,Z1120⟩,⟨Z2048,(zp false [29,39] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1408 u92 92) u95 95),(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,35,59] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1591,(zp true [28,41,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3500,(zp false [29,51,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,(m.conC 8 (by decide)),Z163,Z163⟩,⟨Z1005,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1913,(R (zp false [9,30] [40] 1 0 (by decide)) u95 95),Z1913,Z1913⟩,⟨Z2664,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2080,(zp false [3,6,29] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,11,37] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3270 64),(zp false [20,29,54] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z772,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 37 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1772,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨bk49.1.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z193,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z193,Z193⟩,⟨Z1042,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1979,(zp false [17,54] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [28,31] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(zp true [19,28,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2175,(zp false [3,17,29] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3080,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1500,(zp true [26,41,47] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3388,(zp false [23,33,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 44 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z958 u23 23),(zp true [11,31,35] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1844,(zp true [47,59,62] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z255,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),Z255,Z255⟩,⟨Z1104,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z2006,(zp false [23,24] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z396,(zp true [31,47] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,28,37] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1536 26),(zp true [28,35,41] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3458,(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(zp true [11,47,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1879,(zp false [5,53] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z309,(zp true [14,26] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1178 87),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,(zp false [29,54] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u26 Z2962 26),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R u126 Z3210 126) u128 128),(zp false [20,23,57] [] 0 0 (by decide)),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 Z1630 28),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3506,(zp false [51,53,57] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z167,(m.conC 7 (by decide)),Z167,Z167⟩,⟨(R u28 Z1009 28),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2675 u120 120),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1213,Z1213⟩,⟨Z2088,(zp false [3,9,29] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u28 Z1432 28),(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [20,33,53] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z776 u95 95),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1780,(zp true [38,41,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1068 u23 23),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,(zp false [18,20] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2731,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨Z382,(zp true [28,47] [16] 1 0 (by decide)),Z382,Z382⟩,⟨(R Z1304 u90 90),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,(zp false [3,17,57] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [17,29,53] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u28 Z579 28),(R (zp true [7,21,28] [] 0 0 (by decide)) u86 86),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1515 u95 95),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk109.2.1.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3395,(zp false [24,29,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z967 87),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1856,(zp false [3,20] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z263,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z263,Z263⟩,⟨Z1108,(zp true [14,19,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2020,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),Z2020,Z2020⟩,⟨Z2830,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z400,(zp true [37,41] [16] 1 0 (by decide)),Z400,Z400⟩,⟨Z1360,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 Z3189 126),(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,28,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1575,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1575,Z1575⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,24,30] [] 0 0 (by decide)) u95 95),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3464,(zp false [29,33,39] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,(zb 53 2 (by decide)),Z141,Z141⟩,⟨(R u28 Z997 28),(zp true [11,59,62] [] 0 0 (by decide)),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1885,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨(R Z2649 u56 56),(R (zp false [9,30,33] [] 0 0 (by decide)) u95 95),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [14,41] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(zp false [3,5,9] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z2983 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u28 Z1419 28),(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u95 95),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3218 64),(zp false [20,24,51] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z724,(zp true [7,47,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u64 (R u28 Z1638 28) 64),(zp true [31,35,38] [] 0 0 (by decide)),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 62 4 (by decide)),Z178,Z178⟩,⟨Z1021,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1955,(zp false [17,23] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2680 u120 120),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z356,(zp true [26,28] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2097,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2097,Z2097⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1467,(zp true [26,28,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3320,(zp false [23,24,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z811,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z811,Z811⟩,⟨Z1742,(zp true [35,38,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z822,(zp true [11,14,47] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1754,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z186,(zp true [7,14] [32] 0 1 (by decide)),Z186,Z186⟩,⟨Z1031,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1031,Z1031⟩,⟨Z1966,(zp false [17,29] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z365,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨(R u87 Z1233 87),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u28 Z3056 28),(zp false [17,24,29] [] 0 0 (by decide)),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,28] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1481,(zp true [26,31,59] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3339,(zp false [23,29,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u26 Z894 26),(zp true [11,28,35] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1097,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1990,(zp false [20,29] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R u126 Z2768 126),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z388,(zp true [28,59] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R u28 (R u26 Z1310 26) 28),(zp true [19,41,47] [] 0 0 (by decide)),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2204,(zp false [3,20,24] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,51,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z604,(zp true [7,26,31] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R u26 Z1520 26),(zp true [26,59,62] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3434,(zp false [24,39,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z980 87),(zp true [11,37,62] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1866,(zp false [5,17] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1113,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1113,Z1113⟩,⟨Z2044,(zp false [24,53] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk49.2.2.2.1.2.2,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z406,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z406,Z406⟩,⟨Z1400,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1400,Z1400⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u126 Z3203 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,31,59] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1584,(zp true [28,41,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [5,29,33] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,⟨Z3491,(zp false [29,39,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,(m.conC 9 (by decide)),Z160,Z160⟩,⟨Z1002,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1890,(zp false [9,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2654 u56 56),(zp false [9,54,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u87 Z334 87),(zp true [19,47] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1196 87) u95 95),(zp true [14,31,59] [] 0 0 (by decide)),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2076,(zp false [3,5,39] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2999,(zp false [17,20,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z489,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z489,Z489⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R Z3260 u95 95) u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z750,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(zp true [31,38,41] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2484 u128 128),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z826 u78 78),(zp true [11,19,47] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1769,(zp true [37,41,59] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,(zp true [7,37] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R Z1039 u92 92),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,(zp false [17,51] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zp true [26,62] [16] 1 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,(zp true [19,26,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 (R u28 Z3065 28) 64),(zp false [17,24,53] [] 0 0 (by decide)),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1497,(zp true [26,37,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3359,(zp false [23,29,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 42 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z932 u86 86),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨bk107.1.1.2.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z244,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1101,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1101,Z1101⟩,⟨Z1995,(zp false [20,53] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z393,(zp true [31,37] [32] 0 1 (by decide)),Z393,Z393⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [18,20,24] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,26,59] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1527,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1527,Z1527⟩,⟨(R u109 Z2328 109),(zp false [5,23,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(zp false [24,53,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z990,(zp true [11,41,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1875,(zp false [5,29] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1121,(zp true [14,26,35] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z2049,(zp false [29,51] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [41,62] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u126 Z3207 126) u128 128),(zp false [20,23,33] [] 0 0 (by decide)),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z688,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z688,Z688⟩,⟨(R Z1597 u23 23),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3501,(zp false [29,51,57] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,(m.conC 0 (by decide)),Z164,Z164⟩,⟨(R u28 Z1006 28),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2669,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z341,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),Z341,Z341⟩,⟨(R (R u87 Z1200 87) u95 95),(zp true [14,37,59] [] 0 0 (by decide)),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2082,(zp false [3,6,39] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3021,(zp false [17,20,53] [] 0 0 (by decide)),Z3021,Z3021⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3271 64),(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z773 u95 95),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [31,41,62] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1774,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,62] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1063 u23 23),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1981,(zp false [17,54] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zp true [28,35] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1296,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1296,Z1296⟩,⟨Z2176,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),Z2176,Z2176⟩,⟨Z3092,(zp false [17,29,33] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1509,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(zp false [5,18,24] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3392,(zp false [23,51,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 44 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z959 u23 23),(zp true [11,31,41] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk113.1.2.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z258,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),Z258,Z258⟩,⟨Z1105,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z2008,(zp false [23,24] [46] 0 1 (by decide)),Z2008,Z2008⟩,⟨Z2827,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨Z397,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z618,(zp true [7,28,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u126 Z1549 126),(zp true [28,35,47] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.2.1.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3460,(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 51 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u28 Z994 28),(zp true [11,47,62] [] 0 0 (by decide)),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1880,(zp false [5,57] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2626,(zp false [9,29,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z321 u23 23),(zp true [14,31] [16] 1 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1180 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),Z2054,Z2054⟩,⟨(R u126 Z2973 126),(zp false [17,18,20] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z455,(zp true [47,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2241 107),(zp false [5,9,23] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(zp false [20,24,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u64 (R u28 Z1632 28) 64),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,30,57] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 62 0 (by decide)),Z172,Z172⟩,⟨Z1016,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2676 u120 120),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z348,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z348,Z348⟩,⟨Z1215,(zp true [14,41,59] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2090,(R (zp false [3,9,30] [] 0 0 (by decide)) u95 95),Z2090,Z2090⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z512,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u28 Z1433 28),(zp true [26,28,41] [] 0 0 (by decide)),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3317,(zp false [20,51,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z808,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1781,(zp true [38,41,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1083 87),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1986,(zp false [20,23] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2734,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨Z383,(zp true [28,47] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R Z1305 u90 90),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2200,(zp false [3,18,24] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R Z3102 u92 92),(zp false [17,29,54] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u95 95),(zp true [26,47,59] [] 0 0 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3399,(zp false [24,29,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z968 87),(zp true [11,35,59] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,(zp false [3,23] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,23,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z267,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z267,Z267⟩,⟨Z1109,(zp true [14,19,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2021,(zp false [23,51] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z401,(zp true [37,41] [32] 0 1 (by decide)),Z401,Z401⟩,⟨(R u28 Z1361 28),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 Z3191 126),(zp false [18,29,33] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,31,35] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1576,(zp true [28,37,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.2.2.2.2,(zp false [5,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3465,(zp false [29,33,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,(zb 54 0 (by decide)),Z146,Z146⟩,⟨(R u28 Z998 28),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1886,(zp false [9,17] [40] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2650 u56 56),(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z330,Z330⟩,⟨(R u87 Z1187 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2062,Z2062⟩,⟨(R u126 Z2984 126),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z472,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z472,Z472⟩,⟨(R u28 Z1420 28),(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,9,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1640 64),(zp true [31,35,41] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 62 5 (by decide)),Z182,Z182⟩,⟨Z1022,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1022,Z1022⟩,⟨Z1956,(zp false [17,23] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2681,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z357,(zp true [26,47] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [14,47,62] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2098 u120 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1468,(zp true [26,28,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3321,(zp false [23,24,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z812,(zp true [11,14,26] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1746,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1746,Z1746⟩,⟨bk113.1.1.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 33 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
