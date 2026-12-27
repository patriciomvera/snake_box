import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s23211 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107462768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 139652204838996) (lf 57728185999397) (lf 57728185999397)) (node (lf 8855446076609906966672) (lf 792708304966385672) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057856721)) (node (node (lf 756688309946753158) (lf 123158389325896) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 62125695639569) (lf 954876382780489806) (lf 62125695639569) (lf 62125695639569)) (node (lf 1007699) (lf 8781695092272004923406) (lf 1007699) (lf 1007699)) (lf 136905708437736)) (node (node (lf 114908697059465) (lf 1135039057157292048) (lf 114908697059465) (lf 114908697059465)) (node (lf 1414197357364789290) (lf 1062972116733624328) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1876069) (lf 8560226089090658467876) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 7969714099905612644488) (lf 1474732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100344237589254090412032012) (lf 1004400585250062384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8560145031993947045938) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481))) (node (node (node (lf 1089541) (lf 1008913530189774888) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 1116991674909655080) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9003002018649834406084) (lf 8781289767206029213708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306045013)) (node (node (lf 1140957189) (lf 1144037463741677664) (lf 1140957189) (lf 1140957189)) (node (lf 1080969475564830864) (lf 16913006664) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9224371956932425629850) (lf 97866467393556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139105000128748)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (node (lf 106115624206496) (lf 1004393985898496014) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 8560090982201348735014) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 303139) (lf 13825900622) (lf 303139) (lf 303139)) (node (lf 61028331806735) (lf 130856849883192) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 129756331606096) (lf 132507057627309) (lf 132507057627309)) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 139651064365182) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 123157383315552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827033) (lf 7010564465713276665868) (lf 1827033) (lf 1827033)) (lf 139104664461493)) (node (node (lf 1140973579) (lf 116557896908816) (lf 1140973579) (lf 1140973579)) (node (lf 134152566751396) (lf 1008922871206674504) (lf 134152566751396) (lf 134152566751396)) (node (lf 1040479) (lf 1071953479075741744) (lf 1040479) (lf 1040479)) (lf 3162371)) (node (node (lf 117110136283269) (lf 918839887301017624) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026932878448541828) (lf 14161182740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 7674647268860702900266) (lf 62129454227529) (lf 62129454227529)) (lf 3473749)) (node (node (lf 125906229502117) (lf 13691781196) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750412365) (lf 15571083368) (lf 53331750412365) (lf 53331750412365)) (lf 132507192090831) (lf 107215269855256))) (node (node (node (lf 40133852274697) (lf 138551552819254) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600049) (lf 918834391621926966) (lf 7449600049) (lf 7449600049)) (node (lf 6510288969) (lf 8781397854696597929998) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 44531361898505) (lf 7527091316375616405520) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 9150666041026793046100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876645) (lf 7674593222366639472676) (lf 876645) (lf 876645)) (lf 3424531)) (node (node (lf 819738705199775878) (lf 1135043455740739608) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99135754527527676485877768) (lf 1004399485067329574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425576) (lf 7010564485504485965872) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3228003)) (node (node (lf 1035927981061849222) (lf 116561923440716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 8781289765007005958152) (lf 53331750363153) (lf 53331750363153)) (lf 62129856913457) (lf 1474627)))) (node (node (node (node (lf 1335429) (lf 16643981379) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 139653010145376) (lf 57727649128457) (lf 57727649128457)) (node (lf 942163) (lf 855758700152291336) (lf 942163) (lf 942163)) (lf 8892402629997261095088)) (node (node (lf 9597722763) (lf 1080976073842098252) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 1080987067951743072) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810643) (lf 6272640663966070390804) (lf 1810643) (lf 1810643)) (lf 136905574121688)) (node (node (lf 97316510998665) (lf 11543969816) (lf 97316510998665) (lf 97316510998665)) (node (lf 1040447) (lf 1004380791624548364) (lf 1040447) (lf 1040447)) (node (lf 7315693637) (lf 7010528451209908797478) (lf 7315693637) (lf 7315693637)) (lf 3227961)) (node (node (lf 972865490711117960) (lf 13691617356) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 130305886871693) (lf 1004417077924724784) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329750604) (lf 114361155321906) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1144021519011135528) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915941000) (lf 8265060171711282511912) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 9003002017000365523092) (lf 7674512144379207122956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320661)) (node (node (lf 112709673787531) (lf 139654889758846) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 138552291098702) (lf 100617462112403) (lf 100617462112403)) (node (lf 794717) (lf 127553281785876) (lf 794717) (lf 794717)) (lf 139104597410012)) (node (node (lf 12013756563) (lf 918828892184739864) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 855762000096509966) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 7674701309857208188966) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 1466531) (lf 16644472952) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1071979319612260414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127393965) (lf 98966986424336))) (node (node (node (lf 10134560903) (lf 112162266964044) (lf 10134560903) (lf 10134560903)) (node (lf 1062946280693907620) (lf 112161729380424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2023635) (lf 104463000387596) (lf 2023635) (lf 2023635)) (lf 9298276040563618513076)) (node (node (lf 113809185431687) (lf 16912613392) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339772796967) (lf 8265069198701746569292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 130852622024760) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 8265060162915189489688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5302198343) (lf 122607358967856) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 855777391849963562) (lf 66527500509225) (lf 66527500509225)) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 16107700336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62127843434569) (lf 15973736558) (lf 62127843434569) (lf 62127843434569)) (lf 140203773485263) (lf 1116999920173121560))) (node (node (node (lf 79791760605864921497911300) (lf 112163273834572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436199) (lf 1116992775226589238) (lf 7449436199) (lf 7449436199)) (node (lf 5973286937) (lf 8781442890692871716878) (lf 5973286937) (lf 5973286937)) (lf 17114783927)) (node (node (lf 44533509398541) (lf 927847086018904080) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772715033) (lf 1144052858045317204) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 93469494558756) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 10330428896601853558792) (lf 12080971816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7181295691) (lf 1071979318001647654) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 11811618864) (lf 7449976939) (lf 7449976939)) (lf 3195245)) (node (node (lf 22542605918217) (lf 16913104972) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595533) (lf 8781316786604770230280) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510992464) (lf 1572899)))) (node (node (node (node (lf 1335431) (lf 2064451) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 16913465464) (lf 128104447402149) (lf 128104447402149)) (node (lf 1990867) (lf 7674728314962298044424) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 10403045515) (lf 1008919579315667022) (lf 10403045515) (lf 10403045515)) (node (lf 106114751733905) (lf 9150539923744552026166) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827019) (lf 8560036929110215540756) (lf 1827019) (lf 1827019)) (lf 16980599027)) (node (node (lf 114910844559501) (lf 10201137176) (lf 114910844559501) (lf 114910844559501)) (node (lf 139650863194294) (lf 950357387305697292) (lf 139650863194294) (lf 139650863194294)) (node (lf 6778560549) (lf 792724797640802342) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 106113677861009) (lf 16107536496) (lf 106113677861009) (lf 106113677861009)) (node (lf 130306960629901) (lf 14161412144) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 15972810808) (lf 132507057873069) (lf 132507057873069)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 107214598930486) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 9371900844932887904296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 680007) (lf 8781397853597086302220) (lf 680007) (lf 680007)) (lf 134706483601589)) (node (node (lf 112711552868493) (lf 1134990678644949008) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 1144030866470584404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101305045) (lf 91270202982438) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102)) (node (node (lf 5704458261) (lf 1080958478770372632) (lf 5704458261) (lf 5704458261)) (node (lf 1663171) (lf 1071979316391034894) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 10773348921001831055364) (lf 112162400469046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 14161576004) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574827) (lf 1080971122617221136))) (node (node (node (lf 11208351879) (lf 131953476264048) (lf 11208351879) (lf 11208351879)) (node (lf 3288686631) (lf 1008918478260535372) (lf 3288686631) (lf 3288686631)) (node (lf 2023623) (lf 127552744914956) (lf 2023623) (lf 2023623)) (lf 8523817079)) (node (node (lf 113259362508938) (lf 98967590404112) (lf 113259362508938) (lf 113259362508938)) (node (lf 93696104730989123407757334) (lf 8265096221399022469198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401457348688) (lf 13154648132) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 1677910023) (lf 9150539907251877609496) (lf 1677910023) (lf 1677910023)) (node (lf 15503777927) (lf 1826976) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 8560145027595900534826) (lf 136904835915945) (lf 136904835915945)) (lf 3375457)) (node (node (lf 100616656707719) (lf 13690830920) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 6493884492663606050824) (lf 62127843434513) (lf 62127843434513)) (lf 1080995317913796814) (lf 11274838056))) (node (node (node (lf 92919001325703) (lf 123158188548192) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228177935) (lf 116561118920788) (lf 4228177935) (lf 4228177935)) (node (lf 14564368537) (lf 9529917454) (lf 14564368537) (lf 14564368537)) (lf 66528440393785)) (node (node (lf 10035389090457605750796) (lf 927820693310603280) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405154423445192728) (lf 1004392885984198664) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1990887) (lf 801730897383931940) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 10330573028832560971784) (lf 112161460944936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15772278987) (lf 1004407181917274154) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 104465416306736) (lf 16846266603) (lf 16846266603)) (lf 3375473)) (node (node (lf 57727649128487) (lf 131955220676686) (lf 57727649128487) (lf 57727649128487)) (node (lf 132505178595473) (lf 90169080578056) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488242360368) (lf 1597512)))) (node (node (node (node (lf 1597579) (lf 819747502097350696) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 98967321378856) (lf 97318121808009) (lf 97318121808009)) (node (lf 102762974726248130400632900) (lf 127552476479496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 13624500363) (lf 1144030866671910996) (lf 13624500363) (lf 13624500363)) (node (lf 864788446778294416) (lf 9372062982216054931510) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2056403) (lf 93468420816916) (lf 2056403) (lf 2056403)) (lf 1144052860663513322)) (node (node (lf 114910844690577) (lf 123155503644696) (lf 114910844690577) (lf 114910844690577)) (node (lf 106115691323553) (lf 14161117196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241445) (lf 96768163708966) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 105563922038928) (lf 12215287862) (lf 105563922038928) (lf 105563922038928)) (node (lf 8707854109071898132620) (lf 116011630624824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 127556100358206) (lf 132507057823949) (lf 132507057823949)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 123158389948512) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 12081004616) (lf 130304007577771) (lf 130304007577771)) (node (lf 581655) (lf 93467883945996) (lf 581655) (lf 581655)) (lf 136905641205973)) (node (node (lf 918828891648401546) (lf 100065222246416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 1080976068271767624) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353237) (lf 936842191719497770) (lf 16980353237) (lf 16980353237)) (lf 1148555360443547838)) (node (node (lf 117110136283283) (lf 954862087250280472) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377247941) (lf 1004399483859370004) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7674638261661448142890) (lf 16040911015) (lf 16040911015)) (lf 3490127)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092566125265038) (lf 13959323728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523751535) (lf 13087473688))) (node (node (node (lf 1122313) (lf 918841538581725238) (lf 1122313) (lf 1122313)) (node (lf 4228259879) (lf 1144030865128407124) (lf 4228259879) (lf 4228259879)) (node (lf 6510288981) (lf 1071944681774759950) (lf 6510288981) (lf 6510288981)) (lf 8523800631)) (node (node (lf 9346855575561) (lf 1008900884195442704) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 8855446074954330406990) (lf 105015642742935) (lf 105015642742935)) (node (lf 1013431976714764496) (lf 15973220462) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375377)) (node (node (lf 10268893319) (lf 1135030261601009688) (lf 10268893319) (lf 10268893319)) (node (lf 57729259970569) (lf 1044957720103157796) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 114360618450986) (lf 136905372803241) (lf 136905372803241)) (lf 3490145)) (node (node (lf 819747502366670982) (lf 16107044936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192781) (lf 6493893499862860808200) (lf 62128917192781) (lf 62128917192781)) (lf 1974385) (lf 1409091))) (node (node (node (lf 92919001391241) (lf 16913006755) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 16913006772) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554264) (lf 8781532962685419290638) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 113643491687329514818043960)) (node (node (lf 88520417992845) (lf 138548129366032) (lf 88520417992845) (lf 88520417992845)) (node (lf 417835) (lf 122604673761288) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 1044925280483213348) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 88520954912905) (lf 131952670539816) (lf 88520954912905) (lf 88520954912905)) (node (lf 42336231399437) (lf 1071979318270083114) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 114361021104176) (lf 16040943819) (lf 16040943819)) (lf 3506545)) (node (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353681) (lf 8560036922513145774088) (lf 132506252353681) (lf 132506252353681)) (lf 132507192107185) (lf 14228414548))))) (node (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 131956428636256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069898670224) (lf 7231916385199915925512) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507057856689)) (node (node (lf 756688309946753156) (lf 16913031240) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1369155862660448272) (lf 1080977172347093070) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1007691) (lf 129751902421006) (lf 1007691) (lf 1007691)) (lf 136905708437720)) (node (node (lf 97317584773263) (lf 1135043455203868688) (lf 97317584773263) (lf 97317584773263)) (node (lf 1564735) (lf 1071979315988381704) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 114360215797796) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 972865490711134356) (lf 12215222326) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100344827939109294114947084) (lf 116010288349232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 8707718984583891894322) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 1080971124227833896) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957412) (lf 918839888374759464) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1675405039932162148)) (node (node (lf 5167521805) (lf 1117024662070427760) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 138552156880972) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 104463537258516) (lf 1810525) (lf 1810525)) (lf 139105000128732)) (node (node (lf 10403094675) (lf 8264898033328603856920) (lf 10403094675) (lf 10403094675)) (node (lf 106115624206496) (lf 1004396184921784334) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547813) (lf 97867675353126) (lf 16443547813) (lf 16443547813)) (lf 3457353)) (node (node (lf 1351843) (lf 14228553812) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 1728568) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590605) (lf 130855843250256) (lf 139104127590605) (lf 139104127590605)) (lf 13087408144))) (node (node (node (lf 1006706695) (lf 100067639058486) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 136351522848888) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777863) (lf 1044912086343680012) (lf 1777863) (lf 1777863)) (lf 139104664330421)) (node (node (lf 1140973575) (lf 123154966773776) (lf 1140973575) (lf 1140973575)) (node (lf 134152566751380) (lf 1080980466318344264) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843423) (lf 11812470832) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 954868684320047128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1026937276495052932) (lf 14966489108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 8560090984400371990570) (lf 66528037642313) (lf 66528037642313)) (lf 3539285)) (node (node (lf 8412526040113757855906) (lf 13825998926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 62127843434573) (lf 1071986468652433516) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735783) (lf 107212584845336))) (node (node (node (lf 40134926016521) (lf 12886237256) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449485327) (lf 954863188640956470) (lf 7449485327) (lf 7449485327)) (node (lf 8120967257) (lf 7674611224670521081870) (lf 8120967257) (lf 8120967257)) (lf 17114783987)) (node (node (lf 44533509398543) (lf 9150404794865009737744) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107986125593821334) (lf 1135039061720694868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942187) (lf 8560036937906308562980) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 1253401) (lf 9372062965723380514840) (lf 1253401) (lf 1253401)) (node (lf 99135754527527676485861384) (lf 122606687027238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621465768) (lf 8781451916583824146480) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309923)) (node (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 78074452492296) (lf 62127843385361) (lf 62127843385361)) (lf 62129856716849) (lf 1597620)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 136355548954736) (lf 57728185999369) (lf 57728185999369)) (node (lf 679955) (lf 1044909887320424456) (lf 679955) (lf 679955)) (lf 1085498367919390896)) (node (node (lf 10403029131) (lf 1117004870861127756) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766673) (lf 1117024661063794800) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810635) (lf 6494001592850987663380) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 114908697043081) (lf 12080840728) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341879) (lf 122606285062156) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 7674611237864660615206) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 10403070090) (lf 13825835086) (lf 10403070090) (lf 10403070090)) (node (lf 130306155323589) (lf 1044951123838697520) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639370194860933196) (lf 127555295051826) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 12081004707) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8265069178910537269288) (lf 1400875) (lf 1400875)) (node (lf 729159) (lf 10738565132) (lf 729159) (lf 729159)) (lf 136905641320629)) (node (node (lf 112711552835723) (lf 83572547584016) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 1144027567935701070) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820749) (lf 130851816718356) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 927836091439497240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1004407180038225934) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 8781505954281794551846) (lf 7449944167) (lf 7449944167)) (lf 3375437)) (node (node (lf 1351717) (lf 2064564) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 14161526846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298240007368016167116) (lf 107214464483344))) (node (node (node (lf 11208302727) (lf 112163273736268) (lf 11208302727) (lf 11208302727)) (node (lf 1062946280693907596) (lf 113261241024584) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728663) (lf 7674728317161321299980) (lf 1728663) (lf 1728663)) (lf 9150688575524852891828)) (node (node (lf 79174434898054) (lf 139647641436176) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638441930791) (lf 8855365009061525962828) (lf 34638441930791) (lf 34638441930791)) (node (lf 12986944728738600517712) (lf 1310776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 954862087250813060) (lf 9371873814539030609944) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 98531217785703672605851654) (lf 14966587448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 936842186350592042) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391835)) (node (node (lf 1368103) (lf 16644571256) (lf 1368103) (lf 1368103)) (node (lf 44535523123217) (lf 16376291444) (lf 44535523123217) (lf 44535523123217)) (lf 140203773452495) (lf 138551552573464))) (node (node (node (lf 79791760605869319544422404) (lf 113262583898190) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228210703) (lf 12886376520) (lf 4228210703) (lf 4228210703)) (node (lf 8120901657) (lf 96766553096206) (lf 8120901657) (lf 8120901657)) (lf 16577781943)) (node (node (lf 44533509398537) (lf 1008911879311720464) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136297) (lf 9372026976508780085344) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 792723698129174564) (lf 1990885) (lf 1990885)) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 100066832859176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99740291179273090748661770) (lf 14966636582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 7674701315354766327856) (lf 7315742795) (lf 7315742795)) (lf 3244397)) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858316945) (lf 81372987424776) (lf 114912858316945) (lf 114912858316945)) (lf 13577312605488510992432) (lf 1573027)))) (node (node (node (node (lf 1597575) (lf 2064579) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728659) (lf 107761266884616) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 11476787339) (lf 1008922877850550356) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607913) (lf 1135023666544410678) (lf 132504104607913) (lf 132504104607913)) (node (lf 2056415) (lf 8707610881700160389140) (lf 2056415) (lf 2056415)) (lf 16980599019)) (node (node (lf 97317584773257) (lf 112160387203096) (lf 97317584773257) (lf 97317584773257)) (node (lf 139650863194294) (lf 122604942196748) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906709733) (lf 7674638259462424887334) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 123705863905425) (lf 16644407416) (lf 123705863905425) (lf 123705863905425)) (node (lf 8707854109071898132676) (lf 14966718512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 107764890763326) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 13087637576) (lf 11074084997) (lf 11074084997)) (node (lf 128654337392778) (lf 1135030262674751528) (lf 128654337392778) (lf 128654337392778)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931)) (lf 139104933028069)) (node (node (lf 112711552835717) (lf 92368640737296) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089970077883973778) (lf 1080987068757049440) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101305037) (lf 936839992696242214) (lf 15101305037) (lf 15101305037)) (lf 14093884494345342271550)) (node (node (lf 5704425477) (lf 138550009069592) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 14966439950) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 114360350015526) (lf 15638257831) (lf 15638257831)) (lf 3359055)) (node (node (lf 1315106069256880132) (lf 116560447045686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297862) (lf 1044957723055947856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211051) (lf 1116999919636250640))) (node (node (node (lf 11208417415) (lf 136351522775160) (lf 11208417415) (lf 11208417415)) (node (lf 4228259883) (lf 1144026467081896012) (lf 4228259883) (lf 4228259883)) (node (lf 1630359) (lf 6493920524759159963662) (lf 1630359) (lf 1630359)) (lf 8121147447)) (node (node (lf 113259362508934) (lf 819749699845537808) (lf 113259362508934) (lf 113259362508934)) (node (lf 105015642841255) (lf 8855392031758801862734) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315920) (lf 13959954512) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 3691192343) (lf 1135023664531144728) (lf 3691192343) (lf 3691192343)) (node (lf 1035941177349128326) (lf 1004393987374891044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 8781505956480817807402) (lf 136905372803301) (lf 136905372803301)) (lf 3408225)) (node (node (lf 127005875314855) (lf 13825065032) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395977) (lf 76974940848136) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262788374734) (lf 13087604776))) (node (node (node (lf 84122371432581) (lf 123158390112352) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449600039) (lf 123158188687456) (lf 7449600039) (lf 7449600039)) (node (lf 16711950553) (lf 7674701296663068655630) (lf 16711950553) (lf 16711950553)) (lf 66528306077753)) (node (node (lf 10035389090457605750792) (lf 1008885487811231760) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1405189058262794264) (lf 1004393985495842824) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1892547) (lf 7010564478907416199204) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 88520954929301) (lf 113260972589096) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893197963) (lf 1004410480452206634) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 7674728336952530599984) (lf 15906726091) (lf 15906726091)) (lf 3408241)) (node (node (lf 31338833174537) (lf 136353267253326) (lf 31338833174537) (lf 31338833174537)) (node (lf 132506252353741) (lf 6494001586253917896712) (lf 132506252353741) (lf 132506252353741)) (lf 13577312604388730732592) (lf 13690830883)))) (node (node (node (node (lf 1335443) (lf 878301994170105896) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 918833291304992808) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762089264516544363790356) (lf 6124958620587021942796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 7453250302387237781643) (lf 1080987068958376032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564863656) (lf 113262583201864) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2056395) (lf 792714902036152340) (lf 2056395) (lf 2056395)) (lf 139105067245805)) (node (node (lf 7674638247921714299016) (lf 131951596797976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106115624206496) (lf 14966423564) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443613413) (lf 801731996895559718) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 123156108083344) (lf 1573044) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854107422429315212) (lf 122609505796152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 129755123646526) (lf 132507057823917) (lf 132507057823917)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 131954482970736) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 112162267037772) (lf 95119232770189) (lf 95119232770189)) (node (lf 974871) (lf 792710503989641228) (lf 974871) (lf 974871)) (lf 136905641205941)) (node (node (lf 918828891447050372) (lf 12886081552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 954876376337989704) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353229) (lf 1071950180540858410) (lf 16980353229) (lf 16980353229)) (lf 1148555359906676926)) (node (node (lf 99516071190661) (lf 138550545940504) (lf 99516071190661) (lf 99516071190661)) (node (lf 117111747289221) (lf 950357387842568212) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 96768432144426) (lf 16577781927) (lf 16577781927)) (lf 3375445)) (node (node (lf 99517145063557) (lf 16912924726) (lf 99517145063557) (lf 99517145063557)) (node (lf 8781650092016033906830) (lf 14966980688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211023) (lf 756694357796782104))) (node (node (node (lf 13745036271623) (lf 1008913531129298998) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288653839) (lf 1144046258291196016) (lf 3288653839) (lf 3288653839)) (node (lf 5973385289) (lf 10738581518) (lf 5973385289) (lf 5973385289)) (lf 16712130803)) (node (node (lf 26939175854093) (lf 1144008873016803344) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322663) (lf 9150593980134220103758) (lf 135802505322663) (lf 135802505322663)) (node (lf 8302034753247350751392) (lf 6494001601647080685604) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297)) (node (node (lf 12282175639) (lf 9371954879332323426328) (lf 12282175639) (lf 12282175639)) (node (lf 57729796874249) (lf 1071979317867429924) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465828) (lf 8781695107665167712298) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3514795)) (node (node (lf 1035927981128999074) (lf 16643981384) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750395921) (lf 6567680476157833232392) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946281) (lf 1597612))) (node (node (node (lf 6198790635083801870468) (lf 16913031360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 139650863104126) (lf 3288670225) (lf 3288670225)) (node (lf 761931) (lf 8560226076996030562318) (lf 761931) (lf 761931)) (lf 13872496543862660726840)) (node (node (lf 97316511015053) (lf 7600977371862391160848) (lf 97316511015053) (lf 97316511015053)) (node (lf 1007667) (lf 950367282642059272) (lf 1007667) (lf 1007667)) (node (lf 1925283) (lf 11006312484) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 119307817394325) (lf 136350717116456) (lf 119307817394325) (lf 119307817394325)) (node (lf 59928820162573) (lf 1099000916034355242) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 127555160834096) (lf 16040943787) (lf 16040943787)) (lf 3195253)) (node (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670284) (lf 91268592222216) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192074449) (lf 14228676692))))) (node (node (node (node (node (lf 1138821) (lf 16643981347) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 136354475212896) (lf 31339370061833) (lf 31339370061833)) (node (lf 1080987069898653840) (lf 8560081958509419560968) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132506789224625)) (node (node (lf 1006739467) (lf 139651063988296) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766697) (lf 138552693653588) (lf 106114751766697) (lf 106114751766697)) (node (lf 12765696389844770111562) (lf 130851414065166) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1121531563521933528)) (node (node (lf 114909770817679) (lf 1144052853481914384) (lf 114909770817679) (lf 114909770817679)) (node (lf 516151) (lf 14161084424) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 127554355527716) (lf 7852597349) (lf 7852597349)) (lf 3178809)) (node (node (lf 972861642219094152) (lf 1573036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100344827939109294114897932) (lf 122607358115888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329750628) (lf 104465550524466) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 1116999921246863400) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 138551351377960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002018649834406036) (lf 6124985642184786214924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1675403390463279188)) (node (node (lf 9887797105876965343236) (lf 138554572824688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691405331) (lf 1008919579114340430) (lf 3691405331) (lf 3691405331)) (node (lf 6510321749) (lf 107762072190996) (lf 6510321749) (lf 6510321749)) (lf 139105000063196)) (node (node (lf 12013707411) (lf 98967590469656) (lf 12013707411) (lf 12013707411)) (node (lf 12953452704) (lf 1004399483456716814) (lf 12953452704) (lf 12953452704)) (node (lf 15369543845) (lf 1044926379994841126) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 1368227) (lf 15033860192) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465414) (lf 1826872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 130857453863016) (lf 139104127590573) (lf 139104127590573)) (lf 878294295977984016))) (node (node (node (lf 4764803079) (lf 107214598996022) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 918834391085056054) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023641) (lf 9395699724) (lf 2023641) (lf 2023641)) (lf 134705544077493)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 134152566636692) (lf 1080987063388209224) (lf 134152566636692) (lf 134152566636692)) (node (lf 1827023) (lf 11946688562) (lf 1827023) (lf 1827023)) (lf 3252619)) (node (node (lf 954846693886673028) (lf 1008889885857742872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670172895966150788) (lf 122606687879206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 8707664936990316838954) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)) (node (node (lf 8412490009117514285188) (lf 14228652116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523155985) (lf 1099008066416705644) (lf 44535523155985) (lf 44535523155985)) (lf 132507192058063) (lf 954870333587488792))) (node (node (node (lf 40134926082057) (lf 13087801416) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228210727) (lf 1008906384169500726) (lf 4228210727) (lf 4228210727)) (node (lf 6510288921) (lf 8781415869095107444750) (lf 6510288921) (lf 6510288921)) (lf 16577880247)) (node (node (lf 26939175837705) (lf 1135007171319611408) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 1135043459767271508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 31337759301641) (lf 1144052854018785304) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663051) (lf 1004407181648838694) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 936845484885475376) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211625)) (node (node (lf 26940786663461) (lf 131955086458956) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192721) (lf 6124985639985762959368) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 2064419) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 16913399920) (lf 97318121824421) (lf 97318121824421)) (node (lf 1745107) (lf 9127264264) (lf 1745107) (lf 1745107)) (lf 1085498367650955440)) (node (node (lf 11476770955) (lf 138552156905548) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 918839889314283574) (lf 132504104607917) (lf 132504104607917)) (node (lf 2056413) (lf 747678905762365460) (lf 2056413) (lf 2056413)) (lf 1040507)) (node (node (lf 97317584773261) (lf 100065759117336) (lf 97317584773261) (lf 97317584773261)) (node (lf 140200686117047) (lf 1004393985764278284) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564549) (lf 93469628776486) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 172045) (lf 14228488276) (lf 172045) (lf 172045)) (node (lf 114912724033677) (lf 1044957720908464176) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329701452) (lf 12751192120) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 13087703212) (lf 4630814725) (lf 4630814725)) (node (lf 94569476931722) (lf 9371873823335123632168) (lf 94569476931722) (lf 94569476931722)) (node (lf 974937) (lf 747674507715854348) (lf 974937) (lf 974937)) (lf 139104664576213)) (node (node (lf 95117487743109) (lf 774702708455309328) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602810945683) (lf 1117009268706312276) (lf 133602810945683) (lf 133602810945683)) (node (lf 761941) (lf 11007164452) (lf 761941) (lf 761941)) (lf 14093884496544902529118)) (node (node (lf 1220629) (lf 954857689203769368) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1004417075643023374) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 104464745218086) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 1315073083908046852) (lf 17047126142) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405666967755) (lf 14966833214) (lf 131405666967755) (lf 131405666967755)) (lf 8855504637150434525356) (lf 878301992559493136))) (node (node (node (lf 13355786375) (lf 116561320247380) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 123156845822024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023647) (lf 107761535320076) (lf 2023647) (lf 2023647)) (lf 9298262528114529304756)) (node (node (lf 927820697673220230) (lf 810740301567426576) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407855638) (lf 8265096220299510841420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600517712) (lf 936853186835775550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1237015) (lf 8265096191712208519192) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 127558315409512) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 11408965674) (lf 136905372803303) (lf 136905372803303)) (lf 3473755)) (node (node (lf 3691323431) (lf 2064576) (lf 3691323431) (lf 3691323431)) (node (lf 62128917192783) (lf 5239505895649074839560) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017742) (lf 1144021517937393688))) (node (node (node (lf 84122371432583) (lf 116561118781524) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449600043) (lf 112163072409676) (lf 7449600043) (lf 7449600043)) (node (lf 15101272277) (lf 8781451897892126474254) (lf 15101272277) (lf 15101272277)) (lf 9372063017957968363702)) (node (node (lf 10035389073414974177288) (lf 138551351181328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136281) (lf 1004379691844468744) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 8560081973902582349860) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 10330573028832560988180) (lf 12886278184) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 13893214411) (lf 1004399485335765034) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 8560145030894435418160) (lf 7315742763) (lf 7315742763)) (lf 3309933)) (node (node (lf 31339370061863) (lf 116562057658446) (lf 31339370061863) (lf 31339370061863)) (node (lf 132506252353743) (lf 87970057486344) (lf 132506252353743) (lf 132506252353743)) (lf 111225344864161882050265136) (lf 1572931)))) (node (node (node (node (lf 1204363) (lf 17047249022) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 17047715966) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 8560226073697495678984) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 13624270987) (lf 1080980471888609364) (lf 13624270987) (lf 13624270987)) (node (lf 132503030800529) (lf 9371900852629469298742) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826971) (lf 8781397857995132813332) (lf 1826971) (lf 1826971)) (lf 17114816755)) (node (node (lf 114909770817673) (lf 113259898847256) (lf 114909770817673) (lf 114909770817673)) (node (lf 17047224511) (lf 1044957718492545036) (lf 17047224511) (lf 17047224511)) (node (lf 16443580645) (lf 8560081975002093977638) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 123708011454617) (lf 2064556) (lf 123708011454617) (lf 123708011454617)) (node (lf 8117504253868195217548) (lf 116010422566962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8781587032269226901566) (lf 130307900154029) (lf 130307900154029)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 112163273670732) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 9371954888128416448552) (lf 97318390292645) (lf 97318390292645)) (node (lf 679959) (lf 6567806579146423091212) (lf 679959) (lf 679959)) (lf 139104933028053)) (node (node (lf 774698310208405636) (lf 11543904272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177395601554) (lf 927853678659469384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980386013) (lf 1071947981517602854) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 99516071190675) (lf 1144008873553674264) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 950350790772703252) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 127554489745446) (lf 16577847527) (lf 16577847527)) (lf 3440975)) (node (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (node (lf 8191291231262545068174) (lf 1062972121565462608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826572574823) (lf 1144021517400522768))) (node (node (node (lf 13356032135) (lf 16913031348) (lf 13356032135) (lf 13356032135)) (node (lf 3288686607) (lf 1008919577772163150) (lf 3288686607) (lf 3288686607)) (node (lf 2023575) (lf 8781316789903305113614) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 113259295359110) (lf 94567664254992) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841239) (lf 9150539936938691559502) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709890896033) (lf 15570567272) (lf 123709890896033) (lf 123709890896033)) (lf 3244301)) (node (node (lf 3691175955) (lf 9371900836136794882072) (lf 3691175955) (lf 3691175955)) (node (lf 40136939708425) (lf 1004399484933111844) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 104465013653546) (lf 132506789388457) (lf 132506789388457)) (lf 3440993)) (node (node (lf 127004935774343) (lf 14227767368) (lf 127004935774343) (lf 127004935774343)) (node (lf 62127843418185) (lf 6124958618387998687240) (lf 62127843418185) (lf 62127843418185)) (lf 1144046262788341966) (lf 1409059))) (node (node (node (lf 92918464454789) (lf 131954281570416) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449403407) (lf 131954281709680) (lf 7449403407) (lf 7449403407)) (node (lf 15101272217) (lf 8781505941087655018510) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164312)) (node (node (lf 10035389090457605734408) (lf 1080943082922901520) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 516147) (lf 1004396184519131144) (lf 516147) (lf 516147)) (node (lf 1892515) (lf 97867541135396) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 84122774184073) (lf 116559507521576) (lf 84122774184073) (lf 84122774184073)) (node (lf 8634004080183119200394) (lf 1004417077522071594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 8781532981377116962864) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 57728185999399) (lf 16913121358) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085556881) (lf 747672308692598792) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107241) (lf 13691805772)))) (node (node (node (node (lf 1597587) (lf 107213658587176) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 1008905283852566568) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632852) (lf 6493893502061884063756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 1155085) (lf 1117015865977405536) (lf 1155085) (lf 1155085)) (node (lf 1080961228892078224) (lf 123158187999304) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1663131) (lf 8560081965106489327636) (lf 1663131) (lf 1663131)) (lf 139104664527069)) (node (node (lf 7674638256168252850316) (lf 136349643374616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953567408) (lf 122606285078542) (lf 12953567408) (lf 12953567408)) (node (lf 15906676933) (lf 7010564480006927826982) (lf 15906676933) (lf 15906676933)) (lf 3375433)) (node (node (lf 123158188531864) (lf 1474632) (lf 123158188531864) (lf 123158188531864)) (node (lf 8707854109071898083468) (lf 127558314950712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 130854635290686) (lf 139104396091597) (lf 139104396091597)) (lf 16913031203))) (node (node (node (lf 11074183301) (lf 136352529481848) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 113261778665550) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038938879508502) (lf 7674638245168773726220) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641074869)) (node (node (lf 918828891648401540) (lf 9664266256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 1008919572671742024) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 11409817642) (lf 794719) (lf 794719)) (lf 1148553160883421374)) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 117108257235077) (lf 117108257235077)) (node (lf 1026937276964839618) (lf 950367283447365652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 801734195918815274) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 125906229469349) (lf 139650191573046) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 1062977070374420584) (lf 1712209) (lf 1712209)) (lf 8523735119) (lf 878294296514854936))) (node (node (node (lf 13745036271621) (lf 1080971125167358006) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449485351) (lf 1144050656337707128) (lf 7449485351) (lf 7449485351)) (node (lf 8120901717) (lf 90169483231246) (lf 8120901717) (lf 8120901717)) (lf 17114800375)) (node (node (lf 44531361898509) (lf 819754097892048912) (lf 44531361898509) (lf 44531361898509)) (node (lf 855784546461073558) (lf 9150593983432754987092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1013431976714764448) (lf 6567788577942053109796) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522833)) (node (node (lf 12282159251) (lf 1135039057694162968) (lf 12282159251) (lf 12282159251)) (node (lf 99135754527527676485877828) (lf 14966620196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 129753781469226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297)) (node (node (lf 1035920284480454790) (lf 2064456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418129) (lf 639585917635510280) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946225) (lf 1474595))) (node (node (node (lf 684626317392527492) (lf 139650862964862) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583703081) (lf 131953475846216) (lf 7583703081) (lf 7583703081)) (node (lf 1007709) (lf 8781587005880947834894) (lf 1007709) (lf 1007709)) (lf 13872496542763149099064)) (node (node (lf 114908697059469) (lf 8855355968876922372112) (lf 114908697059469) (lf 114908697059469)) (node (lf 1007659) (lf 1004417075240370184) (lf 1007659) (lf 1007659)) (node (lf 1990851) (lf 104464611000356) (lf 1990851) (lf 1990851)) (lf 3211569)) (node (node (lf 119307817394313) (lf 16912810024) (lf 119307817394313) (lf 119307817394313)) (node (lf 59928551661581) (lf 14161362986) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 130853695766576) (lf 16846250155) (lf 16846250155)) (lf 3228021)) (node (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322190992) (lf 7674611221371986198536) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192074417) (lf 15033720928))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 16913268832) (lf 57728186064937) (lf 57728186064937)) (node (lf 696403) (lf 96766150443016) (lf 696403) (lf 696403)) (lf 1085498367919587504)) (node (node (lf 5033271307) (lf 1008918479804039244) (lf 5033271307) (lf 5033271307)) (node (lf 97318390276241) (lf 1144030865665278036) (lf 97318390276241) (lf 97318390276241)) (node (lf 1827037) (lf 10738630676) (lf 1827037) (lf 1827037)) (lf 136905708339416)) (node (node (lf 88520417976457) (lf 92369177608216) (lf 88520417976457) (lf 88520417976457)) (node (lf 8523341879) (lf 14966390792) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 6567806593440074252326) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 972865490711134344) (lf 1409096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 112713566560397) (lf 1004407182319927344) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 8560226096787239862322) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 138551552704552) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957384) (lf 1008898681950765096) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9002984002601856041108) (lf 6493920523659648335884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104933028083)) (node (node (lf 95117487743115) (lf 1144046259834699888) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717969971) (lf 1080977173152399438) (lf 7717969971) (lf 7717969971)) (node (lf 6510321741) (lf 114359142055956) (lf 6510321741) (lf 6510321741)) (lf 1139548161054703836)) (node (node (lf 12013723795) (lf 94568201125912) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 122605076414478) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 11140530214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244363)) (node (node (lf 1400995) (lf 16107602032) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 1044951124778221630) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130307497500845) (lf 107213927612432))) (node (node (node (lf 9597689991) (lf 12886376611) (lf 9597689991) (lf 9597689991)) (node (lf 792728653582860428) (lf 1144014372453990454) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777815) (lf 8560145011103226118156) (lf 1777815) (lf 1777815)) (lf 9298276040563618513108)) (node (node (lf 113809185431691) (lf 136349106503696) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 1117015860944044104) (lf 1499191) (lf 1499191)) (node (lf 2089183) (lf 127554087092280) (lf 2089183) (lf 2089183)) (lf 3326211)) (node (node (lf 954862087250813074) (lf 1116976278525247512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630279) (lf 122606956314666) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 97867943788586) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 15033958496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412361) (lf 15839420524) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735759) (lf 1080971123154092056))) (node (node (node (lf 79790579942186610048679940) (lf 112163072270412) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2886000655) (lf 1080963978207559734) (lf 2886000655) (lf 2886000655)) (node (lf 8120901705) (lf 7674638246268285353998) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 44531361882121) (lf 105562780532752) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 9372062998708729348180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 6567806592340562624548) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 31337759285257) (lf 11544100904) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302231115) (lf 1004417077253636134) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1044931877552980016) (lf 1925227) (lf 1925227)) (lf 3178861)) (node (node (lf 31338833174565) (lf 136353133035596) (lf 31338833174565) (lf 31338833174565)) (node (lf 123709085573325) (lf 666607515399782408) (lf 123709085573325) (lf 123709085573325)) (lf 62129722499121) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 2064547) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 139654083887216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 104462731952136) (lf 1728707) (lf 1728707)) (lf 1085497268139327664)) (node (node (lf 13624254603) (lf 1144026468625399884) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833297) (lf 954868686333313078) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810587) (lf 7231871355800711905300) (lf 1810587) (lf 1810587)) (lf 17114833147)) (node (node (lf 114909770817677) (lf 12886147096) (lf 114909770817677) (lf 114909770817677)) (node (lf 12886466742) (lf 1004399483322499084) (lf 12886466742) (lf 12886466742)) (node (lf 7852564517) (lf 6567833615037838524454) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 156136825323532) (lf 15033794656) (lf 156136825323532) (lf 156136825323532)) (node (lf 130305886822541) (lf 1071979318672736304) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 15570108472) (lf 139104396091627) (lf 139104396091627)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 100067102187574) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 1135023665604886568) (lf 128654404575394) (lf 128654404575394)) (node (lf 729111) (lf 8560036924712169029644) (lf 729111) (lf 729111)) (lf 139104664576181)) (node (node (lf 112709673787525) (lf 9150269686876188377104) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089971177462849698) (lf 138552693751892) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 761933) (lf 765703206855852070) (lf 761933) (lf 761933)) (lf 14093884496544902398014)) (node (node (lf 5704425491) (lf 1008900884732313624) (lf 5704425491) (lf 5704425491)) (node (lf 1630403) (lf 1044957718626762766) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375)) (lf 3440973)) (node (node (lf 1315106069458231330) (lf 12886392886) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967695) (lf 1062972120760156228) (lf 131405666967695) (lf 131405666967695)) (lf 1957999) (lf 1008913528579162128))) (node (node (node (lf 10134610055) (lf 123158390014048) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693858444) (lf 927853684967718988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1826967) (lf 114358605185036) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 927820697673220230) (lf 8264898028930557345808) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104703966975552176150) (lf 8855446073854818779212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457348696) (lf 12751994942) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529)) (node (node (lf 1677910035) (lf 8855392002071987912728) (lf 1677910035) (lf 1677910035)) (node (lf 13893165191) (lf 130856850292846) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404841) (lf 7674701312056231444522) (lf 132506789404841) (lf 132506789404841)) (lf 3318163)) (node (node (lf 6912663591) (lf 17047224446) (lf 6912663591) (lf 6912663591)) (node (lf 53331750412305) (lf 5460866824533992112136) (lf 53331750412305) (lf 53331750412305)) (lf 1144046262788374758) (lf 11274616867))) (node (node (node (lf 92918464454791) (lf 116561320345684) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449436175) (lf 113262584037454) (lf 7449436175) (lf 7449436175)) (node (lf 16711885013) (lf 97866064740366) (lf 16711885013) (lf 16711885013)) (lf 2039929)) (node (node (lf 82209907429028706310520840) (lf 918813493921644560) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 66524279021593) (lf 1004380791356112904) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 96768029491236) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 10330573028832560988168) (lf 11274879016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15772262603) (lf 122606955462698) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8781505959779352690736) (lf 16040960235) (lf 16040960235)) (lf 3342701)) (node (node (lf 26940786663433) (lf 123159127523406) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 10738532360) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488510795824) (lf 1597632)))) (node (node (node (node (lf 1335435) (lf 98967322124328) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 819754099502661672) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 11476885643) (lf 138552693776468) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607889) (lf 1135030263614275638) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728715) (lf 765693304271880212) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 114910844559497) (lf 116558433779736) (lf 114910844559497) (lf 114910844559497)) (node (lf 17047216310) (lf 1071979316256817164) (lf 17047216310) (lf 17047216310)) (node (lf 15638241477) (lf 8781442903887011250214) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 123708011454609) (lf 17047060606) (lf 123708011454609) (lf 123708011454609)) (node (lf 8707800064226900869260) (lf 950367285460631602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 114361960628286) (lf 139104396091621) (lf 139104396091621)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 116561320181844) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 100067639132214) (lf 97318390292621) (lf 97318390292621)) (node (lf 974919) (lf 7674611223571009454092) (lf 974919) (lf 974919)) (lf 139104933028021)) (node (node (lf 918813498284261508) (lf 12080775184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1008918473160097864) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 11141382182) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678942)) (node (node (lf 117108257235091) (lf 105565197107224) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 1004396185324437524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 6567833617236861780010) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 95119098552453) (lf 131953610063926) (lf 95119098552453) (lf 95119098552453)) (node (lf 8781650092566125297806) (lf 1071979320820219984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826572574799) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 139651064430718) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485355) (lf 1008922876307046484) (lf 7449485355) (lf 7449485355)) (node (lf 9076798002143725928598) (lf 936836692953399310) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800679)) (node (node (lf 1187857) (lf 927836090902626320) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 9371900865823608832078) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709622460577) (lf 15839002732) (lf 123709622460577) (lf 123709622460577)) (lf 3293453)) (node (node (lf 10268893331) (lf 8855446045267516456984) (lf 10268893331) (lf 10268893331)) (node (lf 57729259986953) (lf 122606552809508) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 8560226092389193351210) (lf 136904835899561) (lf 136904835899561)) (lf 3473761)) (node (node (lf 127005875298439) (lf 15033172040) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388905489) (lf 6272532570977943535624) (lf 44535388905489) (lf 44535388905489)) (lf 1144045712696983758) (lf 1409187))) (node (node (node (lf 92919001325701) (lf 136352328081528) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449600015) (lf 136352328220792) (lf 7449600015) (lf 7449600015)) (node (lf 16711884953) (lf 7674728318260832927758) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466033208)) (node (node (lf 79724190736521) (lf 1116971880478736400) (lf 79724190736521) (lf 79724190736521)) (node (lf 516139) (lf 1004399483054063624) (lf 516139) (lf 516139)) (node (lf 1990891) (lf 855774093315080228) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1679437) (lf 1044957720505810986) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 8781587024572645507120) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 57727112241161) (lf 139651802185806) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178579089) (lf 7674593206973476683784) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107217) (lf 13826023502)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841537642201128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 1080962877890625576) (lf 128104984289417) (lf 128104984289417)) (node (lf 134704470204565) (lf 7674485122781442850828) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701)) (node (node (lf 1140957195) (lf 138553499082848) (lf 1140957195) (lf 1140957195)) (node (lf 1080969475564863632) (lf 131954281152584) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2056347) (lf 8781442893991406600212) (lf 2056347) (lf 2056347)) (lf 1139548161054703836)) (node (node (lf 10109185075051545919507) (lf 16912678936) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953567392) (lf 1004392886386851854) (lf 12953567392) (lf 12953567392)) (node (lf 15906676901) (lf 7674647266661679644710) (lf 15906676901) (lf 15906676901)) (lf 3408201)) (node (node (lf 123158188531856) (lf 13691682892) (lf 123158188531856) (lf 123158188531856)) (node (lf 1695823) (lf 129757338239032) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 114362363281476) (lf 139104396091565) (lf 139104396091565)) (lf 878285499884830736))) (node (node (node (lf 13221666949) (lf 16913031340) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 116560313548884) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777875) (lf 96766418878476) (lf 1777875) (lf 1777875)) (lf 139104664461525)) (node (node (lf 1171471) (lf 112159850332176) (lf 1171471) (lf 1171471)) (node (lf 99517749035156) (lf 1080977167783411784) (lf 99517749035156) (lf 99517749035156)) (node (lf 778319) (lf 96767761121328) (lf 778319) (lf 778319)) (lf 9408965512754617893054)) (node (node (lf 117110136316053) (lf 1135007171856482328) (lf 117110136316053) (lf 117110136316053)) (node (lf 954875284410613892) (lf 1062972117538930708) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 7010564482205951082538) (lf 1908841) (lf 1908841)) (lf 3424597)) (node (node (lf 99517413499013) (lf 1572936) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535523156041) (lf 1071984269629177960) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735787) (lf 107214464548888))) (node (node (node (lf 22541666230281) (lf 1116999922186387510) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228259855) (lf 105565331554358) (lf 4228259855) (lf 4228259855)) (node (lf 5973385241) (lf 7674593210272011567118) (lf 5973385241) (lf 5973385241)) (lf 16712130791)) (node (node (lf 26939175854089) (lf 819734301850910736) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161190) (lf 9371954912317672259668) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1013431976714698912) (lf 747687701855387684) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3358995)) (node (node (lf 12282159239) (lf 9372026936926361485336) (lf 12282159239) (lf 12282159239)) (node (lf 99135164195684672269221896) (lf 1004396186532397094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461608) (lf 130853293113386) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162467)) (node (node (lf 8486322021408760414342) (lf 17046683720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192777) (lf 7674485120582419595272) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489) (lf 1474723))) (node (node (node (lf 756683911430455428) (lf 116561319460936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703057) (lf 136351522422856) (lf 7583703057) (lf 7583703057)) (node (lf 680011) (lf 114358739402766) (lf 680011) (lf 680011)) (lf 1121531563521933528)) (node (node (lf 88520417992841) (lf 8855364976076177129488) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228276267) (lf 1044957718224109576) (lf 4228276267) (lf 4228276267)) (node (lf 8929278100447367282850) (lf 7674728330355460833316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337)) (node (node (lf 720660063086346376) (lf 139649252048936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100344827939109294114947140) (lf 14966669354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 7674701316454277955634) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 31338833158153) (lf 16913170516) (lf 31338833158153) (lf 31338833158153)) (node (lf 1080978823360118928) (lf 93467615510536) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507191877809) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p23211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea778c56f1d293bbe1a483609ddb1ccc36c4eb1895e3ac2736c46f1cd9020e04186a09dd7068c1604ee98d0e14c422b4ee78cba1a0a772c33506b93a2e31a8e8a9dbf0b0476f82c29d03190c7404425881a12e42124ee38bea1a82529c05f02dd291646d80a314a5234e46980a314893b86203812d08393b7e01e81c49dbb114c0c04edb8ac6335276cc0a3187d1b7638886dc8e671e4c3994ed78c6e1a8a217c03100f505c626086511dad05a60b8842f02d13b5e2dc85f10d6638fc3b84e6d881a39b276ac42f085a0b42769c54908ce018c1a483cb06c11dd63bb87749c3f111c70f4ed18976167434f4ecf8cbe153433f4ecd82a6398a765c5450cf53b2631b8ec78d423b1c3414e6d8c6a39b2744c45f1d113a0620684b91d012fce68a820b17e53b1e2cb858f1cb93b162068e809d873a7c33b4ec18c3a1a8a75fc4cf1d7b1d4475dc7930f223ad275cc1410272007a75bc463097a12a426787510f261e44328868d1d6b0c243574eb389721a9a758c0a3031d3abe30e86a09d5b0db42504eab826e007a16fc13b003d0b7616e845505bd3aa673c86749d4f19a47474ea582b611c40c14e8f898e3a3a750c4c31d413a8e1d780d09d4311d426e4e8389863a0a74fcdbf0f053a76039806d003d3a6e14b83248e1b1e3c3864e99880e0cd420c47018f261c0274bce3f0f011d163c9874508793a56331866709fd109623884249d271e6439bc7770e6d3a462ce83f707313a3e34786b89d1b190c745c4b90d453a26098816c9d0f118c25484ce9d0b12f4329868d060e1abc72084ce9d070fe426f4e81827e1092265c46107be132a73fc5330abd39f62e98b4e9cf70fc41dc4e79886e0d8273bc4b307e61362738c5531ce213fa73ac43902d539ce030816a9ccb130432c8e649ce3163c349869e9cdf14640e14397880e1164265841b077a0ccc1cb4e6d89721092735c4a91c7539a62dc85f09bfb10346fe4e6789660fd426d4e6586161aba381c7870e05398e25484651c7605b4730c7551cbf1e1c3734e5d8cbe196c27f477d8efe1df272dc6970d2a13fa72cc4110d2a186a72bc40d096e109272ac40d0849394e1b2839a884310342104e098eb61d62041c4bb0ade17d470440818102000c0414e51896a1a8a714c5531c51393e2d785f09c9b02fc0794e4b8c5618ec27f4e498cba131c31386330d1e1adc723c5bf0b8613fa722c4770305390e23b8e269c73130c71c4e3188be101c7184e418ea238fe3c987909c7b12ec2ce86a49c7711942674e3988de12c426e4e378b721ac2716c4c31c5938d61b1873d8e7a1c7e3c7871e9c67101c22c841d1b8236ba718c41d02da38be39e878f0dc938b62398e209c5714b435b4e298cba131c2a684ff0d2e16fc35b4e2782b6060a712c6270c6613fa711c6610d051bbe3c786ee9c4312d426e4e1f88aa1a0a70ec7590eb61e2270dc15b0cd20b8270cc4c70cba1ae26eac4c31ba9385e32e8e158c7a384e2378682836300b40d84e118a7a14ec22b4e0f8af6173a374c7890eb61ba2706c5130ab9382e28a855c9c13144c2d64df58a6637d2703c097094102f614b80b98172001405e4e058aea08ba6ffc1a91bfd380e2b7824c89af110c22284d69c0314b42e74dff824a0aec6ec4dfd8962109238bc5690b150e463a7871687130e241c884a09bf700dc0a14df98ada162a2edc52f09fd14ae2ed852a9bef06a427784f703c2003c15a46898342143c0d746818d0211143444df580a207826f9c4bb0d451bae27b85ce8d831b0400046c38d860002366c6cd0dd51d9e24d83988a5715a429585850ebf13943b3878b0ebd1a86350848d0d5137c60b18198868b0cb41a24def80aa115a6f6c52d0abd37ae296855c9bd301440ee4dd783b2076c00684ef04651dbe0d18dd68d931b243b745738346010429281c68ae316ac2b885730941379e27f801f03ae13fc00f866b1bcb057c1724ddf841a068c6f281c509ce13a46ef4de5800600140ee84ef0461378e19680410a4a0d026f0c32d008214941a14ddf83ba0034118439d873a122c1cb46d78e9e1b5a38ac77f0e2937763b586f78efe1bda6edc50b005606ca6ecc6150565375e29186150566001c0e4476184ce2f7a362c6c50ec213926eac4b108da136a47fc52d1b6d23f628b855a81a7147434f40d181a2003406948fb8c2a0ae432548f191e223f447d83d5077e23fa478cdd511f623d41e188f09bab375455c83c5157d37561ee83d1156923f61f183d707962b2a47dc8fb11fa0f244774dd38c2a14543234dd1812615d41194dcf8a7215bc2eb44d78986135c35b849b076515962b2896f13b615144ec47238eee1c8a2b2c56512f6150c4bc45658a8e152450545638aca139c2b14dcd8986103423684569b97130c23984dc9b93023411b80b49b8f15ec2e84dc58b9a370e2bc8577094137063a98dbf8f1e1cf239fc4ad0836063c378c73f0f0e1bc26dec4a9031e1334377878f0ea50e061b383808e730dcc1dd46cb8d961ce26ddc36d07252fce5f98c0103ea30122eac57b0465174e2ea84ef0ba5062623b818682ff0624223817e9b7317240674db78a2a156a6dac5a309fd36ce2c985a509fd210e321863f108a210c27f4db188d60bb433b4daf897a116425284ce9b5b129c25e83db1b571194265408f8116023c2504da9824a0ac26d3c037016d) (q (ReplayFast.packedGroup 6 0x107273ac36306c2105c73a435f88d21874214833306c63df41af4f9f89360e6a7cbc6511f2d3e76234833502621cfa7cdc07d001e050a7cccf1d09413b8630e8ee09f2f16dc3564f9588d6054c1768f711c621b9430e8dbf0d3e106c24d833307253e4e24d83991f230e4c01d83429f1f12d426c4f8d8cca0aac30d4f8b89061ab21b8c3710b820eca7c4c73707513e1e32886ac8dd33dc43748ef69f0b00c403e4f83802a050a7c0c4f10c8d1cf639e8418825705740954f7f9ee21ba46d84f7d887219cc0b74f7b88720d7a7bcc68d1eef19443574f758b7a1aca7b9c33307393c7e30e8f1e8763370c1d883749def0bb477b4f7182a60bb40b74f6f86920e9a7b6c035067d3dae2a18ea88e57057c3954f699e3a38f27b3c47309b13d9622184d89ec704c420d4dc19b8210627b0cdbf0ea6133a7afce9307491ca639487409ebb106c6df8f5b8ea61332365c6cb0ef13d6604d801e82570aa40954f578a420d027aac36d07653d4e25a84de9ea316ec1d54f4f899a370420e4f4d8a7207827a5c4291bc60b127a4c5830d413d1e34786ba9b7b12bc0988e89066a36f27a2c68d0d5d3d0e2dc86b2869716c41a584e49e8319a435c435786ae1d1279fc51706813bce72f872708d63bcc7444f3d9c5e05aa6f2c1d11bc93cde79b86749e7712c423684d89d0f150c1b1467d8e4e3a1c33e83330c3a10a279cc0410a4a072279bc43706b919f62a1867c9d0f1c84393854306ba10dc33d4e858b8e39ee34786b69ce33cac35b4e6386ce0e92729c2b704220b8a719c4a91e6938162108e5502820d026edc03f0681375e2dc830b0d6536f6717841a9b5716dc1d248438a2e0cf23c9c6c30d9d137625884dc8f1f0ba46d5478d806200d4211404d82be013422b478b86721082395c15d003d0dfe1bf83a50e661caa3c3c4bf1ca50e5e25e83968f0b1534738462b88ee18aa3bfc4bd1cc51cfe203873e8ef712f46de47778c5a210a3b4c4a51c651d8e2318e848e9f131473d41b18a2206c23a6c4bd1d0d1d2e0d38dd68e93069c70247478342376a269c4bd09a50cde1948336835f06840d741b3834206ca1d3c4bf074d1076203841c8833101c20c44d1897a1342357c4c10d5d1ac626086b08d5b130435646b589821ad21d5c4bf07550e9625f83a4875312fc1d441ad834206b2384c77f0e111b0e3c686c28e631e343bd47138f1a1c4a37ac78d0de91cb63c687688e531ddc39846db8eee1b6a21ec7870879047e3c3811e8e4f1e1c3c2471b8f1e1c6a392c78f0e591c3e3c987248d8f1e4c363470b8f261c2a36fc70f0dbd1c66387871886971d3c1a546d18e9e1b421b5c78b06d51b063c586c089cb1d8c27244858e9a1212392c74909091c6e3a58484887b1d1c21e436b8e4a0daa370c72706d51b7e394836a86971c6c1a5411f8dc2047a363c6df023d00063638000899712f42654f3588ca133625e84cc845b08bc27b822d1e67005415946b389821aca6d8c6531b6138ae2638e2a9ccf130c7334efd88ee3bf2710c4c71c4137d60d28df49bd306946f44dd1834e374247dc52311f537660d48dd88edf0ae43b74739898a1ce22eac1a70ba907260d181c8838f068c0e3433d865a0cf21a1c32d0685186e208861a8257104c09541c38346070a0e2c1a30389077e0d281de83c306940f0422d834e08b226fc4c309bd137626184dc89b7130c26d44d9898613620eec1a503b9076e0d281da83b306940ec4429881a10a2211c40d0845109e206842686eb0cc41ba433f865a0cfa1a0c32d06810ed626283b486a70cbc1a94233834e08ca117c1a7045d08c60d38230876f13141db43b3898a0eca1dcc4c507710eee26283ba8d7f131c35f46b7898e1ada35dc4c70d750ace0d482b2856b06a415a42b183520ac2157c1a9055d36a60d48da88313056c0c446b9898e1ae235ec4c70d7938663478e189e630c347534e598cc639626efc2351bbd06060ab81809d9f1a0c3408ecf0cb639c2714c6970d2a170c7148e4b0d0136ae0a98465097a05bc7308daa9e5f0db41cc4f2d822a0202715c6671c553cae31f862d1c8d3ca62c78e949e2f14bc2b046a98b2e19043544ecd85d2054c7184e77897a0ba47664e3b850217c23adc4c31ced1c7e1a4838106be1c7c39647598a32157a315c65d0d061a1c3158e288dcf12f471d87590eaa1d6c3c387890dce3c5a735c4bd1cd53c5e23582ef00ca152478b4f278122062a267c4bd099d3c9617586530ced3c8e1b684b307ce0e4a777c3c71ddd3c861ef85f09cdf068c7374f1f825a395278ec6930d2213fa78dc48f093e1a9a390c7870e413b8e77186809e3339840b44f158b2e3c52388c68f1c791bce38886f29e2f3bcc0b74f158b1e13fa528c3bf14a13c4e31786411c8d3c4633d87810f231e4c26087910d5d3c3e2618e209e1b387433d4f0b8f261e447324f09897a39ac783c7511e0b1e4c3c88e378d1a38da781c59d0d413c063308eff8c6e1a0a71bc309098238da732c68d1cc93bf633086869df718dc3404ebb89821a34328867b1d761e0275ec4bd0d1a194475e8e6a9ca717a41d285831ca53be61758ef78ca619ea740c4711d011c761b383c108c612f42a4833506920d741d387330e393ad634684c11d6903b6078820501d902be057801e8837101c20d4ebf8d1a130475f4ef5895a04c47184ef38876) (ReplayFast.packedGroup 6 0x13323c8c51f048a07223b9c4c7062d1db619a841a8cef19dc3a2ce1d09991cfe23587271cbe19ec21d816c8e3f0fb426f4719850a093a38bc3f309bd1c4e6d886e59d2e3992371c3e509a11b16231877a82a305444c646718c821a820a8c001130a05440cb8671126224cc25a86c5124a249c22d84b5115a1aa4366892901720cf4051833507ae3fa462583ed12551b3625a83f30b3a3e4c71e46c5924e22b430e89250d521a842ce892901720cf40518335189919c64c28151032e12b4000813108be26444ca84b50d8a3cc43388997132622d43eb87db130e194403086e31d5e107439d87431c7e1b340b482ef1302259c354829320161a9478e83030d16153c35a85af0c0d1b8e2ce89890dbf028c7ce46c5896a117c0988197095a1b144c18993116a261c0a982ed00c236f44c483f30b3a3e52362c4b508be065c25684731ece1d6c1de83ed116a261c4c4898b00c21c7a338c45f026211cc330875b0d0e14fc2ac8967116a26244c3805f07ae38d20a8c1511211155e3c8875082a326544c281510aae263c7f78670829712ec2ce8392828f052c00381468ce3066c14b8671063a0c0c4c986511b5e1d4471f8f448ce304c44c386c50fb61f5c340853f0ab215342a989671e3a0194768867113111b3e31b8f7c8d8f04c43bf46c58c6e2602338c3d31c69155e000899082a326547f78001130a26440a886710aad17ae7d483aa8aaf04c42568ff1132e264c4c1868f05da3e8c71886e50c3a36fc768841b13120d2e19a898682a326540008991132e1f5c3ed900e829f1d4471f8eb480b70a5c18e40458cba1ae471486bc804b14cc0f04001931a2614012899512121b140cb834b0d8e194422e84ad026222d4000841d1b7e1e0c80d867480031f643ea81310ca2117430e86a10b0600040a7815100b601142ab831904fe16e46b486730bd5155e18e82790aae17cc1f18986808b13043b887730dde01122abc67306123632000c1310c42194430f855708ba0004339816c8d8f264c2398f0113011b161a586719e62265a2dac4731c450d2e4ca834b12110e4630e8f488697065c1a58983116a054c22f81311cca1e5c72f816b00c2261a1a5c4b50fae1f6c4c189970d1e01a41a5899280d312d4034434b88be04c425682ed0ca63b04761406988e63fd2012c98d130a26547348f31004a24bc49a805d9e0e36ba02dc4c1095a106c39f873b0e860284379901c800304c42ab868d095a101c0b5805d00b6018403486ed0e76000420d4069898238fc3a286ad0b6e16d41a540018d1a12b4203818f0146039c0728001066e0e443b680690ee238fc36382f50d5d155e34684c1095a101c37186e51c7e1c3c37786ad0d8a063a034c5f30e2e17c2000c0a3013e0cdc38c8000804b265473485571fde066c4c780d70262261479884ad080e12f46d787510ea61d543778dbf1cbe107420d850d13263bcc33882ef004a053c0a887d5132e01161948e3f095a101c346818f0e1e1ab4014808706f21b7a012c4bd130a3cc40b58745004a0d5402280690d9e1c4c19b84bd132e1a340c783790e1d3bce6d787551de6406e2a189869cd3155c80d46e184fe39a2362c0a3013e16dc2d8c5b50b621b14370501d9c7e12b4203868d031e1c3c35680a3013e1b7e2db85b10dbd406e4c7890902623fc43bf898305da264a80cc5130d41155e4ca8fef0aae263c4c28f311b5e1d4471f90179c6e265a80ac53f04f217ca2abc98f095a36bc3a98dbf12121f5c3ed8983026239dc20e89670c3a1a044c385570aa23f0478e8df31311404e148831ca02318dc18e86038c061a82807c68f1c92197477186b694a70bbc52946038c061a02806c3310941402e149831ca0130c0c18e500780c603ca802c27b180d400e25284cca003171c1d94ff58d1e197435b8ee70d0e1a9431986270a5a3fd27ffc6611dce0c3434386b90d7a18ec7fec52d1cb51ba603085430dd11a5635c86bd1dce1a1c34b86950a5a145427f4ffb84fe35a27fcc6511d693fde28d864a9feb15bc27f44e589ca0e4419b42cf8eaa397c3a8870102a605b40b7812d00b20b0c11382a303960b3a7f9c1fb1ad13fc60a989829fdf3fbc496846514ad3fbe22f8459125d1e3e02f878e9fdb172c2e484fe9fd714741a0472986a6115a1c2c4190e520e127f4c4ab07021ca420c4fe788323a7e74f86749fbb1c8421e8361029a3f721b1c41706c53f96290833c9fc7184c3244fe182b201fa7efc59d0b2e0d027eec059030d3f6e0ad81869fb312dc72b84230c3a0ccc79b4fd78e4e1c8479b4fd59c1213427e9c5c70d6d3ca62cb8f289fa30d9c3874fcf8b3a0fdc3074fcd80760cfa7e5c03b1f9314841a14fc78692398a7e2c4771f8715643434fc1894a11641e983351eb93efe064801e9ec33d8420e4fbd868614741cc4fbb8a923be27cfcf9f0d4d36ee1f48dba9d53018c2a48ea89f731974343475f8ebe162a7dbc68f1f6b197435b4fb380f2061a7d8c079033d114e221845303091b7e36f80009c9f02fc06f8e4f07753ebe1b683ba9ea30d247a84fad81460f6c3bd45258a4a0d126e9c2bf1ba60b127d5c455030d3ea639b87569f4f16ec2f4471f81460cd438f44dd88da13727d2c04b04453e8e0a982ed1d1138d619a84ab1c6a106a761cec308393e267c487989f430e9474986ac9efb15643404f3d9e7a))) (q (ReplayFast.packedGroup 6 0x1aec79887450b7e17242b7857b142e1a946fb84b50976404c20088f11afe0bdc6a047459d1e3a543478e8f088a034c79886670cc60c740ed90390522084c001800f0e8a0ad453e4745863e3a3c22a84451c323b0c0a4818503350c8607d811107690bd634786bb147615bc17a87451d1e3cc41908a43144240e451c432194760c8415186410a3e0b0253fc005002a0512520c003001e051251dc3210e8a1a3c35284bb1e623a3c35d82f50d4212d43208a411442198c51c81a5142e402c81c80131fda100c51d4a419442404c50b8a388cef118c1ec867694730be45204a178cce076a17ac2f51472285c53f4a8b8bea383250bc68f0d761d1418e905f15161f5450b4a8b9d1e1a3c35d86671c3217e42ad8a1894ff28e43a283211d1e199c34786bb1c321a843208a21063a29fc148829720b62862510c1a70af628841184a7f8e8a1a3c35284bb01721aec7988c4920be2a2a51cc7450d1e1aec7988a390d4a12ec82f8a7f01723124545c8d305920be46a44a7f8e8a0c7451c83210d421904148896703ea07dc0f58cfd038a00cc6044a39863a1d14747868f0d7615bc53f8291147129fe151868f0d761d1418e856f0bf20c8474786670cc6112426385d1053a29f42d6905909760db4250818b002e00647f64a399472259c0fa81eb19ed29f60de86410581290e00880131d2928e628f905503891d1634787450d4a28e411c831c94830bd46844a3d850a0c7251dc8f105ea365a3a2c745063a08d451cc2f505f2355251bc24306391d1619082a30e8a1a74160474585460c84747868f0d761a84320874520aa15ec1268037057d1d1634786bb0e8a092412788d18af63d22448c89b11020f24448474586421a8432082a30e8a1a3c35d8e8f050a0a3414588d1049a15ec2ea8a2180323a52468cf311d1e199c0ed83210d42190425d84b50cc61a3c35d8dc9016e00640448fed11a1287e22c8f4e91a323c42008d591a66099c63f47458976005c00481a3034e3bac34e8249049a0a2c05b4321864212ec25a84b90d1e1aec70c87450b8e402c18e828d052e259c38eca3f11a229045218a3b147a28e4062871c8e8b0c8425d8f310e8a0c74142829120a6212651b88d114760c1481447458e8a3a3c3338e1920b6212450cc2f5142f0be46a848499c3221245458a210a8e29fa429c6dd0eb921264248a1f0a9229f2424c5450a8628623a2c31d064212d4251868f0d763a3c3278e191e62417c142828d109119e623187450cf121465348a170a8a299a424c9991352269c4d2877712d1205e05180f48eef0bac6b043218d1e1aec3528321063a08e482f43219d1e1a3c35d86a50ade111470c8ec101a6416422484c706423bc400c833103161282190c3211d1e1a3c35d86a50ade111470c8ec101a6415435186671e62005c0d187771056214c3d4859f0b52214405b8849048e028c1428e0d102e15141828c4686430c84145831c86433a3c34786bb0d4a15bc2228e191d82034c82c866708a211242638f270d1e1aec352856f1c323b047478321032220ac7864f278bf216b42e883eb06da128479383b4a0cb0f9c26c5063832a3c3a830c5230385416e3ea855c9de33a3c222868f0d76386476086a501a63bc2829ce8f089211143478e19098e02e425d905b1d813c36222868f09723c34069c4b90c7e034c2104f0d9e1a006482942ff85fe32f282fc57b045d41760e68d26a05f01c400f4f0d89721a3c74a863f205e1a7a6b0c4630a8a3c342674d0f9ac2094c1328d0e9ac335841288d1ca0a7111482a90591d2a004c829505b811e409405a502f888a40bc210851d20b10e260c58388a0b3006c00e8e94a0af147c0e150558012002c74a50538286007c1968422a0a3118c2674f0b9e16133a738c68f097239c2827c3a908f61332826c4a70999412e25383d90999412604480b6a08f023405b504588ca0f8403084d31cc23dc2821c60f075e181a820c03d085140fe4d48653133140f601e8041084540ee27984f90ba140e60f086670a721afa81bce6b1e173c2c3a84e718d4a39c43514f1f8e4e397c78f50358eea17ba374c46b0dd13c7e2358f1f1b6140ce24183a49e3f3c7c0b6502f884240bc72a50319b661a9230cc2af0c32185c35c502f807e050a7f1cf1d1fc540b670881e0a0570dcc00f502981463122813c25504c632ea812c0370076108a7afc5bd06920d9c7af86b4a0473c743524e718d1e3ca4738502180ea01bc00f479180721e42363c1530d8d3d6e19a84a507021c947ad501f8d1a155a80ec0930ba940666d88e1d1cd526864cf83c113413d8609884a508ca3d82807c4f70c953fde7328a009b6b15bc6da4ff5897616a43524ff188b23eb27f7c1530efd3fa601780b69f3b0d9c1d44f9584923e4e1278f49811a08ca7a2c4a90ec53bce2cf86a49d8712d4760ce8f0d1e198c3518ff70d4936ae1ea8367069236aa6dec4b31b793a5e1f784de8e2f12cc38b4e698262321a718c54319a938a62cf86a09b7b0fd426f4c4b89ee16b21c2c4ab066a0e1254cc6970d7d24ce39983a89263167c127412182420582497c03d1257148c0e44929860a0c2454c49278b3e09221a2c03f068911f623e84ce924b1acc72084cc915b14c429784568fb322b43ec846308d6119c4a248ad88b2117c22d89448fb325442328adc8fab145480c45578aae) (q (ReplayFast.packedGroup 6 0x116480147af96fe06d4263897f0d1a130c4bb84c512e60f3c25484d10ea2094c12b87ae8f6309545bf47af9c7e1ac23d6c5390bad1e9612d8b5e8e8b011c066471d836a2c2c11d8241168e2d2412b8b4f169209541288b1d168a14e46f446f1804e06b235dc4c50126014406a46798cf22e745c281fd16ad19fe23b86868cf319e45c6820116a919e60fc820716b105d65c38b6d04da2e3a090c175024119de2de86b08c3311d40ca81828bf3115435b86b90a720b640f0456d8ada2ae41e38aca8b330f642cc45e587860f2455b4599879a0f7c55a456d87820f4c55f45678ade16aa295c46f097218d421045038b8a0d341d944a3896e0db41f4859906720e4a216c4bb1f3110ae28b8035068502f623b813f1cae02f421343af883a1bc4758438588b60e121c4c5130a3619fa190c461078e133217ac5030a550b2e1e685b705961ab42168437099a3ea41d242cb8f321e6c39b8e09074a10ac266423d88c20f7c2ab42319f2608ba05ec66102b61a140c280351e7d00862ba851f047a16b2000cf311c321a3c7478663017a0084276801d0016000435286a1097212d425d864b0462402c18e828d052e071415a82f5057d08c67478e1900021a8405e80210d1e1a9430e84bb096a004c333864f1e6208c40ef905b0946002c00c831d06420a2c05b83af0596217c44588250bca1eca165c019001602dc1c4881b1046207c16587a48713006400580b7071221743d688590a8a19e21c4c019001602dc3bb82eb11120e243d843af9136227442d88210a8a0bac0e68d248643128c41d883d1062259c3bb8838846302f40108e8f0d1e000435284f90032199c35d85d10976404c25a83310026114411842f5825a20d441b88391fe21e9a000c68f0d763a3c3338001097602f401084ed09f20c842d684b50662006400984510ba20c741458231819610141da40019d1e11141189063000202f401083310d1e160c00584f9003213b400986bb0b5e199c2288e191e620c7c18e819104f217e405b85ad147a077c54585d101960ed41de82f510ba228c44488230f620bac1c4c0a3039a30b217ac019001602dc40582f510b6221c41087af014615141758c428463000405e80211d1e002c27c801d09da198c70c8f31056a08c476083210b5a28dc0a282be86431a3c35d85f9063908c605e80211d1e1a3c27c8e8d1e19000605e802109f200642d482310b521a3c26380bd00423a3c2248583003a00641c4868f1c7a02f40108331065a0e541de800085eb118c19084d285631dd43ab4001817a0084747868f003a1aec2d78663088a3864798883b107a0bd4158831f063a3a3413c8001106e418c22e84ad10721334190d0350ead0bd617a8d4705ee361205ec3af06423a3c3338e19050a0a3482d80bc8643159c0d381a30012005c190456785ea0a2c0d381a50352343c69f8d0704b234da1d7c1a905ea36147988305105d0c8612482470b5202da05ec2f5034e06a40d181a5064202f46738cf304ca3372190cf3110320c140d482f51b0902f619081a7034a06a40f580bc8643069c0d481a506410a7628e85210d4104461e98f5a80430c743a282f51d1e199c331864f0d1e386479885670faa0084088856d053a36cc142828b0d4a1a8430e86410a460ebc33b86191436233433cc0a318a119de6908c2f1b5206346484619896a128c30c81cd14cd186630c81cd14d118660e68a6514c20f6433c81e71a09179605181cd18650b2e051867718660b2c62443af85ea3cc430c8969075e30d466e43af83d607d4678429d8d1e159c2b683af053915b625d85a30d490ebe2b3868f1d1e11140698a21063d0c866a18d2104ca360214ec5670042044474786631e620a747988848853b1904350851f14720a72088c68f1d1e111406986bb1c3238f42e3900b0bf20a3414b89670d4a1a8425a86410e3902f668e82f71a0d008634780211c7a0a3405e40218d1e3a3c2b387d50a0213a43a286670cc6114435d81110d4a1a8424586410a460c84142828b046e174401083af1e62186417a8d471e62186417a8d2304ce31ba010c2f51e621a3c35286190976122c74784511c320ed446980891486008467a8851036628ec17b86fb0ada360436485e490a334f469f8d071a860b2c428411189d216946da851b01721a8c07d811109160ed42e84a3994fa285e1628579824a0ad2190ce8f0cce114434786bb20a60a5c19085d08acf1d1417a8e8f0cce198c34786bb1c323cc474a8fed1c8e159c2b7857b0d4a1a8425c84b5097615e42ae8a1714720ad418f8015000e2884521c29d016e093251cca17147228ec604850b004e06cc37d86c90b160dec1fd88d29473285c51c88d31b1628ec28185e50ed61bdc60481af148630d61008d1a981333cc17b8ce6948707ac0d74a3b9b060bdc6a245e58a0617942c24a398802044462082f71869285e47d831f142e2886145819102a1285e20088f111a735fc68f82651a8115e674786631c321a3c35d8e950ade1a9425c86a10c9612ec25a848f1c8e3fb43a2845108aa1114798828505220c7c2bc82bd043206140a84579863e02e42bd8579142e234c15f8a2102760542469c4010af60ad400a8db911e228e405c8d4b186e342c6a782cb11a528e617b8d2904ce31ca510c2bf02a204d40688f58942f054403880d100ad1d1617a8e8f0d1e) (ReplayFast.packedGroup 6 0x12c28781ff0bbf09bc5b7450f84de2bd21bdc1e30a1e2e8211bc4c5098e0a342e9828b03c608d411c823706f62e845ad850f840207fc5df808516050dee5ae84c50986143c5cf8b130ad2142c01381b30df61b242c5837706f610045cd450f83c61314261820103fe143c02581dd0a662c545de80270ad2142c0d986fb0d92162c1bb837b08022eca287c4c509862bb458080270ad2142c0d986fb0d92162c1bb837b08022bf2280c1e3164e2c7c10081ff165e021457743a1871e008c26284c707420a342e985008a0f2c7418c8b2a8a0314042838b3116d2099c5bc45078a0e09d41348b228a0f2c841378b5e8a0308d42808b6b04ea2c9c0f38b1e8a032da45d081e716b50e861c78023164a2e145b081f5171a09d41338b8f0f5e2db21c7c023098a02fc068828b170a0e3c5b081f30741113e02881d88857124c2638f8d062d0e3e0f184c5071e2c940688de90a662e345c2820b07432bdc07f8b48871f078c1c783a1165e14cc0ee804b164e081457743a1840e2c9a1c7c1e3098a03446f48533071e03fc5a6820716950e3e1d0838f15fd0e86104820517390e3e103820915f109ce018807e835f19e41c78273170a079c0ff81ae871f19e40f18b5516ae07b41028b53010a2bc2139c1e303ca07e40fd8b63010a2be20d7c1e30cf22d840428af682eb012c0ee40fd8096076207dc1e317262e94102820703da2c1c5e08b6b010b012c033c53303b900ae24984871de5008e015808500ce124c2438023057a1a8c4be4023804606345a1402b80ce00ac07e84c505160c6406888b302ea2c72042c023013a093c1238dd100460274123824f00ce1314263808501f62f242e988190bb21ec437886f50dfa2e4c06d828281f70274127808504c62e4a042cb1f164a1bc437a86fd035e03a407d8b2d165e09cc0428b3084e7131426385f70ba506be26284c7050617642e98b310b760e3a033c0fd004602740da8719050a091c13981af00ce2cca07dc4c50986035c0748b2d0c02100a042c5e10506035c280406780ce098c5e44067810a2d7437886f90da21b5c013809d098a130c5c7827516c20e841148af701b2010c052806706ee058c5a4819b01f6046a1d0cb8f004e085c5c684c3031a2d2459c81790742066c1a2c1150c1906be35d8093035e088207dc60107f500ae07e8023013a00ac0da8719050a091c18d8273068a024c283402b81fa00ac22784c5098e03ec595817512e625fc45985bd05162ea45c38819085503ee26280d101260a2c2ea80fb1751113e263826d861225fa0bac4c5018a25ca015c0fd098a131c015828b051a03442e9817504c22c8c13b8b7884c309b41358b3082eb13140688b71165609bc5d4402b80460274125817504c200ac5b84261898a131c129825904c22d7c6e78b7882eb13142638b8716da09940ba8dcf16c11136226844f05c20aa41558de68a0f131435d822101fe1d121d0c085098a130c28380a506ee066c08a8b890bbe15b41d08ad88a0f130c06b819a868b03ec1a24273904a206411140fb81f6098413940fb81f62e1a1a2cb311752097c5c740fd92da008c04e80fd16a20d14143824f098a131c26189cf138e270c4e689310b5227244e083cd094e13443a887331b5626fa215c25b16c90e3e2dc8a2c868b130c0cf41b183ba004c27f40fd836a25b207dc26304ba2cac35d8b6481ef0c244e740478a720772015c257098a131c5d482511b9e2d92011c0fb0056131401180d701be20ba011c0fb0056208c01181ad0dea1bf426284c7008e174c2ec8282808f03f45e4402b81fa03ec13c871d098a00ac124824701ee022402380d515ea01441288af281ef131426380f71b9e06c45918251164106c612a87a481ef2de412a8b30808f131407b402b81fa03ec015823f162e2bb426284c71b9e2c3412d8b090126011a015c0fd01f609e4411871d098a130c127808d00561bd437e88d116062f0c0d78b31036217642f38bb70216100a0d8c25b16d209e42628283018a25cc10b860713e106be2628047808e03520d0c4c5098e174a07ec0fb104620ec07e838e805706840d881ad035e1a2401585070a1610aa07ec23f068a13141318b3301a2035c07e82830bc617745da4501898a20ba1c7c0fb1076131412b825d04c62d7c5918051011203521a2c1a10dfe1bdc0d881ad035e008c01585010a0e143c285842b047e095c5b98b3716f60e3c20f8344885710ac5de483b81f609e438e824704ba098c58686bb161103ee5c980fb046e2c6a07dcb9301f62eb426284c710620a2c146831901a239f441ccb7f04de2cca418c4c7062903de07b80d081f71c7407d8831047208dc18484c712fe1c644e7483181f62c3c04685d5171e09ce1398b610d7609dc59240fb972603ec1368b7e88572c0459f8bc5175e107c21540fb81f62dfc13584c5098e174c147882f81a22cca07dc4c5162e2de41358b3101f60342412c4c5098e17d42e948238e3a2d7240fc59509fd206626284c70f591ec65a9825b16a91eb62bd87ac8f5f1314263857b0a5a175a38ec71d04762c6a38ecb1b048a090438e8b7f036a124c24387af05721a9c4be47af85f22e0238ec71d0f621ebc40c81b5098a25cc459810f016203e44b883c1165920663d787b10e3a06d426284c31456233c08780b101f228a459683bf144d02f631e80bc8f67)))) (q (q (ReplayFast.packedGroup 6 0x1cfa365c0d118b514462dd86ca836714440d9405180a2032a5b8c33516e22f125e7d025016d135e26b85c707da122c24683b308a21ada5e2c3bf1f8d2f0e23a84da86730ce442c46cb8be21b2c1d5472387aa1c8a5b8cb7117851c8e25583350a861c8a1d3c367074d2f0e22e84ab08312f0661f8c0701b231aa5dec78d03090cf628e833c8e47119c3914bb582b606125d9c6410c5e13fa5d7c29d1b3d2ea61f68f3a973b11747f3478387aa3b923a0cde3173a0d02391c4190e8236fc39187831e6d2e962bf8374874f0f141d34ba18a86102a5cfc46d1bf92e7628e824894bf0bb452f4a8b87ba09fc5454b9b88da40945a244d78b8e0fb438f84d709b12e3e72386b6971b16ec6424b878cd21ada5c2c1d305c52e06289855a80df06d4143806e96f70b1428d886896f318fc2d286a696ef1a3c7794b738456091a5b8c7370e81121639b848496df0d9c399870f086310c47314b6d80722c225b4c1e1069a14e41dd4b658a72089a34cc4fd09f20cc434c4b6389da13cc2ad4b61915a156a5afc2211bea08a241dc4f3065e13e4198883a96bb05d40c34b5b82b60b925acc2850649149602085248bef17dc35b4b57866a01946094b5581022fba14ec29d06792d4e715905a96a300f40e34b4f807a2c325a6c1b50589285e50b82c0969702240654b49824a0aca593c543164d227644e8de310b12d1e0ec81db00a638425a2c46d1bfa3d5c2f14b438f1a0d0259fc781167338fc46a4b37813208ca275c4eb189501be03781d104412cce0d181a7048d2cc63218f4a965f111422382e2965708a411085331b6d2c9e13f8170964b06d438c4b238a3e071a590c5750b552c7e2ba8232963b0a341924aff888e11141718a3715fd2c6e1868f408c8f13a427b864682bb0b74172815d05652c5e58b82489597088c5658228962f13a41184b158cd21af2589c441094124ce1b380c512652c3e1e0904c961b147c0e44b0b818e3efa584c523038d2c1e17686530e4e1c0c6d882cd0c3a0a8c1614b03869e0eea33dc68f0d49072e0e5867a96030924349823095ff074400f4af395e608a257ec28d06392be6186831c8aaf0c242ab4af78a7e193c33a45918b2213fa57ac6d7036a2bce7d2807c95e30c3418f4aef836a088a576c04b00fd2a661e983351b8213322b3c51b0ace2a642d54acb8096078255fc4e9201d2ad60d182be8cf711ac0b7867b00b214fc11341bd837a0b12545c5bb15161b2c2f74a8b8b763e7253ec003000a032a4b9c367069225ca534c1b50441299e197840f08ad298625384ca94a7029c056801e830311c409b8180948713a427785609477056402b4a39984a2f3c0f78c26946f06a40d282e2945b112420882b305c528ae2218edc9453356417c8d88944f101c255871a8e7b1cf41ae4a1f82b63eca3f3c2c5057e185415a47e58fca1f9c00f4a1b901e204c00f49738ca21a342db8fa08edb12ac3b647778ca61dda497c46b14a523662358f7e812b122c04a48d788b638d22b6c5990ad917961e685e491ab19646eb48d3894a287a205c46b1ded0dae2358f70823f102c08f432b86560daa20fc521083d17e625990648243014c2fc404980920482468c4731dcd233e11c8748919b11642528f5c8bc711b42f148a388ea418a44ec2bd125d226e25a8f668c33056c30c488b8b6e40cc358488987720edc1a7902a910f132c1ef87570eea17ca1d2c3c706920e921d8c4a1012b02541d8437f86ce0dfa434c2c5057e185432342cb8d1a0b2a42fc6370d4121760ee82e290b701e42af485988da12c421048518cba19fa424c32d09fa13b42388423084204fc32446998d32128241ec651203d20ee2e783ba905f08640e2449f893e1a923e4c7c90a861f0a412c2930ab2089a411c28b064920660058019016a02ec0a5c3f702951ec6263840f065e1b9633486e48f5f0fa40a5c32d0662052a3a2c3f10e891e961968331097616741cd474586620cbc800471d88ee3c0237cc21b1dbd1bd623784228de311dc207832f0cc21b960ad84568daf06d414282288da318dc35dc4771dcd1a5612186a08d1321a419a886e8cf306d416045e7818e0dcc1da437b9ae634bc0f781e518220dec67f45e38962108a20fc41f06851786296857709fd177e239865d0d2916b623a8e208a1f130c4c74507898a130c283850f14aa0f2c526450f879e0f845254507898a130c46c88d7078e2352280c46b0dca3bda24ac4c5089b000c00280d48857086c0e243a18612265a1c7c53303b50446233811086f7146410e8033038903ee10b80fa84c313bc2d641df8a66077a11bc9c5066a26fa0d8c1b1170a2d540f38b60836306c45a981f916c506c60f681e516ad03ee299804b03bd008e01181b104f203ea0d8c1b1106206c45d684c701ed082e29c81da83632e4c1d081a5071e008c0f184c5092a1244263828b051a174c11b837b04c22e845ad81bf048206c404d8bbf04162c0c02581d903ba01ec279801f025704d409541b18046078c29981dd0026003400181db098a131c2e981a5092612440e082430aba160472581b108561132130c38f0742008c11b84c5098e0a342e9850116460984283450180460e8411b827704de2dc418c8b4686f7008c11b84c5098e0a342e981ab0a020dec28785df040209bc5bb450f80461314263828d0ba60dec0f1853303ba) (q (ReplayFast.packedGroup 6 0x29341e08a489e930ed42eb4dc589421a3c6e24cb388e2108262bccb304ce315a7a0c2151cfd20be019882e9e7b00d47f54f3780824102794c66905c90f2e1a483cb07551c0e3818ed49e4f1a447c64f21864216f43a887331c7e3c7e7c583a4829f053c8284f198d1e3a32789c68f1be53c460cb8dca9e1b065c26e4d09895a34221d7c13108be0eba6bfc63d1afd3b06017807d1d7f003405b435f895a04c40c7416986be04b40b4816b0ce60592670c1931c59320632f865b1b6531ee03b818498f318f46fb4b8f8c6a2e3a078c0f109a131de1848f7497c312ec2d48f9e96a3148c5a841e98352069416e41ab835633840fb81e8835706ac10181e886b30f2c1ac85ff18ee31ea1accc8118f20d645f04c7797be0d6463b45138a2616aa722c157026a391275ecf19099d10764848dab131a04c4256846b0ca21aac75e898f096a137c19283bd130e09e475a87950f3236fc3ba841d0eda18744c486a10e2e0f9c2c189911dca17ba75ecebd121136ae4848f0d131e26047358ebf0ea238fc746868b0d1e265c6d5898318ce264c760831e9e1b14744c04ebf9e1a265c0a88f111306319c4c98651121211ac28e898f09523afa28ec64318963cec42c86a102820d0628e838b06813c4648481511e1a265c6d5c98102a612e43ed87d71cca1e5c3cd8e091cd6263c761846d1b56264a786c1510d1e3c0e74689809c77151471d4ef990be1a0419285832029022e04580b69def267419a89a29de310441594273809609ca288c0c50a21312672d8c488dcb131c3724ee59dca27dc2dd8a0e9dcb16f42dc89f09dbb11d40c98a1e971f11bc25c852e96a71a3c5a946718b2e19c235dc67f0a2a1aea356c5bd018a3e2435645f7896a17da354c68f096a15f435286a90c5e3ca45c74ed182b60b82764c30b1b193b161ec84d09d8711cc25a885f0c6e39f42974ec186063dda759c52d0b9e13a42ae461988ee056c33084c30b6a065430c8e4b0cfe06246ff84890a2a22b417182170abd3ab65d58b471a593aa623b8ec896732ce43a84e9f8b3e217a2fbc5f711351b3630e857c80ab01540ee45f78d1e19742fb8e490d3d14be35186810d0614bc78e416d82a60bb40b6452187e6167425a86a50d421b3424d85209d2319443468d969d0f1e3466e4e8389621e345a24e7d8c7639d628986809cb302ac059801e9caf0f048268dd70ea1139619484e49ca7197435e43438a2e0d0a1cec5a107393946006800500f5393e06b806116a9392e0ca8ea08307060c7f0817e85ff0bfc6674093800a024a71acb1f049d024e0498b229c43175430549a1934226926f4c1911045214e6f480f190a603c270ec4630a86132c70e867494cb00cc28c81c6943b29940e68a1c9c33194434683090479383630a82ae96a30af45a84dfd812608ca21cc06307ae305a0b2c469087205941b04df788e23b126fac6431e05134e23184d28aa7197c32d84ff1c4a154a67cc5c71f6d1bd61d983b7069e032a326c4770d05192632686f50c9133ae6758cf903e2337a394ce110e5115f63478e50845f15f41174de9894e0f6c2684dd7897e129c7e846bf8cd21afa1d4c3ab075210dc7c54dd19aa223526e7c65d1f8937260c88a1e9b8304b40b3835e9b73056c3308a36966f3924621478b8022005c06546398c7211bc3c54095893a025220cc45908311db622d876c8aff15fc59b4db788ce3f726dac4671fb136ae1768f1e9b5311a473a44a581c2393a1cbc4a5072d0ebe25683ae9b3f119c7544d97877e3d7a6c5c4671fad362622f8f3c8b030dbc2c04c6788de319a6c1c2b90c2a1932633c6351c45307e1e684d09647092c5918246982b197c3434b03983e039463345958b2a173a54fc36d16052a6e54d8c15153d2a6e1ef8a9a82df017c0b74d7f88de395a6b9c66105821a043418519088e0b8c7298e7e9aa33f543cd416f85d205ba290c5210725297e0098019065e032c1da45538aa61a0249bca5f126d11f6231847c9a9f0cd47434d4b881e40326a2c179044d350e1cd839d06da100a6a0c4ed09fa192a69fc4110c952ad60d48ab48833129420c473f8826104415a4347898a3ab219dc33b084502fe05f85af068e3eba33ec4630a861e241ef87550e7e19f269ec5af0bdd34de1778d609a63016436b4d2f80c23daa694c06306c1348e334830d0d793406087810d0c1d1d3e1a6874e99eb12ec7484c1587be33d20f4cc151a0207a469848878a86221a690ce9f08392a6e1e68a9a82e309f40b84d1f869a115a68ece591c8d32463468c909a3711147d54d0f8a8a3be2685c68f18863c4c35b4d09826210724b9c3d512e5341e1bc8a2699ff0f546d585b706ce0d2439a8fa1090210f267bcde3085133d61e38aa699e738ac5c08db70d3d253619a894c883f00fc20f405783a2015a3c4c3df09a511f63c0847d0f1133c61138e530441339e2a18f2099bb108c7ab8e549923194478843eb897602c42d483ea88fb38fc704847c98df0ac42f84c51896a3a0a625c643173d31267f686be988f190c7594b3189722cc2621c68f1da1310602c812d02fd30de2d0828f049d30d628e851b084130ce01b8144985f06d4143824e85ff0bfc6624c2d9c120c82612c4671f7511f623e8f76872b3ef41ca4c1380f20a1c0c38229044205640124c09968e073465b43eb86da0fac1cc473f825a) (ReplayFast.packedGroup 6 0x1e7c3d58845061a348c02d903a8f57002c00e87ab1c2e050a422c1df0f72211409887fa908b077c005801d028a13f415a8ca103be002c00e814509f20064437823310e6211417c886490e7007427e82b505f20b0c432863710c121be279801303c1219664482c9192d1eae32e84c7065a11bc211848d1eed1e7e3cf800b003a066c3d58e1711820514734468983be1f0426a88730fee219419683c70d1214ac43d437b86f61fba376c751161d1a264378465065a04c43bd88cd11a60274344861d10f62f844c246b59c7e10ec35a437b8f461aac27984f90bae006411987f70b7a0c2400980d50dda0dec4408c7518ca0c6463482f904a231b41698c60910313e400c82331abe099c12a87db051635bc68b82d305f2358a376c4f9003208cc279801303c20c5c63a8d2b04ce354a1bdc5bd09f200641198c59204e1f6c1458cc083bf1354410888106f61fdc0ef87ff0f4620541e7889083bf1fbc0ef837b11261bb244fc2f91989224e00584f900321b447db868f046640ec71e8dcf051a02dc59141df90a22204163837b09aa0cb441f852b0da23edc347903b1c7a373c2fe85fb03be213a448cd511cc922061bd847709aa1fdc27c840f065e006427980131102224c37286f10cc23f1406682330bae100c44f8891078e0f3c1e688f4913f2edc596826f16e922061bd88811127002c00e801900261f92440c477001613cc009815b0cc2388c03f81dd1eea06121bdc7ef06f606441928297100521fe23b86611c862d747ba8e22904312a4256889286f70dec254887e86f7208426a837b114121fe6148751183e1fda410cc290ea2135427c84f30bb21fdc3f786ab0b6e173441084a9079a1ecc265832d10fe14ac4414821832220844278935113d20862ec847709e613b43788dc91042157c4408547177d0dee3f785d906f530a678285d90fde20541bdc19109e613b41bd885097d308140f98d1889ab1fbc26a8a1b91461bb6005801d0032004c50d44d59ce61fec3fb87ef17d21ee41b38377001639cc00e8145098612fc00c8407095637140cb80b70f4604c41e280a31d6230a437684d50e1e1a2c6a54dc588e6002c00e801900263c3c50d4be99ce61fec3dc87f70fde39cc733800b003a05142618331081e006427980130fea12cc76f807d03161e8c6a588030fe204c47af868f00c2371440a85b717d1399e23981971cce1fd27bbcb1b1eb53d7e76f84b308e6130c207801d0032062c34c865d1eb640ec6914ef98d1a22a2777c32d112a14ac4524edf88e61d6a750c32d113214ac4544893865a227c29588929ce70cb4005801d0bc6216431e8142884f11bc31e8426909312c44244e418d1e352a0a7c651029d37c62388e7294cf130c2398a6694cb08745324dbd8932124c22b4487890e12244564d9788c23bba6c1c82905de1f3224fc48f093d2aae2dd8aaa9ac312e421045918b361642652c4a91ac210ec3bf4c4d994a06346264cff8a46360a417c235105d2cfe31b8ef894bb369c1234a5b8952291e3468f77148b3904828498b9ebe0cb429549358c6e217c4118e9b064a39f434084eb052210ac46dceeb1dbd1e9e2d0860a8e2f07e468c45ff967e343a012c221004a08a21a3c4bb068d17ae19083490bd50a5614a85590c1d14762538e650f3638241e084d0868314ac31a803f06821a821c2c0a3070910764ca8f8d0a3a10740b18d971be114767bf841d8a3a265425a89871c5a10746288993130626443d384670ca636f44c485ff132e13044c38ea109be24241f7815319fe262a2ffce2d096a33cc66a441d932a107423a8f0e883b265428e8985096a261c71685ff0e2e107446d471799e61e9c66a45ff930a3c3c2228e2d096a1c7c38b80b9185610745228e7b01a2417c2ff48db94ba291c46d89350dd2296a28ec9950a3a3e744cb4cf38d1e33ca7cecf3113093e6e2398f009f3301343c6807a9f270d241e485b720663e1a793c1e71acd36ae3178f268a3b26546d5851d12113e364848dab91462612526c61d1a1114764ca8163130a293428e81511c5a058c20e4a4d930a058c6cb84dd02c629346d5441d883a264a7c5c473198719847e145ff896a137c65e8c5b04de095466c85ff19853e2600281c89eff065c4c2435782a6194c205835706d51b1e17686c69ce704fc2134e4b827e35fa359c6590d6536ae0a38c869b2f36ac4ca4b9f8cb20c2c6cb483788d239ca41ac4b31c9520ce81e892a8f4f264480d89928e5337bc394473d88b60cd41df83490e790dee2af82910649085e79d8b9f10b2145c01f8f3f07e6157a0efc967002620dc41a87a71066077c1ed833506f50216171821701093dd60ad8dff05c52d760ad8b5c8a9b197c2a68686885715e415a82c5000e10aa37cc6f9058113ae3488df309d532c65f680fd1961180e31b86029ee313c433582b305c13dae0188f9a9ebf12e423786351d9d180e30183249ebb064474d4f5b802600740b08a669eb30c341724f4f9a4a07f46884e538cba394c7fe86b89e97131c1058b4709323ed20b7c46502a605ba35ec1db041614ec35e466783b6082c3338e7a9a97006400e818b1a95235e032813111ad1e3e1ed878e9d2f415c83086a09b5736ac0a846d9832e3a5a079c46500be09ec1e780c501e61b6436d87330eae413a528c3f31e7529360988a3e949329241e38a509493))) (q (q (ReplayFast.packedGroup 6 0x98c60d43c1878232d412b8cae878309741288cba814312b40508133031d0eae0da8dd2870312d426f8f8f06f711d40cc4327888a39ea191c7350f2e3e4a17ac421057a108a0a5c0c5190904461b384bf144d03362308bc50e661bb205ac5b71e3d01ee0c8832280b7016c40587f70fde02d4231800b003a12a406683cd099a1d443a987551c7e36fc72f80f302220bd43dc807b028a1fec0988d090c3a110442b8841058a06d44148d83194901ee05a84a90fee01ec23180cd079a13343a88e3f01e60bd43ab87750e66016c27c84f309722d8c17d85cd110a0d242a1814a85eb1fdc05a87ef00f60334088805b05e90bf61778ca485eb12a43e58855107e118c1e684cd0eaa1c845b188830a861b9c6cb8d31104d044640987f7016a03341e687ef00f6132427c84fd003a006408882f51e620bec11982b50976100451442f582221fdc3f7807b016a03342548463079a13343a88e3f01e61d54390805b0f6a21045b188850a863b4c6cb882900b21b5c42b411182221fdc03d80b5019a12a423183cd099a1d4471f80f309920fec25d82fb05ea221217dc4c71c810bd605a87f7095201ec23180cd079a13342a1834900b62d8c3a887570eea1ccc27c84f30b9a052e27c8019046616ec2f883ab04aa356a088c7ef0fee02d406683cd0322334a079c68d1f2d033603d8802816b1ffc03d87ef016a033445188a4819b01ec05a87f7001613e400e84f30f8e229426a80f3112a05142e688a7026216f465540b5816a1fec08887ef016a016c06684c3081e007400c84b109aa062c34c411181e6204a066c8a31092225a05ac8130016105400e80b5028a01ec02d87f709f213cc07985cd16c6033409887cd0f9213b2066cca91956150c2db888480f701ec3ff80cd0fde1fdc1bd811102961ee417a84c70d1e352c25c84630fea11047308b0e85eb205425483ce82231f2c73582f5111a0f0408842f5865a0e7441f411189521d4c37787550e4e1c943a8829708c6176425f832706ce1e7408883810706142417d8e5716de10cc204856905ea161433a876b0efa0d7c31242fb89f213f400e80191df20bec17e8af9056a08cc6a3411188c61d5472f87270ea20a5c25f81111bae3be457c886106ae220a088c297086a10cc0c6877f05da218457c811086f70dec3d143cf8ca241443a88e3f18ed0dee06687ef0fee18141bd87b90952118c1e784cd0eaa397c3a98dbf102611044208899149a38a2220c00b003a00640098f310ff63e8c3f2437b902612e41bd84411c822052302c4a90fee0f3c1ac437b89720cb4005801d0c0a108a088c81509523c843f840cd819a3d743f740cd80f61ffc06687ef0fee1e8c08883030fea204c3d28afd103104461e7846309521fd4409837b107a2052066c07b0fee1e8c3f887ff0146044440987fb00f61fdc19684710972108c09687a3078a1ffc05186c480f701ec05aca1b0fdd01ee3f7807b032e3144409407b8f72002c009807d016a006405b87f70fea1e8c06687f100c2028c03d4605884e10822abd04b1f522f12276c5b71b491356196800b003a178c42c84278c86050a1cec3f701620e721fec40f065e11c437243598ca21a34231855683bf187446c40b5865a002c198801909661d6c1f9846d072a0e4c2d080b481e7131c34784b51a9501ee0628bcc80b70ff443d87f700b61a241e780d703be1354196800b09f20064279801300fa03cc3e1807b0f7a018c11980cf03ba031413d8bdf17ae2f545ec840304d218141ac407b80b6035c0ef800b002601f43fb8689079e01ec26a84f9003213cc1198761018a078427640f389aa077c02d807b0d12109c07980d70016004c03e87f7079e13e427e801d003213cc1198761056a0784412840314511d861868d23201640ea276c0190026033c27c84f3104a100c2e88c6318be09a463e40f38cba035c005801300fa1fdc00c87ab019e13cc00981dd09f2006411984fd003a3d6415a80c517ae2f745ea8bdb059209a4079881a884f016c06b81df0016004c03e807b0fee1a241e7865d09f2006427984ed088e109c343878f0f3e157c2fd8233019e07743d58bf70ec22ff23d5c06100be20723cfc1df00f6197421384470d0e13e4279879e8f1f1fdc1e784f909e61e3c3cfc5590ba11e3e3e180d70016004c03e84f309da157c3de85fb0f7d109e00e80131a4605821fec4d50ffe01ec7db805b01ae077c3fb800b09e6004c1fe84271e6240ec0f0807d104a1ee4253800b003a006400987e50f1e1f4a213c3cf1f6e16bc3e08dad12661d421fec7f506f71a3c26384bb1a9501ee213807b10261fd43ed82cb8b52217a03dc6890fee13540ef805b06f6129c1b382cb079e1a3425f807b0f8e3cd43a98a271ddd01ee1bb87f700b61a241e784d503be0dec06b800b00261e7c7be807b07fa1eac3de87c30f7f018c60b47ab8d1a1eaa3cfc1df00b6035c21387f70d120ddc26a837b0d1a187431e83fd0f3e1eae23283cf1772395a3cfc4a70f8a1f0c3bdc45915311a2626a87fe884f1354427885503be1efc3fb805b09aa20841e7832d0a56213479a87531b7e1bbc232835f1a1204c4758809d105a18745f0884a86f71f3445083cf08ca0cb4719875310ae1bbc2138eb10ef6223c454809d108218dc5f0405b86f6016c40a4427865a04b409884271131016e34484d503be) (ReplayFast.packedGroup 6 0x27bc4f1873d13ad0d0e56d89e715ba1cf4563425b852e3a6c0d1802b0ce236ac08281dd00320444350861d032e3cc429685d70af624640a8824b013a27e43b987430de60d7a00cc3f10c1e182c29685c109fe006419783310466223c07c824b02a1044674d8197020a00ac0ee885f0fb21a8430e8297063a0c0c6d5867103463cc402d81111c7a0fdc7e781ef8bc2182a088c4a90222291c4908a010ee636fc3a989f7161e27aa088c9e713e62c3c3a989fd1b7e1dcc088868d12c507760828e9b0b3e0542082ce9b005636ac33881a3032e12e43218df50d4238a479b8cf70e92071415b810503a63c5402d83f10ffe1fc43fa83d3145104166fa84b90c8633dc15b8671165e381206ac54f1e3900ae0d18e9b1e620a5c06a859f0056127c3508523020a340407c810f014e02b430581c70a5a08442ac84ed03ba12e47798dc309363c742eb832f111d077629181c70422068c6a08abf11f61cac2ed82e2820b0a5c74d80d50b3e111435080d704960d0c2b98b511612000c002844d020a07742ea860683bb167c12585d90bf608cc2778a4303ba319c24a81ef04b60ec4613425b85061bf4396825b079d07be51c83b10ad22f9c0f78c8c8ad308140f68be4892b12544858569031a30ea2b4c3b102ce2f4224ac18d079d113614b8100888b0454532860e86873a6c14b80d50b3e092c2bf8cf503c61a84291849f0056068c79885d901ae040408283f11bc6016c1a186070422153c2768f1d094212e40a3844505061bf439683cf031a096e226825d04b63152226cc93191e15a464a4445987e0ec60a3818d1916314c13a8c9e868715ec2fd8b650bad040608d901d0c1503560d18e9b1e620a5c79c8e97020216742cb8791161a2d3c0028007001600cc0c5844d0236035424a861b02a2103425c888108520ec422284470ede18341a182e28c37126c2818f1c889b165c74d900b052e180411382db05a6074c78a8f1d0c3618b40a841019d2e068c350892b0ede148c0058151097222043528445088e2e1478e40d5889a072458685191126181c3078101044e07440e980d510e6175a449d0571cde070c303904309ce13a42eb488f87e20ed22a9c4770a9a38942a9864c911b003c0018148910b11c44404883a06e298a440c4b91e7220cc6b04429897210a2439c4e91f112096094818a8beb15bc2fa8e0086870844737403b80760d0a13cc27901d6037c58147bd89ce3e022aec5190ab91e76186879c864f0c9c78747bb80be0ba465844d389a60a143de87bb114625f2269c873104a134c146828512f20f944be84a909a21d5c3ba8b3f16a6159466a47bd850a25da3ddc28512fa0a14146828b104a21cc26984b51e1e15f426f867b088a18bc32085a9110239ec1ff87bd0f763fb2269c82505160a1413c8883110a22cc4bf89770b720f9471b87990f361dd470485ef09a6160c4bd885f12f922161458285116625f44518881120d220e146828512f117ce1f285f2910302045f7887b80c225ba439c28b050a22ca412c28512d11bae27886ea8d73197441286b880e70644039817e884312dc237842090cb16a425d8d428fa716841ce80b107ee11041258de10afe1f4a430c2af1c1a185c32641bb80060a440dd80248b0b31042c248579cbe1a64096816c90ab051c3d582c088ab11542228119022e061a429c305135d213e23b8efe84c3139c130484d8c4e186a425c6a5097602da424c8c10dd22752422c6451ca921064788cd2907f0f7c6e0867c907b158c6cc464996a2192241dc1d305c920b60028f8285cf056c39482e690532d241714827865e016c3a280130b8e0eea40dc265196d177e18685de8a2f206c71145158a2e145421048258d1e26aa03fc00700fd20861458994903b197423988d11037145434346498ae6148c324480b88263bc22eec3e706da3e44797458782a20c922b4c5090bba15a41be85868fef06345a0420f800a08ca0d6c2230402259a0bac20f02e9009e01381f903591f9621f8b128fa712dc1cc47cd9bc62d4421047cb8512227411247c983820b02044c4e709d2173a028c08900a11f1e1f083e51571004e009801901951f1622d8e988f871f0c1ee83d911e51f0e47783e5156d1f061eb8c108f7f0c3c5c383148f732a8419a8aae8f6b003c00a80ca8f5f173c7078e028bb719942ed47ab824a05123d2cfed1f6d024e04480928b0b0f542c2479f8e4a342a0b6c46b02d91cf6255873c8f3b056c794478f88be3d8a3c4c46d1d051dfe3928b368d77197435d450b8a1637e23bdc4a70ef513b620984ec8ee7117c684471f896a1c7a21ac33108691d8641d805a812b125c04a409981322e9231cc4b70c711d163a2805a8e4b1ebc02d46ed88ce34ba34cc153160d1a261428af48c0b07a46f345cd943e304a2c2c45d1a9d13f622e8d2089f3031454544ed889628b2220c0b1186d10d652f805a886711843c4440f896a3bca204c4b11735100674983ca867717c415887b280a71dcc0f080531bdd081e32f85330cfd07de1ed885283eb12dc19d41f383e607d45f98207040a2fe20fac1f317ea34441048d2483e707cc0fa81ef03e2302a0fac1f3180207dc6b341f383da07d40f98c04840308042008ceb03da07d4676420188123d3c0fc82011a29102666f8cdb040e338a200c1e503d63c9a1e7c3cf04ba096c61043cf9862)) (q (ReplayFast.packedGroup 6 0x8144db8e37152908167358755206e2b9c182885683f324f44aa8f4512a1073e4d981f91346073c4ff41f9839607e481b8ae9059629620fcc92d0596254a0e7c4bb0d1e3b5a0e1c4bb0b5219ea0b7c9e102de2a3c0e18943039e278455690190c3a310c55741c383f2070c53841f9951e073e4a190371561072e0fc8a8683872abc31b8c4282df176425484c913c2070c46082050fb2133c3a887550e0238fc3938e5f03961c4454984c90fb212a446084cf0eaa397c39387510e02254c0a9816f15ca406482282ed0ca6102c2828305059a0b4415381cf0a961d9439886248397072c54a8ff91521072e732895515ce054c0b7830505da194c51882d10526072a102c9e1040a07f60fe89fe840b07e45428a870ff21dfa101c28d0403066c19241fd8b3a217a0fdc4a9099e1d4471f8ff68387002c0e1899483f3220c49c41f3861a11dc7ff86b880ef01dc11041f1839a0bac69341ef96721d320f5c081181907963c2868083ab24bc21d8d3682a318dc70f8150815f02a405741c9871a093a0e2c3e51ba1070e1ce8de10881054633090110c6e217c340831d05ca39f47a04111825a1a6205dc481017503ee616879a812b03ec04a410b849e091c61a8b2082030b6416d872881f7378c17a40d58e52384433640bb88fe3e8204ad03d0f9a2c2467b40538bc60e3479d40418b8a1d3a013c205040100762328ebc80333d74005c2970016040449381a30b3e092c05686a10032007408783cf01f2182c0f78afd004e2c245d985bf062d009e00582970202249c0d1859f049600741e786a10a4603e40f78f1d1de612e457e810f032e02c400c81b5052a38343258611062e3f4c4d08a28803b208c005c019052e009c7e7800b003a00e40298671038a0c9408781070081014e586892b0d41010601c82970c1a02ec113800d1e99007600c80270016007414b896700a602546bd81eb040634640208c06812b0a5c0fe81fb03ca30640208d3480a70a5c6828cef041207c45f88ce50083042c0258f4d0c19007600c8027052e0074192400b804e00640058297064a06b400e820b12ce183479681f91a0a2fc41048cee803b088c114804b1e9a0d12005c0270202006414b81a3003a148c02081c90016014c3038e9b02a212e44c58f2b0d4a3f8c18b8539074203ec6b84053852e0c9414b80271f9e0074291804103920014019858f012a1a7434d80070316014a04ac49106ea0fc430680950235014e3f2883302a1010600e82970c86161a00ec297004e3f3c350801d00823faa00ec6a10222068c0138019052e014c5a782b7007a404c19280d5045e0074746868f062d00763508597028a007468e831681ab1a8402981112026068c00c886f01aa075452083b11e29014e08886a10346009c00c829708520c9418e8681032e11e40e1886f01aa000c0ea8b0d1e2a0b0c208861700a5035600c8f4d03c214ec06a41c3852e0c9435081110346009c113822f01fe01d458682c3038607be19881ee83870a5c19280ff063a1a842cb81010032070c810809b0d461a4415a409b8916123c04d41c3855a391c18b41119d2e19c40e280030032076414b80271d2e19c40e2803303e6259a06ace7b062d009e14b8027064a068c3ea815109720ec43ed81110476070c06a854f1e2a1a9211dc1a30faa3a3459881411e3a153c0e240fb81f634b41298d0c81f7094412c8d54804f040414b825b0032035c19281510fb612e41d8820512ce08ec07f80fb0686009c6748c5d04ce3392013c0271a7631ac1338d18804f176414186ff0dee111412a8027187111160138c228687353463882671a4d081610281f901f60d0c6b481e51a4d0d0e0f38716840b33ec677820503da2fc407d8ce484b70a5c1928819020e054425c83b10476259c0ffc1f919f633bc1028bf083f307fc60681f9180d07fe0ff8ff284771f542a78221034a3c5481141dd865e0cc41d9805a81ab068c06a81c28203040474d81dd02a108be3068115044d077608084b9045d071e25587c48203006414b8325063a167c35081a7062e1d147248e7103ba08ec291825b04663a5400680051cf63d342e18bb3088a071c08085fb044d096e2cf86a10a460a5c2df8abf0c0e39ec0da8f1683bb167c14b89310462043c2df860a80330a5c00c81dd0972096c117859f16023bca117c749045e1a9212dc2970032249c3eb84ed0b1e165c14b8019124e1f6c0ee83b109fe1254276858f0b2e167414b8e9b0032249c1a18197063a1f6c0ee83b104b606b416989810c860b0212dc4ff0c0214cc12d44ed852e006449381dd0d42190c4c044958a5a14e40d6444d8c1614b430743cf821e3404296860a86870fc40ee84b906861a8435286430c7e1f6c415861a876312e4348862d0d450d0e1f881dd0fb61f5c2cb861b1e05096e12d8d591b4609a4699425b9492295452783d3149507be197888f00b5077600c8e9b052e05442cf89310492029c0878e2082230a5c71e83f71f9e16740f741058012006c0a28ab480570c2450440199d36065c7988297034600ac3388dab063a0c0c08281dd0d42217c30e80190222096c7e786070b5e0d0c50289ef13c62dc44eb4343879e2b7212dc2971d36068c01586711b5604140ee801902221a8430e885f063a0c0c0cb8f310a7e096c30583f706860ec41e7cadf159a2b447488ac08763) (ReplayFast.packedGroup 6 0xb6205dc6510b6e0c8c1a480ba86471944260854306460d246db4619813a3dca282c19503f61862218c66b10750b7e0da869883a306e4218410f88e21414752408d821e359203bc1b50b3e0a241278927011a06d403b82d303a20b7c15f46ad9fd6093a03bc1b514d201dc817469f895a12bc4f0438187da0e0234cc85516990a0e1e882828d0b3dac3c4440988da12c481280b7105a10220eec1dd1111145e33085168cdb0c3470d46658cb62132312c4ad0f1d186e2e185bf0b8e016c27f46119f6e16fc2e18cf900b638921abc46b06ad10ae21582ae82d3119c0b4460d975a3ab22fdc3e30dd9155e230855689d713ac35041ab80b206aa2fbc4b108da093c124808d179d17860478bce8bbb40f412340db81b62f8a2edc0c513e50ce6322833883eb05040fa45cd898a19ac68f458786ce161a2d3c6431699168e6d98c468b2f3c74207458f80be2fb22c3c3bf1edd15c62068f988ad3174c0628b8c8a2b18f470285150cc21a122acc40d186a15c22aac68f1d15152e1da805a8a77198470a45118b3e103c1448b0088f311e4160450b8c821f22282cfb1176913b602a82e489a30f5c0318816892b16e46be4491839a2e0c5a38d10891f1984768418780aa0b8a09dc13b091d05660ac806d030d123e0df82c489033bdc4cf447f8966177223ccee1057d015622b8e1100a9111e42a82c484b311d40c98258888b169c40f40038b3e06d4144892712623e54046884b09de000c0f080768863139c2aa8aca885304ec63d4411895a3a24717878e880339ec2c98e94879f212c12643cb8662209a1ccc4b50cf50e261c484b50c661a7a1c1ce5b1f690dd67f680d0868b377428543438a8e17c2193c5bb07490bd631b88d085c301841eb881683bf0d9c1e184af0b72130471b868d03bd0b6e2dd80c507950b660e68ed51a1d0b4600589c4859b065418f42ad88ee18dc42f8efb156a3b8c763860103b90a5633282e084c3064413041718a8a05c2130c47710be3bfc4118efb04c239f40e7c85b1a35072e0da8b25208e09220b7c159030d01ce09d80728017002c4ff88a303960064460816f13c212bc3fc87fb13f20f6c26887510eaa263471f87270b3e1a8430e89a31d522bf44fe830308c63de45008f3113660ab47928974839727ec00589ff1146072c355816f13c227e40e7879b1c1229844ea4259836a17320e5c9fb001627fc45181cb14023cc412c86d1134509660b789e111820f744d9898d04fe27e425789fd0eee25d4104c28503fb10146bc41cb8412002a0cbc0031d7d002e4ff891702de27840cb800b1182028c0e581fd13aa27b41f683d700c2313c7608c1683fb065c00588c102de278405181cb073e0d9c1e2805b0ff207f412c82cd13f90966500868d0016230432886ac83fb016c2fb81fc832f065c48b41df8f2a1e6438d87370861065e0e5816f13c2065c0ef87f90ff60b320efc1df118227ec184825883bf28040e58f31052a077a166cec3134507f625a84af1e6219ec2be85830c3a0e0c397872713fa36c44d94197896a3c4436c819713da27ec4fe897313a9065e25a86d9032e3c440fe8ad515ae2b4c55d8cf31c6107f60cb84b51e2228041938f310b5e27545e287350e4e26cc4fd8ba113f907de0cb882283d3028c0fb41cb922e27e40fe816f13c227fc4d18e6b0eae1dd4232863710be1a042c1853f03d2072c7db85af1dc627ec1ec85e883d33cc40f48e9f13190ab614981b5164a092404680b7000600bc01241fd934607f40b789e113fe002c460819b014630ac58e80b8854f13a42cd81c11f2907f648b89f903d239ac3aa8e5f0e4e1f640fe82a7000227f4181885713650a9e5728ae3132a2a4c2058d0f06d614fc6988a2e84ab097c13b85ee83f312ec31b885f0b4614ba0f2cc770b7a0314200403b889a182c01d836d03f105be12a816f13f614844ff41df9182253c5618ae100c22b8c798857d03be26da01dc60f072600ec1cc416f83ca10740b74295922e26cc42489fc82df07941bb816f14ad07960f2883504a90a0e2a18267869209fc28841e583ca070c4ff425b8a86140212cc9fd13aa094e1f18b2683cb094c4ff85a90d42187450089170bb227f44ea846b0ca2150c33a81e50f0109561bb816f13f1094e4d182cb13fd02160ad847703121984721867f0d0637fc042423b8cc21932117c4a90dc505be0b789c483f30dbc2eb416f93c207e40b742058322208c4ca416f93c205bc1028a010952053c4fe420593fe081410488c1097611dc25489fb14021fe43fd83e5112226344d985a902b63bf433086a51b7a1f542988f1c84130644411898c840b27fc23b854d09761c943fc8ecf0c6608120f9c4771b721ec40f942058e4a3da20fdcefd0ab211dc2a6887e839707ec4d9416f938a05bc0e581fd122e07a6735875103cb38fc0e7ca011c6e27ea0e5c16f13c2072c0e78a710cd221b43cf8aae839f079425481cf1562291c55641e594e22784557866109761c940f241cb839607a40fecf3113fd07a60f48e6b0ea238fc5008ff913f907a62548955029e25420e5c1cb122e39ac3a88e3f03fa2a1c34683090d6219dc2d78a81147e0fa414687a683cb3c046d58637088e28dc0f241cf86122ac20e5c30d162a1ae40f485c700b601120b7c9e102de073c0e581f993fe070c4c641cb839607e473587511c7e))))) (q (q (q (ReplayFast.packedGroup 6 0xb14160818f024a051404e80051c6a00da057c029015e0566368811d840a2322057c4c9010602ba05ac31f03360c7c510831c81073edc77d86371e6214b43ea80830abe2d6416f8075033502be464800b123e3d8473584ab132a1d5414587211cbe0c744ee830d0efe25f4054c1b500ea111a039c1f904c100a60148073010d026e45b8de91301021e25489ad029e26a2039c0730052021c50988cb141e08140c8800b0952277c265854307be1d443a987550eae1ccc6df87210eea265c145858513d612ec1f580b10b5227dc12785bb1ea20c9c1d18de10f0d021e03980290016021c04d40a59e1622e204dceb7118d021e22c820503221a34254808705160c6c181809b0ca2407c05289d91e420f4c4f883eb13c9029611e83cd07b2274c1f589d08137282c3c489da810f26444c984a91c32261a039c029001601cc50989211196283c6d781311ec21d4c50a82fd0c3a1bbc4bf899706be0a1c0da809d0e32091c16f8593041d01ce014800b1b5e1d4471f8e371ff2282a014c02900bb269c3c289ac805300a423b800b08b2017477d884f0e3a1f54327865f00e6232c31b87f909521e8c45c88c503f20c1c45f83d9203d01ce0c881ce80bb2854014800b1b5e1d4471f805d1c6e231202ec19100ba205c23b815900e639140058459095213341de80871002200c585801f03ba0dcc4ec83d313ca02bc08e83950516417c04d408780e63914043831710420c6a043c68d0952101c25e8459209613341ef8e370f2a1c6c1b28dbf077a13140c48e431b721bc474e812d1616274405485e7072e0edc4c385370b2901763468e3713e20c2433b40299032002c05a839f005236bc3a98dbf066e2482014c66f080e12a425e868d00ba3d8473587510ea61c3c3778dbf06be1894014808706f2143405286d50da61df419584e30c45017602e891a816b217c2c18efb0a7e002c05a8daf0ea61d5c6df877505620cde312899705961b62158c94b12be0f347d340b590be160c77d853f0cde101c25484bd0d1a0ac47b08e6b206e1d443a987331c7e1c3c3778dbf06be1894014808706f2143405286d50da61c543be83370c46138c32a832b0d5e02d41818151136d0ac648a891b079a16dc3d982b10bd120660058a151b5e205e3a88e3f1c6e28321c8ce1d0722221a3fdc49d076d0d8e03183628ff306a477547f189960f7c2a38c6e8fcb0bac66547db999633141648cb68f231e445b686a08d2b0af434a47bd89e21ef450b451f942e147c46d4793807202da30cc6190015030e78384ce80d709fc0f48783018603043c9806a8fb33f04389877a823f04bc08f46ad9bc61ab23ebc27f1a790aae30e86431ec20b42041c68f1f6e1a8c0418680852b0aac14a459b8b363e523e9c20b071e181a3e6c27b1ad11f2e2558f7c8c3336fc377835f0c3218923c1c3db102d1cc67c280248d7f396c35f857b0ade0922167ce6b08ca194c80c861d059d1c4e30e812d05890b3e3aa872705da102c29f82ce8a9711c438941618bb2058222dc45b0f050efe5a18f6c86ff0efc1bf43318662152a109c0d70e610256258809480af057c02b402f842600ba3e4ce81110918a632d86288ccb1a44332429392ce0a4c4c247c78f96089a3ddc2c70f751f1614787d28f87197c77447b182c6393a28ac46f0a29099e1f18266871311cc1c4426180320982152c61d0c860a9201bc1bf058a00dc12347a78b522c047fa45f384fe17ca3cfc61d0ec912ae30e863d054b3d8400541fb8d1e12aa03dc191052e07ec18b807a837704c448f407580ea06ea013c1db004d047e152811e8f1f3c1c11747899e0e132a3c2c05d00151e061778eca8c7718ec729477f80ca0f7c2a38da886770f342dd833a8edf0ba482e476d85d6363a3b3ca0d13762e844ee416987c6018439387211cbe05a22fdc83f02ce39e470e416982d217ea3b2c773001512ae3df8f4686ff0cd4255837e8eb33f9442186808e9f2ec45e3837d1631036e06d8bd28bcb2cac2f2437f86920dfa389c1791d0d079632881e48d63117c098816a82c31ac4555404f809e05822b6c56d139d179642c8229044214cc47e459993b60184463456d860e26ba0f0c61d0e2503a607180e91799039e0738c1c80cf019c02f8063128d019e47b8065115d012e025806703c202022a5c56d158a2b3c1df8ad8866316642f2432f865e0cc42a5458d889606122c4c51b1ce910062d28400840f084428c8e7e83c33bf410381e089c31624270858c8d6f0b2446e45818d6e160474a403380662c223a4c62f0c351d16476806315411d0e24687668e7b100c54f8404805f04240178aec8e630f8c3e1417d942e0aba04ac46d012905de0be817708ad18a63148e128a6b14b429a86868243131c1108025024237ba397c52d0a321582396d01d0af615fc7a44223844614e4565472987b61f1a392c52d043a1d6238bc8bb04fe27222f2c5e5157a0f5456446ff8dfe244403189068dff017c43d46fd917603144e146f7929225344a246f38b263892376c33511791b8e45e88c70a86231236cc9eb14020cd44ef45758aea15fc70382328d33244c48b8335122111a673289ba846f08dc4e041af80c211a43908e5f0d3101560d780548b0b16143b645dd8bba2c8a2f0c40d0bc11ac62dc85bd154d125613f84948d333dec41b43238b7216f454142d985d6) (q (ReplayFast.packedGroup 6 0x2fa40f181d8813f12a43a98dbf08b2106c28683330652187437787511c7e101c25e818f1f5a027404f8be113ce27944f587f30c3e1a34079870f0b623e1a05fc0bf13bd05ee254800b08b2133c3a88e3f008a38dc50940b581e207c47988991008a264c01484a901e2260c13f86530722261a057c4c90052035c0cd820f16b20114078800b015e116425484cf0eaa397c09882ab1fe21a842d4820713cd02be264802901ae066c1078b590016116425484cf0eaa1c9c3a88e3f008a246c48e817b120e02d468780ae841f002c01484c901ae066c078890902620aac64386a109d60c944678cbd03e23cc42bc889e840f27940ea897083e3002c22c84a9099e1d4471f81f08097012c0c2409b93323c2c4d640458016116425484cf008a1d4a041c4770cc208ec0ad8cc3030a012c1718dd900ff003c03f40459b7e13240788083013611dc022800b0fc61f7c2a98ec713021a4c30e8ff5040b120420c409b899203c4041804500160814264802901ae020c078804501350816098890a839f193464086a08153269c0e789ac810703c401480d700161324054820502c604c4041809a840b03c40548fb70b5e00a400584590952132410288510da214fc4d383e504fe31bc26742058106242a054c20501e200a406b84a9047a0c5c00584590992133c3b487510c3a38fc13081630c9a081c32d820f0af21a040548a17063a1f5434a86f884c3066c18f423d840a03c40058459095204b40988207862e133c3a88e3f02f6081c107c9ad1cca2662103c4770c6e3bec42f8eff058a0b0c18e87d50cb6090c215420581e200a406b800b08b212a4798820502c604c4264819b1e62002c3b48c87013618746b987ab1df6217c0a882d314fa17d465b8c5b04ea3362102c4cf0ea238fc0bd871d134e07ce71b89ac82f7248471b891a82db28344dd8a111a1e25f2090c0d701a215a44fb40bf87c212a4267875d0dba1d5439080630a8e134409087f106c202fc4f541218502401a07ac97d05d609ec24840f1935612a400584590052133c3a98dbf02da02943aa87210ea238fc409899501e20a3407a8a1103e626ec2348a15163a0a9c102897d036a1ef423c88691cb61cfc2bc817b02f2198c090420585d61f320f9ca110016116425484cf132a0a343a88e3f15f23fe450a40f5902611dc3158afd142a0c0c234868d19863bf4357897d13ba14fc21b83e11a5103c6014800b08b212a42678753132a36fc0b687570eea1d543938a0d03e6284407889bb1a1e25f40da8479036a1ef41428acb0a7e374c2f985790b0613dc7ca40f182da056c0058459095200a426787511c7e265450681f303f20c3414a879d0cda0b1c50883e50eae1dd4078828512fa38ec2d78b1481e3283413f8a1107ca116425484cf0ea61bbc4ca80a1102620346df80a50eae1dd4078876908363eb40c7861f0c4227a404e80f5056e093c2c18445110e17bc29485b309c903d630e8c9b058a19cc1038c9c81e309fc50883e508b212a426787530dde0284408880d0eae1dd43ae86dd02c604b4097818d01ea03c402c8043018a030422986c113ea2774382854319ce018c13784a504ee0bc42bf8d4883f307e450641f380520f9440984a90016116426787531b7e02943ab87750eba1b743a88e3f03e611a450a86bb10a214fc13f85f1067616bc4fa8fb50706126c1a6855113ba0eec4be80631c9907ce00584590952133c3a88e3f03e607e671b8a1483e3405c4c841cf838a26620ddc4d3064905b601484c901ae066c4ca8b590dfe2d520acc9a912161b1c4cc4147941a132c4ee41358eee25fa057c9b9121a25ac09882fc80e702a423b880300e62832054c80f0c6e1fe2052c1a9034611e204dc1470336321a022c0a5015100a6022809b005101160228029001602bc00c88c7026a3adc465868f1e62006445c88b50b3e0a3400187d303e222ca09ac019095213240cd88ab026204d44658f31039e22e209aca47023b0c0c18f40af808a00a4005811d015e232414b8af903f104760228029119212a45088a1513ba0d641e989950f8a27a2052c2ad0c6e1c7442f884f1d3e1b3c09a865b056a147a022c029008a026a019cb51006605fa04dc8b7003226aa022c0290016026c1e584c902b20414022830d015226ec0dd891f1cee1f2c4be409b88b212a404d811d1eba0294465411d899202a46d787511c7e26ec7328a148137198404d884f015f3d74464409b8992026c054c0190336180a04dc8c9132a1f144f481bb1f822772014c0290152026a014c0a90052002c4d5890b130204c40e1899f1f822672054c029015202bc46281911046264205ac30d099202d2057c00b1b5e1d5472f84c9123604c45068f31010626dc0b68a0a815302a405780290016116408e8f3100020c0c10288c7117222d40e188bf20961d443aa87010e4e0b6445981b50fb222f2102cf310322208c192829116a6264c4c18967031315143b6411d823a02a605780290016132405488c7033622ac09882fd11662d6445a40a983123cc40058205026239ac15287551cbe083c73b816d12f602a44c9420f801604c44dc898305fa02a44b542059e62002c254891d121a24240e189130eee241c0da87d9122107e60dd891f137628440e7c2ed1fdd062600584a90376247c50882fd1ec239ac4ca897d0c3a1d4c14581b50dde) (ReplayFast.packedGroup 6 0x28ca01fc6350a5639b4350803f0b523faa076c59f08da1d6c04a85f68187167c05086110d4103060e1868f098e103425c84710bc219ec2ba85dc817324144728903116214042a488f8814b06fc002846d096207d402640a1802e00240d181a7166602dc2d08248813f09ec68c874b0416113c69d8d7d04de31aa049c03f0d59019e0338bee811b24042ff88e480770fcc2d084b30075021e1c581c880f7024c065405d8616243202cc4b11e1a17e461a85f6809b2f3c085404580261d82021c08b0ab100764d58059005204fc238804d137601145088813101e010c00e840d09521d8c50a84c71eba23244ca828d01ea06d45a687e70c62003c0038157205a072c66e8aef090e164202cc04d137601145088305123e0bb47358fef02221d52026c045142200a42548059009a021a02cc045142212a4264805903362bc40434059808a284400e84a9052e027a00ec9ab008a2844231801d141a010c4f4904b0eaa1c9c0b680591376194c01484a9027e26545a6861d1c3a277202cc0451422118c00e8a0d008627a482587550e4e05b44dd89ab123e0b3c1428994803b26ac01480451422118c02189e9141a412c3a88e3f003a01340fc401d808a2844231804313d2283482587551cbe12a4264891f132a0074464819b018100760228a1108c6010c4f48a0d20961d4471f899503f20c34334891f0eaa397c39083d91026203c254828b064a01ec4be81b500ba3e542d585130ace1b5c0de8059025a05ac00e89dd0a86059203dc2ef05fa09f40c6808d1875013609f8471176a056c20684c707fa0c343ce82951c2205d416286450099017627484ef0d7d0116014805d008901ce6ff8dd900fe0612022c043005212a44f48a1500e623241ed8891008a26aa039ca15008627a4254807b135626ec81b8891123e0f647ae807280f700a429d89aa808726ac01480a1027e12dc2388423066637dc30e84c90086035c052807b142227743a683e10eaa362c4ca853f0a920a342d0897d036a1c6412480ab071a175430440a1899200a402180d7014a01ec48f8a11132a0a3405089bb208a277203dc4b700f631e410140a58952010c01480a51c9612dc6fb861d027e11c42118333142228344ee80b9028d029602180a50992035c0cd84a9123e28445068e6b0eaa265472f80c183aa06ea052c043005212a431e8d7f084204b4199891f13ba02940a3404d898e2ad418686690dca1e745da804d0a7a31241a940b987ca150c6c58754814b0f840d7875480f718e429d863d1afe3df446d862902720ad2021c029008601ec25488c91eba27742388a0d028e150c1ef87550e4e1c846da813f135501ee48f8e6b0eaa397c393875100f6010c25e88c907ee0a5c05089bb06d6102c4ee835b17720d5a050c4a9013f2be4043c14f142901ee021891f135623243a687550e4e1d9c01484b70e9a1d5472f8721141a118c33780290952277433e86e70a860f7c0b2897d052201ec362816b013a01644ca8a69185e1b5c0e98b8080f70f7c2a1867d08c617ea021c043142200a402ece171355010e0218a11142a017403d88c880bb00a448f89ab206e011629d89ba8087284450a8029096e010c63c89aa8087247c7848a0c8053002c014804508b212a426787531b7e03c402180871302167c0e186a10c3a0812014c09f00ba002c22c84a9099e1d5439387531b7e03c402180291c5218bc30e828d0b3e19c40528afd062e186c73d8af70c0d00a6005845901e2010c2548029099e1d54393805d013e028406089891fe204b405c40c18e2216744de83170d42402c30e8f2512fd02e606b80b91312002c14e834b1899027e05084a90016116401484cf0ea636fc05280f11e62010c02e87550e421c9c06b84c9102a265c714859f15fa2c7430e849f03361da4095807712fe027c4ef40a19d6e0172035cf0b1371017602e800b01e2010c022899313ce38a430e877b13b5017602280f1008612a400584590052133c3a9859d1c7a126c25d8dbf0d42187420c8333073602741c983bd1b760a943a884bd080e1a2c38783770eba1b7406b80d10bb6320c284856b0b161dac638870901da0bca021c04300ba269c0058459095200a42678753018203c400083031e621d7436e87550e4e1bbc3a88701008a1f843ee903f02b2266413f816305b202844c081c30722267c0358155023d030602289a880bb010c02e40bf8ea238fc0f940b5942607144dc409f88b20f846cf854906c5010e254800b08b200a426787531b7e02943ab8775008a03c405a80431fe21da430e86a10b0616a44f287f5013e0f943eb8400808704b405a804501e2002c25480431416053c5078f31038626dc4f280af12f22d3430e877b13b102be0f182eb039a199c6934043815e02d4021802907ca002c097813309521164267875d0dba058c02280f101ae132405f878501823cc413f80c3041209fc254896b12e21f443e78653072201aa061c27f07ca12a426787570eea1d5439381e31c76343c2a2866716a626c469a827503d103061f280d709921b642028bae817f02d407880290016116425481c30186048413f80bf12fe0a140da87a68087002c0978133025a11642548029099e1d7436e8163008a03c406b8805101205ec79880010386279c13f80a30f0607a402c8043018205fc36183190e0e30fc6b4819705e6))) (q (q (ReplayFast.packedGroup 6 0x10c50288a303762d640408066808702940438007163a010c50188a3123606ec5ac80810179010e0438b1d00862d6404085630aca03d2021c00700861aac0528087114600ac03ec25313ad010e0528087000e02a403e8a13140a3cc445189b900862472054c0a5010e001c58e8a03141e228c798891b008626da052cb1d014a02a475b8a0a815302943c78086814b001c58e80a51416283c79889b7015e06ea052c087000e2c740548f31142600a411784b90eaa036c052892081b73a044d640a9800e02a450980290d1e3a344d440a9810e001c58e80a9064a06ec142854516a63352054c007163a26f401484a90eee09fc2698cbf05da02a47408920810f021c0b18007163a231c46188c5023a036a043c127118e12a404341639196049e0038f31118e06ec05788b8822300a4078cc67062d01f658e81bb16b201f206dcf53077a05c40dd40b98e5202e2009c78b00260dd205ec2ef0b1d025604088ab012a241a05cc213158a0f5c56740a5941e05a44ef4087829e232a03ec5451db5010e0b18043037501260e387131f81010e0f182e900be07aa01dcbc101b6037c0728c22804f242c6d88998800f009c14289ab000e00ec021816b0b6a3e2c51e853b0c3a0c0c186800b123e232450a8a0d13ba1a342dc80610171010e01d8007004e26ac1428201017a044201dc0071356009c03e8a3d062e06d470b818f0fce29040d740079356008c01382850266001c03e8a3d061a010c01d840d08da12c479d808707da1e340808a68807703cc0da8031007621a432381948087009c00389ab147a01f409981b5050a010c0788030800f01f40998027135601240bd8f3b010e05040034049935604cc0bd807d0266009c4d58023050a11b42588049014a2114093407d82da04ca021c53b036a11b420684c3014a010c19c8af30bca01f45b0815f1f0901f620682c516562bcc03e815f16c1065653f823314b903c60138285064a06540da86471f2a2dec52081b8806f06d414282c501e229fc42a8c33006e2c7c59241b99f0a2caa018c2c50582215416b82d505a600c467840879e7611b40da82850eb617dc30086888093050401382851e7611b420681b50986010c19c808700922162003c4b108da06d414287e70bc6211400380871e7e0efc36b4049836a0a143448b6100922caa093c40d036a0afc3f3812716c21a220d7c2850e61063e003800f050a01f4012417b804e06d43de8285064a065456583ab14821cc2026c2af1c1a185c3414043896211b40218005009905de565855b17022c5a085c5511829010e25884c30bee010c085417597962ec420b8b4082df01c40b7416d804e0a140b5c1950649059618588b8829b09fc544412f8a7214dc0bb822681e30b1409282c0804f009c4be40b9895a04c43b98d890d6a1cea04ac6990dfe09ec6014027817204cc01388c9012a017c07885b50cc21874097800b095a04c43b98d890e76053421d8e3f14ce28dc2ef8eb5142904be23985170cc21a1c2da8195098612c429d86290ae219240ff828d063239fc0ae40f19192025402f8027017204cc0ca8a1105de11ac0978a1504f63aec2a280f1141904be1868b1b1b1a303434b82f71ca208cc6a6412180be065407ec2ef03d503c61468d68812b02e40998195123d023631e8e150d02197c10b4027817204cc0ca84c3004e0a3418c80f1011a11cc04a408d81e2009c18c8195024204bc04680fd00be303460782ef125103c60138319032a130c35e812108e619744688f5b01e21a1a090c9bb032a1dbc0b2893e804f0654013812102af0c5c18e4121832a05ac09081571ad209f448084d701a231c447281cd04c6349c1058d9082d722c449f827b1ad20bac4b04095812a05ac02f8319032a130c0b68081160a303c0ba8b4717f505d60f3826517e208d45ff416d832a07aa0b5c8e505d22e8c5a3905c812b24fc0e6860d06162482013c47302ea05b476f854d0102076c01380950a4a002c0bd805f02d607ac0f68bfa82f705ec4708b5711bd05ee0a982e908221bb445f416d82ea05b4472890105d209f46b44175916205b613d816b898635a45c88b4717d20204603408d811a04ba0b2d05d05d62472090c27b024235a417789b882af0bbc17488e2811b240c482846b0119051e1778d68825f25740b2893e82430ba46b440b5816a282a078c6b90c76385c08240b9837602e40998b1d01e204bc50a891f141a38dc2dc87951b7e048471c879f0b6904865068a1105de15146648eb3198d03c657880b9837604bc0b580b911ca017c5aa40b982d6051c078812f02ae048405c416b825e24fc0a380f1163a04bc090816512b904862618dcb08e604820b2c96112ca055617581cd11aa0c2c2ff87030f2d051e078812f09ba002c0aa81470262239402f8c8717de29042174155927e332c175893b12c211cc4688f4b0fb60ae408f40f182aa03c20acc30b141105560aa812f003a332c174895882af07343dd4155803a2a5a0a3c2e9199504be09781330a0a04cc097831f062e372c2468b1d103a2144715855e806711dc01986810d06299468d412f942204bc0998b1d059a0c0c1868a151192283412989dc82670074503412f837628443f289ba82431224604411f996e32b40f38cca822300a450340f58dfe3062079c4e90372166a04fc1e3121a073404f40f1803a) (ReplayFast.packedGroup 6 0x5c046805e802f000c009803300120a3400383190002011414284b508e6228c0268665002e18cc3ef807d0cbe1a1c6f685310096013c3528239135a0c24032860c809f126c6de83bb0f6a013a025c0591359005e1468033000e0c640008045000611cc34086a10d061f542c987df1cb900262398007096a0c7418b81c31f6e15f433d82fb1f72002429686f28027001c0018033002e004c142831903360544330847702b608ec24782e50c4e2d2402540138006005c330800718ce004c019819b08ee1c740ad823b00c23f14041854d00e6223442e40618006001c23b85171dfa36e40ad871d18ce00dc02280611fea101405c8d7900520532030c499092622b478e4017800e000c00b828d050a018431b885f1df6169412180a880cb36741348d5480c300cc00b8319050a004c0038003033611dc0308635005200ac50e860c80c30a34022800700061f7c0e7405986120c8c6ce401782ae004e01b8007000600cc79880010d1e070c32e819b0632213c430864d0cfe1aec06186651c56002400b869d080a3edc009868f1c5610d43d28dc704921c944788c171af2037c63f40178d1e1a9417d8db28013005c00480b7166500de0038003006e01647cd88b680bb0c740ae82851cfd016601b8007000601640608317008a0c741428061007e11cc02f805c80c30594465405d80ba183202fc8a3020a3b0a02ecd8d009a1adc6c2405988e612d432e82fb1dfe1ea40344037800600cc0cd80a51185000e019800700063cc402e88a3006e01840328059050a0c64509897b0612017c0408c0e80b3001c0018f3100ba00dc030806511460c7402c80af0b320204802897a80b3284c505827f092a38dc2e987950f32016436d89db05c2279a032c8a3123901864638037800e000c02e803311463cc401b828d050a0c640308065012a027c6c682ef016a25e204fc12104d9025604f897e80cb2484483891b0a8a0c2441e4061914622cc455846b05de034a01bc007000601744518f31063a0c0c03280af012a02f4030831d0606228c05e803713b23de40f2879513e21bbc02c89e50dbe3ac4005812d1896269a02cc5a907ce3cec30c4037896a0c741818651114602f47a1849504a61e542e98dbf133a02140da80370f4e0162030c00700060174451831d015e3cc4507827f13be26b403081b5180e1e9c7608ed913d502f649080bd123502be261859f081e028428880f30d42126434881b7036a192c23684d517521d6c0808597168a1a142a787c6812b025402e80071146000c7988065063a0c0c4658f790f2a36fc05788b681a7232c3718eba815f06d404287a700620b142fb88590b4a376a02cc46d00b2381204ac00700ba228c4554065800e0174451809500ca02bc2cf840f01da1a84349808100163e545a881310dfe2faa057c065000e000c798805d1146025418e8303015e25e44bf80b584a625ba057c2ef0f990196003805d1146025445982ef0102303403288bc812b22ac05780ed0a420a7404a40af920e09ec2b18d7b0a8a246a04fc05f01f901f678e903080ef11c42b9903d161232ca02ec03303360174502800700523a044d4405d8066066c00380031e620174015809f0ca201f4146859f01422bf424f86a10c3a1ffc7bc89a50f2e3a040958727001601dc22e89770cea15244eb407d9186001c798802b00fa280a04fc00700063cc4019819b14120176001800709523cc40a7802901b6001a001c00300ba02bc4dc890d013e26f418b8309063a363414282ef12d5027e01988b9000e12d426180010d1e070c5bb857d063226c44db861d01460ebc13f8c3f001611b42f040858c3a190c3b2405d810a000c01980c100ba24744638a131416027c174897b062e28f202ec0c100ba0bb405a80d306160c5c6c640d3941e1ba44ef40b59196231418588d5016a1e5a02ec0c1124222ac48d805d017b094c48840b590ae22da04fcffb06323b22042c0030066001c000868f03860c6405784b50afa103c17d867b0c3a160c2d2809f016a02f4505880713ce100427c83af13e6021400540bd85da23646b480e501be31146388197169502d60a988c705da3bd40058e8d116d027e2c1868f098e22ac3db891b1226027c13f840101460f7427c8907172235e461f89151d46065c0478245075a2da47f48220815f00cc001819a810b0ec47f64043880238ac11140038086001c4518a05136a000c0ac83171b1a28f41758976800700cc00388a3118626d4000868f038602bc18c89e312ee26940018a0304fe0f740fe4043800e02f401484a90182010c05a874d010a1d444db8f051379030618b8afc817b00cc00384c700021a3c0e183190052103425c8e8108e20ec406986a505f603042f0859316663a5427f84011c5604ba042c08514163d145074085895202141f280bd1122284a05ece810952118c04d4085918e22e43b188ca8087231c46288b903de232a019c00700860c941428033010a38b448c88c30f62275a054ca1709e2157a042c007008602146338028810b00cc0038043064a0a140dd831f199602144cc80291e3203c2042c2e9039a242c65b838f1df500ce0038043006638b43ff87fd039e18dc4d24033800e010c0428325050a0c7c0dd81110da2199c019811e814b001c3d187a1039e18d4014408788d61e02033c1e316a60622021c0a5000e)) (q (ReplayFast.packedGroup 6 0xd3c0648a3a800f001c0008a72800f12d44518ce108ea064c2d68c5109b60ef41f78006804b008c3508589096a11cc297402380021fba010d01d002d007674f80128003000400940178496004a00ac24d0027260420e898f002a2614009801d130a00a478c8909206e265a009c0131305005620e8985131e00747408028802710744c28013131d002625c8b78800f29ac53a8a7b14de02ec53b4003804211c427880071d0212e401180150012005c5a482b319ba01fc0c0819f00060a8200bc01500460084004815b0cd6009414c82a10b3e103423885cd002e0b9a012c0090cd6056c238840d05c620c47084009802a008c010866b09e2001c0ad84711d02009418c80271fb600240c1402580260004238840d02b619ac01282e4804f0c645a48182802b008433584f102b63a040e9843105c6005418c8b491d4900560ad8e8109e219ac0e982e3002a2d240874015804219ac0ad81d305c613c47408dcd002a08645a48452802b139c238840d02b61734011802700420a24015866b1b9a14dc26188ad03a60b8c21884f509e613c42778e810972089401882b3002a0c54119868f0b0100c61ff854b1ba900ae23885a907fe3e3a013c0210046078c149829e80470084335815b08e23a042068023050e074c03c8a1f0f920b8c0818225045a22b429688391791008e0ad8471081a19ac2788e81004600040c880131d4a20a4012c50f1c21008e2388021004a00ac00384b919ba108c335815b00463f7c01340238d4a36f4011874280570434084817e804f16a414d40259d02056c2068471026e13c45a4866b030e20c47b84023822e0464515402182b611c420680210f92008c01288ad035900960ad840d08e2008c2e684c30362259c0d682210a9e14b403c850708062edc5c4825d16cd008e33581d300aa259a010c0210972008c24986a4804700842778f95081a11c40ad866b1c2213c474084b900ee10c417180231692056c20684710cd6115c1a8800109ea13cc00384b9084633741c38e59025212843478314804711c40ad840d1c2219ac171802109e213bc740824b1e6608ca010c471081a056c2e680071d0212e42cf85a9004601dc01081d3004a22b466e82271a8a01e41ff8840804b2e4c5bf825116d5008e2d480070972008c11f80250e8232ca012c0230b52167c33584f509e6001c0ad84710972103434d8025011e115c66e8351026e294c6d34025847e2e4c5bf81a104ae2f22011c4b9000e16a412380270d36008c261859f08e210340ad85cd07f60092013c5a9097210940498cb2804b11c4206815b0b9a001c25c869b1f1e008c1988bba804711c4206815b0b9a026433584f509e6115c2508cdd06a2025c755400782b612e400340198356305a00bc49309721a92009c00100263cc44cb80130052319c25480011e620e845238992802700044ca400788e2001a005c0d11909002613982e2800f04f45de40018012004c00080070032281a004c001000e006400e400780020a2c00b8009063a37a400380270c6e00fc0da82df006201d2003c0010516005c0048de90026008c0038f3118ce002c01382cb10be3bec2fa8759004a255c4ad89230dee09f42dc8d74800f001c0194025940625dc4f1803b13ad001e0098023134a002400b8fb710be001c77d40098026008c5028043006e005c0128f31004e004c011802b009e000400b828b0026008c48c87fd0ffe1a347bc87950e1a36fc00480850cf100260da806f0011013e01280171e62004c0118a088087004c0118a030046005c0098025006e3cc40218977002e009400980231e6200ac01b8545123211ac1778c908087004c01180010516256c5758a3504fa051a012c01300462814012803380020a2c0ab4025806e005c0098023004a00cc5014025804e005c78c81050002208c347828b036a013c012811501fe041c1978b25008605da027c00f14821f9a019c9b500ce25da013c013134a008e01180170066009c0148c671d02013c5058f091239013e0148c671e62284a013c0170046009a019c023002e00a425480271d0200cc01f806b08ca247201fc6430ff212e442f852b08de1694196852e806700a478c8a131e32190c3fc841510be3a842d28b8e804f00a401f89a88047016452d80010516005c0138f31005200dc01986430ff2008c25c840d0e9a1d443858059102a2484027897f00de06d42d386791d720a8c0538b25048e08ac180868b0ae90166000828b2011013e25486e713bd00ce4d380bf0e99009e000828b004e00dc0278eb70065013e01380170d1e3a34014402788c6009c254809a804f00dc00b802909721a3c351861d0e9a1d543938026806712a42648a0f137a24840198134809b12dc659404b84fa0d0a022cdbf0dde0d7c683862480770f542a388d6806f37a4000403394120b3c4de40178266004e0fb800080130a8c154830114a62dca003c5a51bd9000e52885208003001c0018033002611cc00086611f3616d428b86870c4e0024146831900b90026001801308e6001c0008517096a3d9c00480a10a9a0fb402d85968013001c001831d002600042da862711463e6c23986610d0e145c79884b5098600dc02280090fbe01f4085853301020b8c0af807b00761e440ff8968801306a416a880b0f8601f2000c0330026001c0018009051a0a1418c8001008a) (ReplayFast.packedGroup 6 0x4fc088861d11a60b42027c0ad0126041435040118352024c00a8085003600443888144802300440008015010a067c0548875019621c402783df07ca239a027c1a518ae32e2026c085054200a200dc001017a024c1cc800f002a021401482a1062a006c06880cf009a06640b9817908ea266c34886930932024c1cc80bd098602b4054805701ca03c431b804f01aa053a02bc1a90af2020c6f2845100ad013606786910d26024c1cc8001062a00540428029017a0a8400780ad015212ec06f838d009a06a46ff85790106013c42c85271bca30cc10f8d1a809b024c00a84bb001e037c1c680cf0d2602b40b58065005605246fd810b0099037e6ea8bc31865033e0498015015202b404280de8037000404280bd01260e6418a80a9015a0f9c1b68f230dea1bac044801b083e37ca00dc693025e013c0be82c11335003e049801502ce003c09786a0801f05a4091801b0826059c261810f0002024c1cc8125001e00540548085019e052c032c0930732000405e8015010a00a415080ad01520194072414b817a27242e98a6f117605840a541698002059c05e8093073227242e983110ada05a20b5c0930732000418982fe82d305846ce416781fa059a01dc853061e00ec6664167824a024c00a8085028b00040cf831505fd0416213814480cb190c0b3815b020a01920b3c637054227240b382e30cd601d443b82dd060621f443182531175059e0d281d300e9059600088ba8287025c114404d828601340a44163833e32f2012c0b50faa00920afc5630a4d057625f83a706ce121201fc62d0c7e00fa08ec11d08e205ba0acce370025055e052860e827b103469f411d827a04720a8c9c707b22702075c347080901f6108807c812b0254075410b8c7e18b4001803e804b12d4239810b004a189c011412f9e460f9c79d8fca81c7068c0d3802880ab15bc02a4061881a0fa41b684a30a060182021cdab0085017e309805f0006192a05ac66108e61a1a055c001139a11cc46880ab0cba1a3c25a83891f6e189c29a8022815f15ec2b78028815700ac17a800110f100f6057840d1bc202d401e849709120e6c4f0840d1bc21d3a01ec0b5081a104c055803d015610346f080e3057205d2071c40d0912038c24c80ab0d4a33fa071c489093204ba01ec03d056e0522055cbc7092e12242068de1015e0e6c24c80ab041a377c5be80e316a21a9c0a8815681c7377c0ac40ab81c602bc0558b7d02be05740ab415f807a103420982bd0291057624c80ab16fa125c244840d1bc20e6c353815182ba0df40008aa281c7125c244840d1bc202bc1cd80e302be148c4178b7d02ba00040ab837d0892112c1718151031a2a3459a82c91675038e05780ab16fa055c0578497091210346f0839b02be18740558b7d0892112c17180e302c62cf457d81671731058e000837d02c6029c5364163881a1a7c0988a8d1d9a288a071c4890002038c24b840d1bc20e6c0ae837d1281057e244840d1bc2126424b839b0d4e00040558b7d081a378455187b902bb0be45cb415996fa1fdc0abc2f91621054617c8b94825f1a9c09741298252048c161414f96c208920a6c2b71691051e000899a82771dc43bc87331c120c9c23d84ca80b33edc77385350b92016209bc4a71d89043e274810e81e70284079410181420402036c2310051017e015805e805b00b40d9402780da009a082c105005504d655a802a826706a430a803e824f0cf42928fcd013d044e00089cc818300040cc40bd87e6049c1f98f3b0182378405e408182260202090c1211545039e09783ed01cd04be0008a78824f12cc08fc001023d04861eb8aa081c300041c089cc81bb2a8455187b911da28943a287c081b3036460b80e101b9047e26c837b09bd037606e8bd881d702cc04f40e98b8a1cb2073cf8f08860dc46fe83b5093602ea06cc0d901cd03860708279182d038e21f858c81c309e407440dd81c603745e840d981c20362073cb0301d6039a01bc0371979046e08d8aa507a223aa08dc3e5079a23a2033c0670235047609b801e81b309e458180d91879045e2848df88223024c350410f89de0dbc030410980b6010c353401380022722004c009002503ce07980128203074400940838106004a07ec1c3002501fe03f801280f701ec00940f58a22004a078c50b002503b609d801281cb19e400940df879e004a06dc2590025034e1f580128193219400940c38f5e004a060c39d002502fe5f08012817b1104009406f80de004a05dc40f002502e65bb801280cf019c00940438086004a05bc593002502d61218012816706dc00940b1837e004a057c241002502b60598012815708d400940a98156004a053c1b500250296147801281430a24009409f849e004a04dc5a5002502660e08012812f0a1c0094095815a004a049c5a90025023e79d83411cd9008e0118012811b01dc0ee40858162004a03ec5330ab9008e011807c8107008c72c407f8046165a03dc0230b4501de0118b0a80eb008c5d9407380463aa2035c0230d5101a60118afe80cf008c529406580461caa030c0230859017e0118fe280bb008c7f6405b80463c7202cc0231c4901560118e94809f008c3024043804636ca01fc02309fd007e011801e80772a6c54e8aa507922aca01bc81b199d00ce35080318b3e004a015c001108d00a61248012804f)))) (q (q (ReplayFast.packedGroup 6 0x33c2e3801d825a044a003c075019e00043558013000e00dc028807f0cb20c2c254846102260074032808f01be11f41e98c25124a00440508ccf02160fc403c8d6b04c6018c639408f87d2034c0b2810b07c2333203ac00100db004c00a80ce809f1a2c05d8112800f001c00cc001022600740094007800e044c032800100a2004c03f804100623abc80c40078226019400084b500a2004c020803101721a840f0812480030144000806d00ea006408980650992013c0c980070b5a049406d81550021013e16884ad00ca194c0168543011e03f42be861d009d023e04a8064803301d40288165003200b403286e900810066016800108ea059403a808f02220062047c07500ca0594141806d05a2000401b808f019e17e406f408f8e461b34089401980ca094c07c81250032044a03ac06d00020144055803700ea02ac182812511aa1e6439b8775005a023c6708112811f02ac09285b90bb2059408e83e305b617bc0678583011e0f9c23f80891b29023e0898117053a364a03ac001015601b402882d100820494203845f02a6130432c88d50f2a1e5c6df8e5f087a189401683550d6101b6000806d00ca023c089406d80da00b40288075012b010412d812480eb00b42a1806d00021764089866f09621a3c6798e8d0246363a036c06d0225018e0568b5e8003018c000805981fa044a000c5d900b2042c000840519a5016603f80df00c6014402c8041022612a403a80110eee39dc03281310aaa0b4203ac147005a029c09b87550e4e1d4c6df8ba100ca155402482d080b301fc06f81370ea636fc00084a900c6014401680590b5e044c7db80650eee004404b8075028e3a04093405981be00b404080cf026e1d5c3ba8051009600440898079005a037c09b87570eea1d4c6df80f900b2019403a8de30286025c29f85e90b06025479f405988ee016203ac0df0952194c70e861d028e37c403a82d0810316ec066406380a2049403f88d50f3638240314075814e01c6024802c8073039401c81df01b101b67408146806b00d47ab8f3d0d4101a66ab82f91b0d015601184ec808f01741dd402f8a8600b2014c113002600a43348e7b1d0a03ec03481468053004c089802f0cd2004c0898e7b0b5e1c4406f807f019a00b2010c03100ea182a00cc3990afa146c74780551e8d00560548021002a00640b280a5013e041c38f81128033035c07040158052171400a84d707da0064221872c803300a401083ed017a01c41a7806d0bfa3e3c05280a102ca00440238121003101b601480a900421704036407180520fb400a84d701d100a601480e0809f2e7427e833502620202014c0a907da013a00ac3ed1e7600840548015017a3f34014404d82ca01340164029804202a4014801507da01c47c7871f08ea04340604071804202a401483ed017a029405080dc8043008425a8112804301c401083ed0152055a000c00102a10486000812081bb000406e412d800207ea092c001139d048e0008936823f0004433411d80021c5a08dc0010df9045e000823682230004429410f80021efa085c001033d041600087ec820700043f440fb800221aa07cc0010fd503de00082a081cf00040ce40e5800229b206fc001138103660008a6e81ab000455340cf8002270a040c001128101fe00089c680a300044d740418002243a01cc00114f500861f68f67017a008401c837300820594028821d04361e4c06c40518a32158439785310771010600080210a320fb47b381a30082158403f805080730fb47b283b480430fb405480390bfa137c03880f9004101c61f6811e807300e41f68f6701ce15fc28c8503014e158201cc039019e14641f68f670152005c10d84df09b2158423a8503010201c40008165005a0fb405e801108722a8a01cc0cf017a00e482440cf87da02a4305810309bd032e00080f6815b029c0a340a98062044a00ec01d028d021607d867680eb1d2401940718916126c352406b878e17aa034c5c30b7e01d401940658002272a031c4330059015e00084d710d6051c0358aa880a7000401789cc80a3029c53c404f814a182a026c063002100de0008310805f12d405c402d800226fa00dc4e90c82026c04c80ed00da0cfc04b815e802300044b6400f81261a8401b800f002a02141bb8011003604bc17b800102c5006e0498037001e0054042800106ee00b40178ce9193235743a386fb0d9213842ec811b0806006a017c2f7002100b61bb8093001e1a8400a808500a63f2c017802c807700040b0402d800206640168cac805f000407e83770126003c01b8011005e15b2008cca319fa35540088d9a805f003c09a84bb08ea024c350801500021a9434980370052056c0c2802f16b619ac03a899a805b334465e8cd7005a377408b403781fa008e0008314803735646818da1194e00461a28746801f024c350804f0126005400780110002021400d80ad00520414011814905420004042819f01520472011c093002a02b40078105009e00440418001010a006c0cf80a9097618dc320862f057601340b78071088601a401b88ff044a14e401140378126000400a8085033e00ec39e8051033e0c3c01b403b9eaa00ea026c04f01260054000804c809f024c00a808500361c44000819f01261a8418a8dff05fd004604980150036003c00883bd000221c4015812d009e) (q (ReplayFast.packedGroup 5 0x13ec08484c31b86383c011800f00220154705827d08a228646b68d8101ee11542f38824801f130c25a85d302b611d42e685cf1b86383c76e8429014e003c04580c2802b000c03640078006001c00b8007002a004a00bc05701a9001e08980010cd239ec1cc80b70136160c2be80fd096a17640558003005a33cc0038dab0c860b44067805d034e005c08f4007815612d401685d919e600043348e7b073202dc04d85830afa03f434784c3005604f42ba80070b9600fc16880e5002f02ac03285430c3a0f5400b838502c9005e2e583ef026601a2005c35f0226027405f400781b2000e0038165018a000c1cf8036800f001c009800b002e037c040802c802f016401680070026002c092810502060f3425485bb0aae0d24190806b02763c843a886570caa1ccc71f83a511160da412f82550be215043af40078002001c2ec8028800f049400584a9005a0c843a88e3f0e660f1c1a480a5073e16f41d483a51cc6120c06f808507ee001a005c00300fd001e12f826b04e235dc69c87ad1a25000e089800b00ca001c001801100320e6400e85830b760f0c13e8545002e17b200cc007095e0e7c01080310176032c011802d0d1600641a4816502360344594815c8043000c008800b00ca001c1cf80131dca0f0c13e85450be2005e3b88733178a00b2001c00b000e0ddc1cf80010006004c01880bb014203cc07a86a101c61a4402d8019014e02cc2a7805f0c9610245a28607002e20b42ea401d896a02e40094003800e0e7c00085d90b76007434783991d4e160c05b810f0ba238ac29c800305a20dfc016400380063cec26e80c1022a0464113401d800e0f0c2dd800b00ca0ddc1cf802d06922f142a184670e6a1c8422d835d05a20ccc2368d610c8600e2005c0070002002c2dd83c3005a2f1439987710096004408980251f3600aa005c00b00260fe444d81128017001c0008165018a028c01080131f16004413d8165078a013401680ef1dda161a003c39f000e0074009803b0ba600cc06b80c5001500ce06f8007003a004c1cf803b0ba605941fa8da3079200b2010c001005a0a0c13380650a7e02d200ec05901bd00661fc80a50c1611342bb80530bad001e05e80de8003000400c8053000e000400c80bd00a2049406f804f173e00b200cc019003a00cc00880750002029407c806500c6051c08080210225007603f80750002014400383f7005a037c28e80cd024a16bc00e4075800e0e7c08d80368067014403f84a9000200640328463099e1d543938f250c3a00cc089406380a201fc2548007060a049452285bd0d6500de08586ca800300040094007805a001c09280010026) (ReplayFast.packedGroup 4 0x4c36880651b56005416880f9000e01fc00683730036037c78980d301063f24064401b805a110c6d787550e421d4c6df80490b0a02640858077008d0066221843f000219a400180cf1d0a004c34780070b9600641b9873901220ecc06380ea803300b421f87550e421d4c6df80f90006033c00380010316007c1a381d701be009c0858584802f005c0328113000e0054168807f1b5e1d4471f812501f201cc0ac4017800e01fc75b8124802b3a04089400f81a636ac016801b0e46017430e87fb01da04ac04640078006044c067800f002e00740328015000e032c0b28019005900761f780d3001e005c0328007002a00040a380f9024a010406f84c10d1a38dc32887950f2e011439382d1010e190c625801110b2050409c809700de00d403b8066802f38b444d83ef0181003e000800f00ca044c7cd8146801f000c067800f0226001c00a802f028e3a0400b82d108a2101c256812509821a3471b87950f321c6c3ba836507660ef41f786e102c9005e000815b0986005c23a802d000e005406580551dba059400cc2530249005e003802301962eaa007c66f0002056c00a85d9000e008c0658089005e003c2248ba705ca14b46f58211042a02bc2e7400f802a001c01781130cde000406581470bb21bac25a85d302b611d42e680890b9e))) (q (q (ReplayFast.packedGroup 3 0x34c15d810b1c4d006603880de801f000400b86690006033c74280130da201946d5801505a203e4003814d11f6389c5da8f13021603fc08a800f01bd0036032847905c6029c03e8011030e09f42a2803d171500160008dab002e005416880f9000e01fc00180cf088600b4002812b0552127409480f1008e18743da877b01a6037a002c02d087e005c3478007002a0b4403f8daf0ea636fc00180cf001a0014058818b00920d1c06f400d805a10fc00080170cd2000c0678e8500261b44032868f1b56001c00a82d100fe36bc07c8019008600340c5834701be1dec00d861d09161a9a006c001002e19a400180cf1d0a) (ReplayFast.packedGroup 2 0x36ac002804101ce01fc2548003019e131407c802d0a2a0f4c03283590dce049400886690d1e3a14004807b188e004c02e81d30b0615d41e08886801b044c003807f000a0aac02040058226001c00a82d100fe36bc3a98dbf0002005c334845902b612a400180cf098a1b447428013000a003400780191e26)) (q (ReplayFast.packedGroup 1 0x1894199800b022d00060068113000e01fc00280411cd61d4471f8003019e131407c800101263c4c78d812500c20562000c00701be044c25c840d0002) (ReplayFast.packedGroup 0 0x51c003807f000a010473587530dde36fc006800105a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23211 : (runProg 6 (evenMask 217) (s23211,get4 s23211 0) p23211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h29 h30 h64 h78 h79 h87 h92 h93 h100 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23211 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4238 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5302 u15 15) u79 79),Z1004,Z1004⟩,⟨Z2099,(R Z6819 u92 92),Z2099,Z2099⟩,Z2878⟩,⟨⟨(R Z192 u100 100),(R Z4604 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1220,(R Z5632 u26 26),Z1220,Z1220⟩,⟨(R u45 Z2307 45),Z7164,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z386,(R Z4899 u62 62),Z386,Z386⟩,⟨(R u29 (R Z1492 u13 13) 29),Z6016,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨Z2522,Z7474,Z2522,Z2522⟩,Z3572⟩,⟨⟨Z613,(R (R (R (R Z5209 u15 15) u22 22) u26 26) u79 79),Z613,Z613⟩,⟨Z1965,Z6452,Z1965,Z1965⟩,⟨Z2731,Z7707,Z2731,Z2731⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4296,Z35,Z35⟩,⟨(R Z1036 u92 92),(R Z5349 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2202,Z6898,Z2202,Z2202⟩,Z2960⟩,⟨⟨(R u14 Z258 14),Z4708,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1252 u87 87),(R (R (R Z5759 u32 32) u62 62) u100 100),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 Z2328 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4936 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6116,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2556 113),Z7517,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5240 u15 15) u26 26) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2006,(R Z6560 u92 92),Z2006,Z2006⟩,⟨Z2776,(R (R Z7839 u64 64) u128 128),Z2776,Z2776⟩,(R (R Z3982 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4368 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,(R (R Z5438 u22 22) u26 26),Z1133,Z1133⟩,⟨(R u107 Z2227 107),Z6984,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2990⟩,⟨⟨(R u23 Z303 23),(R (R Z4778 u15 15) u79 79),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5802 u100 100),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7340 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3317⟩,⟨⟨Z505,(R Z5013 u32 32),Z505,Z505⟩,⟨(R Z1780 u100 100),(R (R Z6230 u64 64) u128 128),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2640,Z7582,Z2640,Z2640⟩,Z3712⟩,⟨⟨Z927,(R (R (R Z5269 u15 15) u32 32) u79 79),Z927,Z927⟩,⟨Z2051,(R (R Z6688 u64 64) u128 128),Z2051,Z2051⟩,Z2816,(R Z4084 u32 32)⟩⟩,⟨⟨⟨Z159,(R Z4508 u62 62),Z159,Z159⟩,⟨(R u23 Z1157 23),(R Z5590 u26 26),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2247 43),Z7092,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z360,Z4841,Z360,Z360⟩,⟨(R Z1409 u92 92),Z5857,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2491 49),Z7405,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3405⟩,⟨⟨(R Z559 u79 79),(R Z5054 u62 62),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1862,Z6356,Z1862,Z1862⟩,⟨(R Z2678 u100 100),Z7635,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3769⟩,⟨⟨(R Z988 u87 87),(R (R Z5286 u15 15) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,Z2847,(R (R (R Z4203 u15 15) u26 26) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4243 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R (R Z5306 u15 15) u79 79),Z1008,Z1008⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6840 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2889⟩,⟨⟨(R u65 Z221 65),Z4636,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1240,(R Z5643 u26 26),Z1240,Z1240⟩,⟨(R u109 Z2314 109),Z7202,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z391,(R (R (R Z4922 u15 15) u22 22) u79 79),Z391,Z391⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6032,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u49 Z2528 49),Z7493,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3583⟩,⟨⟨(R Z617 u92 92),(R (R (R Z5214 u15 15) u22 22) u79 79),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1979,Z6472,Z1979,Z1979⟩,⟨(R (R Z2758 u22 22) u62 62),(R (R Z7722 u64 64) u128 128),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4312,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1041 u92 92),Z5392,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2206,Z6911,Z2206,Z2206⟩,Z2975⟩,⟨⟨Z277,(R Z4732 u62 62),Z277,Z277⟩,⟨Z1283,(R (R Z5772 u32 32) u62 62),Z1283,Z1283⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7286 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4958 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6137,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z7540,Z2575,Z2575⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5244 u15 15) u26 26) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2020,Z6620,Z2020,Z2020⟩,Z2780,(R Z3998 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4438 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u94 94),(R (R Z5473 u22 22) u100 100),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2994⟩,⟨⟨Z333,(R (R (R Z4782 u15 15) u62 62) u79 79),Z333,Z333⟩,⟨Z1362,Z5818,Z1362,Z1362⟩,⟨Z2435,(R (R Z7359 u16 16) u92 92),Z2435,Z2435⟩,Z3328⟩,⟨⟨(R Z510 u78 78),Z5031,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6248 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R Z7589 u92 92),Z2648,Z2648⟩,Z3733⟩,⟨⟨Z934,(R (R (R Z5273 u15 15) u32 32) u79 79),Z934,Z934⟩,⟨Z2055,(R (R Z6708 u64 64) u128 128),Z2055,Z2055⟩,Z2827,Z4112⟩⟩,⟨⟨⟨Z164,(R Z4560 u32 32),Z164,Z164⟩,⟨(R u23 Z1161 23),(R Z5595 u26 26),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2251 43),Z7115,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z369,(R Z4861 u32 32),Z369,Z369⟩,⟨Z1421,(R Z5862 u62 62),Z1421,Z1421⟩,⟨(R u113 Z2507 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3437⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5195 u15 15) u26 26) u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u45 Z1904 45),Z6392,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3811⟩,⟨⟨Z992,(R (R (R Z5290 u15 15) u62 62) u79 79),Z992,Z992⟩,⟨Z2078,Z6761,Z2078,Z2078⟩,(R Z2861 u64 64),(R (R (R Z4213 u15 15) u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4247 u15 15) u62 62) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R (R (R Z5310 u15 15) u62 62) u79 79),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6863,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z231 65),Z4656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1244,Z5695,Z1244,Z1244⟩,⟨(R u109 Z2319 109),Z7210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z395,(R (R (R Z4928 u15 15) u79 79) u100 100),Z395,Z395⟩,⟨(R (R Z1620 u87 87) u93 93),Z6058,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R Z7502 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨Z820,(R (R (R Z5218 u15 15) u22 22) u79 79),Z820,Z820⟩,⟨Z1989,(R (R Z6490 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2764,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2764,Z2764⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4324 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),Z5407,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2216 43),Z6956,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2982⟩,⟨⟨Z289,(R Z4749 u62 62),Z289,Z289⟩,⟨Z1304,(R Z5778 u32 32),Z1304,Z1304⟩,⟨(R u109 Z2356 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u14 Z472 14),(R Z4962 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6160,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨(R Z906 u22 22),(R (R Z5250 u15 15) u79 79),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2038,(R (R Z6650 u64 64) u128 128),Z2038,Z2038⟩,Z2789,Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4454 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1149 23),(R Z5483 u22 22),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2238 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4800 u22 22) u26 26),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1385,Z5838,Z1385,Z1385⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R u43 Z521 43),Z5044,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1830 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2663,Z7607,Z2663,Z2663⟩,Z3758⟩,⟨⟨Z970,(R (R (R Z5277 u15 15) u79 79) u100 100),Z970,Z970⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,(R Z2836 u87 87),(R (R Z4191 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4570 u32 32),Z175,Z175⟩,⟨(R u23 Z1165 23),(R (R Z5611 u26 26) u32 32),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2272 107),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3056⟩,⟨⟨(R Z377 u16 16),(R Z4869 u100 100),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1434 u26 26) u32 32),Z5972,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u113 Z2512 113),(R Z7434 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3454⟩,⟨⟨(R Z591 u16 16),(R (R Z5200 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u109 Z1930 109),Z6420,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3826⟩,⟨⟨Z996,(R (R Z5294 u15 15) u79 79),Z996,Z996⟩,⟨Z2085,(R (R Z6792 u64 64) u128 128),Z2085,Z2085⟩,(R Z2865 u64 64),(R (R (R Z4220 u15 15) u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R (R Z5343 u26 26) u100 100),Z1027,Z1027⟩,⟨Z2176,(R (R Z6877 u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1248 u87 87),Z5706,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 Z2323 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3153 u93 93)⟩,⟨⟨Z399,(R (R Z4932 u15 15) u79 79),Z399,Z399⟩,⟨Z1659,(R (R Z6098 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R (R (R Z5235 u15 15) u26 26) u79 79),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1993,(R Z6542 u92 92),Z1993,Z1993⟩,⟨Z2772,(R (R Z7811 u64 64) u128 128),Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4352 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R (R (R Z5434 u22 22) u26 26) u100 100),Z1125,Z1125⟩,⟨(R u43 Z2223 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2986⟩,⟨⟨(R Z297 u78 78),(R (R Z4772 u15 15) u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,(R Z5792 u100 100),Z1342,Z1342⟩,⟨(R u109 Z2361 109),(R Z7326 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z495,(R Z4985 u26 26),Z495,Z495⟩,⟨Z1774,Z6188,Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z7572,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3686⟩,⟨⟨Z922,(R (R Z5255 u15 15) u79 79),Z922,Z922⟩,⟨Z2047,(R (R Z6669 u64 64) u128 128),Z2047,Z2047⟩,(R u23 Z2796 23),(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4484,Z141,Z141⟩,⟨(R u23 Z1153 23),(R Z5498 u22 22),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2243 43),(R Z7065 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z354,(R Z4808 u22 22),Z354,Z354⟩,⟨Z1403,Z5843,Z1403,Z1403⟩,⟨(R Z2482 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3392⟩,⟨⟨(R u107 Z547 107),(R Z5049 u62 62),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1853,Z6332,Z1853,Z1853⟩,⟨Z2672,(R (R Z7622 u64 64) u128 128),Z2672,Z2672⟩,Z3762⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5281 u15 15) u79 79) u100 100),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2063,Z6736,Z2063,Z2063⟩,Z2840,(R (R (R Z4195 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z184,(R (R Z4582 u32 32) u62 62),Z184,Z184⟩,⟨Z1201,(R (R (R Z5615 u26 26) u32 32) u62 62),Z1201,Z1201⟩,⟨(R Z2294 u100 100),Z7155,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3076⟩,⟨⟨Z381,(R (R Z4874 u62 62) u100 100),Z381,Z381⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z5992 u92 92),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u113 Z2516 113),(R Z7448 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩,⟨⟨Z602,(R (R Z5204 u15 15) u79 79),Z602,Z602⟩,⟨Z1950,Z6440,Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3831⟩,⟨⟨Z1000,(R (R Z5298 u15 15) u79 79),Z1000,Z1000⟩,⟨Z2095,Z6801,Z2095,Z2095⟩,Z2870,(R (R Z4230 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4240 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5303 u15 15) u79 79),Z1005,Z1005⟩,⟨(R Z2100 u100 100),Z6822,(R Z2100 u100 100),(R Z2100 u100 100)⟩,Z2879⟩,⟨⟨(R Z193 u100 100),(R (R Z4616 u62 62) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z5634 u26 26),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u45 Z2309 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z387,(R Z4901 u62 62),Z387,Z387⟩,⟨Z1572,Z6020,Z1572,Z1572⟩,⟨(R u49 Z2523 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5210 u15 15) u22 22) u79 79),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1967,(R Z6454 u92 92),Z1967,Z1967⟩,⟨Z2734,Z7708,Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4300,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u92 92),(R Z5374 u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2203,(R (R Z6900 u64 64) u128 128),Z2203,Z2203⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u14 Z262 14),Z4712,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1254,(R (R Z5766 u32 32) u62 62),Z1254,Z1254⟩,⟨Z2329,(R (R Z7271 u64 64) u128 128),Z2329,Z2329⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4947,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6120,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5241 u15 15) u26 26) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2009,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2009,Z2009⟩,⟨Z2777,(R (R Z7841 u64 64) u128 128),Z2777,Z2777⟩,(R (R Z3984 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4422 u26 26),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,(R (R Z5440 u22 22) u26 26),Z1134,Z1134⟩,⟨(R u107 Z2228 107),(R Z6996 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2991⟩,⟨⟨(R u23 Z306 23),(R (R Z4779 u15 15) u79 79),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5803 u100 100),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩,⟨⟨(R Z506 u78 78),(R Z5015 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1781 u100 100),(R (R Z6232 u64 64) u128 128),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2645,Z7583,Z2645,Z2645⟩,Z3715⟩,⟨⟨Z931,(R (R (R Z5270 u15 15) u32 32) u79 79),Z931,Z931⟩,⟨Z2052,Z6692,Z2052,Z2052⟩,Z2818,(R Z4088 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z4554 u32 32) u100 100),Z160,Z160⟩,⟨(R u23 Z1158 23),(R Z5592 u26 26),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2248 43),Z7101,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z363,Z4846,Z363,Z363⟩,⟨(R Z1410 u92 92),(R Z5858 u62 62),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2499 49),Z7406,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3432⟩,⟨⟨Z565,Z5055,Z565,Z565⟩,⟨Z1863,(R Z6364 u92 92),Z1863,Z1863⟩,⟨(R Z2679 u100 100),Z7640,(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3773⟩,⟨⟨Z989,(R (R Z5287 u15 15) u79 79),Z989,Z989⟩,⟨Z2068,(R (R Z6747 u64 64) u128 128),Z2068,Z2068⟩,Z2850,(R (R (R Z4204 u15 15) u26 26) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4244 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R Z5307 u15 15) u79 79),Z1009,Z1009⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z225 65),Z4640,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1241,(R Z5647 u26 26),Z1241,Z1241⟩,⟨(R u109 Z2315 109),Z7203,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z392,(R (R (R Z4924 u15 15) u26 26) u79 79),Z392,Z392⟩,⟨(R u23 Z1590 23),(R Z6040 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2529 49),Z7495,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3589⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z5215 u15 15) u22 22) u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1981,Z6474,Z1981,Z1981⟩,⟨(R (R Z2759 u22 22) u62 62),(R (R Z7726 u64 64) u128 128),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4318 u22 22) u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5398,Z1042,Z1042⟩,⟨(R u43 Z2212 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2976⟩,⟨⟨Z283,(R (R Z4734 u15 15) u79 79),Z283,Z283⟩,⟨Z1284,(R Z5773 u32 32),Z1284,Z1284⟩,⟨(R u45 Z2334 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨Z455,(R Z4959 u22 22),Z455,Z455⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6140,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),Z7543,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3671⟩,⟨⟨Z883,(R (R (R (R Z5245 u15 15) u26 26) u62 62) u79 79),Z883,Z883⟩,⟨Z2021,(R (R Z6626 u64 64) u128 128),Z2021,Z2021⟩,Z2781,(R Z4000 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4440 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u94 94),(R (R Z5474 u22 22) u100 100),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z2234 107),Z7016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2996⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4783 u15 15) u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1365,Z5819,Z1365,Z1365⟩,⟨(R Z2456 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3337⟩,⟨⟨(R Z511 u78 78),Z5041,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1807,(R (R Z6256 u16 16) u92 92),Z1807,Z1807⟩,⟨Z2651,(R Z7591 u92 92),Z2651,Z2651⟩,Z3735⟩,⟨⟨Z936,(R (R (R Z5274 u15 15) u32 32) u79 79),Z936,Z936⟩,⟨Z2056,(R (R Z6710 u64 64) u128 128),Z2056,Z2056⟩,Z2830,(R Z4116 u62 62)⟩⟩,⟨⟨⟨Z165,(R Z4562 u32 32),Z165,Z165⟩,⟨(R u23 Z1162 23),(R (R (R Z5608 u26 26) u32 32) u100 100),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2252 43),(R (R Z7117 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z372,(R Z4863 u32 32),Z372,Z372⟩,⟨Z1422,Z5865,Z1422,Z1422⟩,⟨(R u113 Z2508 113),(R Z7424 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3439⟩,⟨⟨(R Z587 u16 16),(R (R Z5196 u15 15) u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1913,(R (R Z6400 u64 64) u128 128),Z1913,Z1913⟩,⟨(R u49 Z2687 49),Z7661,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3813⟩,⟨⟨Z993,(R (R Z5291 u15 15) u79 79),Z993,Z993⟩,⟨Z2079,(R (R Z6763 u64 64) u128 128),Z2079,Z2079⟩,(R Z2862 u64 64),(R (R (R Z4214 u15 15) u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4248 u15 15) u62 62) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R Z5311 u15 15) u79 79),Z1021,Z1021⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1245,(R Z5696 u62 62),Z1245,Z1245⟩,⟨(R u109 Z2320 109),Z7211,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z396,(R (R Z4929 u15 15) u79 79),Z396,Z396⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z6064 u92 92),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2549 113),Z7506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨Z821,(R (R (R Z5219 u15 15) u22 22) u79 79),Z821,Z821⟩,⟨Z1990,(R (R Z6492 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2769,(R (R Z7802 u64 64) u128 128),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4336 u22 22) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5410 u62 62),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u43 Z2217 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2983⟩,⟨⟨Z292,(R (R Z4768 u15 15) u79 79),Z292,Z292⟩,⟨(R Z1305 u93 93),(R Z5779 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2357 109),(R Z7314 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u14 Z477 14),(R (R Z4964 u22 22) u62 62),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1731,(R (R Z6168 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3680⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5252 u15 15) u79 79),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2043,Z6656,Z2043,Z2043⟩,(R u23 Z2791 23),Z4040⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4458 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1150 23),(R Z5487 u22 22),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z2239 107),Z7041,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4801 u22 22),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1397,Z5839,Z1397,Z1397⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩,⟨⟨(R u43 Z522 43),(R Z5045 u62 62),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1833 u100 100),Z6296,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2665,Z7609,Z2665,Z2665⟩,Z3759⟩,⟨⟨Z971,(R (R (R Z5278 u15 15) u79 79) u100 100),Z971,Z971⟩,⟨Z2060,(R (R Z6730 u64 64) u128 128),Z2060,Z2060⟩,(R Z2837 u87 87),(R (R Z4192 u15 15) u79 79)⟩⟩,⟨⟨⟨Z178,(R Z4572 u32 32),Z178,Z178⟩,⟨(R u23 Z1166 23),(R (R Z5612 u26 26) u32 32),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2274 107),Z7146,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3067⟩,⟨⟨(R Z378 u16 16),(R Z4871 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1439 u26 26) u32 32),Z5976,(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u113 Z2513 113),Z7436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨Z592,(R (R Z5201 u15 15) u79 79),Z592,Z592⟩,⟨(R u109 Z1931 109),Z6424,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7667,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩,⟨⟨Z997,(R (R Z5295 u15 15) u79 79),Z997,Z997⟩,⟨Z2089,Z6794,Z2089,Z2089⟩,(R Z2866 u64 64),(R (R Z4221 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4268,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5344 u26 26),Z1028,Z1028⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,Z2942⟩,⟨⟨Z244,Z4696,Z244,Z244⟩,⟨(R Z1249 u87 87),(R (R Z5754 u32 32) u100 100),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 Z2325 109),(R Z7228 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3189⟩,⟨⟨Z402,(R (R Z4933 u15 15) u79 79),Z402,Z402⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z6100 u64 64) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2553 113),(R Z7512 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R (R (R Z5237 u15 15) u26 26) u32 32) u79 79),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1994,(R Z6548 u92 92),Z1994,Z1994⟩,⟨Z2773,(R (R Z7814 u64 64) u128 128),Z2773,Z2773⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4356 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z5435 u22 22) u26 26),Z1127,Z1127⟩,⟨(R u43 Z2224 43),(R Z6972 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2987⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4774 u15 15) u32 32) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,(R Z5796 u100 100),Z1343,Z1343⟩,⟨(R u109 Z2363 109),(R Z7329 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z499,(R (R Z4989 u26 26) u62 62),Z499,Z499⟩,⟨Z1775,Z6190,Z1775,Z1775⟩,⟨(R u113 Z2616 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩,⟨⟨Z923,(R (R (R Z5256 u15 15) u62 62) u79 79),Z923,Z923⟩,⟨Z2048,(R (R Z6672 u64 64) u128 128),Z2048,Z2048⟩,(R u23 Z2797 23),Z4058⟩⟩,⟨⟨⟨Z146,Z4496,Z146,Z146⟩,⟨(R u23 Z1154 23),(R Z5505 u22 22),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2244 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z356,(R Z4812 u22 22),Z356,Z356⟩,⟨Z1404,Z5844,Z1404,Z1404⟩,⟨Z2483,Z7399,Z2483,Z2483⟩,Z3395⟩,⟨⟨(R u107 Z548 107),Z5050,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1856,Z6340,Z1856,Z1856⟩,⟨(R Z2675 u100 100),Z7624,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3763⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5282 u15 15) u79 79) u100 100),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2064,Z6737,Z2064,Z2064⟩,Z2841,(R (R (R Z4196 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z188,(R (R Z4584 u32 32) u62 62),Z188,Z188⟩,⟨(R u23 Z1207 23),(R (R Z5616 u26 26) u32 32),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 Z2299 45),Z7158,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z382,Z4876,Z382,Z382⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6002,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u113 Z2517 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨Z604,(R (R Z5205 u15 15) u79 79),Z604,Z604⟩,⟨Z1959,Z6444,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3843⟩,⟨⟨Z1001,(R (R Z5299 u15 15) u79 79),Z1001,Z1001⟩,⟨(R Z2096 u100 100),(R (R Z6805 u64 64) u128 128),(R Z2096 u100 100),(R Z2096 u100 100)⟩,Z2872,(R (R Z4232 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4241 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R (R Z5304 u15 15) u79 79),Z1006,Z1006⟩,⟨(R Z2101 u100 100),Z6824,(R Z2101 u100 100),(R Z2101 u100 100)⟩,Z2885⟩,⟨⟨(R u1 Z195 1),(R Z4620 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1238,(R (R Z5641 u26 26) u62 62),Z1238,Z1238⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7171 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z388,(R Z4903 u62 62),Z388,Z388⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z6026 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u49 Z2524 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3581⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z5212 u15 15) u22 22) u32 32) u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1969,(R Z6456 u92 92),Z1969,Z1969⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z7711 u64 64) u128 128),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1039 u92 92),(R (R Z5380 u32 32) u62 62),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2204,Z6903,Z2204,Z2204⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R Z270 u22 22),(R Z4716 u62 62),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u29 Z1266 29),(R Z5769 u32 32),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2330 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4953 u22 22) u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z6124,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7526 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5242 u15 15) u26 26) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2017,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2017,Z2017⟩,⟨Z2778,(R (R Z7847 u64 64) u128 128),Z2778,Z2778⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4424 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R Z5446 u22 22),Z1140,Z1140⟩,⟨(R u107 Z2229 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2992⟩,⟨⟨(R u23 Z310 23),(R (R Z4780 u15 15) u79 79),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5807 u100 100),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3322⟩,⟨⟨(R Z507 u78 78),(R Z5024 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1782,(R Z6240 u16 16),Z1782,Z1782⟩,⟨Z2646,Z7584,Z2646,Z2646⟩,Z3716⟩,⟨⟨Z932,(R (R (R Z5271 u15 15) u32 32) u79 79),Z932,Z932⟩,⟨Z2053,Z6696,Z2053,Z2053⟩,Z2819,Z4100⟩⟩,⟨⟨⟨Z161,(R (R Z4556 u32 32) u100 100),Z161,Z161⟩,⟨(R u23 Z1159 23),(R Z5593 u26 26),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2249 43),Z7104,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z365,(R Z4847 u62 62),Z365,Z365⟩,⟨(R Z1411 u92 92),(R Z5860 u62 62),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩,⟨⟨Z573,(R Z5056 u62 62),Z573,Z573⟩,⟨Z1890,Z6372,Z1890,Z1890⟩,⟨(R Z2680 u100 100),(R Z7646 u92 92),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3794⟩,⟨⟨Z990,(R (R Z5288 u15 15) u79 79),Z990,Z990⟩,⟨Z2069,Z6750,Z2069,Z2069⟩,Z2852,(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4245 u15 15) u62 62) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R (R (R Z5308 u15 15) u62 62) u79 79),Z1016,Z1016⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z4644 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R Z5664 u32 32),Z1242,Z1242⟩,⟨(R u109 Z2316 109),(R Z7205 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z393,(R (R Z4925 u15 15) u79 79),Z393,Z393⟩,⟨Z1605,Z6048,Z1605,Z1605⟩,⟨(R u49 Z2530 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R (R Z5216 u15 15) u22 22) u79 79),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1982,Z6476,Z1982,Z1982⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4320 u22 22) u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5402,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z2213 43),(R Z6949 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2978⟩,⟨⟨Z285,(R Z4736 u22 22),Z285,Z285⟩,⟨Z1290,(R Z5776 u32 32),Z1290,Z1290⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z459,(R Z4960 u22 22),Z459,Z459⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6148,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z5246 u15 15) u26 26) u79 79),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2025,(R (R Z6628 u64 64) u128 128),Z2025,Z2025⟩,Z2783,Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4448 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1146 u94 94),(R (R Z5476 u22 22) u100 100),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2997⟩,⟨⟨(R Z348 u79 79),(R Z4786 u26 26),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1383,Z5823,Z1383,Z1383⟩,⟨(R Z2457 u16 16),(R Z7371 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3339⟩,⟨⟨Z512,Z5042,Z512,Z512⟩,⟨(R u107 Z1827 107),(R Z6276 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2659,Z2659⟩,Z3738⟩,⟨⟨(R u23 Z941 23),(R (R (R (R Z5275 u15 15) u32 32) u62 62) u79 79),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z2057,Z6713,Z2057,Z2057⟩,Z2834,Z4120⟩⟩,⟨⟨⟨Z172,(R Z4566 u32 32),Z172,Z172⟩,⟨(R u23 Z1163 23),(R (R Z5609 u26 26) u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2269 107),Z7125,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3047⟩,⟨⟨(R Z375 u16 16),(R (R Z4866 u32 32) u62 62),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1423,Z5956,Z1423,Z1423⟩,⟨(R u113 Z2509 113),Z7429,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5198 u15 15) u32 32) u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u109 Z1918 109),Z6404,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z7662,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3816⟩,⟨⟨Z994,(R (R Z5292 u15 15) u79 79),Z994,Z994⟩,⟨Z2083,(R (R Z6769 u16 16) u92 92),Z2083,Z2083⟩,Z2863,(R (R (R Z4215 u15 15) u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4252 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R (R (R Z5312 u15 15) u62 62) u79 79),Z1022,Z1022⟩,⟨Z2155,Z6869,Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),Z4680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1246,Z5697,Z1246,Z1246⟩,⟨(R u109 Z2321 109),Z7212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z397,(R (R Z4930 u15 15) u79 79),Z397,Z397⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z6084,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2550 113),Z7507,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨Z822,(R (R (R (R Z5220 u15 15) u22 22) u62 62) u79 79),Z822,Z822⟩,⟨Z1991,(R Z6494 u92 92),Z1991,Z1991⟩,⟨Z2770,Z7805,Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4340 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5411,Z1122,Z1122⟩,⟨(R u43 Z2218 43),Z6960,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2984⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4769 u15 15) u22 22) u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1306 u93 93),(R Z5789 u100 100),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2358 109),(R Z7317 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3237⟩,⟨⟨Z488,(R Z4965 u22 22),Z488,Z488⟩,⟨Z1742,Z6178,Z1742,Z1742⟩,⟨(R u113 Z2612 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩,⟨⟨Z920,(R (R Z5253 u15 15) u79 79),Z920,Z920⟩,⟨Z2044,Z6660,Z2044,Z2044⟩,Z2792,Z4048⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4464 u26 26) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1151 23),(R Z5489 u22 22),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2240 107),Z7050,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4804 u22 22) u100 100),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1398,Z5840,Z1398,Z1398⟩,⟨Z2476,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2476,Z2476⟩,Z3375⟩,⟨⟨(R u43 Z528 43),Z5046,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1841,Z6304,Z1841,Z1841⟩,⟨Z2667,(R (R Z7611 u64 64) u128 128),Z2667,Z2667⟩,Z3760⟩,⟨⟨Z972,(R (R (R Z5279 u15 15) u79 79) u100 100),Z972,Z972⟩,⟨Z2061,Z6734,Z2061,Z2061⟩,(R Z2838 u87 87),(R (R (R Z4193 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z179,(R Z4574 u32 32),Z179,Z179⟩,⟨(R u23 Z1167 23),(R (R Z5613 u26 26) u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2275 107),Z7149,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z379 u16 16),(R Z4872 u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5980,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u113 Z2514 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩,⟨⟨Z593,(R (R Z5202 u15 15) u79 79),Z593,Z593⟩,⟨Z1939,Z6428,Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z7670,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩,⟨⟨Z998,(R (R (R Z5296 u15 15) u62 62) u79 79),Z998,Z998⟩,⟨Z2090,(R Z6796 u92 92),Z2090,Z2090⟩,Z2867,(R (R Z4224 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4280 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z5347 u26 26),Z1031,Z1031⟩,⟨Z2178,Z6889,Z2178,Z2178⟩,Z2946⟩,⟨⟨Z247,Z4700,Z247,Z247⟩,⟨(R Z1250 u87 87),(R (R Z5756 u32 32) u100 100),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u109 Z2326 109),Z7233,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3201⟩,⟨⟨Z403,(R (R Z4934 u15 15) u79 79),Z403,Z403⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z6108 u16 16),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z7514,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R (R (R Z5238 u15 15) u26 26) u79 79) u100 100),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1995,(R Z6552 u92 92),Z1995,Z1995⟩,⟨Z2774,(R (R Z7816 u64 64) u128 128),Z2774,Z2774⟩,(R Z3966 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4360 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R Z5436 u22 22) u26 26),Z1128,Z1128⟩,⟨(R u43 Z2225 43),Z6976,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2988⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4775 u15 15) u79 79) u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R Z5797 u100 100),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z500,Z4996,Z500,Z500⟩,⟨(R Z1778 u100 100),Z6206,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2617 113),(R Z7578 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩,⟨⟨Z924,(R (R Z5257 u15 15) u79 79),Z924,Z924⟩,⟨Z2049,Z6676,Z2049,Z2049⟩,(R u23 Z2807 23),Z4060⟩⟩,⟨⟨⟨Z152,Z4500,Z152,Z152⟩,⟨(R u23 Z1155 23),(R Z5507 u22 22),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2245 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z357,(R Z4826 u26 26),Z357,Z357⟩,⟨(R Z1407 u92 92),Z5854,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2484 u128 128),Z7400,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3399⟩,⟨⟨(R u107 Z554 107),(R Z5052 u62 62),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1858,(R (R Z6348 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2676,(R (R Z7629 u64 64) u128 128),Z2676,Z2676⟩,Z3764⟩,⟨⟨(R Z985 u87 87),(R (R (R (R Z5283 u15 15) u62 62) u79 79) u100 100),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2065,(R Z6738 u92 92),Z2065,Z2065⟩,Z2844,(R (R (R Z4201 u15 15) u26 26) u79 79)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4586 u32 32),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u23 Z1208 23),(R (R Z5621 u26 26) u100 100),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 Z2300 45),Z7160,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z383,Z4879,Z383,Z383⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6008,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u113 Z2518 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3546⟩,⟨⟨Z609,(R (R (R Z5206 u15 15) u62 62) u79 79),Z609,Z609⟩,⟨Z1962,(R (R Z6446 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3845⟩,⟨⟨Z1002,(R (R Z5300 u15 15) u79 79),Z1002,Z1002⟩,⟨(R Z2097 u100 100),Z6812,(R Z2097 u100 100),(R Z2097 u100 100)⟩,Z2873,(R (R Z4234 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4242 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R (R (R Z5305 u15 15) u62 62) u79 79),Z1007,Z1007⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u1 Z201 1),Z4632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1239,(R Z5642 u26 26),Z1239,Z1239⟩,⟨(R u109 Z2313 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z390,(R (R Z4921 u15 15) u79 79),Z390,Z390⟩,⟨(R u29 Z1585 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2526 49),Z7490,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨(R Z616 u92 92),(R (R (R (R Z5213 u15 15) u22 22) u79 79) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1976,Z6464,Z1976,Z1976⟩,⟨(R Z2757 u22 22),Z7718,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u92 92),(R Z5385 u100 100),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2205,Z6905,Z2205,Z2205⟩,Z2973⟩,⟨⟨Z276,Z4720,Z276,Z276⟩,⟨(R u29 Z1267 29),(R Z5770 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2331 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z446 65),(R (R Z4957 u22 22) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1678,(R Z6132 u92 92),Z1678,Z1678⟩,⟨Z2574,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2574,Z2574⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5243 u15 15) u26 26) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2018,Z6610,Z2018,Z2018⟩,Z2779,(R Z3992 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4430 u26 26) u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u94 94),(R Z5453 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z2230 107),Z7011,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2993⟩,⟨⟨Z330,(R (R Z4781 u15 15) u79 79),Z330,Z330⟩,⟨Z1360,(R Z5808 u100 100),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7357 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3327⟩,⟨⟨(R Z508 u78 78),(R Z5026 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1784,(R Z6244 u16 16),Z1784,Z1784⟩,⟨Z2647,(R (R Z7587 u64 64) u128 128),Z2647,Z2647⟩,Z3719⟩,⟨⟨Z933,(R (R (R Z5272 u15 15) u32 32) u79 79),Z933,Z933⟩,⟨Z2054,(R (R Z6698 u64 64) u128 128),Z2054,Z2054⟩,Z2821,Z4108⟩⟩,⟨⟨⟨Z162,(R Z4558 u32 32),Z162,Z162⟩,⟨(R u23 Z1160 23),(R Z5594 u26 26),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2250 43),Z7112,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z366,(R (R Z4859 u32 32) u100 100),Z366,Z366⟩,⟨Z1412,Z5861,Z1412,Z1412⟩,⟨(R u113 Z2506 113),Z7412,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨Z579,(R (R (R Z5193 u15 15) u22 22) u79 79),Z579,Z579⟩,⟨(R u45 Z1892 45),Z6380,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7647 u92 92),Z2681,Z2681⟩,Z3810⟩,⟨⟨Z991,(R (R Z5289 u15 15) u79 79),Z991,Z991⟩,⟨Z2077,(R Z6754 u92 92),Z2077,Z2077⟩,Z2856,(R (R Z4208 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4246 u15 15) u62 62) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z5309 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z227 65),Z4648,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1243,(R Z5666 u32 32),Z1243,Z1243⟩,⟨(R u109 Z2317 109),Z7208,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z394,(R (R (R Z4927 u15 15) u32 32) u79 79),Z394,Z394⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z6056,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2531 49),Z7501,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z5217 u15 15) u22 22) u79 79),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1988,Z6484,Z1988,Z1988⟩,⟨Z2762,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2762,Z2762⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4322 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5406 u62 62),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u43 Z2214 43),Z6954,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2979⟩,⟨⟨Z286,Z4748,Z286,Z286⟩,⟨(R Z1302 u93 93),(R (R Z5777 u32 32) u62 62),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7307 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u14 Z466 14),(R Z4961 u22 22),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6152,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z7546,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z5248 u15 15) u32 32) u79 79),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z2032,Z6640,Z2032,Z2032⟩,Z2787,Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4452 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u94 94),(R Z5481 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨(R Z349 u87 87),Z4794,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1384,Z5828,Z1384,Z1384⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u43 Z516 43),Z5043,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u107 Z1828 107),(R Z6284 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2661,Z7606,Z2661,Z2661⟩,Z3756⟩,⟨⟨(R u23 Z954 23),(R (R (R Z5276 u15 15) u32 32) u79 79),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z2058,Z6714,Z2058,Z2058⟩,(R Z2835 u87 87),(R (R Z4189 u15 15) u79 79)⟩⟩,⟨⟨⟨Z173,(R Z4568 u32 32),Z173,Z173⟩,⟨(R u23 Z1164 23),(R (R Z5610 u26 26) u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2271 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3052⟩,⟨⟨Z376,(R Z4868 u100 100),Z376,Z376⟩,⟨Z1433,Z5960,Z1433,Z1433⟩,⟨(R u113 Z2511 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5199 u15 15) u79 79) u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u109 Z1924 109),(R Z6412 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z7664,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3817⟩,⟨⟨Z995,(R (R Z5293 u15 15) u79 79),Z995,Z995⟩,⟨Z2084,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2084,Z2084⟩,(R Z2864 u64 64),(R (R (R Z4216 u15 15) u32 32) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4262 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5340 u26 26),Z1025,Z1025⟩,⟨Z2175,(R (R Z6873 u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z237 65),(R Z4688 u62 62),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R Z5700 u62 62),Z1247,Z1247⟩,⟨(R u109 Z2322 109),(R Z7217 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z398,(R (R Z4931 u15 15) u79 79),Z398,Z398⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z6092,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2551 113),Z7509,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨Z823,(R (R (R Z5221 u15 15) u22 22) u79 79),Z823,Z823⟩,⟨Z1992,Z6506,Z1992,Z1992⟩,⟨Z2771,(R (R Z7807 u64 64) u128 128),Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4348 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z5431 u22 22) u26 26),Z1124,Z1124⟩,⟨(R u43 Z2222 43),Z6965,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2985⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4771 u15 15) u26 26) u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R Z5791 u100 100),Z1341,Z1341⟩,⟨(R u109 Z2360 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z489,(R (R Z4981 u26 26) u32 32),Z489,Z489⟩,⟨Z1754,Z6184,Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z7567,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩,⟨⟨Z921,(R (R Z5254 u15 15) u79 79),Z921,Z921⟩,⟨Z2046,Z6664,Z2046,Z2046⟩,Z2795,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4468 u26 26),Z139,Z139⟩,⟨(R u23 Z1152 23),(R Z5494 u22 22),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2241 107),(R Z7062 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z353,(R Z4806 u22 22),Z353,Z353⟩,⟨Z1399,Z5842,Z1399,Z1399⟩,⟨Z2479,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2479,Z2479⟩,Z3378⟩,⟨⟨(R u107 Z542 107),Z5047,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1847,(R Z6312 u92 92),Z1847,Z1847⟩,⟨Z2669,Z7618,Z2669,Z2669⟩,Z3761⟩,⟨⟨Z982,(R (R (R Z5280 u15 15) u79 79) u100 100),Z982,Z982⟩,⟨Z2062,Z6735,Z2062,Z2062⟩,(R Z2839 u87 87),(R (R (R Z4194 u15 15) u22 22) u79 79)⟩⟩,⟨⟨⟨Z181,(R Z4578 u32 32),Z181,Z181⟩,⟨(R u23 Z1168 23),(R (R Z5614 u26 26) u32 32),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2278 107),Z7152,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z380,(R Z4873 u100 100),Z380,Z380⟩,⟨(R u30 (R u29 Z1468 29) 30),Z5984,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u113 Z2515 113),(R Z7445 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩,⟨⟨Z596,(R (R Z5203 u15 15) u79 79),Z596,Z596⟩,⟨Z1943,Z6432,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z7675,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨Z999,(R (R Z5297 u15 15) u79 79),Z999,Z999⟩,⟨Z2091,Z6800,Z2091,Z2091⟩,Z2869,(R (R Z4228 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4284,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R Z5348 u26 26),Z1034,Z1034⟩,⟨Z2201,Z6895,Z2201,Z2201⟩,Z2949⟩,⟨⟨(R u14 Z249 14),(R Z4704 u62 62),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1251 u87 87),(R (R Z5757 u32 32) u100 100),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 Z2327 109),Z7235,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z429 u13 13),(R (R (R Z4935 u15 15) u62 62) u79 79),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6112,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2555 113),Z7516,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R (R Z5239 u15 15) u26 26) u79 79),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1996,(R Z6556 u92 92),Z1996,Z1996⟩,⟨Z2775,(R (R Z7822 u64 64) u128 128),Z2775,Z2775⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4364 u22 22) u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R (R Z5437 u22 22) u26 26),Z1131,Z1131⟩,⟨(R u107 Z2226 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2989⟩,⟨⟨Z300,(R (R Z4776 u15 15) u79 79),Z300,Z300⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5798 u100 100),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7333 u16 16) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3263⟩,⟨⟨Z501,(R Z5000 u62 62),Z501,Z501⟩,⟨(R Z1779 u100 100),Z6220,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2628,Z7580,Z2628,Z2628⟩,Z3710⟩,⟨⟨Z926,(R (R (R (R Z5268 u15 15) u32 32) u79 79) u100 100),Z926,Z926⟩,⟨Z2050,Z6680,Z2050,Z2050⟩,Z2815,(R Z4072 u26 26)⟩⟩,⟨⟨⟨Z158,Z4504,Z158,Z158⟩,⟨(R u23 Z1156 23),(R (R Z5588 u26 26) u32 32),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2246 43),Z7089,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z359,(R Z4840 u100 100),Z359,Z359⟩,⟨(R Z1408 u92 92),Z5856,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2485 u128 128),(R Z7401 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3401⟩,⟨⟨(R u107 Z558 107),Z5053,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1859,Z6352,Z1859,Z1859⟩,⟨(R Z2677 u100 100),(R (R Z7631 u64 64) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3765⟩,⟨⟨Z986,(R (R (R Z5284 u15 15) u79 79) u100 100),Z986,Z986⟩,⟨Z2066,Z6742,Z2066,Z2066⟩,Z2846,(R (R (R Z4202 u15 15) u26 26) u79 79)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4600 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u23 Z1211 23),(R (R Z5622 u26 26) u100 100),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u45 Z2306 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z384,Z4885,Z384,Z384⟩,⟨(R u29 Z1477 29),Z6012,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),Z7468,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547⟩,⟨⟨(R Z612 u92 92),(R (R Z5207 u15 15) u79 79),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1964,(R (R Z6448 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z7706,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨Z1003,(R (R (R Z5301 u15 15) u62 62) u79 79),Z1003,Z1003⟩,⟨(R Z2098 u100 100),(R (R Z6817 u64 64) u128 128),(R Z2098 u100 100),(R Z2098 u100 100)⟩,Z2876,(R (R Z4236 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23211 ok23211)
