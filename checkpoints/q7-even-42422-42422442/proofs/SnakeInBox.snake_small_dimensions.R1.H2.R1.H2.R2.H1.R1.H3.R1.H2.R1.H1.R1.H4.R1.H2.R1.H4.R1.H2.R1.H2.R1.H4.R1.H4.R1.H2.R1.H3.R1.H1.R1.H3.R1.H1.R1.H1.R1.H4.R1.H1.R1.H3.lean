import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30113 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 475164) (lf 15637749925) (lf 15637749925)) (node (lf 15101206673) (lf 9298086860234290741312) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 11409817642) (lf 2007157) (lf 2007157))) (node (node (lf 900812294115631236) (lf 13087703092) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 99517816152213) (lf 131951999451166) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007699) (lf 116011228954686) (lf 1007699) (lf 1007699)) (node (lf 1121531562716496056) (lf 127554355527716) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805715081) (lf 1117009268907638868) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028280) (lf 9150485872852442087464) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 720657313635139596) (lf 1990851) (lf 1990851)) (node (lf 3260687) (lf 936856487249707076) (lf 3260687) (lf 3260687))) (node (node (lf 10551960965571011592206) (lf 136349106503696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1044923084413141012) (lf 7449976939) (lf 7449976939)) (lf 3359055))) (node (node (node (lf 1089541) (lf 89619861815312) (lf 1089541) (lf 1089541)) (node (lf 1400999) (lf 136347495383068) (lf 1400999) (lf 1400999)) (node (lf 134704470204565) (lf 9298113886230101524552) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 114361827065936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559941) (lf 13826023502) (lf 15944059559941) (lf 15944059559941)) (node (lf 9002839869819446395028) (lf 9298023791147809767454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056347) (lf 720657313366704136) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756252) (lf 127554489745446) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 46732801122323) (lf 756683904920027152) (lf 46732801122323) (lf 46732801122323)) (node (lf 1630403) (lf 136351522422836) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 6789140486433576091660) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 16376103028) (lf 3440925) (lf 3440925))) (node (node (lf 105563922088080) (lf 9298023783451228373008) (lf 105563922088080) (lf 105563922088080)) (node (lf 15906513037) (lf 139653010145376) (lf 15906513037) (lf 15906513037)) (node (lf 8389533805) (lf 846774596413046804) (lf 8389533805) (lf 8389533805)) (lf 3539287))) (node (node (node (lf 11074183301) (lf 116559171977244) (lf 11074183301) (lf 11074183301)) (node (lf 1974465) (lf 1144024264971190300) (lf 1974465) (lf 1974465)) (node (lf 2023641) (lf 9371954912317672259668) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618382004) (lf 1071986464424575084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9731956871) (lf 16912769148) (lf 9731956871) (lf 9731956871)) (node (lf 136901614280873) (lf 7084360464600666636328) (lf 136901614280873) (lf 136901614280873)) (node (lf 1040479) (lf 6789140484234552836104) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 127554758180906) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253975) (lf 7379409277394614468624) (lf 253975) (lf 253975)) (node (lf 13893181639) (lf 9298086853637220974644) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1062952875548573708) (lf 16040911047) (lf 16040911047)) (lf 3309863)) (node (node (lf 125906229469349) (lf 9298275985030361579536) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364644899552838074382) (lf 1080973869248479290) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 114359142055956) (lf 140203907735759) (lf 140203907735759)) (lf 3211625))) (node (node (node (lf 1140924423) (lf 878307491057238046) (lf 1140924423) (lf 1140924423)) (node (lf 133052920774802) (lf 1135043453861691420) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 122606553661476) (lf 6510288969) (lf 6510288969)) (node (lf 66528440295481) (lf 97867541135396) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224988445433233416) (lf 927847087293972544) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16912982196) (lf 138549740404776) (lf 16912982196) (lf 16912982196)) (node (lf 1013431976446263456) (lf 882808890184990728) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326211) (lf 882808893406216248) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 98965710602256) (lf 1946378259) (lf 1946378259)) (node (lf 99135754527527676485877768) (lf 16107044922) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 846770197963816974) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 57727112241189) (lf 900812289282998300) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843385361) (lf 1117024657037197370) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792527921232) (lf 11007164452) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3342709)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 14227767324) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353681) (lf 9371900858127027437632) (lf 132506252353681) (lf 132506252353681)) (node (lf 64329148440629) (lf 1062947379332612146) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 2885804043) (lf 1080971125033140276) (lf 2885804043) (lf 2885804043)) (node (lf 103916265447573) (lf 864777994169171998) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007643) (lf 127557510332520) (lf 1007643) (lf 1007643)) (node (lf 8389615723) (lf 846774597621006374) (lf 8389615723) (lf 8389615723))) (node (node (lf 7674566190327676371080) (lf 1117015863829921888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106115691421857) (lf 8265096200508301541416) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 1044949475376562256) (lf 3408145) (lf 3408145))) (node (node (lf 88521357615255) (lf 900799095143612432) (lf 88521357615255) (lf 88521357615255)) (node (lf 1925323) (lf 131955220676686) (lf 1925323) (lf 1925323)) (node (lf 7181262891) (lf 10738630676) (lf 7181262891) (lf 7181262891)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1116999919636250640) (lf 2483134469) (lf 2483134469)) (node (lf 1564839) (lf 927847081589604380) (lf 1564839) (lf 1564839)) (node (lf 9002984002601856041108) (lf 9372026963314640552008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028069) (lf 134153036365940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887580933094851559428) (lf 14228676692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953542185) (lf 9298059819944828796958) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 738678308946083848) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180221) (lf 97867943788586) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5704687637) (lf 864770297587531792) (lf 5704687637) (lf 5704687637)) (node (lf 11953868501719538221060) (lf 8265006135112823734324) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 846767998806310924) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 127557308317776) (lf 3359007) (lf 3359007))) (node (node (lf 123158188531856) (lf 9298059812248247402512) (lf 123158188531856) (lf 123158188531856)) (node (lf 1062970472298791108) (lf 138555109113976) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484331) (lf 846777894947979284) (lf 16980484331) (lf 16980484331)) (lf 3375457))) (node (node (node (lf 1105927) (lf 131952334995484) (lf 1105927) (lf 1105927)) (node (lf 16174620817) (lf 1117005965339246620) (lf 16174620817) (lf 16174620817)) (node (lf 1728663) (lf 9298276037806919712880) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 15973220462) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261812) (lf 8855247895680004816936) (lf 136352328261812) (lf 136352328261812)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 9002839868166017318962) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86871553228934) (lf 9297870661063897497616) (lf 86871553228934) (lf 86871553228934)) (node (lf 8486430125394151096454) (lf 9371900851529957670964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 8412526037914533249156) (lf 86865311154204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092566125297806) (lf 1008919572671742010) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 134150351650836) (lf 17114718439) (lf 17114718439)) (lf 3162479))) (node (node (node (lf 2751537157) (lf 1080971123556745246) (lf 2751537157) (lf 2751537157)) (node (lf 64325255864371) (lf 92369580261406) (lf 64325255864371) (lf 64325255864371)) (node (lf 729161) (lf 129756533358700) (lf 729161) (lf 729161)) (node (lf 13872496543863466033208) (lf 9002839860469435924516) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1225023080250834952) (lf 1080971125838446656) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 69823350956063) (lf 954855485616898088) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 1071960074534895624) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1071960077756121144) (lf 3547567) (lf 3547567))) (node (node (lf 2080595979) (lf 8264952072126085890064) (lf 2080595979) (lf 2080595979)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 1044938477173276686) (lf 136904835899593) (lf 136904835899593)) (lf 3522881)) (node (node (lf 31338833158153) (lf 1080956277062172700) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 1144050653250650170) (lf 14027448521) (lf 14027448521)) (node (lf 16175194321) (lf 103365234393126) (lf 16175194321) (lf 16175194321)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 16912449564) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 9298276011418640646208) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 855785095008075832) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624254603) (lf 475171) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 1080950779504181278) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 14966833214) (lf 2056413) (lf 2056413)) (node (lf 16980599027) (lf 855787294433984550) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 1144037463741677664) (lf 10134659219) (lf 10134659219)) (node (lf 12953559225) (lf 9372062974519473537064) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 801728703997820940) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1062977068025610344) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627843104918) (lf 1116971880478621712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027415693) (lf 123159530176596) (lf 14027415693) (lf 14027415693)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 89620801110044) (lf 4630814725) (lf 4630814725)) (node (lf 1958079) (lf 1135012667535654940) (lf 1958079) (lf 1958079)) (node (lf 729111) (lf 9298113889528636407886) (lf 729111) (lf 729111)) (node (lf 136905641205941) (lf 1044942876427747396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 66524279119913) (lf 9150539910550412492830) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305045) (lf 828750301493657608) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 101166478721066) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 98966046916740) (lf 1080943082922541072) (lf 98966046916740) (lf 98966046916740)) (node (lf 14295834821) (lf 7822320306140008218676) (lf 14295834821) (lf 14295834821)) (node (lf 7449944167) (lf 846774595876175884) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 134155988795496) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 9298086833846011674640) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 927847081589604410) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 101165002326036) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 136347495456796) (lf 9597689991) (lf 9597689991)) (node (lf 32439150206995) (lf 1117009263874179100) (lf 32439150206995) (lf 32439150206995)) (node (lf 1630359) (lf 122608164077576) (lf 1630359) (lf 1630359)) (node (lf 13798732086666477846630) (lf 8560036937906308562980) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 113810124955783) (lf 123156241842234) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638576115755) (lf 11274764328) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148553160883421374) (lf 1062952878098710578) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1261038683465875464) (lf 756683906128085008) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 81373390077966) (lf 62129453998121) (lf 62129453998121)) (lf 3326259)) (node (node (lf 1324114368224616482) (lf 954849988058529820) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 53331750412361) (lf 1144027563506122810) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 828752502127525924) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 1134996726899245086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885013) (lf 116011094540324) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 936852087592583204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520417992841) (lf 1008916280780783688) (lf 88520417992841) (lf 88520417992841)) (node (lf 17114341567) (lf 7600923341861002149928) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 7674701293364533772296) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))) (node (node (lf 86871821664394) (lf 9371756716550672252944) (lf 86871821664394) (lf 86871821664394)) (node (lf 128107132035209) (lf 131954281152576) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 12617629710) (lf 132506789159081) (lf 132506789159081)) (lf 3227973)) (node (node (lf 11342766245) (lf 12080021532) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 11141382182) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 878288798419763216) (lf 1597579) (lf 1597579)) (node (lf 7315218469) (lf 113254932627484) (lf 7315218469) (lf 7315218469)) (node (lf 64327135043605) (lf 9150512912042392404040) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1098979474886524984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 846753704886501384) (lf 2056403) (lf 2056403)) (node (lf 1144052860663513322) (lf 1071960076548161574) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 12013756563) (lf 1144046259834699888) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118368) (lf 113261777895476) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 1044923083876270092) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1071986466303623276) (lf 3490073) (lf 3490073))) (node (node (lf 106113677910161) (lf 7600923328666862616592) (lf 106113677910161) (lf 106113677910161)) (node (lf 15906513093) (lf 139652204838996) (lf 15906513093) (lf 15906513093)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 10939219996) (lf 13221568645) (lf 13221568645)) (node (lf 1581225) (lf 1008916274136809500) (lf 1581225) (lf 1581225)) (node (lf 103367511432038938879508502) (lf 9298239990318203011150) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 13959954512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593097067841052678) (lf 16107724912) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8120705081) (lf 9298275992726942973982) (lf 8120705081) (lf 8120705081)) (node (lf 16980353237) (lf 1062937482117349384) (lf 16980353237) (lf 16980353237)) (node (lf 1139544861982818492) (lf 1044938479052324906) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 954862087049461892) (lf 6641539514444890226704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15369674949) (lf 9298059832039456702516) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 855787292689154060) (lf 16040927463) (lf 16040927463)) (lf 3326245)) (node (node (lf 1466531) (lf 9298167898639304491024) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 1144019866924613690) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 1098981673104474132) (lf 69826438291535) (lf 69826438291535)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 139651063988252) (lf 11208417415) (lf 11208417415)) (node (lf 98968060313746) (lf 1144037459110920220) (lf 98968060313746) (lf 98968060313746)) (node (lf 6510288981) (lf 122608164126734) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 93469494558756) (lf 17114783987) (lf 17114783987))) (node (node (lf 9346855575561) (lf 139646432919587) (lf 9346855575561) (lf 9346855575561)) (node (lf 139101174472885) (lf 116559507521576) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714764496) (lf 7674674271766769500168) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 9003074055346641010738) (lf 3195139) (lf 3195139))) (node (node (lf 1261056277933637640) (lf 8855193839290336739344) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 57729796874249) (lf 13422362682) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1062937482520002574) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162431)) (node (node (lf 1035920284480454790) (lf 810740295393411100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412305) (lf 1135023662652096570) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1044925284241702948) (lf 62129722695761) (lf 62129722695761)) (lf 3482023))) (node (node (node (lf 756683911430455428) (lf 13087604776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103916265447603) (lf 10603675678) (lf 103916265447603) (lf 103916265447603)) (node (lf 761931) (lf 14966669354) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 1098981674178215972) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9731940489) (lf 1144024269602144328) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 882809993186279486) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873654468620) (lf 113259361976336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8560226109437932765320) (lf 116561655005256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 801728704534691860) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408201)) (node (node (lf 128105521160359) (lf 927840484519739420) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206729) (lf 9371846814931498893376) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 882798996190953514) (lf 16443662515) (lf 16443662515)) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 12885426204) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948497) (lf 9371873836529263165504) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867123) (lf 828760198708920370) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1006739467) (lf 900827139937992756) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 136350046027806) (lf 134702322573477) (lf 134702322573477)) (node (lf 679963) (lf 116011631607876) (lf 679963) (lf 679963)) (node (lf 1121530463204868280) (lf 129753378816036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 114909770817673) (lf 1135023667417153620) (lf 114909770817673) (lf 114909770817673)) (node (lf 21475369016) (lf 9298059825442386935848) (lf 21475369016) (lf 21475369016)) (node (lf 1990819) (lf 6567707499954620760076) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 1044942878306795588) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399830) (lf 138548129792016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7181295691) (lf 139651399532616) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 1062937482922655764) (lf 7315742795) (lf 7315742795)) (lf 3440975))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 1564843) (lf 138546787074076) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320661) (lf 127555966599272) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140957189) (lf 14227767331) (lf 1140957189) (lf 1140957189)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 846758102933078024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065690716) (lf 6789203553321033809962) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1946329093) (lf 810727101253779472) (lf 1946329093) (lf 1946329093)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 846766899294666764) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 7674728344649111994430) (lf 3473693) (lf 3473693))) (node (node (lf 123156108132496) (lf 9371810759746200797200) (lf 123156108132496) (lf 123156108132496)) (node (lf 15906611397) (lf 136355548954736) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314408036) (lf 8707664924895688933396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 116561319460892) (lf 13221666949) (lf 13221666949)) (node (lf 1974417) (lf 954876376337989660) (lf 1974417) (lf 1974417)) (node (lf 1777815) (lf 9372026969911710318676) (lf 1777815) (lf 1777815)) (node (lf 9150688575524852891828) (lf 1099008062188847212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184553) (lf 7379508369780556333096) (lf 136902151184553) (lf 136902151184553)) (node (lf 778271) (lf 846766899026231304) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 129753781469226) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 188423) (lf 7600770206279531741200) (lf 188423) (lf 188423)) (node (lf 15503794375) (lf 8265096207105371308084) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1071960074803331084) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 810740302977712260) (lf 9372062961325334003728) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 131405666967695) (lf 1117002666804314170) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 127553281785876) (lf 17114734831) (lf 17114734831)) (lf 3309929))) (node (node (node (lf 2751537159) (lf 900827138461597726) (lf 2751537159) (lf 2751537159)) (node (lf 1482805) (lf 1144050653250650140) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 116010423418930) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 846777896021721124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389073414974177288) (lf 927847081589628992) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564735) (lf 139649252048936) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 936852085713534984) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 936852088934760504) (lf 3350935) (lf 3350935))) (node (node (lf 1946378251) (lf 7084360451406527102992) (lf 1946378251) (lf 1946378251)) (node (lf 99135754527527676485861384) (lf 16643981370) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 846777894545326094) (lf 136904835915977) (lf 136904835915977)) (lf 3440961)) (node (node (lf 31338833174537) (lf 927833887449874460) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192721) (lf 1135039055815114810) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 765703206855852070) (lf 132507192107241) (lf 132507192107241)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 15637749897) (lf 15033171996) (lf 15637749897) (lf 15637749897)) (node (lf 8855446076609906933904) (lf 8855446067257749012544) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 68727597867109) (lf 1098976176351641650) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9597722763) (lf 1116999922052169780) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 900806791725006878) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 134154580099188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615675) (lf 846777896155938854) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1117015865977405536) (lf 1204243) (lf 1204243)) (node (lf 12953575609) (lf 8855446054063609479208) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 738678309214519308) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 1062963873886077008) (lf 3440913) (lf 3440913))) (node (node (lf 105014166282395) (lf 927820693310488592) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663115) (lf 136353267253326) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 6567779561946705330196) (lf 16040960235) (lf 16040960235)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 1134996725959720976) (lf 4630618117) (lf 4630618117)) (node (lf 1368207) (lf 954868679756480540) (lf 1368207) (lf 1368207)) (node (lf 9003002017000365523092) (lf 9298276015816687157320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 1540256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731940491) (lf 15033172003) (lf 9731940491) (lf 9731940491)) (node (lf 4362543157) (lf 9371846796239801221150) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 747685508200841224) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 846777896424374314) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 46732801187861) (lf 900799095143366672) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940559313576148996) (lf 9150449850652492824628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 129756331606096) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 9371846788543219826704) (lf 303139) (lf 303139)) (node (lf 990906280788394124) (lf 139654620758136) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177957) (lf 7674674278363839266836) (lf 16175177957) (lf 16175177957)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 131954482479132) (lf 1006706695) (lf 1006706695)) (node (lf 16174817425) (lf 1135020364117164060) (lf 16174817425) (lf 16174817425)) (node (lf 1827015) (lf 9372081032898448162936) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 16375873652) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671480971) (lf 105564055535674) (lf 10671480971) (lf 10671480971)) (node (lf 136351858458792) (lf 9150395800859894513704) (lf 136351858458792) (lf 136351858458792)) (node (lf 1826975) (lf 6789149491433807593480) (lf 1826975) (lf 1826975)) (node (lf 1148555360443678942) (lf 101167015591986) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3825393685) (lf 9371657637358869921808) (lf 3825393685) (lf 3825393685)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 129751768203276) (lf 62129454227529) (lf 62129454227529)) (lf 3391789)) (node (node (lf 1026919682161262724) (lf 864777994168942620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125265038) (lf 1080977167783411770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 747687708834709540) (lf 16040911055) (lf 16040911055)) (lf 3244399))) (node (node (node (lf 2751602697) (lf 1116979577059827742) (lf 2751602697) (lf 2751602697)) (node (lf 29140480991253) (lf 7379454321087469649950) (lf 29140480991253) (lf 29140480991253)) (node (lf 991321) (lf 129757338665068) (lf 991321) (lf 991321)) (node (lf 113643491687329514818043960) (lf 101166076067876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 79724190736521) (lf 1135012670153392192) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823216705567) (lf 1080956277062320168) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1098981672299167752) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1098981675520393272) (lf 3178761) (lf 3178761))) (node (node (lf 3959676955) (lf 8855247882485865283600) (lf 3959676955) (lf 3959676955)) (node (lf 128107132035269) (lf 113262583201856) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 1062952875682791438) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 57728185999397) (lf 1116985074618007580) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206735) (lf 1144052852273938490) (lf 15101206735) (lf 15101206735)) (node (lf 16175177961) (lf 1044926383753330726) (lf 16175177961) (lf 16175177961)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 10994736881380117200906) (lf 17046683676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1990867) (lf 9372062987713613070400) (lf 1990867) (lf 1990867)) (node (lf 66528305913909) (lf 936849888300892216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476787339) (lf 1335354) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 1116979577060016158) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 14161576004) (lf 1810587) (lf 1810587)) (node (lf 16980599019) (lf 882808892198256678) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1117024662070427760) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171361) (lf 12080070708) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 828750301762093068) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1071984267280367720) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627843104910) (lf 1134986279256539152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15906463941) (lf 131955623329876) (lf 15906463941) (lf 15906463941)) (node (lf 16846282987) (lf 90169885884436) (lf 16846282987) (lf 16846282987)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 107212987154460) (lf 9463472261) (lf 9463472261)) (node (lf 1958031) (lf 1144019866924613660) (lf 1958031) (lf 1958031)) (node (lf 974919) (lf 9371900865823608832078) (lf 974919) (lf 974919)) (node (lf 136905641074869) (lf 1062957274937262148) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 1843421) (lf 103364831543304) (lf 1843421) (lf 1843421)) (node (lf 1139548161054572732) (lf 855787294702420010) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 116558232961156) (lf 1116971880478375952) (lf 116558232961156) (lf 116558232961156)) (node (lf 15369576645) (lf 8265042163909842763828) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 846777894411108364) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 134156257230956) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 9371873810140984098832) (lf 1351843) (lf 1351843)) (node (lf 1062970472298741900) (lf 1080969471201902650) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1957999) (lf 882808890990297108) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 136352529055772) (lf 10134560903) (lf 10134560903)) (node (lf 11289668610479358230546) (lf 1144030862041055260) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 2023575) (lf 116011094343692) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 91270471270436) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892837519) (lf 131952334995514) (lf 13892837519) (lf 13892837519)) (node (lf 11585104751532957909018) (lf 105564391079976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348696) (lf 846770197561163784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 1098981675117740082) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1261056275651919880) (lf 7084306408210998558736) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57729796874309) (lf 9298276004821570879540) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 738678309348737038) (lf 66527500509225) (lf 66527500509225)) (lf 3359035)) (node (node (lf 10847144904496058220550) (lf 1080950779503951900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434569) (lf 1008922871206674490) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 103365100175396) (lf 62129856946281) (lf 62129856946281)) (lf 3408241))) (node (node (node (lf 110512261111943) (lf 1135014319085289502) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864357) (lf 7822230222052832739358) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272265) (lf 14966620196) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 1044938478649671716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956873) (lf 1080973874818842696) (lf 9731956873) (lf 9731956873)) (node (lf 140200686117023) (lf 7822284270745919422504) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 8560145008904202862600) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 9003074058645175894072) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 9664151568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107668906121) (lf 136352327729216) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 738678309751390228) (lf 136904835670185) (lf 136904835670185)) (lf 3260741)) (node (node (lf 12416524455) (lf 98959939239964) (lf 12416524455) (lf 12416524455)) (node (lf 114912858284177) (lf 8855337980866691924032) (lf 114912858284177) (lf 114912858284177)) (node (lf 1990771) (lf 801734202898137130) (lf 1990771) (lf 1990771)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 878300893047848976) (lf 1335443) (lf 1335443)) (node (lf 7315218445) (lf 116553870163996) (lf 7315218445) (lf 7315218445)) (node (lf 102762974726248130400632900) (lf 9298086864632337252424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389300) (lf 12349341752) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 7600923336363444011038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 7231754255613330292744) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1098981674312433702) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1135043458626453624) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 116560312827956) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1062937482385784844) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1099008064067895404) (lf 3522841) (lf 3522841))) (node (node (lf 123705863954577) (lf 8265006115321614434320) (lf 123705863954577) (lf 123705863954577)) (node (lf 14027366541) (lf 131956428636256) (lf 14027366541) (lf 14027366541)) (node (lf 15772246187) (lf 846770198366470164) (lf 15772246187) (lf 15772246187)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 105564055535644) (lf 10000375941) (lf 10000375941)) (node (lf 1384593) (lf 1080973869248479260) (lf 1384593) (lf 1384593)) (node (lf 1777875) (lf 9298276019115222040654) (lf 1777875) (lf 1777875)) (node (lf 134705544077493) (lf 1062977066146562152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87420906365067) (lf 16644333688) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639529) (lf 9372062969021915398174) (lf 8120639529) (lf 8120639529)) (node (lf 2072797) (lf 1098966279136378888) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 1062952877561839658) (lf 2089087) (lf 2089087))) (node (node (lf 116560313360516) (lf 86871082516496) (lf 116560313360516) (lf 116560313360516)) (node (lf 14295801989) (lf 7822347327737772490804) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 882808890453426188) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 3557105701) (lf 9371954874934276915216) (lf 3557105701) (lf 3557105701)) (node (lf 100948774286038799349235726) (lf 927851479636181050) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 12617678868) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 133052988022946) (lf 1117024657037197340) (lf 133052988022946) (lf 133052988022946)) (node (lf 5973385289) (lf 116011094409236) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 6789203550022498926628) (lf 17114783975) (lf 17114783975))) (node (node (lf 44531361898509) (lf 900825489529700416) (lf 44531361898509) (lf 44531361898509)) (node (lf 12886450356) (lf 123156577386536) (lf 12886450356) (lf 12886450356)) (node (lf 8302034753247350751392) (lf 8560117987306438590472) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227907) (lf 129754318340146) (lf 3227907) (lf 3227907))) (node (node (lf 1261056277933621256) (lf 9150341744470226436112) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 99135754527527676485877828) (lf 13825065018) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 1098966279539032078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277119)) (node (node (lf 1384489) (lf 11274616860) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 1080987063388209210) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 1062939682751217700) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545))) (node (node (node (lf 900799099506311300) (lf 12080021539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 105563719991326) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 116011094655026) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933496) (lf 12617809956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805715085) (lf 1135020366734786638) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028280) (lf 9298023796645367906344) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 1044939579771912254) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 123158724870216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 828750302298963988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424585)) (node (node (lf 128104447402121) (lf 1116991671687872540) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948553) (lf 8265069192104676802624) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243)) (lf 3391869))))) (node (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 13422362652) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353737) (lf 9150539929242110165056) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329415253) (lf 103366039699506) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2885787659) (lf 954870335466537012) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 138549069316126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 116012436914256) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 134151425392676) (lf 2056315) (lf 2056315))) (node (node (lf 14026940553) (lf 1144030866671910996) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421881) (lf 9371846801737359360040) (lf 106115691421881) (lf 106115691421881)) (node (lf 1597603) (lf 6789068428839538032652) (lf 1597603) (lf 1597603)) (node (lf 3326223) (lf 1071964476071067716) (lf 3326223) (lf 3326223))) (node (node (lf 10551960982613777399822) (lf 139647641436176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302214667) (lf 116562057658446) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 1071944682177413140) (lf 7315742763) (lf 7315742763)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 878307490117713936) (lf 2483101701) (lf 2483101701)) (node (lf 1400975) (lf 139646432919580) (lf 1400975) (lf 1400975)) (node (lf 8117540287063797563540) (lf 9150666034429723279432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320629) (lf 129754989854828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946296333) (lf 14228414548) (lf 1946296333) (lf 1946296333)) (node (lf 9002857885867424645268) (lf 8855337962174994251806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 8781316786604770230280) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037532) (lf 846774597889441834) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3557007381) (lf 9663905808) (lf 3557007381) (lf 3557007381)) (node (lf 1613893) (lf 139650057355316) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 8560172060188781084734) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531870) (lf 7822320286348798918672) (lf 123158188531870) (lf 123158188531870)) (node (lf 15906414733) (lf 138554572243056) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091627) (lf 9002812830075578630164) (lf 139104396091627) (lf 139104396091627)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 123156241842204) (lf 13221798021) (lf 13221798021)) (node (lf 12953395345) (lf 1008919572671741980) (lf 12953395345) (lf 12953395345)) (node (lf 1728711) (lf 9298276022413756923988) (lf 1728711) (lf 1728711)) (node (lf 9298262528114529304756) (lf 15839002732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671497359) (lf 17046683683) (lf 10671497359) (lf 10671497359)) (node (lf 105565532881064) (lf 7600869298665473605672) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843423) (lf 7231862342004387381256) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 846777896961245234) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546515) (lf 8855148803294062952464) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 8855392017465150701620) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 12617613324) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 1026919682362613922) (lf 9372080975723843518480) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8781650092566125297862) (lf 1135017065582231610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 9003074038853966594068) (lf 16175194319) (lf 16175194319)) (lf 3342697))) (node (node (node (lf 4899020807) (lf 954870333990141982) (lf 4899020807) (lf 4899020807)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 794713) (lf 122607493185586) (lf 794713) (lf 794713)) (node (lf 13872496543863466164312) (lf 8560118002699601379364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1225023080250851340) (lf 954870336271843392) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35738356244511) (lf 900812289283145768) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 1044938476770623496) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 1044938479991849016) (lf 3482023) (lf 3482023))) (node (node (lf 3959660571) (lf 7379508356586416799760) (lf 3959660571) (lf 3959660571)) (node (lf 128106595147973) (lf 16912449594) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 882808890587643918) (lf 136904835915945) (lf 136904835915945)) (lf 3473729)) (node (node (lf 57728185999399) (lf 954855485616750620) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396644407632502259728) (lf 1144046255204073530) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194349) (lf 801732003874881574) (lf 16175194349) (lf 16175194349)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 16107044892) (lf 128105521160329) (lf 128105521160329)) (node (lf 696403) (lf 9150666030031676768320) (lf 696403) (lf 696403)) (node (lf 68727597867093) (lf 11946688562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 1135014320561684532) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 954849988058759198) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1728700) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 8560118003799113007142) (lf 8523833403) (lf 8523833403))) (node (node (lf 1543675923) (lf 1135030262339436640) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389089) (lf 9150666016837537234984) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 747685508469276684) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1071971073140834384) (lf 3457297) (lf 3457297))) (node (node (lf 105014166282391) (lf 1008885487811117072) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893197963) (lf 138552290541646) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 6789140490831622602772) (lf 16846266603) (lf 16846266603)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 1135014318145765392) (lf 2483200005) (lf 2483200005)) (node (lf 1958055) (lf 1080969471201902620) (lf 1958055) (lf 1958055)) (node (lf 729159) (lf 9372081006510169096264) (lf 729159) (lf 729159)) (node (lf 139104933028021) (lf 1062953976402378814) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731940485) (lf 15033720928) (lf 9731940485) (lf 9731940485)) (node (lf 66524816023605) (lf 9150512888952648220702) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 765699906710355976) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 8707691958588081111082) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 117110136283283) (lf 927820693310242832) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 846770197829599244) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 134154378182736) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 8855364976076177129488) (lf 319523) (lf 319523)) (node (lf 1062963874826322060) (lf 139654889193596) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980517101) (lf 8707691946493453205524) (lf 16980517101) (lf 16980517101)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 136347495194652) (lf 2617319431) (lf 2617319431)) (node (lf 131954281611408) (lf 1144027563506122780) (lf 131954281611408) (lf 131954281611408)) (node (lf 2023647) (lf 950360685572194312) (lf 2023647) (lf 2023647)) (node (lf 8523800691) (lf 6789149506826970382372) (lf 8523800691) (lf 8523800691))) (node (node (lf 113810124955787) (lf 113260637044794) (lf 113810124955787) (lf 113810124955787)) (node (lf 136352328261800) (lf 9297969753449839362088) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843297) (lf 846767998537875464) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 882808893003563058) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825393673) (lf 6641584550441164013584) (lf 3825393673) (lf 3825393673)) (node (lf 57729259987013) (lf 9150593965840568942644) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 720657313769357326) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 1368103) (lf 900806791724777500) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1117005965339246650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 765702107344224292) (lf 17114718415) (lf 17114718415)) (lf 3285391))) (node (node (node (lf 4899086345) (lf 1116979577060089886) (lf 4899086345) (lf 4899086345)) (node (lf 64324987412517) (lf 8855193846986918133790) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 134155385176180) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543862660726840) (lf 855787294299766820) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520417992845) (lf 1135014321366990912) (lf 88520417992845) (lf 88520417992845)) (node (lf 1432213954964701214) (lf 1134999473396072488) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1990885) (lf 12617580552) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 12617973816) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 9150395787665754980368) (lf 10671579283) (lf 10671579283)) (node (lf 128107668906181) (lf 116561118134336) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 1071960074937548814) (lf 136905372803273) (lf 136905372803273)) (lf 3178821)) (node (node (lf 57727112224777) (lf 1134999473395925020) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948559) (lf 7600959383852160712768) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 1062940782262845478) (lf 16175177937) (lf 16175177937)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 89619861569552) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 105557411708956) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728659) (lf 9372081002112122585152) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 1044936279357980728) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11476885643) (lf 548922) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460773) (lf 1134993975837933598) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 16376291444) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 936852087726800934) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 12953559201) (lf 105565196386356) (lf 12953559201) (lf 12953559201)) (node (lf 7315693605) (lf 103364831576076) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 1099005865044639848) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843072142) (lf 1143993478645497872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624713357) (lf 136353669906516) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 846767999343181844) (lf 16040943819) (lf 16040943819)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 1335324) (lf 10000343173) (lf 10000343173)) (node (lf 16040419471) (lf 927851479636181020) (lf 16040419471) (lf 16040419471)) (node (lf 581655) (lf 9298167932724164952142) (lf 581655) (lf 581655)) (node (lf 139104664461525) (lf 13154648132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961376916589078724614) (lf 16107462768) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362543145) (lf 9150666011339979096094) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 936836692550746120) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 882808892466692138) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 116560313360530) (lf 1134986279256293392) (lf 116560313360530) (lf 116560313360530)) (node (lf 13490495621) (lf 8855337974269622157364) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 8707691942095406694412) (lf 7986864231) (lf 7986864231)) (node (lf 3178789) (lf 134156391448686) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 9150539902853831098384) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1116998268757737530) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 936852086518841364) (lf 69826572574799) (lf 69826572574799)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 138549404860444) (lf 11208302727) (lf 11208302727)) (node (lf 11289920812058490978322) (lf 1080987063388209180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002143725928598) (lf 14966423564) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 6789167521225479897124) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600770206283894702214) (lf 138549404860474) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11585104751532957843482) (lf 109962437656616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315920) (lf 846774595607740424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 12617924658) (lf 3162371) (lf 3162371))) (node (node (lf 1261056277933637652) (lf 7822176171160722800656) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 44535120437257) (lf 9372080995515052818484) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 828750301896310798) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803)) (node (node (lf 10847144904496058220550) (lf 1116979577059786780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523123217) (lf 1080980466318344250) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 882795697656070180) (lf 62129856946257) (lf 62129856946257)) (lf 3441009))) (node (node (node (lf 110512261111941) (lf 1144021518340046878) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864341) (lf 9150395795362336374814) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950553) (lf 116011094556710) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 1062952877159186468) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805715087) (lf 1117002671837872200) (lf 10805715087) (lf 10805715087)) (node (lf 17114325151) (lf 8265006128515753967656) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 129754720993336) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 105562780467216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262142083443769540) (lf 138551351017536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 747685509006147604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509)) (node (node (lf 11342766217) (lf 864790088797028380) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353743) (lf 9150485886046581620800) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 828755800662409258) (lf 7852679219) (lf 7852679219)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 7315169293) (lf 123151745237020) (lf 7315169293) (lf 7315169293)) (node (lf 102762089264516544363790356) (lf 8265096218100487585864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434528969722038816768052) (lf 104466222415934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15944059559947) (lf 13423108168) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857885867424759972) (lf 8855301933377975222302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 720654014831771656) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 12617826342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946329107) (lf 1144052856904466556) (lf 1946329107) (lf 1946329107)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1098966279404814348) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 15839232108) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454623) (lf 8855301925681393827856) (lf 123708011454623) (lf 123708011454623)) (node (lf 15906611409) (lf 136354475212896) (lf 15906611409) (lf 15906611409)) (node (lf 1941613) (lf 9002776801278559600660) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 109962102112284) (lf 11074117765) (lf 11074117765)) (node (lf 1974441) (lf 1117002666804314140) (lf 1974441) (lf 1974441)) (node (lf 1827033) (lf 9372062995410194464846) (lf 1827033) (lf 1827033)) (node (lf 9298276040563618513108) (lf 1099005863165591656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 16644595832) (lf 9731956875) (lf 9731956875)) (node (lf 106115288703145) (lf 9372080983420424912926) (lf 106115288703145) (lf 106115288703145)) (node (lf 794719) (lf 10738532360) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 1071960076816597034) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 711647909854298128) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 8265069185507607035956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 936852085981970444) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 6778331173) (lf 9150666003643397701648) (lf 6778331173) (lf 6778331173)) (node (lf 100949364644900102929465358) (lf 954873077803057210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 9002866873271107174420) (lf 140203907735787) (lf 140203907735787)) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 89620801339422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089970077883973778) (lf 1135039055815114780) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901717) (lf 14161182740) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 846774597486788644) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 900827140743299136) (lf 44531361898505) (lf 44531361898505)) (node (lf 138551351550132) (lf 131952670539816) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764448) (lf 101164197019656) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3252619) (lf 134152364916786) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 9297915697060171284496) (lf 1269787) (lf 1269787)) (node (lf 99135164195684672269221896) (lf 14227767354) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 846766899428884494) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935)) (node (node (lf 31338833174565) (lf 92362869375004) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 1117015860944044090) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 1071946882005975076) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3178869))) (node (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702591025331) (lf 116558836432926) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 116011094704184) (lf 761883) (lf 761883)) (node (lf 1121531563521802424) (lf 104464611000356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 114909770817677) (lf 1008922877850550356) (lf 114909770817677) (lf 114909770817677)) (node (lf 175926223028280) (lf 9371810772940340330536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 1062953978281427006) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873654419468) (lf 123154966773776) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8560262142083443769480) (lf 131954818023496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 103364831641620) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457353)) (node (node (lf 12416524453) (lf 1135006070465789980) (lf 12416524453) (lf 12416524453)) (node (lf 14027399313) (lf 8855365002464456196160) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 1062942981286101034) (lf 16846315699) (lf 16846315699)) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 13825064988) (lf 12416524425) (lf 12416524425)) (node (lf 123709085524113) (lf 9298113881832055013440) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415221) (lf 1044932980823097394) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033271307) (lf 1008913530995081268) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 614427) (lf 122609506680912) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 846770199574429734) (lf 8523849851) (lf 8523849851))) (node (node (lf 14027071633) (lf 1080987068958376032) (lf 14027071633) (lf 14027071633)) (node (lf 12953575613) (lf 9150512894450206359592) (lf 12953575613) (lf 12953575613)) (node (lf 8929278100447367282850) (lf 846758103201513484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 13154877508) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613777367054) (lf 864770297587777552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1695947) (lf 123159127523406) (lf 1695947) (lf 1695947)) (node (lf 7449960491) (lf 1098966279941685268) (lf 7449960491) (lf 7449960491)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 900827137522073616) (lf 4630585349) (lf 4630585349)) (node (lf 1958059) (lf 900825483422728220) (lf 1958059) (lf 1958059)) (node (lf 9003002018649834406036) (lf 9298239987019668127816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 130854501482606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946263557) (lf 14227767363) (lf 1946263557) (lf 1946263557)) (node (lf 1515577) (lf 9150485867354883948574) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 81372987424776) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 9002812842170206535722) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5704491029) (lf 79168729743376) (lf 5704491029) (lf 5704491029)) (node (lf 11953940565910847266882) (lf 7822284277342989189172) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8560226103384309628990) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453079184) (lf 9150485859658302554128) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906611341) (lf 139654083887216) (lf 15906611341) (lf 15906611341)) (node (lf 16175177963) (lf 97866467393556) (lf 16175177963) (lf 16175177963)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 123158389325852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174817449) (lf 1080977167783411740) (lf 16174817449) (lf 16174817449)) (node (lf 2023635) (lf 9372081013107238862932) (lf 2023635) (lf 2023635)) (node (lf 9298276040562678857908) (lf 1099009161700474990) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113810124972175) (lf 17046683715) (lf 113810124972175) (lf 113810124972175)) (node (lf 1116998273120764072) (lf 7822230227550390878248) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (node (lf 140204578889967) (lf 8707691962986127622194) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10671546503) (lf 9150296708473952649232) (lf 10671546503) (lf 10671546503)) (node (lf 13893165191) (lf 9150539922645040398388) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)) (node (node (lf 1026913085091496068) (lf 10603446300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 1144024264971190330) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 130851816718356) (lf 17114718443) (lf 17114718443)) (lf 3195245))) (node (node (node (lf 1140924421) (lf 1008913529518686238) (lf 1140924421) (lf 1140924421)) (node (lf 31339638579221) (lf 6641584558137745408030) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 14966816928) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 8707691955289546227748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1225023080250851336) (lf 1008913531800387648) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 69823350956091) (lf 927833887450021928) (lf 69823350956091) (lf 69823350956091)) (node (lf 106994141370981130044981282) (lf 1062952875280138248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1062952878501363768) (lf 3514795) (lf 3514795))) (node (node (lf 2080595987) (lf 7600869285471334072336) (lf 2080595987) (lf 2080595987)) (node (lf 128107132035271) (lf 17046683706) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 936852086116188174) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226540187664) (lf 1135043453861691450) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194345) (lf 828753601639153702) (lf 16175194345) (lf 16175194345)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 16643981340) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1745107) (lf 9298239982621621616704) (lf 1745107) (lf 1745107)) (node (lf 68727597867061) (lf 103366442352696) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476770955) (lf 1144021519816441908) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 1008893184392511518) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1827004) (lf 1810635) (lf 1810635)) (node (lf 17114833147) (lf 101166210285606) (lf 17114833147) (lf 17114833147))) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 12953575585) (lf 9298275998224501112872) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 765699906978791436) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 13960183888) (lf 3522833) (lf 3522833))) (node (node (lf 8191075032088930599054) (lf 1080943082922786832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15906513099) (lf 139651802185806) (lf 15906513099) (lf 15906513099)) (node (lf 15906726091) (lf 846766899831537684) (lf 15906726091) (lf 15906726091)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 1144021517400522768) (lf 4630683653) (lf 4630683653)) (node (lf 1564815) (lf 1116998268757737500) (lf 1564815) (lf 1564815)) (node (lf 974937) (lf 8855392031758801862734) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 12751994942) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79174300680324) (lf 15033172035) (lf 79174300680324) (lf 79174300680324)) (node (lf 3825639465) (lf 9298086841542593069086) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 801728703729385480) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 9002839863767970807850) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136283269) (lf 1008885487810871312) (lf 117110136283269) (lf 117110136283269)) (node (lf 11953940565910645915652) (lf 7600959377255090946100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 93467883945996) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 130857453863016) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 9150512881256066826256) (lf 352291) (lf 352291)) (node (lf 1062970472298791052) (lf 900825483422728250) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484325) (lf 9002839851673342902292) (lf 16980484325) (lf 16980484325)) (lf 3473761))) (node (node (node (lf 2617368583) (lf 136350381572124) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 1080980466318344220) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 116011094310920) (lf 2023623) (lf 2023623)) (node (lf 8523800679) (lf 846768000416923684) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671480967) (lf 116559171977274) (lf 10671480967) (lf 10671480967)) (node (lf 1116998273120764072) (lf 9371756729744811786280) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 1044938479589195826) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825377289) (lf 92368640737296) (lf 3825377289) (lf 3825377289)) (node (lf 40136939708425) (lf 9150666023434607001652) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 846758103335731214) (lf 66528037642281) (lf 66528037642281)) (lf 3227955)) (node (node (lf 1324080283297005574) (lf 927828389891653660) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1712209) (lf 1135020364117164090) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 801730904363253796) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342703))) (node (node (node (lf 4899282953) (lf 1116999920575774750) (lf 4899282953) (lf 4899282953)) (node (lf 64324987412501) (lf 9150341752166807830558) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 1728672) (lf 14564368585) (lf 14564368585)) (node (lf 13872496542763149099064) (lf 882808892064038948) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 9731956877) (lf 954873085252239432) (lf 9731956877) (lf 9731956877)) (node (lf 12953575583) (lf 7379562412976084877352) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 7231979435594699227144) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 104465953177656) (lf 3227913) (lf 3227913))) (node (node (lf 10671579275) (lf 9297969740255699828752) (lf 10671579275) (lf 10671579275)) (node (lf 128107668971721) (lf 123158187999296) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 1098981672701820942) (lf 136905372803241) (lf 136905372803241)) (lf 3195205)) (node (node (lf 57728185999369) (lf 1144006672784883740) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448465) (lf 7822320312737077985344) (lf 14027448465) (lf 14027448465)) (node (lf 16175145169) (lf 1098969579281874982) (lf 16175145169) (lf 16175145169)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 107212047613968) (lf 1335435) (lf 1335435)) (node (lf 2885984269) (lf 109955995090972) (lf 2885984269) (lf 2885984269)) (node (lf 1744981) (lf 7822347338732888768584) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 1062950677867495480) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624500363) (lf 1597498) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460757) (lf 1144001175226892318) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 720652915320127496) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 1044938478783889446) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013723795) (lf 1135039060579942512) (lf 12013723795) (lf 12013723795)) (node (lf 12953526433) (lf 109963242962996) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 882793497290637324) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 15570796648) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140077751713934) (lf 7379562399781945344016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906463885) (lf 138552693194836) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 6567806583544469602324) (lf 16040943787) (lf 16040943787)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 1597468) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176328683662) (lf 954873077803057180) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974871) (lf 9150666037728258162766) (lf 974871) (lf 974871)) (node (lf 139104664461493) (lf 1062963872007028816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961593089371192508422) (lf 16107044931) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524816023593) (lf 9298239963929923944478) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810645) (lf 1044923083607834632) (lf 1810645) (lf 1810645)) (node (lf 9335178535360133824700) (lf 936852087995236394) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954862087049461892) (lf 1143993478645252112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 9150485879449511854132) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719)) (lf 3195173)) (node (node (lf 1400995) (lf 9150593946049359642640) (lf 1400995) (lf 1400995)) (node (lf 61028331806735) (lf 1135012667535654970) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1044938477575929876) (lf 69826438324303) (lf 69826438324303)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 138551552344092) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 1117015860944044060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 116011094360078) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 846770199440212004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 138551552344122) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 113260972589096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622460577) (lf 846777894142672904) (lf 123709622460577) (lf 123709622460577)) (node (lf 3187075) (lf 104465550524466) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832359645192) (lf 8264898028930557345808) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 57729259970569) (lf 12885426234) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 103364831592462) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 1324114368157466630) (lf 1144001175226662940) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192783) (lf 1117009263874179130) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 936838893184614436) (lf 62129856913489) (lf 62129856913489)) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 11275624488) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885001) (lf 14161362986) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 1071960076413943844) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14026940559) (lf 1135017070347386952) (lf 14026940559) (lf 14026940559)) (node (lf 139650863194270) (lf 8855301938875533361192) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 134152767569976) (lf 3195149) (lf 3195149))) (node (node (lf 1279072873654468628) (lf 109960827043856) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 7969930299079227113608) (lf 139650862661696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 765699907515662356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 15637749927) (lf 900818886352863260) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573265) (lf 9298059838636526469184) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 103365502828586) (lf 16846332147) (lf 16846332147)) (lf 3219847)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164933992267812) (lf 131948912001052) (lf 164933992267812) (lf 164933992267812)) (node (lf 102762974726248130400632852) (lf 8855392028460266979400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 107764757299268) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140957195) (lf 13423370312) (lf 1140957195) (lf 1140957195)) (node (lf 9002857885867424759956) (lf 9150449838557864919070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 846754804398145544) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756268) (lf 107763280150566) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46731190509587) (lf 711647907975233552) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 131953475846196) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 10738565132) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 15973449838) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454609) (lf 9150449830861283524624) (lf 123708011454609) (lf 123708011454609)) (node (lf 14832771213) (lf 138553498501216) (lf 14832771213) (lf 14832771213)) (node (lf 8389501035) (lf 6789203541226405904404) (lf 8389501035) (lf 8389501035)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 109964249595932) (lf 13221601413) (lf 13221601413)) (node (lf 1581201) (lf 1135017065582231580) (lf 1581201) (lf 1581201)) (node (lf 1777863) (lf 8855446078252865290324) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513076) (lf 15570567272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (node (lf 136902151184565) (lf 98967321215016) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 12617859114) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 188435) (lf 7084261372214724771856) (lf 188435) (lf 188435)) (node (lf 5302198343) (lf 9150512901047276126260) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1044938477039058956) (lf 15638257831) (lf 15638257831)) (lf 3227943)) (node (node (lf 88255274414891845003001860) (lf 9298239956233342550032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929432590) (lf 1008916274136809530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 8560226080294565445652) (lf 140203907735783) (lf 140203907735783)) (lf 3178857))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 1122313) (lf 1122313)) (node (lf 1089970077883973778) (lf 1144046255204073500) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729173) (lf 116009483894820) (lf 729173) (lf 729173)) (node (lf 66528440393785) (lf 9002812838871671652388) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44531361882121) (lf 927847081589604387) (lf 44531361882121) (lf 44531361882121)) (node (lf 16913006781) (lf 136350717116456) (lf 16913006781) (lf 16913006781)) (node (lf 1013431976714698912) (lf 855787292420718600) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293443) (lf 855787295641944120) (lf 3293443) (lf 3293443))) (node (node (lf 2080612379) (lf 9371702673355143708688) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527523827993837576) (lf 15033172026) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205353373736) (lf 846767998940528654) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425)) (node (node (lf 22542605918217) (lf 864783491727163420) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 1135030259721961530) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662138960) (lf 1098968479770247204) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 12080144436) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 103915996995749) (lf 123155906297886) (lf 103915996995749) (lf 103915996995749)) (node (lf 680011) (lf 14161477688) (lf 680011) (lf 680011)) (node (lf 9187586568371679461560) (lf 114360215797796) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14026940557) (lf 1080980471888609364) (lf 14026940557) (lf 14026940557)) (node (lf 21475369022) (lf 7822320299542938452008) (lf 21475369022) (lf 21475369022)) (node (lf 1925283) (lf 846754804666581004) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 12752224318) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 131951059927056) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443753096) (lf 136352864600136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 936836693356052500) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539273)) (node (node (lf 11342749833) (lf 1144013269854748700) (lf 11342749833) (lf 11342749833)) (node (lf 16175079633) (lf 9150512907644345892928) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 1098971778305130538) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6421c508b8cb2196c2835089898a101423984d88ed31dac3b45087901e1e163ec8784a10b1a3c366508380da0562840c63909721aca83fc12702a941f623184a909a541ee35f901309a541e620484dea0ef119c83ac54d0cd9133e23083dd099d41ce29f8578a0e31a44359506f88660d822d2c4b307fe13622b3c5670b4a141a836c12502ed41ae21a8152a0d301b40a945a58b4a1a4c3574feb8a4607127e4c15f0d0e0bac0bb8fc91fd5419e7e48806a0cb11841ef84d0884f12e4213506389524022830c0c5035140a63af876710121ecc39487b12052060a7d3c40f1f4d417e80481410f6a060c399c76b0e654176259840109b5416e25484652012055482cc7ad20af1fb438a50558cae194c28350538ffa1fec3514fd59faa060a7e8cfd1100d40ee26084a92075414626482f303221284366504f8d2e1a54283504d8a3a15e27bdc40f1ef5412e20784b7084d41262078426a08f0cc4211504587de0e1c1d550438a3a16c2820c40f084540fe3d987b0a07b045412c503b88ca4054269503982ca05da81bc177206b3f6c3894fcd82be05047e681829ea33d440aa503382823ffa040c4c905ea170c368407f80fe000c040503189920bd4366502f896a1aca816c729101240ae3af82fe8dc714e428e86e2a05310c426950278a920a9c34050258c4618bc811c5c72043172428346258c4a18c4283501f8b861b2a80ec1271fcf10347f3501b8a3e19122dfc68b0d4116f62de85bf0a0d406626090189fd713047f5501989a61ea44048feb8e52201c7f54ff389823fca7f6c4af1fd93fc622f840d1fe1405e79e901585fa1ec43d98766a0271ea4808c809100d403e06c8174a01b12ec2d686b49fdb0ba47f6500b88fa1a82804c46509a5401e35f8807200b2024801c75f05f93fce2538fcf1fe61fec21787fd0f56134a7f4c4c51fd140063fe87fa9fff130c172816b03053ff63d58f3c9ff71e543d988030d413fe63c887fd0ef13fde3508f611e791e4e3f687929feb12b42068459083e3da479e4ff389821a1c7e786bf0ff61ff44054ff1883e05547f7c7910ffa1c4a7f6c4c10d0e3f3c3fd87fd0e56202c7f5c183086e1afa7f4c4751fb13f9e20f87930fda1c840bb4fe58a721b2a7f1c6a109a63d867b087fa8b27103c31785930a0d3f8630086a09fbf188431485068e631ecc3984fdd9ec605da7edc7fd0e3d3f6625a84dc9faf1ec43d987f09fab0bf47e9c7291fa320243af4fcf8d0e1a827e6c1771f971ca47e4c8090e393dce2628f729f8f19547e2c6331f8711c433e4fc1867e0d727dfc4b7066210927dec2b908d6056239dc0710e761fd437545458a8a150c22a405b836a151402d4fbb8fe23ee63d987189f6f1d3439a4fb58a5610843234fb38a3a15da2bdc52106ca15ea7d6c1b71f593ec607780ae9f5f16447d6c08f0429074629b81d09f3306e42fd8f9903b13eae2f5851d0a7e07dc2bb428583720a127d4c52b0c7d1b9e21f84410dcd0a1608a828504bd3e9e25884269f4b11dc2b9867e83a306ac0ee81d09f4714f41bb432f863a0cba7d0c1b904fa097a3bac7a70ee93e7e7c187349f3b0e5c1d384a29f370c7420c832c9f33003c1304cc5837233123f0c51f0af11b8e2f1857880b7016c0ec46838dc61f8233dc67b08821a0a7cbc58b0b611bde3fb86f69f2b12ec35946d58daa000236cc6d900013e4e29485b09f230c7428b8419065d3e3e0d980410526072a3a7c46f084d0e4e1d1839309451d363fa874c8dd31ba438d4749893a0eba35cc74f0fc61d22358c6b109221ae27c6c5390af13e2e29c85769f131dcc3efc7cd0fbd3e1e08785f50daf06c43b686d70e9a09527c2c1b3007a070a7c1c7f50e751cfe0d980450a5e072236ec6dd0e7d163e2c6858f09453e062fc863e9eeb06cc7ba47478fee1d1a7bfc10f04a53df618f80450a5e0cf27bdc47108511d1629981ad03a10ece3fa8744875b0ecc24783ac9ef30e2c1d74f778df21dc63f187708b3706cc022852f038d025e2cd80970429097e2fc825e9eeb14b42fc825f000e072a7b9c4b108da136a0e9c1af009e074a79ac8090e5126d629386ae92db25b44da8619138129ae5358f309e6725b40368b3686ff01341bf4a6b9e66174c79a46e7898a135c365849d078915fe2bf8a6b154e153c55246e58fde1fc437286e70efa1c641b0843502ad29be3ec877c94db1314239840709b515fe2bf8a6f0a9a29b22bfc5510aa62ad22bec57f09d215f27b8c4c508ea13727b7c4c507d60e1c1e34f5b898e3d6a1b6c08f015d0d961b6836508a93db62c985ce9ed73d1c0cb859582de007a1bfc53303a90de61bf843f06f1164e2ca859309453da63d5855f8ffa1e422aec55f09c615727b3c7930fda1c827b2c4a902ea13447b1c71f1ec31ff43d5438d871a0f326eac1fd1ba93d7e0fe8d0a8f0f1b9c3c34f5d898e0d041c383e9078d3d6e1a083ca9eb30d0426283f1078d3d5e26283f9096613627aac38707513d4e0ac8f518e5220243884f4f898605ac34681851e9b1afc39887b310213d2e04a82149e9314c42c385ba9e8f05140b681969e8b147c2ba4f438b523d062d785069e7f175c2ea8f109e7b12f422c84a509a53cee5b982ab16413ce625e83e308ca135279bc465099d349604680910945331608a825c9937331401480251935331669280231989) (ReplayFast.packedGroup 6 0x1d743e2478d8eba1e323bbc75d0eed1c0e3d387028de31e9c37846518f9a19423adc7cd0eb51e963fa87a48dab1fd436a47b78fea1f223acc7f50eb11bee3fa86fa8ca31f9432844e78f76139a3d2c7b709cd1e8e3de84e68f431ee4273448b8f4a122a3cfc7a3091510e63d084388f3b1e7421c479b8f3e10e2370c79b0871000637080008db71b6c00051618c9642f6346816b2179434e29981d5835a0752267c4bd099d060e2618182a0bb1194268c4bd09a1411e00a825c822f09f42fc811704b940f623784b7208d1b0e26086c29fcb13247f24fd9898a41727ccc19f21313e460dc903c9eeb13247ec45438a863e627a5c02f1f21097e0dc825e85070a0c7ba438d898e0e320e5c1b3039507260d981c8867b0c7c19e45ff882617fa0ecc1b71e9507160d981c4838f06cc0e341c38366070a0dac1b503b1137e26284de89bb131426e44db898a136a26cc4c509b110ae207842a884b103c2124429881e10a21e3c4c7078d138626284e086930c841a44215836e08521e4c4c707910f1626383c48797131c1e543cd898e0f32369c4c90da51b2e26486ca8d9f132436742618372098212ec1b904b909660dc825884b706e412d4195899606520c7c4cb031d064626581908327132c0c946cd89921b32368c4c90da1418e23990629f5f1a3c8694f57836e3eba04bc1b7012d3d1e2398f568acf132c7a345618cfa19ec2b086530acd065e2658196a0b3060424383ba87e70d041f9837c9e6f119425e815920b23cda8afd08d0cd1040e081807e9fcb196c7f2435f8aa60d7a8aec27504ee398a880c7550e554256192859d0759418e26284b307f2136a804c4af0f213f8e25790389f7718648ae477ba2021dea3d8c7951005169626285a48f23057c0bb477d897a3f8a38ac4bd20121ec43d687b30fda1fc438a91368e3312f4831442380de154c3c8435f881e01bc23582bb1f7610dc21981590e2e1c643ec87b30efa1fc41af866f064a1804211479188d6049c85090950f2210dc3fe871302ad4256235860d2142425433540bb817602fc00f50a188d612bc850513788d60aec0378553226d4576257872889a712f4269515b8d16424a8acd03702a143360a090cc9f77103c23582bb0aa63eec33684350fde1fc43ec87b30efa1c641af8151064a046c2124fbb88d60aec037855302b23eec3365157870e12cc1f583a8a2a7192c34384af0c1e454a8aac45d0c1a454e33487e90ff71ff43fd86a0a2a31fa4332514f880206828a6c2890589452e261814103054526256812720711f5e26487630eca1fb43ec87eb0fae19b42ef86490b661b2a8a3c3d122053fae0d98feaa28b18b433e5143823641228a0c6930d22141a89fc3ef07513d9e3f6877a883b103409390391ece10723b5d05902a11c6e38d835d0ed61dfa89ec7b520721c9e3b58726a27712b40938151206a40e289cc4b520f144de8858158a26b12d484450df8d1e437a899c68f203d44c63479118a25f0a2416d512d8c4e18dc2de509d89821a3484e48079012130440386bea25713147ec51198992170c88c501f8992407a894c64b224f3f5c33651258d1e448e2648655203d4486254868d223f05941759019a0324476218842f1e9941e6262819b20f1446e231868d05d6406288cc2f50d9d445e056801ea22b103420e511389960b8c0628194a223439c181510f824a12b43098ff0a21b131426e84d908120682885c4370cd944267ed8760a20f162c8455105895a432a881c33f06c144063f687d4a1ff046c213c471084d43f60d9829ca1f71a0429e8454a1e7195433e5005825605da7f3c29d21e60a7a394c12b1fcd0ade174864b056e130c0a090050e511b7e00087a70dbd43e6254815f20bf130c82f50f78282055287ac06b02b11c7e3d587fd0e3e05e286fc2e321bd43ce02081c6a1e33f6c38450ef94de1c5a876c7eb0fda43523cac7b30f291c3e3b5870e8f0320243c0415b806602ba0a8c15b08620542875c11b21d1437e26490dea1d3122423d8176a1cf0554872d0570ec5109e2078426a1c7103422e812b0c2612b420f5047881e411a7dfc40f1f7d43863b48302a1bf170c36750dd8fb21f5a86dc44308a619f286cc4bb0b5a1aba2b0c6570ac219e286bc4bb0d5d43563b18302a1a7132432a86cc8e9f103c25c86390e9d109e3158426a0ff117c83f50d189761ad2867c7b10f661d9c18150cd8d16192c85e50cb824e05da7eac4c31fa9432606c8178a18f3f3c33490a9a1521fea7e9c2e502820bf47e98ffea18b40043b050c3895e049483690c1a06a055285fc68d217b0bac7a6c4c11e9942b623590aca177425433450078982401a850c40d024e428285cc12f025a007a85bc60f212542d62a68360a167059483650b18c021ac2857c387094541ee25e84a70d0e41ea394c729100e060c24486bea12f12ac84b50ad82aa3eec33450ab825612b43098fe6a1531ff43f450a78e4a1ecc40150978d0e192c206845d0c1a425a852c68b0c1e1a82837d06f0cc93d367a68182a10b132484250a3881a4286306841ea13f12bc235860d2039427632582e7200d3f467e882fea137046c0bb5099898a41e284bc41f0f221e543fe87b30fd2202c40186650d7a174c34e50958abe1fa2849c4bd08c6129c7f147558ffa1d52848c7e90cd1423e2e3908aa11b40443f347999012)) (q (ReplayFast.packedGroup 6 0xf22923c51f248d4a0e7908ed504da39ea940c529039549fe3d88fcea4fb184c4b7515f8d0e457c35f527ba07e134293cc64b174149de23587b920ae19b421b8154a4eb0504541527387ea137a938c0b31ae149be1ff84dea4db11cc26e526b96421834591526986ae38d2933c165095e05e2932c3e320b91e462548790a4c704943fe51a7a26a12d41ff85ad234e4032930c5ad1ea942fe325814102be42fa92fc2bb00d6054209dc4bb0b5a0ea209ac13b000e04d292ec1270ff9496e0698f5ca4b301ac8ac52578c1a19a2199c3330b560ea292ac60d0d41494e836900fa0021caa7f7c00500f51e3e0a0815f08be049c2568fef083e1e3c3cb8f350e4e403c0c052518f3e1c7290dc4b508ea486a927c12505661ff2926c09d00030cac3bb8000a49700f405752498c5a19ea923c51d0d61461e8c3855aa48b1e943b652438b223e4a7eec127095a3f72920cfe3247f3d8c38c523d824e48ee25687190f563f6c3c84fdd9fba1c628d9d1b3077d48e624784d8a1eb0aec87a52378646128a91ac5c30da148ce3d38000a4631294268522f8b820f1290dc68f0caa3ebc365830d061243cc34086b50c52188429c921aa45b18642df522b85e2173436852298a72413a913c6cd0da243cc34086970d2a14e428f8506a44b17248275223a09e1b2a80cc16b05d61a3480c52218a52487e01e81caa43b1494321521b8b16141a90cc2f10d99485e3d187750655479e05991e7077948560598180a427400425586a0a3b705ac8ed5211838e14fc00181b48e731ddc39c456f8ade19ea8f1c5b50d0e40448f186c101620b8c0ca434986921152907c12b1b751b8680086e0a41b18640958db8a4171e6c3f852098f3a20328f4d1e90301481e28f8f4509ea18fa902cf6309a5480e81f84d2a403022c05751ff86820f128fecf4322821aba8fdc7ab22db3f6c800916c8ccb1ee47b38664a3f3127c1d75175a2ea107a8fbc1970197032c067801ea2fb0fb41c3917c9eab0fb47aa45838b061e7a8fac7bf0aad47ce1a9835719ed47c634791ef8caa1b2a8f6c56b0a0d46167b387b9230947ae3c287aea3d310d41dd51e7890e06028f2c2e30d99478e80887810d0e16d435e8433077d47862e485c71fbd477e19286012081469623784b90b5a0fec7df83312349477622783cc9f0f0cc47c350bba176107a8edc2eb229547661c385c50789475e1dc90870d7947560a080b302a6474e82b8f64a3a310dc79b51cf88a606428e6c33f0166472c7b24fef9fde107a8e5cf6706c147267b3835ca0d70d8c1b0841920d5471e25581290c32107a8c8c4690c0210ac192836323220d728e2c43502b1470e24e83b0a38300e403d51bf88de18bc19b9040a37b026c1d850318d1e40c28ddc6872353192c8d451b980f646de0078130a36b18cc160867ca3671e1439751b1a282128a8d7c2b302aa46b621b8668a35715cc33d51a98b6a1af28d3c49d075e0ea401f833ca34b0ea41d6838b234700ec05751a1890a1af28cfc4890d7d188e2368622a2a711ac8a9519d8d0e12bc3068ffb2141454e1599152a3371a1c8ccc64b0d79465e01a807aa32b0054098519380660eaa7b2c72d0f063d928c8c4350cc605628c7c471084e18ac08d904102a60c948c6c43506b9462e006807aa313192c35f51438c02450a8c3c7a10f814616306906f8a9a41ba8c1c5250b61460623a84d8a2ff03241e4517d8b8a0f228bdc6a9094545e625484d302be1ea479a818087e701dc1f951778d7a10dc0a943f388ee15cc1f951758abe1eac26947dba22a157c3d584d08f0f0ee42ed87870fb542d619f90b4a2e7051400f51718c9645be34386bea2db43a4350516b85ea3eba8b4c4770ae63fde7fb837aa2cf1ffc35051658c7210aa323c3870789190632384ed0c81424622f860d0956107c7f8855f086e42428b1c48707753da62688f69083d3fe67fc835ca2371b7c3d1507da0ae1ee4235910b20fd41b625785be9fdf3fbc0a94665a0fa1992832c7b920ca41b4192860108554336022852f03953f5e7eb84d4a0fb10cc1ad506d8a9a19ba832cf670f7215341ad84330cd9416e34786caa0b33f6c3e650298952417280ec57306fa3fde227867e9f9b0e1c1e34fc98b3a0eba328c38f0945139e32884e69f0f0d041ba4f7f8236412a7b5c3392081188e25884d88b27188c2c94f65897e4162394c4ad0e513d3e2538ff6901312bc7e447fd897a416a3fbc4c31f991fd6256901c8fdb12f481447eb84d23e1a372c4690dc91f962658f6a8fc712f47b247d982d643323e7c16b22351f36257906c8f930bac7a747c7897a41923e2c4bd20f91ef6289832e8f6706c47bf437f83ce0dfa0c2c4c30309073e0d681ce89ab12f426a42558362095212bc1b104ad094e0d8825283af06b40eb4213835e084a195c31d06550cb618e832c86530c741944327863a0c9a1ddc4bf0775107e206841e8837103420d46bf89821afa0c0c4c30301061e26181868d83130436046bd89821af2362c4c10d890f0625f83c0877f12fc1df43b9897e0ee21dec4bf077906fe0d581be8f371ecc3cd47258f661c9236dc7e30db51bbe3f186ee8f431fdc3d046d98fee1b623b7c7f70edd1cde3fb87368f771fdc3e3470d8fb21c323cec7ed0f391ee63f687ea8e971ff43a5479f90121e7a3a9c8090ea51d763ae87ce8f4f) (ReplayFast.packedGroup 6 0xbbc7c34ff7867e0f441dd4f8783324aaa7a0c471097218ac8204e8d86720ea2728c4bb2361350623b8ff69a6311841e884d099b711847c3466588ce1534332442d87ae16d421686bd085e10cc26891eb077110b640788110f0a40fc1dc842d09a1333e254901509a5331e425854d107d0ac6325908c82fb0ac47a084bb02f9165e2cb8e651ca2078c66345978b2e07740f48cce8b2f336c0ef8e8c82fb1a3c9808d41210a13bc36785972602350400584ef02fa08e40e3417d8d1e13249808d410646421422384a30016007400c845302fa4acc057819902e105f615893011a82421400e817d0cb209846985317a1ba1eba980d301036e0ac40dc81b30036002400b817d210a111c229868f099234c425d86b501f64aca98ac68f20194c4e0048017015d4c060db81b30012005c0dc817d056202bc6984d4185621a3c7528d4095932b242a68ac29d4b12ec2d786b49a63397475282171a61423e9808e7a9d7739c410b8d3c9ceb0a9472bc11504c13506842868f211d34b66a08e571a5a08646914e578436395a6a0cd411cea085c75d531184363c2a987c005002a04ca983c003001e04ca7a0c68f21a105f634782b102fa421436793071e821ac431b85970b8e4c14449889721153d0634786cf260e0ac4842865b0cb2089c9828893112e3d02984c5e31f65165e0db859726120852478c90b0a9a23c2986c037261714a40e353098032422a7b4c4591ed14c1e1588efea60b0b4475f51079df60b4475c4d9f8e1e1ed20bec23f210a1a3c36782b1260a12ec6cf817d1d7e1a3c36782b10d6a162c0db82150032441a982c4bb112e224c883530387d61362980cd4525ff085c75f52fb8a5a071277ed2470aed05f61688d390436085c77e817d1cd9395e10e8e56a43b4a5c165510785624214220868f0d9e3ebc90e86b50c6a441a6cfc2b1210a111c220868f1f5e132425d8d9f24393b261b182ca82fb162c294817d039526d669291a285630c541584635897218d44da90408e53059439445fba15625ea158c2391d9217ec16c868f0d9e0c4411392ff05623e149798d1f1c8a086c70042b1a5f62b440dd82b11cd54bee97c82d125f54bfe5898e2f25fb0b4470052fb9dde099473e52f99d62099472c52f7812e165c97ac1d90945449e231854f224e134a860d23f21653b2634786cf210a114c764823303293b267d782d9210a11048958b9d1d922c845078b6324ea396a764cb21055e08e456f4e5f83fe070a72dc4652181367e6928595015d362e6cf8e5b1cbe09d46c54e5b84e609c46d24d9f9d92367c13b8e5a8bf70b642fd8e0ca5673e7405792b302e14bce29481c4a5cb00ec09c417d8012002c845417382e611f40be52df88c6134a963c11b1f7d474622080809e6f1b3c368865b209d15c617192de86c70d8c96340bb85e602ea1b1c2bd048a25841b192e5252e0b0c15e82a716423cdc1e783e307be0f6458f8b170ae22c6279bc7190f5a415c7b387b90952119425b8f3723a2046c0aa8151086e01b43348b170c0240f279bc465064a0cc458b806d231a3cda8e8c465084a10ac2378601162e19a403691d0a5df0104215507580820114212450389e2002428181310c7e41227ebc46307ba3f5c83a4f87894e13422b8c57108de3e1a1b1c2c3057a2c8494b84b108da4bcc08d8425064a4bbc0cf819d057a0a9c1b152f18e5e1e1439684c325e10d8e2368961256a0d8c2d28b1e86c7188c1e783631e8e2c5a1b1c46b0a9a01b40ac90ef06c54bce94b92ef0c46067c0ce82bd054e27c45388961256a05540af87111e6a060405983eb16314bc6059833f0f3a11fc1dd415588d60552977d29725db11b425884dca5d712141dc52e98a4a18fa973c46d09624b8682092e120914b9615e8b1c8bf7096c2fe85fb0d994b8e25b842aa5c3010c098508d8cd2423435e52df8b861b4436784410cb6124421290490a56413a96ec40b1f7f11bc7df4595807600fc21240bba58202ec060d2c1032a064c0a38594817b02f4060801ea5b7413c96cc6cd211f423c36752d788ca134a96ac199256548ce9198558a5a712741d452d1888611441bd52cf8752127486c52cd8f5a40a2965c32b25931dbc37e40c3868e030c1e352c7857a27c2962d2c104b14b0e7028d7d04d6374a880d10105a54b060b68145032145d625291748e731ce41954f418b163d02926c0a124994afe2ac80710de21f0a95ec7ab0e31430609284a9218242ca8d7c46b235d4aee0928dba9863173461852b988ba42aa95bcf4714094a56094929488371274367434d869a106a95ac14114e14a5e18b9296a43b421434786590d66487435a5173828e45ca955c0c503254a76259929ca5470fdc26f5297a556282494b92a302523622959c2ef018a06528e7d1cf09ba4ac6220844320a1482e905866ca5574aac95151cf8926124417991cf255f0bcc36652ad898212fc4d952aba52e4aa60928d88a4df12cc93752a3857a27c49519297254f049c6c452a58a9a38fa951c2bd16354a860af914aa53f1ee4336529d8802137a94dc68b0d454a6617886d0a52f0af409a529589563fc28eac33f23a93fee7fd841ea527110c26e529182220522947d2470aea13d4321528d80824a2e29681caa513001400a81369ea305047a8914aa3ab01b48ea436786de0d9c22a52878a7a14ec22a52858b96))) (q (q (ReplayFast.packedGroup 6 0x154c57b4bcb89e616c25ddcbbb07ba0f445e54bbb97760f5c5e04c17982e0f741e88c2e982f307c1eb8c16a83716440ec541989fe16c27a9c1411ea60602a0bc60d22b54f8e25593e2a0bf129c82f525788ba495aa0ac2ff221205e2a09c025037d094e9eb8252a01311e40bc47dd88023dca3d2c7a50fb9094e1298b64849f093c1694fff88060eb27dbc3df01d1094e9fc8fb705723f4c129410d821a043c7ff4fb785723f4c50042539c56098c17c865d057211ac70d9009059a0a2c13c8287024604740ed8e4b1c1a3784129860b1f6d504608d9276a2031da417f502d814a05e2373c76106051706816818287eb1b9c2e083f5091e12441e2844f0d953ffe8808ffe8f671d343d95009a1ee40d4804540388c60ba4325814127364d1c3d494031e99503e23193fea14712ac851540d87a6177a905c4670a9a0cfc206920aa81712ac2df540985723d429bec0b326f9501e1f584da8a07006c281540586724dba8e4d1c90f59500e23e84d2a8031a1484953ff894e134a8d6c43123594fd69fa90d4a7fb0ae487b529f886e4a7a9fcc2f927f14fee1728b649f5310947d49048a7f30b7471553f7a1ba20029fac54d08ce1ee4337843320ed4fce1728b12a78715349e153f18c6e189c28353ef8dba1be28b8c2e922e14dc630693708f93192c3e44fa788da3e9a9f6c47306820fc41bb53eb86a21e729f4c2b316294f9e38380e6a4e70b2470d51df8dee1bb2337c7b91ece19bc8ef835aa33f0ae4235864b05d2467a373c5c107ea49cc37384d8a7cb15345f653e382523fea9f0c51d0ae94f7e1748ba0a7bb4f5c5af53db86fe013439d53d985ca2d7a9bac2a50a4a4dd29ebc2b91fa54f567318ec504d636a29e9c4ef0a0218fa2a2c54503694d9e28084fd06464d9a9e8c4ef09ee15d285dc45d21754f3e0ff93bca79b01fc65e4efd9fca3bf29e5c4eb09e615da8cfc6690fce3cd4808919f22950b5e0d781b105ad4f2602092809ceb39d414e53c78b2208529e2c2bb15b14f0e2a78afea78317442a78ac8a147117485145f78bee1a629ddc05100f14dc634393709c2f4eec70b53bf89d613ec31e53bd8a5a31e29ddcd83029e32e29dcc14124294dc69b89170887b10f42514c1d88ba119c60e53b78d1e1ad29dac64b273d4ece77b83131c954ec661691db178915c62b8933ea75f2e040368982a75b2d640368972a7573d842df53a98686151a9d3c2f124694e960638192a747060405883cc80ab015403e53a183660a6a854d0a90ccd4e7e0a090bca7070b945b3532da65a4e0c54b500385d2400c9cdcf3520224e6a801c2b920054e7617483011faa1d7c2448806a7370ba48c4848922954e6623582b90cd91a76854869c965b2cb4307860d164d2cb65968613180d4e5e190841108a94e0e172938290832104421801ea72b20dc41a801e8ccf199c217866ea7270a9414d85f904c14e46895938f888240c2949c193032a124c949538d8c961a342da91d6a7171a3c36692d9088218d29c4c1950326110c24984daa70f0b9c509538587ee136c21f8443078e127c0c7538385ce2a1a94ac619252943d623590f4a70318647a7533d820a4cf29bfc03500f13da62528f68a3d709d48f551b588e246d27f6c15f1fd93c6e16c8f1aa61314e4984530389664c0a72fc0371cbd4d2e23a90f2a38f117c8e347bd80561ef284bc4c1212d1f6e22c84a50fb54a36236934aa39f06748e7429985324a329b1c4b52301486e90d8fe8a47716d497586c08eaf04ac91d473185a61d5c3aa873110164d8a9bed02d03094dee26783dd0f5e43742f0537987a24dde19f83b8a18f192c8635375854a0a6c2fc863ca6e70bc40be4f1b8c5a1ac2446cee704d23c6a442d373110a183444653738c26183c4814ffb8c323fea93dd27b10054dc640590010d394dbe23684b1208101de18f832109ee13bc239840706ea0ddc03b8576a6db1834798536b88ea4da625984dca6cf1a642514d919b1636bc1328d90a6cb07fc0e348f191e2241a75dcebb1d6d4d8e0b5936185d61afc9afc43703054d760058019015e4d6e201813b863e0c8c09d5359863e0c8c25d85ad076148be1918321245d1c7e252871f24614d5e1008fe6a6ab0804994535382ca1fd29a8c47108494d3e8148f6321654d3615c81548ef70f4c881877b0bc14d2e2588424a5234a440888003026147b62b291ec8feb117c3fa534988ea1a9632a92268d3f1a7c23d86a48bbb16842ee534788f6122482f5345867a0ea29a1c201038d0dfe0d6837ea68306dc10a84fd003d4cae01e930aa653148c63cc03d038d315663c821718a9324617c932919213ede7db81be99230be49958c90a67f05ac8a542058a460814999c037038d07ee0fd9332a67b082c2f7824ca67717ac12653398a7e06d299bc165213d4cae99584c909964cd653d8b7705d62d5a999c53f266301540da532f9ece440a7a4c3b71e91451615f91449f3f3e7c990532b89964cac996c2e905ce29e2995c4c909962d9c1728a86a653132426582f6a23f12bc345911ea64f013498e5325809a0752991c5310ab14c86027931c839f013c0e7531f9f06073a98ec53703a94c6e04580d4a1a7013c869531982be12a40ba523188b248c2980c71f20b94ace3d38742a557014406a51eb84e239e27bbc02b06563ddc05451b180e242363bb86f29f0f) (ReplayFast.packedGroup 6 0xba43fb54bb880e52e623984d8a10711a484153cd81ae01b49e652fd85e605f20c3c3f7030d383671792fd1c1952de2f5857c9b4f369c138826b1d95369e6d882651b4d52d673d8dbb04d63b52a59cced06ae3c1a9e0c077116145ee7ed87ab20b929b60cd8a6c9fc33f847d3474d9f061d3499284e504a94236846832a966b38446fa82d11c052b2620a840f02711ab6356917a8aa74f045648553166952c62fc825aa95f012c01180d900e152b6285853306b217642ac54ab8a1a525c1bf54a98ede1cf2a53d0b91f4d438e871812b0f2e1c9c0b94361886210d41b054a588d210d40a683608b33166410a54a39da639e41328eea900f1a1c174815f0b820bfc21b8806a94312bc7ed90011fc6509c2df549f8e3a1fe47f1906d284f046ca134d8d9b1a09bc734549d8d1e40baa4dc2f905723ceaa4cc1250fed47263c08f352391481e25c868f0d5d37266e48ef704e23a128f4c1130261468620784130c89421e1ef91e89d933b2416443bd877e0ef421991a08d8b1c641e0c7b50ed20b9c17f4187818e481c0cd848f09260f1c228818e830b061c0c28435086e121c24483c1210e1b12a4bc73d0ede0caaa4ac0230a16524e1ab832aa923433c932524f8282493aa47c4a909a5523608d948b829e4642a21c1270fed4e8e09e8451274515a62b48563209d44760b5868d223a13528f3c7811e6a510a8b1c0b31e6a1e048b182e30da216cc8f354898f5640049c2c4a728ad3dae31784711ed5487690e82c8a65b0aac7e9528fa7064cb2903c19b270930762318c1ca31f12e48c7506b88d241aa832c46720c94616947920688b7116c8c252f187aa4bc2a43c655274d47768ee86d0a90b10cc36253ab894e4eac9ff54838c5640f2572c06b15c952062539458a6c305ac8088f350d1a4d82a3fc2e91731440688087b4a8fb3ebc5ca47fb8ff61d82403c8070ebd51ee32b86809ff7129c22c8ffa95ff25540368afea8f301040e554778b2216c2a36c42128d951d6324867ca8e70c8c18f83b0a8e31a1c351543d92b601b4580523b8f4a186a361c6c3086648ea2dbc5b50b6e22cc88d54299eba08cca1e510ba852442c5f9542987ba50a2622c4a7094a3112a37c471209551b68c183b08f47181430a87a2a8d714ac1d451638f023cd40598187030a10d48b154698282061aa33c2b9060548de2089236a8c7518c4cb83e317e551961d883ad070e102a693ce591d06086c693546387be0f744ce54618826190a9d0c1b92741517e06483ef28bb0e1c1e4545b82824d32a2ccf610d45515e34594558b421a8aa29c5a11e3951461f183d91711513e1c383ed075d42be26390aea89b0cec212541188c615347de83dd0f5a5044832544b87420e5c1e25449a3620caaa23c32b288b1dbc3e054438166479aa20c2bb224d41be036906ea3cf479c21a83be9f93026c7e4543f8b421782a1ec38707d247fa8f4c06d01cd472605991e89a630f448e48d30a2170f7488554318a9a4dea98cc4a9240a4c62a14c3d717d950762da8a28a25b1a3ca12912d0d95500e093841ea7b3026c0b9510f8282443a617c1270f210d461a88c2ea21f0acc887539b8012006c098529f867610aa061c3870185442e1e88bfc95830acc15d8ac0a133001c7ebc4ed04b92d4610c8df694b3401c4f9d43105f90d4615c941d22163f5c52c815f13e6119c9c183510a9a4a7a1a8d38321324e6c0af846706a23d440928b50a7374e0c84c815f08ce0d447a8811b024e50bc62152099f060752885c2b91fae29644f9938321f20d445d04fd793e60d2ca0e865d0d1e48242e8854d1fae12d471f8f459fca4f847a286ae9faf0ae44f992090a9a29640af8467253e27cc52c941d0d1e48249ec8fd70c92442a93cc4790771442e2a6815f08ce1f141ee87af2216437417186d30b66177a904c2b9283a482484c9278a4134f7490482b924f33f4c5b0520994b2507415c87c50f6a1da486f82fc86a3050423384c30c960ba49cd84810fce1c44241848906a219b27a6d2770ec5296652c89f31e9a4a745054f4d9e9a2804233933f1e6a1ea426a83dd14193ef61ee84d494b30ae4a0e909913e6119c2619429280629649ef927902824e6c24087e70e22120c244939906a33ef48c483512411500ea149403142550ee3ae8742a853507470d868f0cba50a41645439823640e2885c7a90f5a3cd43dc910b03054a7e94f82fca407480c3b3529f9faa4a7c3b153eb8082070a7a6c2e51401120615c814108ce130c325939b05d23d343f38711229612043368fbd27d61cb2a1bcb83213a2d62a1ac2e9142550ce84d9048a8631d847ed90e8a85b3cf4504538385d24e0a84cc4b5213127ce15c814113e6507425a8a6d285a28140af8fd4a85f18e47d3542da83a12d453682e305d22e0ca15cf7508824212a13c6011f4d27ce4f993dca4bb12b483f8127206d27cea1382b91fa6497415c814113e6498c50049f393e64fcc87c525d85723f4ca0e925d0f8a3cf450d86392079497615c84630f5a415c87b811b283a1d3c15c8141140249745ae5429a1b20a2c806542785723f4c5ac54258d1e4362a11c4910d99484e3459212a1df43bc82554218a4e149482050ef82361e420abc15721de440aa0fc03b0265407e248901ea83b094c617c65d185e0aec11d8ad29f9b0fbc7e64c2f9c3608ec1664c1f8a9a)) (q (ReplayFast.packedGroup 6 0x5840b1800081a3063c05880d101a63f02843c3df29a93f065cd8601141a25fca2890290f6a1c3c81e908716f9136e300903d096e51bc5be8ba300da4642068c6011f4e046c9b78325096211b40c7897f116a22e481e8b7d00da538c3908fc120ae2e240a880cd01a20faca5384db163e06741558b70a9c71804a71897ea27b0674895418f8c0244f4a69818e8e371c6c0a854d392fe4dbc192846d29c63f04a6954e3941a3e9c08d94de9f831c847b3903d16fa11a403683d51f81063e89e84b3227a2e4c0c78b710c0225fca728ba308ea117c50684d9079e538c15382b50cf62b742a4857316fa01b41f58b8922061de47ed94e9a2922d82a71d4e31419494626084ad081a05948a4868d24a1539e50686550cf22d8489d806d00d62df42b98adca9cb44f45c9818f16e228344bf82b929c72d8489d94e180da53667a38b7c831f18040ce94d91ee22e8c3068613174a2c7c89582d908861acc250818ea9b306743008493096a063c5d286190c1a2c7c5d182bf21b544f64bf8b9b29b253845c98b61141a049c2548465227a1342a70cb9b12fe536450684a908ca13443d690571ece1eac7ed860116c212dc81e8b7d00da46445d1946f231e046c7f18ba4a323464408d815102a6198ca5254df814a05caa6ec71d1fb640443d586bf085e134aa6dc0a501c95366a6c83df16f9535e853817aa927535ca4954d99eba5142a6bca0d02ca2d82a6ad03d16f9444e8898ccea9a74c0c5c44fc99f921a8aa68c4b309b10bee7ed876105f547868f091f0a99f12a48165493a05a25fa7dbc06d1f6d51ae2568fa1288502b624f849307fa0cd405683aa86fb11dc1be54238caa508c7b854558a1a524aa09c44b087e1144222928704160da42bc5407841215e22abc1d52566155a7a9c15f01663d4a64dc02719354efe25b833107514bd617a80d30da6127425083cd08a2065a3b5c76b09a54b2630982b321754b0e04b927d8b224bd290bc2d90c72188c9b7920387321ac28d3c62d0adf0b042b75015a02a1c628aec60f235d447681e840aa0c3046c7d34fed85ca2d8a442c8851fd940168028ab90c322ac2802c60f0c262aca7d0c2e516c130160f08f9e961f18645874bcb89d22f2a596d3bf230525b64b68fa112f52cae5968c11180a186459545198a32504a7f6c9011116186448d4fa18c1a49f27c4c2e902be1a1c80384371fa910e6393843886cb14ec9438365067a11c42be4f3f9f123cfc78485d31e153e267868f130bb23c623d8c60d20da1ec48514f1b9dda39ec0ee8e9c9dfb001c1304eef9e42198c78b4ec983d2078c7274e438d1e3bf2716ce2d1b513906720826904e63972720ce6304da3b12716d15d1dd538761008fea9c1312b48024df187b6479a6ebc46707aa3d9c82b91030cc2420a6acc4b3280d34c62579454879711d415f84b505b23c6c31683cb18d1202680094568f4b04949204751833a3fa2398c4af29311a0e18383111ddd187690182fe84ab0aac3d2861c821b1a2c172816b1fda2024257873126c2043413782550bea1fe43a894710d06144430e4c6d81a631ae1f5945c85530aa41814c698d6619ec33e853b2281319e32582b9200d319678e8c639cf62bfe10c8ebe935b44749b087a8934b0ffc2d684b50d6a1ac48d3849d28d5187e15c909c8b5708cc0cb457b8b56141a2a1c461067e34c21e5c63106ef147433d4367832241840cb42cb863a485a163c6550da1045e1d2842a8213145c2bd405b95fe01bc03589a480930d54195402d84120b2c2a181091b1200b46f8804906ee016c29f86730cee045c13b8c6c822f318402c405b845a0ddc1318049045614fc08b8c611aa6377470e83671bae016c0fd82c7076e17541e58ca9048208fc06e89ac822f098c0248277058e0c4412092c318ce045c714437786ee08847648de1043237dc13c8df2822f15f428f811704fa17e42bb928708de190a016cd890a8600b46f8457b88323e6c7c4861e87cf10647cd8f890c3900b6016837780920ddc6329339001e096413c8c8e80931054209826118c500b6115853f1f56376c7048c6918d635640168e1d03f64ce41b3857b19720884116800f009238dc7198dfd1c823e841aa80dd0a3602241db8e43016e4b247cd41098212362212bc5d504ad042610482cb0a8604246f84257876e0f9a084c25702110d9e2f783670af93876221805884af0884769410984ae042471546b98d723872636cc6d00b11ae61688df684af08ac087851f0a3a390c6ed8d5904ee17d41148221045a38b46fe8e410b0e022416882130d72095a084c1091c890dde29f867700b10426188933b0a7e17ac2bc83fd1f5619dc115837703f604221bbc3fd074a03e402d8376a99b13cc2bc45438a46533c6f485432999533e14381c4a99b3eac1108523038a4ca41438c6f9a2a389410d8df68a8719dc2a18287191e37c429f8c6f00b1150e29181c900064ce46f8405980b606d402c8454859737c41048671059a0b2c29d867104820c442bb85230a3e150c1514f9f9f3e06faa65c2191c013b4e70082191bc101f6006800500f939e67698d8f1cf209bc72e4ed39da636841368db89da709dc1358ed2a99300340028078841b19c4106830b0599531e07c803306d953161b9807e86df19dc1b7857c84ab17d412a54c3800a071aa60c50f037d52fe2508196a97b) (ReplayFast.packedGroup 6 0x11949ff87ab1fb612bc0af87e91746426c1c247e9828211949ff87ad20ae1ee400087e904762b723f4ca0d226e0aec5be92c70ff9039e5d280e7141a2e6c23293ff0f563f6c25788b511721fa4540879121f2046c1718385174625fc824842b08820ce45b087cf174e1b4491286cc92ff283423293ff0f5640044bf47e9941a2e6c23293ff0f5640043f4897f8c0241b45b047e996c228345cd846527fe1eac7ed90010f1e2dc47f186c502362e9c1c290491746110422182b9202a0b8c36687e389420d9a3c7ca0d095e00040cc8b610d163f8c933906d0d46046c300821d08563784122859a8f1311c4319876b857e43ca0bac11b0709039e5d28a0d163e2e6c25780e7079e05d21bed1ed0589039e5068b1f024a2e6c23284af27fe1eac7ed900102e643a47e4400186fa0f3c0008a0d01ce1fa43f89001207e1c645cd8789174a12bc35084890fea1daa3c4ca0d01ce1fc481f871917361fa42af837d079e00049b18ba308d610d43b5c623172510d6256940281cf0df41e78001141a039c58f843517361dac5b88789172612b4093845f28061fd43cb879309121ba43ff85b70d422e8c9b18ba48f13039c58f843517360df41e786228b6f0ae48d6934c886b0df40008a0d12fe12a423283df0e322df43d58fdb0abe500c5c990871f7e43ac21a44e18f2612248b340e786fa0f3c506897f024a16dc5b880e702e6037c3c490570f5a1c642708b9a8f132834092837d079e00044bf91af02a22e8c1578add0ed62e6c23283df28a245d45be8341172611dc2b9833106e91dae1be83cf09c312cc27040e7941a04941be83cf000225fc3908fdb20ae1eac8d7871917462e6c073862315021e3c5c945b7824a0aac2db81730e373f6c37345b781be136e18190e502a10df626d8b7106fa00044bf8f4716fa11a403685b7172611b49818b89067e1c6c5d182b90ed6420c0a8811b251a0c941ae8a6f0fde46b23b5c4db16e20ae482b90d48e370df47a38b7d0b6e2e4c236930317120cfc4bf806d08d212cc506876b0e362c7c09281510e261c5c7ed8a6f06ba0c947a08ba51fc62d8238dc4690c660e14820811b064a1c6a3b5c5b717260df426d8b7105562c7c31994d28b6f0df47a38b7d08d2000450684ad28061e5c39394e889b70df4506897f16c2059425984db0b6e2e247a384e116fa01b43b5819d09ae2a040a0921525e247347a986490a921984153868117451dae506816500024bb43fa8b928b6f12cc1f584e1800225fc506862309be2e4c0ce878f1501106e20d91dc89b711a4a6c409d813a1b543b6832e886b000431986391746424c5d243858c6651ba1beca0d173612a481487ab1fb6524a0c7c165205905d69a78b6081c706a471540d182be40b2033c11b02e50006506897f00022a040a0815f00ce03440718b9b095240a43d487ab1e6a3f6c864818081c725fca7080d192fe0004540806701a22e4c0a08601141a40f45be846901c6054c08d8fa709b62e6c7b392cc81c725fc0008a8100ce03445c98601207a28340af81410e22415c79a87ad242a06048148b8901622e6c7b783eb1f4e0d1c8cb8cf681a328340af8141095a049c22f81530e221c4c82b8f351fb6157c3d6921500c244548148b8901360c945cd8387014312cc1f583aa80cf28340008a8102be0504300897f00ce02845c9812708be054c38887131e6a3f6c0c080db00c102864bf8601079e421c3118b9a80cf28340af814100da037c06e8b7d03021cac7ed8061207a2e4a030c4ad024e05d2000c60112fe03445c980e3079e028402f806700da01ac03080df16fa2b740008ba50c32183458f8ba3058211dc80e400196fa0f3c0008b9b01c312d4a5c400188be283409388b711664af42568fdb0abe05d488a816102c6145c00040a181c60f3c0688b93031e25fc0508b7101c22e941be8b9b096a067426f437d81a65142070c3cf08be283409386010c32183458f8ba3057e039c5cd83df01c22df45d3847721e5039e23a819d09c1038634383cf07be51449ff8b7d070e1ea43d691ff2022415c2d991768143038c1e780d11726117c5068127095a063c300897f01ce2e9430a860d0c0a2e8c0508b9b07be4ffc5be876b0f560a9c15a80e115ba2e9c32a8fa48143283409384750142054438980e129ce2e9a050c45f141a049c153934b174e038438980a102a50386506845f024e12b47ed855f200205cc88a947101364252050c143027e10dc34380b1141a22dc384880b0d7a0384050809d01a62e242dc85b681cf038c1e780d11726283409384ad16c240e489d8fdb05721eac5d193630e322e6a071c97f031e03445c980e3141a049c0588a0d014a039c878817281c7038c5cd80d1172618044bf806d00d62df456e847306fa2dc494b913d174a18348d58ba286fb25fc030806d01c62e6c0688b9308be283409384ad0c0222dc459838506fa1c4c7ed855f1f82445428b87e2870b25fc0368b7d00c2019c02f80e3173603445c9845f141a049c256818f016222dc4598435027e053487087890f2e4454192851727da2e241dd838500013f060b98a0c86fb01ac56e806d16fa017c5068127269a41fc5d182a70ae63e9422783f906f9038e0688b9308be2834093818f016225fc45b88b324621f6c3da85170e1e029407147e3a49a05840bb40e381c61f8c033806d00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x38ac106821b29962b1c59881fd03e2379c686803d0e0e37bc2ae826304ea09a490f8d751bca13b46624b31a9961f3c299853119391f3e65587cf03b638ac289820d043632b45988b9a995b532c65587cf1aa608ac6e54cab83b61f7c7158513041a086ca6581d3288e076c289855b0ab2174c5988c9d9b9608b46ee4b3183fa07c46f38d0d0cc600f43838dee958f2b1c65581f119512b1e0fa81ff1b951f7e28994968f9f1554106821b29961dcc0ff8d0b1aa61f0601980f924011dce6548c97193a00f47d8461b9f064c922aac357004e52aa1f3c02f0a2637cc08483e70eea168427287c30aa915763318513004e07bc19587730eea1f7c3e1861b0b421572106cdf70f8237d43e78df9041a532c6e6859d050e32e40fe8dff050e070c0e28003000e010401b84e909da148c6bb8cad1bf610645988ac703ce06d46f14ac7a07a2b1a3e0c7cf1bf2144c106834b299637343e08df71a1e070c02080371aee053c65647c19bee076c3e78df90a2608341a594cb1b9a16746878cb91c3a397c0f88dff1bf632b46f186630a661f026f9c02f1f35343e6878293005e35da3e7d4cb1b9a14bc3e78fc119591f3e6f987cf1be937cea658dcd008a14bc0e582871bed1f3e80e94cb1b9a14bc814420da99637341068cad0f9e07f46fa8df31bf214bc80e90299f1e37da80ec14f1aed37cea658dcd0f9e08046fd81f11bc614cc106850b03fa076c2ce8df7195a0d5c0138df51a1e32e46ff86630f83156c3e0876f0f79343e14982951aee37fc80e8f9a8f9f532c6e6859d0b3637e43e78dfb0a46387499481c718de010414a8d771bfe40747a547cfa99637343e7804103860a4c6fb47cf841a32b4a658dcd0b3637e41ab80270b3a35dc8148c6f1a1e52548158007203a4bec0e28dff09da10643e78b3184de09746f947cf966212dc3e7501d852a4072815c1c30e0e407680e8dfea053166c6fc8513007a4ef40e18dff1f3637dc80ec27f050e37cc3f58df48f7b009ca2a43698a46487a106d4cb1b9a00dc2ce8e5f1f8207fc296852f1bfe37e40e68c6f1a1e09fc14982870f79073607c807980fa02ba029c05300f100b62f38369005a11540e6820d046d40560fb90729f63022c7d850099ba208646fa4cb9a5f60a64296928b243e00dc8048cb903fa385c10d8d77029e37d2804cd01192e07f40a78d129fef08c482d4b5196a238922abc5330aad3f2610382ce8f7b35dc6f98df508321fac3de4cb99972086c6564fc1806e4d92700ce01042e37827d0cdf7042e374a7a9c4fb0c89333e14781fd25e52e9e959855a974b1bac5d1cf8306fd2e6ea23855a972707f433d4b898cc6386a384c34b00f51c1e14a928a81cb02cc0af80a501ca1c1c38491c91fb64022180c06d05720f842a6830116fb1d8c7b3905716c30d848414b1f824e424256ec2ab24c52a062389048941b50e482448b789520594459c0a526010ef639988130e5e1e1405985b507790fc623983f1247247fa0acc42f02b11f3e02292ee8f1f12b409382e50fed150e174936120550d6e22e860d0c96457a05fc15f0b820bfc21b875f0ec240447ed90e90d7d021e093911480cb2d84000c7cf02fe28341ad811b024e2e4c05f8125163e50bc5cd8427174605845b887c50f563f6c3d48781057212a425c863920921104235842b064a1d3c5be8123023a000406b88b7116605943628ccf174e05e4171868f0da616cc2e68b89067e0f442a19379077e0194043878e916b1f3c1ad811b017e28340938b93084e2e8c0928b1f285e2e6c0b08b71057212e431c9049088611ac88980008f9f0d6c08d80bf141a049c5c984271746049458f942f02c200045408351834a0d420b0ca0d06b6049458f80bf05b2046c0938b93285e2e6c25484b90c7241242218427174600048408b610d1e2e9c3e7816086b700041ad8b9b116a2dc44bfc19f253922d61ad8b9b000222d454088b983364a7245acfa1141a057c1ad8b9b017e12d400088b5174e52ec5be84691ea2502415382ab17462c7c316934a916b28341ad8b9b017e000445a8a810282057c17481830e5a415c9a68ba308024d8a45ac0bf06b62e6c000819b1fd22e8c15c909d16c11fa617183668c2f48fc81c435b941a48fc5068b6102c712a481c4161a5aa2a0205fc00101ae283445b88b3174a12bc05f8b93024e117c1ad8b9b27fe1ea43d587ad0f023f6c2af900120ae43a43c8817702e64454351848702c2058c04d802b064a16741d683ef07fa2e245be8ff70c2e1e3e36d86ff0169185e025814302a50d6e25980bf17260004506835b1746181c5b88617033651ac540461786b63dc45d14607833e3dc21adca0d017e2e4c0938ba50f622d8205fc0bf0002039e2008622817f12dc5cd8465141a2e9425788b71166039c1c08387171202fc58f81250f1e1ea43d587ad0f023f6c8008f670f9a05cc874816102c642dc5d184710d421a8c30086170c0e40f48208b7d064a0f4419f93790a860d6c2c08065004614c488d478f8e32283205fc0e7173628345d2846527fe1ed43b487ab20023f6c3d48781070e2e241c5849f0702000445a88b90fd22a043c78b7112fe2e8c15c901505c602fc7df8b7d1fee02c40cb8443289a45ca05fc12f217245cc05f819692ff0e2c24f8001116a22e41c2812f217245cc05f819705c60bfa3f4ca0d174a) (ReplayFast.packedGroup 6 0x19543198fc7236a4104214914d1caf1244715818d0d99391e18f800b003a4a349b78633026138f630085b69c6b057c81b90f69c5f117c9f1413b87fe04ea6c8cd8b1b22099c1358e689c27131423a939696a32d446e944958932125422a4d3588c2451a695c60d196134866908d2b043234d2705c4a9269d37fe23582b30e0d37ee25c9040996b050465a4df9896a136203cc58100f137de2c790428a3309cc28c4df588ea19e26f9c4a9224e10dc3fe4def8e3204948fd4deb87c622da6f2c4ab28ad378e346918920264b7a6eecca91bab43f47f34dcd897642ba6e5c19b272135de15c87ee9aeb12d46ba910c85ef0bdc9478e2e9aeb11048994d5b8d1e3d125b0c33f07a616d497591988fe3034c8be47ef80da15341f090770fde1fc45378fb916c1296615c864b14b1355621a80870a2e48ea6a9c127197535363468d129a3305049ce46c38236516a0c2c3db03090ef680887810b6a0f6c361418585d216d41de80b30309344e7e886c09a230ae458f4d0f824e425a686c4ad08d23fe40434d0b867e16d405991b32429120e978879d0906485265dc46920d132e605983d5067e05048e99082996f41d49454cb588d201b48e64cb182be1fd2657c62326de14841b583ff0af1060e0af87911f96060a656c4bb24c132ae6f581eb1b950a5614a92fa8abb40d40a9444d8972103c7a0862b084e19ec7e1831f0a42010c9cd844d0cae194c8f4850722821572654ce5704c20a940039342993b4d5c14e4c978d223e52637c0352371158625c84710c561582630d14918bf40d483f4ba78c72481a5d1c013003a05249cb4b9b8caa11dc2b48680966b3b246664b318caa0b1c91486cc958f06540c9845309424aba3f5c019003a05c491b47df861a05f23e7d2f325f61ac23d9c19f25451dce05991e727cd1d761ff86228e9b12b4a21470782be050486146d58d6a0a2c35745e382be3d42202c4050c4515b61e993768abb163c35744e58a3a178c2d8420d8b1617948c1413989461a3c7b6402da99637840168e350ada139410694cb0a5e3e3c10d8fc10aba1b541cd8139192d1b567098cf7029e35fa2aec59b040214bc7e08f8f0aba360465b814f1c2915762cd81f10a5e3f0402287071f1e15745638d75029e379a2aec5d90a16076c2998327196232ec331855d23e90c9e19394ac8adb00b42ce8c6f1c3e14bc2cd8fc103b608040f88cb31c4637a4299804d07363884a5692090f7d1396016820d0436532c2728dd31c3e07f42cd44e59bc2139468b8f5f0b351396143921f1f0a14bc6ea42938a660a4a1f3c5310ab20c9e5d187be8527156495981d280f3175429b83b7016e16ec3ae8704805b083410d94cb1c5601e40168de1050e07f470e8f851a3100b6a65802d1bc109fe0d7808900961b52016c02d004e01e47158513041a086c13f8d191c2a00f43838e3d064e3e3c14984ed1f0a076c0f88deb198a381c13481350262105c085832f0e9a1db2193ce15029e360213fc02d1c56083410d85231f1e4d5409ccd13029e3402016c0791c56083410d94cb005a3b4c09c8c9726aa32da09cc205006e38543838e5f1c7a0a4c13f8d8109ca381a016c3e718be31846858ca91bb20c44103803301f2014ca62824d0f8201fc188856d005a0a247e440799c56083410d94cb02720d2c1ab83530ee60c9c03c83e7850e07f47c281c3006e325a03ccd0b19520f9c103803300f11dce3b98d0b19520f9c01d87a7a31602ba3b9c2930082397c64b83e70e8b4654057432782720d5c1a5820d0436532c1938d7319420734680474381f201fa2aecf8303b61d145634327a996378409c8357064a16741938cb90aba10642ae85491cbe32c4331827525c619ec5a3455d9cbe32ea193c13906ae0d2c715820d04360a541938cbb039a3472193c13906ae0d2c106821b064e32c468981cd83fe00dc0e64327883238ac13f802f02720d4c1ab834b0a26083410d855d064e34422aec3e709ca32bc0ff807e89cb10640178513064d0f9e07c80ff19690c9e3f5832e827304e4715820d0b0a06bc7698327007a3e149de81c704c60a4c13f828709d215743e084e501124cc43a18533009e0f9c6c3802f0fbe075a1f3c513063a1dcc0178df307ce1db433186d5021e380a3b9cd791af617d4331853303ca461a2aeced31c5604e41938f85050e09fc1498263277a1dcc658855d19751dce7698e2b02720c9c7c282870526098c9de87730aaa1d0a3b9c1391da60c9c9de8e2b1f0a098c149827f050e1dcc6c3855d1af51dce09c8ed3064e4ef47158f8504c60a4c143822b09ca012c1068089045a08a4013827f0a260c740d787731c163864723810f03de174c29892328ee73b4c7158139064e3e14143827f0526098c289855d1be62cd470187b30ed90c9e1068e2b02723b4c289821b0b3a0c9c65c81c31cbe071468e80030082325c2748d011be61db47c1837f036a3432193c26305260a541438d011a3a0c9c689455d8cc60f9c6508d790bea15723a1cde71aea0c9c6f744e59ab635346aa83278cc60f9a09cce2b0a26083410d94cb03b613940108027005e2b1c29987731a1632a46b9820701f240240579201002a354c0e9873d0e861dbc3d383270ab6105c3318139052e377a3b9cac70a66076c289821b03fa07fc3838cb10ee632ec0e98663174d13963e7853309ca)) (q (ReplayFast.packedGroup 6 0x3f6c0bc882f23791b5e47e886505ca26b448284c91201000644f811d027609e428080010dae129438f884b09760c7c191854d105e210e1d880ff075120be2ce937a8e3f12ec18f800b0646006420588328daf0474423400184f204ec08e80008c7b13f427b8907114224442e7860b8b6a3cba000c8b1095a059425d850111420f4438f809b28e61674a1880008a03043445e4279823a043409d889b114209e43058501121623d4622891b07ae0a2c66d45018a0213bc08e810d113604ec13c863d27a21b5c478890f26da23f236bc11d1142043444d813b04f2182c9e886d71a9623da36bc8a1021a226c09d811d04f2182c1eb8c1d094e13443d590010b7e1834454460b91e6244c483891711fe0f44918860d24261eaa13cc001021a228413c890b11ea246c1eb948919b50a2e40487aa84f304349e8831f04f212dc305868b105e23c478b82b90dae0a44778828b051210aa417c4af0f8a456c3d586010faf3f6ca1c842a8daf4f44131860f27a63cc484988f08c170ae4487941111ed0a4615c88872822220a13cc2b9108e20fc25b9410823b043409d889b11420c7c005801d105e22f408e928d26de04c4148829705723bb208ec7d700ca22f49e8800b003a04cc421811d0a9a23dc68888ee823b0ae408e8903229241f4390411da7ae0ae428084ef0c7a0c7c68888ef10ca3cc430586030c1e221408e819b12f635dc0368303086e375c3b1411d9c4638546c08e3104f2048c08e8e070dae0cba421ccc710ae210c15c860d2152502a3ebc065117a11ac34782b9113e0f4c2a687d70605354e18f800b003a4a349b788758c7204c2417c10d0276226c41789130c3e2462417c10d117a226c417861f27ae21d2417c89b027620ba6a5c54d05be3c5a417c61f021a4f44005801311f2153471f819b105e21be03d806d19f120a67418d4b042e3b0a09dc89b021a20a47348863027621ba480c68f0fd521be204862310de240425982b920f23f4c432486f82ca1e3c6a9909f117221ba6a9c8b910e5218e18f800b064600644314829913e228408688b11aa60f442308e6902ca12a426a87ab1fb640e40bc811b01364d64052831f105220b48ad94170c024b8c4bd4d5387a24d6c20182df1e1d32960cd87dc91cb10240cd8f7291934a3414c936e90cf1a84800915090c712cc1ff8833815e0eaa09cc3d9116d043609c88a1021a0f64005801d0032004c45b9394904f05ac9dc47898016007441387890261209e32a84c9063e11c42128491255e2e8a40dcd911b1609a41368d8c821b043444d823f103d206632a929890273904a514785836a08da1dfc2711c0504e609c88b0870708c43664139821a0e0c44d8e47027221940ce936a827322841c1810d1136391c3c2800b003a04cc26283230822006427b8013096616e47a38f7100f606740b8883310321fac4348863024e0efc347806d027221d42da8ca48f0b11d40cf8fd88e67391c472472f8c0216fa1c1c17f07060efe2598475098a104400e801902e24d9c32a8ba2870705fc23a84c5021a228425f831f1e8212d49b1838308023d1c412882712f60504234833f081a1fac40b868f095a20bc8ed82eb0e5a52643ce881b0c9245121c1c8a10d3605ac09d8f470282485439690570706219c4648cbb024e212a1c1d363079e12d4262816b02824854396905701661a6c0bf87eb0d0a1a3c1df88590706354c47c43bf8e66204c39787850b6a0baca4283be9c274d2c300906c9aab4d749ac4c9183363f62464c31f11fe3d0448b48678b723d1c479410d9cae043445045b988ea169216bd2691c7d062634685b50d8104360c4817f05ca40cc39988131cd21e3c87c810d07060c6c34684c508ea32445d1410d8f1e19747e8810d1c8e24120c4ce6903120b5c1c188670d8a0c6a1c1c31f120a3d0448e431b863e404a16bc65d0636232434684bf22921c74256840d02ca1e7c1c18fdb0ec21c843c990110ea6117c17386c105ae1afc17e85b90c9a185e1558d5483130624433800b003a00640099395063e12bc30b88a91162232408d82e71ef63fca433ce4711510626005801d0032004c9ca800b003a105c099868b0956140427e869b0d324524093871d1fb61c9c80887ab100a1c64351859d10ce185c3458c9109961a6c18f83230822232425983a905ce1b049b383ff0b660622648c64911920b9c35f41899c26062445a88c90b6a3612433c867192212cc3f54e5785f2195472b8fc9106605947f388731f2a1eac38c88671c26391c09e8f5f10c93e5618f8fdb200245247f1906d1f2a21927f3c83309920c7c005801d0d1e3d043f58865026612d409381a51b113f2618f82e51fce3fe47e4900921f2404e4878f4111f9402618f800b003a006400988411e82215a7e4d0331e6a1ea43c78fc89ff31954264847517453f9e819872b20023f4c1538fd11c8e4d2c300940b20da210a7e8c16b05ca417c819872b20023f6c18f884722923f8c83688fd1f2b046c7bdc6011ef5395e72b8f951cd2049c25686169f933cf44234f9b8caa02027cac6551c2604f472b800b003a0064009939502ca3d7e3fa8c611e8b1804153934a9caf395c4544ed3856a0c0a30bc00b003a006400988b10c2e4e52734c00b003a006400993949caf195423884c9272e0c7c7a082f900160074734813105ba395c2124e6988e2) (ReplayFast.packedGroup 6 0x316c0a78c4e887b10ec21e491181ba244203cc0db00f116ee29b9321287616ea48dc5252341246671691eb1b1e09cc6dc491790c6069a489c02301be01c203cc04f00f1244602483550ee21e2c12b4079810601e2487c11502651356a4084d4865b0d5c1964109805e042205dc1990175242e6aa912c905f11644174907895e51c2432c46910c924161798ac6810f117c04340498a260122197c51b065d14660f48518920719546fa44e58b161392480c05f193510d622f843484a71a6c12948ff896e3daa47ed22f000119be233866e91f3119c83748f788d2463a0abc46902ad23d618e924c91e711aca0448f1895648b2477c4611f7922d615c8ac0865f00c419748a185b22c92447c041051a070a0a3ce6503ce3932067d369081500e6188803909260bbc1128192807300e417781b72582221c9a08013019e030201cc8a1028e076c04b8005042a16441d8859b0072223a450c147011e08fc0578033007a223e4478de7113f33740ef8e6a911f223c0ee81e919a1223e72981e31991222e25d82e0911313ac7a94887836e001400c809301810cd60e281c309d6001410a4147844a051a0ecc5bf144905be6828d0904d2340a0a3c2ef2582025c2658193032a124c0ae849b094205bca0d81d9088611440a392f709d613cc1e69341047e0c4411c824125260cd42ca803f00660ea41e7840b25a215dc86d8601110e24843fa8954910f221c70b85a1111227b44f389e505b23da409489d891131fd458488b715d1221e4f48b0b116e2baa19ac09708a20f341d7840b066a0ec21dfcd471e56087473f426b84d60efa442c30525811f763ee84b320c64d121e0c7190f523cd481983c114f921d62e692f490e70bd42e680d308350f061e08b9910ea019417a87190f6a1da44398883a9121c6243ac71907822e643da87691f36519c5ca487386062e5c15c947c90df43e453e4869833610049c44867896e51b2432c3d523a9218e25a81a109bd2106220905a907f1e0c4068b6090674f4c098842a88530c7c005801d02624f4c214482f824e45d2416c44306cd205e22f84ad0e561cb42af905728063d1483f450185ea508a145c4b303363dc2000c001112d05863d590011a61043682c87aa800300042804077833e4bb2000ce691142000403b846302ca12a408683d709a21ea43d590111fb604e414590b309520c7c36b81771152046c25c8161085618e444746d78952432a145c07709522284231810d07ae13443d590011fb60a2ca2b86d68e37153c78b46d78952059486589028517228403b828b0219182e15d8df2851712a423183d709a21eac7ed8165051605dc25b84a908c60f5c26887ad1ece20bc47b854d1a6a053ca08428b8952118c14584d082c3132436b41398d1a46a2086c13902c2000203bc8b1027201dc4258001021a245c38d8919217e21a40ce88b4821b212c18f9337102e23fa03bc139021a228430588a1000201dc09c84fd09ee20b42e78833120a192c2da939f1c92067443248339066354c461482d906622840008077063e002c00e80190026473c38d887312064a349b792ed02620a5c0cf882d01aa49c2419c077063e22a440bd28d26de046c300827880ef043403b813911424cdc30540778016105c00e81330272000408688a10c16205c093883300ee4f4447b854d07a610046df483391420064009882d1066473c43980d501663542419c8a109fa13dc2e7891d0b6a371a40bc00b082e007409981390002043445084fd09ee1c6c2e78f4727a2049c6e18dc70a9a16d447c471b896a13148e789008c17002c0098f4727a220fc66383d31e52100443788168273182c734813926b61c6c38c482f8236049c7df89028e371eac2548fdb02ca0c7c191840302f2026c7ff83ab0b3a12dc8008fdb02ca05dc093929b12051b5e97e8900823b12e418f800b003a0474212460b91620004937819f10c5101622093a680031404000860b0e36101473481650f8a12a43d58fdb02ee046c36b831f084a10a425c860122b6230a202c00b003a0064009840527291c7e3068866880b1c7c454840511611c7e0b2909f118644d4458471b88e611bc45886d78016007400c8013272a1f143d58fdb229222a2305c5010002002c00e80190026182c9ca87c50f563f6c8a484a902ca1f143d58fdb02ee046c7df88a88c17043400093c1000204e430588b08c7b0ae438d91488c170c7c0058323003212cc1fc883282732284005801d0032004c9ca8139103d0a4691f914884f312bc7f181638e4e20142df413b8b6a344a08ec8752081000608688a1063e04ec08e8279000212e436b8163121623d41eb84611f7a1eac7ed885309524d3c81c860b1115058e086889b0276047413c800109724f4418f816311e218f4264868f0fd60a449c7842485230ae408d927721a9058e450810d0dae118c1eb84d51142043436b83d70f563f6c148811b09720ae4a088163107d0a463d684b9063e10ac3008639057241943d690570f7212e42db883f024a0a4236bc4b9063e23cc489890708ce0f4426a87ab1fb6212c254934f20722224305c11b22c9000609d8501021a4f4445084fd09ee000447788ff0a9a1b5c2e7860b12091b5e44d811d04f204ec28084bb000223f460b88ff0dae132c477854d063e002c191801d0032004c3479237108205743e284a90f56))) (q (q (ReplayFast.packedGroup 6 0x178c8028dae82ab0ab40aa91cf161623ec34784a9257a3f6c8598b648853128424884711f861a0429c859287a33d8c3e34333855a05563478b74801f1b1c2d98b0b055a1a3c0928333001e2edc5ef91cf152a050491593a7179e2f8c1e88be7221e05545ec871100ee37c44c943d18d1e473c54a88d511ae1b24248847526920b0c26c82a7079e3d1c576400f866623ec36386950d1e124426483d108da135c454842909d25084981833908da127424c84911e8e0ec42ca8131001e04441a4433789d2126424892e12082003c0888337069110a6248868f0a0610a436386950c7e413c97085410222125226bc3d10c461a3c1f58b8d076a0f449768b0b09ae067c8e784910d9211b43fd862f19ba049434a868f2046004400b939b10e220ac06a80b3062a353a26bc4910d9211b43fd8cdd055a1a3c475902487a317ec58581250d1e04d41e884d7033e0b742008db489af12441e881351616049436482ad0d1e3dc461f85bc87a304d45858125055a1a3c24884d71ee213742de92b107a1135e248868f16161b242fd8915026a059409282ad09ae23ac4768c07134216f49a484ad0fea0a9c3009159120601b42b48bf689af135c0b286c70d1e473c1e88b97239e1a3c2648e090fea1c843008f6720ae240c5d188c10a9215a45c093af20d50f463478ab307a2117c4bd4ab38d1e2acc7a3816518424ae46154ab382ca11a46188ab321562ae2618c165024a05044328cbb0e263f6c7048c30922b04d409284df09b236d423a82dd062636ac396c2b3175117ee5858333024a0ab43478491079e170c2fd872d11f6188c26c8475026a115c23985bd033e0f441ed83d5184d16f632085bc91f71a3c5cf472d879e0ccc347849109be2e7a2fdc5c306661a3c2fd85cd1869055615981548bf70f3c5858125055a1a3c24884df0c46136423a81350c8210fc22b84730b7a0f3c0b281250d1e12748e7819f07a217ec1e380b10e5a2adc1f08aa88e5b05040c0872b0e5a3f6c82b817301be054a2fdcc3907c2306a2dec2dd165636e21e8c1650bf62702199cb0b0666170c1e843d9895243021e8c5cd0d921a3c2de8b6500021a3c7058e5b07b20a9c1598c39122a31241e88b9b184d16f634784a1027a05040cb8ab7152a0f6470543338d1e0ccc64d83d90b8601921ecc46509521a3c1eb85bd179d0cce199846509521a3c1ec85bda40a42ca1ecc0b108ca264c0638a95028245e2199c5cd0d2a1a3c24e84910002336c1e783df07b20f8c61c8c1b11f60ccc2de4cdb8d1e326e7058b64987f01dc0cf8607243a0b8418c47c789521f1a585c68f16450ab634782ad16162c8a60ecb9b08152cc62d2806496172c2c15682f909422c4c58e89f10e3205943d487ab1e6a3f6c81986d714e22c6c17a836708863132585c68f05f20b7458582b90cba326a585cb0b0d2a096c156868f05f20b7476a8b3105ea0b1c77f8b1305a22f561138ebe9663124423a84d91ee20be48a74b0b855a2c82162c1a51c550ab634782f905ba0b1477f82f9183a0ab417a81a0855b0be460e82ad05ea12440d2847516152c260c68ed51dda293e1338dba831b195434a8697093212442648135273611c466e8fc30c5e141c34092871662063494842ad8d1e0be416e8c9b05f23cec34782f905ba0ab464d48f196123a5a461ca4f187e1e945ea48a988da3ea23f1d1071d9d19d6257816529ae41b21bec60f0c322e52162c2c50d1e0be416e82c929363bb2162c2c505c619d434288c319b60df47178a0886fb12bc8598727100a23c425782f90d0a22a445282ab06fa18043f14cdb9a0612bc8598727100a23c466d4d0394164e045044cdb87822e42461c2e30cea230c66d849108e21fec82482f9058a1284970811106ce271c3d28a7e99b71a3c17c82dd0d2a096c33a8cdb036e20d49cd81251b420b446cd4cdb8c5e124466d8cdd803a002c18f813126a1336e171869520460b1a3fdd0492082240c18f852127362cc23f1c7fb060519d6162868f05f20b7434282ab0fc619d4238846d16c642dc5af46759402049409a8b5d1b52186416486751b711f8e16282e3118629e434287e31c5e2d723f1c68f05f20b743f18893112e1a5434b8cdb0c5e40841634cdb85560be464dc2c91dd91f8e34782f905ba0b141558893112e1f8c1be8b630592183c775437d8d2a1a5c9a4837d12051f8e24882f925c2412408887e291870aac46182c4989b12bc34284911fb640040bb91430d41311681186d091870b94500817f05f212443838dff08ca11a47f68b5f16b23dc4a5d81a0858b0b1417c8c1d034a06844618475182f1244585c40109b12bb65f18aed178a2f3c092814100de15440ab48c3858a1a3c4618a850d1e4fea461c68f17522c2c16288f302be230a479c68f1509230e09288f2858b0bd434a8b0b0d1e0be416e86970942311446088c3189a0b2416291ed1936305c5cf4c9b8d1e230c460816512060b1c30087f5204a2e5a626c2ab1dd9305e17c84cd182e0d9a622c68f16c9307634793f8982f04f41558e5a96171a3c5084b0983da393a575d35f22dd2ba609a920e9593071c00293c6850f4c341434ac7836e104c20885910a52141a143cc4d050e313a560d4450ab103c607893ba93d3143c0f085330ab1279e01d8ac892371aac48d49ad881e105401a813292ab103c20a941e923b) (ReplayFast.packedGroup 6 0x258458c92b5102e485226ac34902aa108432a922b05e20b1c19b862f021a0ee4007816509aa2d2c7ee8b4489ab04d43428593024e2cec5a183d708ca168426a45939b7611be18a8d888843003c1dc810d02aa108423781271635140e34a86970a0511be23792410e6111be34791cf0b262d1c53a926b19611086237842108da2c72210c00f0772043434a868f093a12447d4811b0b7a180431f8525084246f433a45bd8d2a124434785bd06920554178869720820ce4281d08b188911be31783b9001e043403284af0e321eac80081651fb63f8c08d85bf0f5a415c7b3830508de1244590872d162d0d2643e83b9001e04343d2800f021a05549cd83b905e21d5c0db84f103721a543478491024a0d2431f88a90a06183c484434982aa4e6c3ab84910caa11c49a8922b0f121a04456801b09f2004424c84910992473c26c814906d60d223c4c15527361d5c2488471115a0c5c26e4757836613c40dc86950d1e1244322881b1cf248741898f7111591cce2488f7106120c4c3834731969a4cdc5a1472d87ba522ca08472b87ba5234a08471785a24be2341c6831cfa099476b4713911a3b42388c919198a204a383c475099219545d193488d731ae470246e99dfe4c1476a418d9cf2206c90e831303191b2622f8fba8c5f09040aa45fb8d1e0b822dec01d00160c7c419459382ca427c58d437d8d1e164c0b28dff172a0df43fa45938c82487480281251b5e0acc54145039b7a36741688da489af000c8db44959cd6099c73043338afa3c5a156c8f1199905561568b15055a05545b7800f07721e94086415586660ee4007810d02ca1f3439388051c260ab4199800f077204340b284911ee21f343908793238e1ccc0aa812508ea1954257849909920a9c8ac849508aa2264827854106860b1c5b482e300da1cc44ba819b14f5125615382ad001e0ee40868165027a430c23484299e8e2da20aac3b90666049424884750caa1a3c16e8155026a36ea1fac00523290cce19983b9001e04341568b73095e4294401872521650cce1568b1482c7058c0bb410d87ea0ccc08680648667521c19943c388e20552199c333001e0ee424a8b1286672c4c0078685216e521c5b1410d96260fd41dc83c3001e1cc400783b9066619541e18491021a181c23a84d9079e10a40bf8ff905c64d2416382c305c64d2415384910772057c00784af0d2a04940a087cd0e0e456494a871d08d2135c4c4897b237e408a26bc475092213641e7865500d6458c1f58ae68853057c41087cd0e3a458c91588cc821b0ccc1dc83c302be003c08688d10eae233c2388305989a4af2086c3330caa04349158000821b135c08683b90786003c199815f0caa174425786950d2e127424c849109920d942388155189a0c14283872b0f562e6c21490fb27462eec82e4365826a4aa2182c333021a38ac18282c70ba20d92086c3b90786003c3ab833302be140c16383170219147e09a92ba821b195425784c9173610a45de810d099d140e34a830d0612096c58444d787720ccc00783c302be174425781250fee1f341718721058e1e4c8e3850287870f0c26b8b5e8a072f4c1b2d02506c9135e1fa91cf14f105560aa862f0cf10f0e15683c316ad0fd61568b5687870ee4199865509ae0bcc1e19051256204f44498897244e0a9c93143c386660ee400784910a06180430c83c327362a0446743c3801e0ee419981990a06186430082f3058e13342e884a106ca04d44bd812507c636ec1fa8dc106260f0c86d81968a0712bc6f744d790ba003c1dc83330ba212bc34281251bde3fec300836515190cce1568b571626003c1dc8333092b12bc34284950c1e1a8440187ff1f721ee409291ae892b12745ee8125239e2a4c0af81410f9a1c743908f3520ae1e4c0c091c701622f5c03b8991016632ec5e68f5917850cce1998b6288f3516426843b9855a0ee450143658caa126424884c90f1211c47e19049208219e497082c3008615a40aa811106ca15e21fac0011b7636246e0831318390ee61dc865524560bc416383f5001e27c43428e2e87eb282441a833788e2172400086550d2a128424884c92046164c19b9048877327c424a84d70772473c50543b9892a282c34783b90c82135c00783f50566183c9d98f2087eb003c1dc86851c5e29421dcca0f138e0acc235800f0c1e135c31183cf09221a3c34a88a9023601dc24e90f70e221c5c3748f3514de1fcc1dc9469267e02c449383f5016623e450c8f59142d0fd64938a1f01660fd450c43b985c6124434786951152046c15984d708d643dc3888141001e183c31183cf00ee42b432486d10772249c8b185cd14310ee626b82e30282124434786951152046c007860f056642b432486d10b6610cc23590f70e26400438887810c460f3c8528479077248ac50344d7855a280a24ac9f1001e283c199c60f2801063617992c125624b82007c68f001e28420aac5210a3e4102007c18d02aa003c58583330952049434782e30fee2a12199c68f058e1cb434784a9024a1c643fe87ab02823f6c8598a94831b1a3c1998b9f092a003c0aa8b0b024a135c163830d061206346dd44d7833e04943478ba908d60acc17888f302be050487b87111e6a0604058841b171a48544c14495801e0554585868f09223dc497684dd026a190490e844108ae1b44171872d024a)) (q (ReplayFast.packedGroup 6 0x674259871323023514000830f07423bfc78e85a10e5e2e64452921b172d2ef63458bb7895e34c4853902c97470afc19b472f85d629f202dc5d1252e15f490e819f0e5e016c67c93c317292df62e893c50afa4f0c7784b4996922e425a6c9d1276a29425a5c9d1146e32d4521463f9dda36ec31f827504be3c8223cc4a70d1611e25a4cb19141105560568154968f0b9c12a4b45895249925a1c0a528292cee248849d07552c6658c83c116b92c6658c8b5c9637192ca204b198e321eac7ed84a9047e063c4bd4b178e321eac7ed8165299d093e127829e96171a343458c46961318b4a1243c187822db22d3d10124c915ee2d3857a95db51fc3f6c15f09521fb417f4ae7834e38aa56fc3cd000122ce1f188b295b33f6c0684abf8f56523a559c5a1120d2a3605591168247195416386cd0b92171c34a8122950334c403246c1a992056a326d02d091234c22dec3df116d048e31285bc813b0c0c3b2870d0ec6415c0368a7521060544074835d0a9604fc0a18123013914462a4890284ab1a1c63384a708ca3fcc9ff907b0f521eac3da864d0c9e404480087690d8251c417e85110b02095253ac06d16fa0c0a539c4b509bd29be7888e73043a34fa534c1e11995299e9468a4f8736188a49ccced1cf607b478b49159a8a3c74487c21b1d7d17ee2fd8ead1a42085c73348b5916a3cea136c26d1d9639841398edc8c7f293c76a426d8c7e39ac1368ef692134a0494586b091f7013429992be91e70d5c26a43c586420c8c1e2800091e3023c7ab88ed8b321ad2450c2bf2491221e004801b02664e82030c15f0282317c030488584ea377a398c7310e6521e604793408f9b032c060473190f21cc418a82d90f9a3fa4188862f089a23b45398b4322422d223e6c73105b229c49b98879062a0b64450814105d61d348b08b4725da44845a6473185de1cc2399c2d913e11cc6442887905b20c5418887310472090455f8733110e0cd410a93cb0f991cce16c83150e651cc618a92c105b20884398488590f20c5416c8885026a0c1c3998039844200e2476c135254d221618a82d9097218ac238844d110a4b82475c4b9219a32dc6fd442b897210aa46bc8d71b323abc1378ea291af235c6ce82671d4d235e13a82691b2d235690f88771fad23462dc8064919f0bac3a644959b4e12546c948c38b321aba454c691208e1662446c87704bd21e616c8b1290ef005400380ae90e700d409848719b9221c413982751b2521c66d882771cd52176296921e908300dc0e1482b814a438a410ce3b1c660d4c71b47fb862a39123f9c28f25f51f363e68cab1bcd1f363e68e1503ba37623e6c1e103ca37423e3c84122551ece6c18d850ba636023c4c8030e4a05ca0e4c041198a13b40e4475787c649ea399d2c10e63096470643378caa0cdc366472f84c60d8c03f472d896e11c4820457194d21cb44ed8adb15be2b44a07915b282e1ea43d58ad91e6a3f6c7f1811b0e5e019488f8ae310ee21e42b8472fa81e1eb482b8f670c0240f425b872b15a91cb639689db15b62b4488f8ae30caa1cbc88f8ae302be0afc7e38fdd15b11cbe00792188e5b276c56d8ad115a60b9487c447b870e44fa158c47b05611a260cd8fe88b071a242c186a28e2711d4981470789561a1c15c864b22a91b267f68a828ceb2e7479e8b948c7f09941348e848c5f0c1c0be4607826a243c14e45ff856a159a2fdcd210436087472a45bd858647b433d4593895e45b21aec4691ece415c8e2835c8aef144c015832a8acf2b4c15c8ade8a3f085c63844d583ce0fda210c6210bfd106e25d83ae87ef008c9ed43f1805a346c6fe82171bb50ee629182010af10d2629182010aed066625d83aa831b000496d85ce830314a47c74163895245ec0b9415585e606649d2410d87ee45fa007c685001e0ee4210818102aa21cc08690b702c5043621083b9001e04343d2833703022e720aac3370302108408683b9001e05543d28b9d02c737fc53f41558002058c1f8869504b61a3c19b92e908420d240aa82f10922140c36885290a4e11040c6904102690fc60b184a102aa3e1c0008337030210841a482f10c5e0ee4007810d0d2a1a3c248825b0a061b4422083f11f52190490e82e108361c4a1f8c165095e046c09a81770e4e20142df8601223a0fc220dc135241a1684461416382aa058c2fd8235021a0bc434a825b0dd10fc624e84911d19058e25081551f0e0bc43478567032e0b84221869504ba0d240009023066e10840aa83b9001e04340b284af0d1e12441f88fa925c2046c300816287e30bc409a86411cf214bc29182270472397c968816500fe1b2402d837d99be334c1688cd4866f055417883490caa48ac1638337030210841dc800f021a04940b284af02ee1c843c991c70f4a2e420c0c4210692055417883b9239e060432a82c70e6648ac19b851e830305548e7842105e20ee4007810d02ca12bc24884d50f66173420d83f101620df408d81770e3a1c843938f3520ae201485292750302251c65d8aa689ab05541a482f10772003c0868165095e000428184d5023604d40bb8727100a1cbca0244d582aa473c21083b9001e04341bec6950d1e1244454837c88430d240aa82f10772003c0868165095e12442108655058e48ac19b84d5239e181c38382a705862c6c2c9893914ce049c92c459382ca) (ReplayFast.packedGroup 6 0x1da43d690570f563f6c22c80d705f206a4256861d2922049c8a486d71da60b8c153815d0b4e054c0c842d58d360b523a9c02b188d1a261738972885b0d3c216802b1fd211d417c8c3f08ea1a244b9816522921fd438e8fdb0c0240443b0898505ce1a3417e86bf054e51d2216c34f085a25f41488972885b00ac093869b095a311c16a8f3d0f563f6c2af914921d205dc0b98087090e026c192842d16b614d625d904485ab00ac6238b5f115e22ac0b2914924a20b9c34682d38fea1c743908fdb0ea640443c9876105aa14d41694c4797420a445b34c3f984606821a7c065069e30fc01584ad13062d940b28bad188b0b9c5a14c3f987e2efc6224153827a114c0a98fa52759311661f834f0c0a25ca61fcc3f00562d9c621c165177930fe1a7802b1309305e174812b017d2f7e1f5864697bb4cbc38544e1895a138226dc2b500d6136a5dfc687024e1e2605287891a6113863fa84e10869185e1738b128c2b089475f45a795a2253c56d82e70b4d16265df8a868a6b16242fa845f095a1afc17e864f0c2d0d3e29a834f0c2a2f6e8a488c785ce3f6c462c76105fd18562568127297a11d46488a78869f00ac5d6853500ca11d4015834f19222a1a29ac5350c2a1f865cf8f3d0f563f6c8a48b648c2b18540324605895a181230ac4ad182e2d7c302c2e70a0114d601585348b0719f43f086808a6b01945d68c171741139e93f841e8987147480a434f82be130c01584ad081a049c22f8cb1028205dc30086050c2a231c462871d0e421c8c39390570f26437440290f702a6021c2c182a7056a017c1928ae322d22e0c1a7835506ae1e642ef853509cd2f2609e8adc977f48f49ef874c82c31a1c0b04bbb89760b6c35946378c6e16bc86b4a7580da0f5467b4081824e12b48a4817702be2a4a015c08100561b243a68a82810329d4040806505ea00ac5b191490e4e201453a81650fea180445e88bb095a515c5d4868f096a2f7c96c4a75805619d620b8b630cea4522404c2f510124b0400087cc90130bd443a80d308a606523edcd7d1c3e106471446759fb61eac33a42a18da21b3c22994be805700ac15084750caa0be47cd901f22190a8601582a10caa1e3e91a82e30e990a863c7802a803706e4004801b036604cc150478f9f361e3c53f47598b9a00048114569a09e47ba288c1050759140617f88090ec100ae280802b05f214440d08127082e362409a8c431c55144632a82f510ea1b4400085c90b8e01943ac84750caa1b3424884d9079e1b442d985692292059439187f521ba180428885de8ad311d432a86cd092213641e7833711264d2431282a7120615242b48a7516b11d664b991491fb61d8440e9349054e0c0a015c50100561e3c01587588f1f1c6491e87ab1fb62f723accb5f0f1e29fa11accbb07c25292015c65502fe0be40d486bb05ea45ac43a86cd0da24b0425086950326098411a82f9035238345dd834b16ca01945af802b07c60f5c4c5402b824e12b45af882f0fb6058c30a802b06561db44b9875905da169a5ddc40b177e205e5dd881717b52efe09382f90352105c6bf8133006a4eb467b481797762efc5dd83d31791140640b8c3f03361402621c29705124d2a61fc817187e1c643d58fdb2292019460b916b16c9305e38c87ab024e3f6c8008c16987f019461f916b173d30fe2568b5f22921c9c4029456986b031c7e64817902e30ce7d7823123e1205e40b8c3188ea308e20094d0902f205c032812714fe1c643d58fdb20022a1460bd0e91a61205e32a8141247a308c23a881725420b8c60b86cc98471e3c5af4be7896a47c4347862d2696240c35782c10dc52f768a48a7896932e545e18b4917ce2f746118081810211042d24be7972a2f9c5ee4c21895e0c0c884818e81a312bc06847e79be21f9a5e1cbc300c92f7e2d786ae97872e545ee82b918422f7c6188bc312f60c0c3b18f4720ae2de415c87ef086e420a5e1c4b514da066c5f38bc316f130c65ee8c2385722d747e98a7c98432e545ee82b91722307686787188f8f16cc3e34c0781a63dba5efcb9500ca2e5c5ee8b4917be25ec15c88a7114602747a38b7897bf0ae45ef88b917323e2453e4be796ba187c5cc4bdf96ba4f5c53e886985ea21a21e0cb5d07822e425eec05b16d92f661f0883f1ece2f5a04ec3e10139094e0bf81a104a52f5e235806d21692f4e2579457179b431418143618866472a0a6c361029a41da5e1cd5b2549123e2478b4d893a1aca5a5c2ef25252c2e33d86530c89016e02d8b5c86cb16d45e9405b96920d94937805b00c90d965a4805b033a2c2c03285b9169a2d2402d819d033e25ec03285a5087e3d1c1ff8315014a0d946a292010116000c8ec80d496172d240cf897b1616016c62183ff29a23d1c21f8c23062a3c3c1ea91d918652c2e02d8b4900ca101620285a486cb3c3c6b880dd19da091c03f405b9692016c1b2831526d50d96504805b062a2c2c39882d906c92c2e5a4805b16960c545854869818a21a2585cb0b20c64a744bd8bc3184208e49e64bc382ca2eda5a5cb490966016c8e78f471786294451b854d062a137c94e83cf07d62d2c4bd4bc3a6e605945a48bcd253a2f0a5e9cd3127ee17725e6c165033e2f0e4bd8bbd172d2df60b9872fa1e203a202dce2b16921cbc7a3805b172a08e45be472f9692067c4bd8a09014a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c877411d8e321eac7ed84a914f205d481c41118e5a04445cf863308e212bc5af82e51efe1fda088c09d14fd032e3c881831fb610c455f409d805604f408e809d019616e417c8d53096a132c096862b11fe0442096c13b025a354c213811b26c60f3c25a82f9290609540528b7d00da227212acf41084e18ac47f83990d621abc897869320aa3f1211ac0a516f904b64c2868926c625cc0328d4d0b6a0fac4bc40cb8b7245ac5cc936316ba01941738d4d0b6a0fac5c2409d823a027411a85b902762eb47238b6505ce032c13c8b22819718cc7d3812d025e0b9c4608065019635342d985b518d62e3211ac11d013a0a2c2dc813b066e1a1c032834f04aa08d4589425584aa0e121a7c2e72942231219bc33716ce52843b0834f16490cde3198fa702362d9c7f18727100a1a2c540431b8b420192145c11d0b72047409d813d095e26144b986890a02019209dc65505ea0cdc1638633236a17246578902813b00ac5cb811d0b720474389802b013a1a1c5ae8065170a0b9c09d409d800204747a3802b027a25ec08e8b9911462294453806516f20bd49a482a70139095608d8788846b04943c4418787c20d9208ec13d0056061c11a8255023a0f0212ac97d0d360c6c1e08427023615bc43688ad054e158403282ff0ec6520c7b3905716f601b41f088f6846b061c09e802b046a185c1e082f9035209541458b6484ab0954145c1750321095644888951126225c12a838505c604bc09687cc84f30aac092886c846b04f40c3856f12fa2d7c5cf8165095e2d0a0c3c13d00560be40c382350eaa09e43158471130a0f445b3427985f208d43aa8ba0822304445dd4235a2d608d20c3c13d0e5a061c1458471130a15ac5d683d10c0209e49d5811b08c23efc5c143d18952412c81e811b17060f4481c456b8e5a061c5b3428b8e5a2e840c3c13d05160be40d484a90caa3e6c43a8065030e514493287ab1fb615ac81c811b25ba0b7c710456b9f36019425492650f6a1da43d58fdb0caa21d4000889310120c0c00180050556181458941878caa21d400082f508e225cc4c1881d02ca202418281870da50a2e09e82f903522d7c14582dd0caa0bd400786d32582096411386b8851711c431988ad101204bc825413d851604f20c8c2e709521a34a6e9038827b00ac2c4818903221afc08ec7190f563f6c2548427023640e4238862b0e5e0be408e87e908ca12a430e411d9126109c7a08043023611c408e862b081e132c09e845322e61ff415382b50cfe2b442b2856b0716394235fc1910d7e185e38c87ab1fb612a44358125055605dc81d815d0c2d21ae589887f10f62d1c591461785f20b8c30b8bc906cd1afe0c48471032212a438c87ab1fb618cc39787b50ed21ea4808846505f21afc3628ed315a11afe45591b506ce192417186bf20f61a345b2472f89260574a19419183120644213811b08e204742b7886d054e2d7c456868d0ac2019468985b30b6a517c5c34191832215bc5af8b1d0d1a21aa0c8c189173e15bc3438b5f03221cbc0ba842e832312bc31982f9058246d4324916f10163f6c0c848ab88a646d2436c9f3085d21ae09282ab085f401c17e8437085e439a3f0c3c700011cbe15a8ada8b130a2c2c441118d26109c3158471081e4b849cd81112282415494386788b1300ac2c48f9b0e5d1d5623884270c5612ec34790f3225e1aca2c4c58900561cbe11a8ba109521c643d58fdb0e5e046c092838516491cbe81c8b668b1300ac2c4472d80560f022c4c3c1018a1622302c385023642e481c88928b1323fc23882f50caa0a8419b85c90c6646d433c903d0af10f0617c83c085a7163c2d84235963231020c4cb191721061e19d90250e59054e192872e81030b9c5b1402b82a6020401584ad046a2d8a05ec00101790206040802b05d21d32040c187048602040c3c1531301020601581530c0a1a6c0c3872910d621b4549867501021a3416941878b12061c015815300ca2d8c5c582e72292419c0c446058056054c3aa8a93156a181455c4755917216223a9c5c517bd1cbe1c083a88e530b9c1748a928ceb057c0b28a928b13054c33a402b8056054c5d5456f85ce2d7a216c21d1a2906463aa819085f7126c0cb415382a616e40a9802b085a12b409382fb1fea3cf430087ab1fb6157c0438325097616b42b790d88ae7180496742fb9742117c17c82fb0b5a2c745af82db21621ca22b7c49d27b20ec217dc62d0ade2d7c56d82e722920ad417d442d8056054c623842d0fc212b479e87ab0abe021c1928fdb2292049c800890702e6026c2ce8fff09b702944b9442d8056311c5ed8b5e83230b7c0c843bd9efa0eb20c8c1650d1a0b9c0c89038869f0aac18142d385a649420a9c15300c90b56397818e849f0ef43af41918236093a0a9c42d069e00ac0a98191082e04d409382f905b636ea11ac16518890646093862d095a136c0c88235118e40e211ac62d096a11d444b889315a20b0433e867b0cae194c2b591fc8323136c5b38ae320720b043908fdb0cf63d9c82b87610a9215cc18182351705054e0a98191085a00ac09382d507c622aa16ac58914fe305c58e4153885a0b54417860102a61d4a16ac2d5069d169e2da8d4c832300ac21681910b4e0f8c09388ab814a058a2d3c589095a049ca5e8a7e83230d3c316842d0ea60b540a9cf3d0f6a) (ReplayFast.packedGroup 6 0x2fc04e8b490d764a3c19b4081817e02745a4802b0a86184415c812705120aa422e8081060644443b0876302863f6c2af905729be05cc0438151014e51221e8c3d304f10a261448064855300ac15c82890552019213cc54d04f10aa62d3802a85130aa405f809d169212d42d683ff0b4a49bc2218543066e180417190d9093a128420d83a9032e00fc2b7413f805604fc05f809d081218f45e1413f805610241e8859500ca0aa425a813f297602746ad80bf1786049c15c85430c0252742ef8dc31de20a2409a45df8a9a2a2a2caca8707a31024154813f0b2a372c15484b514da02fc04e8bc30056049c15c914907a244ec5c1872106ae49da2cac13f03360aa49c88b66881304fc15484091bf21104899813f055244e4543413f8b2a0aa405f802b013a0be45a4813f0bfe177c09382b922920f44630913b127601943908325086e017c81887b924ee110422790770a920dec4bb45df8d1e177a2ffc973027f02fc04e8b49005618f409f45e38c6e044209fc0bf013a2d24448813e8bbf44646ba4595930a02fc04e8b49095a00ac2ca818f1fb61d84a33459591b204fa2a1c4ad0b2a00aa154c5430552140c5b245db88ba183427343378056049c52c42a9855212b419b85c382be176a19bc543150a170c43483368bb7049c81b802b08ba049c9fe45c38a86260c15485430b85165609382b90b29170e45f813e8a87150c15445959fe210dc85d4593a1da19a209fc02b0572049c256845d22220c0c21b813f02861d843b190bb1fb6157c82b907d0c2205cc043815106ae23d219bc2a90a862eb2154c09d017e2d2213cc5b50bbe1f443c0901116c102fe01582b9017e140c19b8a7904f2164c31c903d0056165405f85030c960ae46528b590fde25ca05fc02b057209e42c982a9017e170c7e98a868b8709e41548593017e00ac23582b9285e046c54b93830bc50aa613c8593017e18e481e8ca50b2a00ac15c898505522e0a2ddc54d1555169e32590ed20ed16563ae806485530f841544593813a0be4164802b05720be416d8eec819702ac0654589804e24422b7c0ed24010cb6286832c8ad7175c7a443d1895a0f420e4c2810391150e688802a8a07187c0154087895a021a024c0270091140602d8a2a890b1f14015409d8cba0272233cca904b510c6233919088430f6c685441d87c223e21f9c4010fb90f9e0f383e687a3117c20e43c382524b221e0c3d519690d3e01583398cba0be416482b91c1d0a5e7df829720790cde015846b02be467c174860120c23d42182c3b70b7509e63ae8278855300ac258846d27e909e6032802b05720aa418187630f72415c13c854d17023efc81e811b1c790aa601582b906061d8c13c854d0ec252845ac802b05723efc81e811b0c02164c37342798f7249dca1386668323433446440818572153c7a68ed280570204015411185ea04b205fc6230c722e9c1cc936e810309e41548111017e11b42d280d7013a2eac5b1806501021a340c88d130b6616d46368b8a822302fc04e846d2606000417c81111176060a17bc39326dd0b9631d9404855302745d4809d16c602fc2368b31188609e2150c06d07aa03a2145d011293d09e604e898101ce02fa12ac5950e8a299a0c8c0bf08da169404e867505f206846ac825505ca150c0c889c284ab027455d8ab5155a1ca42d34191a6fa30f20c6c11b285d04ee2da8cfa80cf12bc7ed900100ce3f82088cc3f1ee9032e2018f78805702740158b94817f032c05f809d02761b145d540cb8222027405f80cb048612a44c087190f562b6454140cb813a044417c813b019608f417a8243059a17fc0d48e108197059405f84a9005602745a4811105f20b8c36485c322622ea438c87ab1fb640042df860101961b4c250882d06090626190832315bd060e17a938a82c30e6478e412d8a064b62088c0bf013a04447f690f88223044404e8a828223019408880bf013a26046f58b62822302fc088809d16c60f645904111817e04b404e816100562f0c31c84b9013a060c5b182e70221060e04e8baa82c3027405f812d175601945d4813d82c21c62096c0bf018a04b209dc09d16c504b617a84a9005602745e182a116c622ec2e685c90b8e1c640c687ab0c7612dc19c87d6822312a417f87610c3a3f6c22b8a0c81971104229872f06cd02fe5ce809d819602fc04e847505f230fc97640cb813a02fc065847505f230fc7f440cb817e00ac0658111172e201c5cc41118222057c0968601172e2d74929914a825b4d2c1538fd316b904461728b5c819702740158a7c817f027408880bf05f2069417c912505ed02fe04e8111005604b40c480bf027a109c08d813b05d2032a09dc4a90276109c08d8065164a1e447ed87610f560aa45a2905d11de2b8c4c283d717060fcc5c7413d8276060a05fc0bf02773d0418f84270c5612e4238865523e21a3c90383c30cf2162c7f28f9108424e6c283412d825a04ec09e818327061fb20c1ca87084e046c0c88a78827b04b409d8aed14f904ee32a868f0276109c7e28289210104ee7d782e310de04b60968b91017f29fc9ef8427023602fc5d0412d8d1e2e44213908105123f1a08ec5db0f0e1f4c24290528223044404e811d025a050487c8add27e504b608e8a8514f21e94538411d94fe2c749968b5e82230444396809d023a18cc23887190f56)) (q (ReplayFast.packedGroup 6 0x3c7c78e858119da0c1413e8ebf035e086c6a2803d26aa3c5c28585310ba60f9c78394b30e3e009c16581db03de4ef40e18eed1e4209ec2fa8ed487cf4d5478b859b073607c47878e9d06b20f9a13ecced1e3a16041108e9d04fa3c5c28585d303ce1c7c2c48d45004608946b880d901061d6a13ec2211d3a01340d693550a4608047f58d45038e166c01180411e0e36ec18e82251ae2036404180a90df21b743b886db26423d2c08781e31e423b5413e8eec860b33b478f8f1d0b0239ec28a821d0432351475f87871d3a077c1828f170ba61cb638f8589873608943968f0e860b3c7c29b81df1e3a086475f821d1a8a009428a8581044a35c47cf93210e7a1624783839b1e1e175418245898ede098c78e821d1a8a14540d58581063a162419787a11e1e105c30485f3073e3c84144901a8f4b023c1048eed04e236ec11d91a28f0f3c7473d821904423afa38fcced0e3e3c1a3b4ced50ecb3d2c2fa92448eb74c849f780a88eab08746a244e38046020ca5791df0151075603886eb0dda3e0c3b7832b09c6075238fd4b30f7a511438f43b98ad61b9a084c69b04020ee470e8349038e166c1a582630cba18b40208f071e4204246dd474581ea38aa397cd450d123c72396c3051ae11ca62ec8f0e8e3f174c9914713845a3c7a380c5291f811b9e1158d708d930d4c19546af846635c2042c08501061aba362c1011c551afe0838e2a8d5f18546b84689843a39ea33cc92100da278202cc67100b1199e498806d147518f616086808c774cc46764637842e39ea30ed41d1465185e5019387140118464c4806f12a112261668eec86b727ac1ad89ec890328945108a1718ce1224240460593a627542a689cc8b4f085c6a24543845a3a72245d435142a0bac519446f8c1a42a21d7d1630ebd0d9e1168f1a8593340468b84191a39025e04b83a9075e00fc19e84eb1f590aa627684fb0b610a1632586870e3d05ee3468b7300ca46a45b54153895a428c3cb87930e4e1ffc0bd848924a9051603684691ece415c16440b5881a021c0a9848a8057008401580b5028a04d4073828485133c744788afe828b02d401582c31b76049c0a280e700420a1611f8b28828b00841548b26816b00ac05a82c30512046c09a83f523463514052828512d225c42d686231e8e25ac1cc83eb028a25947a0896707a23cca144cdbb024e0d9c154828912d202946a28fbf0c090d9e0108b2905122c9a015c0b5058600ac11f8366885b03ec7154367858604946dd8135016a00ac0738021047611ba142cf1d0d6208742a1402b824a36ec09a84b907ea468c6a280a5085a0d9c01589b705663bb414293c90b4d0a1635886b5131a0a142cc830b0dd110b66a281911cf6087410b8f1d278e3afa0b0c6b70b3234b208ece25085a374a05ac0b5023a0b0c154816100ee2c720b0c16112d202946a286050c2e3efa302c969166601b467685c380661e9a0b0c623032239ec14483f52346351410e821702c23c7475f936f07fe11362c891828513064473d8623251a05845338d4482c308740b0411d816a0b0c0108b29023a039c09a8289164d04760108963023a02946dd8d45024e2c9c12ac4b304a902d605a823f016a0b0c0928dbb089a0fd409a91a31a8a02944dd861111fe51e42d3c5a71cf502d616181251b76113405a446f95ea06ec1578e7b111e3bb2226c3f5026a4bb431181911cf6039c8d1811d1a8a0c5c10e82171dda3c7475f82730bda0e3c2c888671e41047609a81911cf6188c1e7846d07ea00848d18d45014a08744d189a11e8e16949818f1d095e31bc4cb899d13320e64a5985b5067e04721b3c021133606a40528d7d0c2e3452161c2c305c21cc40d84313a8420b4a161c2db024a11bc16d860505c20d9c238844d11d60b0c189436786ce0c4418a8e1a86270c4c2e18de08c2f0fd48d146119372454c4db4605824a1814237c13508dd181623682e1062a44aa2ffc02115a5177e39882e08b8706ec56d45a7837608e44ab425588da09522cac3d116810d9634383648adf0f845b440e587b603922afce771a86085c75e4543853239ea015c02b089a109c7a0862b05863e4439f92828a0700845b94485938627143d8899488134d84a4f436785662e721a7c34f12a601bc4cb434f80da01ac5774339870e4efa19bc11b024e51bc02d42ed862e38aa164d18d19750aa602d81350513049c6dd42518d0e1a2c5f441b180422c520a2cdbb18de33b209fc02116ad02fe0108b70816b00845b7409d833a4bb2040c02116e900ae574805a804300ac04e808100424f7401540218056008404ec2b9183900860408a7f004202d405f802b0572020404e813f05ea44c45af806506061d843b187651fb61ee486e9149169218e481e8b7b20ee153432488750da22e1c2d9940c817f00ac15c8c1d00560ae40408b5f173e30845e9897d04860192010c021016b12143da876928ce00aa010c081163a049409f86bb05f20b6c01582b9010202741648339017e36a40d482f51f22035c06281451dbe3b146b18873026206c466b80210076010c0258d331dc2020c18e80b50dfe1c0436d875b04a20bb209fc081027e140c5d0416d82ca1fd45a44145828a05b41b340bf810202fa0a1c59b1ffd04fe0408b5e817f0be40d2834e810302fc04e8081169212b42e140a787423512040c13f0102) (ReplayFast.packedGroup 6 0x12443a443838caa0e0c8f743e78922470a182c49323f10b2e358862d0f9d01f603e830507ce08fc78e82271e3e3a74047836d249600fc01982250e3e39ec7838ced1ae215540ef82cb1e2d0f9e216824c860b01f46328e9d1e3a4d5401e93bd0b363c5c0e38f070a16155419784e919da0f9c18281e51dd91c7e35884bb277a0a261448e7a87f706a40c9407d80fa3a7412182271e3e3c74047924b015e39ec01f80330a2a3c1c67681df0e3e3c5c2f781031e1d01f66328e9d0486166c78393551e2e3c74925832f0aaa17c467683fb00f91d961768f1a858f086473d4229845a08a4163475b8a463e3230dc2270446186a37cc91d18f9015607c803300a91bd637a8b351d151bd637a81df1d92398a37accc303ba335a379c6f31e060d6467046f386a60d5467246778cee3c42377ccc319ce086466946e78dce39741338d8e8dcf09941388da08c13182478546c98d9239cc66181ef1cc51b2636481e903d63392364cee503da335a323c6ef0f950ab632382ac8d5f35ac67f821d1ab919de73982191d71191e32381e103ce330a338cd5d04323582323ce7319ca077c74b461b8b321b3a304ceb7043239c2301d3290386071c15f86310cf517962918f8a832f45cc0cb45a39972274a29fcbdf087e4c0a1dcc03d008a0ec21b8c02300e10d9e21f84410a8e488a0e9ce9b1d2610646ca41ab80da2c0a09bcc8b1906106462d410980da30aa02cc53f0cee0162029c51b00620caca2289e8809f14c429b8e96806b00d409b85e50b16013c380852919da16c40848f1700a6079c2a14053806a04dc2f2804f0a52162c2d881091e2e1c0467680531a8a0214011822d1d3a01340d583991e1e037c1ac80a923be01c20d5c035026e013c3808ced0bca14a42c585b102123c5c116827d1d39042629c810880a71c0467683a526aa4cac7838f1703e21ef474e876d0a66186a027c035026e17946468c8f1cf6013c0ed836703a633b41168e9d03c23c5c28e94130dc64c241b9867108aa06ac75f85a7006603e402941d39cf6077c2a1404f9cf604dc01a804f19da0ee40d58ebf0b4e08b474e8e7b072e03e41198d710b463c5c29983712952074a2d1c58b0bca147429c820b26761394a099373078e173a2abc6a72505138e11392fe809f39ec01a8137009e3a742718f0f03563afc2d3804d004a0e94783851b06aa0cac3bb86f300e2037435744e39cf60ee609b83a11a8a06ac97f436f8b360eb209bc0351e3a04dc78b832f03f63512197c50b044e3afc0d78585019e39ec01e832f03b64ef40e1859b1e423c1c18e822d1d3a14cc2ab432f819e39ec1138ebf0b0a0cbc676822d1d3a14cc0ff859b1e0e4f3c790822d1d3a089c75f87c1046235c404481d30e7a1d1c3b782131e961ba40e48dba865f08b474e832f064e3c3a197c39b04fb155478341379e3a00d409b8d45006a07ee113890e8357089c01a41379e3a4d5473d80cf844e2bfa027c22d006b3c7c13e80350e0233b40278f17019e3a740f381211a8a02140118555264e3c1c39e83990dee3c3c06f80a8824314c467683a1074a3c3c78394b30bae143456087bc819f013c78b827d006a1c0467681f12656166c6a28f07296602142868f7701b21b9a027c27d006a1c0467685291e3e4d541008feb1a8a071c2cd8085004601047838dbb063a013c75f81af0b0e033c74e8537009a036c39e932703c63bb4667827b1e423b5428b876481b706bc18e876f0db23d2c0878f2105063b52067c03504fa14a41009210809f00d413e852904022b2201ac27d1e3e39ec0678f1706de3a7401a8d71044a3afc10b8d4507420e941b88f0f1e0e1dd42eb83530f8627a201ace7b019e3c5c1b78e9d03c2143c0d5827d1e3e013c990873d0dee1dbc1b88d45010a00a40fd80a91f3e036c1318f0f07323c1c18e832f0db2105c08581211b7600d409b43718a1e0e841d28f0f1e0e00c4364436f9e3e033c78b8e7b0a1e09f41108ebf042e35141d083a51e1e3c1c018835306561db43db83b883f73c5c676893901b2138c1ac94b307323c3a067ce7b04fa3c7c2f5851d03f63a740678ebf042e35141d083a51e1e3c1c0818ced2826082c32383051e361f046b883b713c5040e28d803103be01341aa94972639033e13e8e7b03f63a742f58f1f044a35c402785a31a8a0214014810301521be437a86dd0df64c8405b81db1e36077c1da83b719da3c3c0828371267a0dbc18b80ce8207036406d8ced1e1e38ac10583710205168e13e82251ae23c7c1d08f0f28ba0edc50341fb8a3a17ac78f822b202a35c41a582211d7e085c0448d4507420e947878f07076e00c428d832b0eda1bec2c481fb19d9162602580dd016d0c1607c824d0f820c2c11b427d9e3e3c742c0827d060a3afc0d7821b0432351473d9355279e07fc72f8fc11e2e3c842cd84e90a1214c4783831d07ce4cc42ab8e9c87cf3c1c18e8f1d1e3e3c5c79093311d3a0f9c02787c11ae10c1678e8581060a07fc1028e5f1f8208842cd8f170a1214b474e8f070a62089479081ad063a35c402783e70aaf0794776888f04f61da46dd43e7835a174c2988581263a155c39e87bb0f42180c2d143059e3a39ec10e94c71a890b2e02785150b024c7439e82cb1e0e16241cd85d51e1d0b2e3b7853703560c74018832f0f423e7c20b86090be6098c80d8f2084fb))) (q (q (ReplayFast.packedGroup 6 0x12c0ed82171a8a0e94783835503a9033e1008e7b0066076c67683a1076a35142718f1e810b0904042822b19da00cc6b880a7010a088475f80cf19da036c1498f1681b708e40428ced191e3234019851d1f56484473d81e90241033e6768085047235c43948f1f019e3c5c02580db1e1e0d642b586470e3d036e11c8ced010a35c43948f1f019e3c5c01983a11a8a008c34440cf809600cc28e90150696088475f8089019e3c3c1db871f03c21622067c089069600cc28e804b07420dac6a28f07019e52bc37682171cf6036c0e380411b751ca61168084814f037406c80a71e1d1a266768d71009600cc1cc8f0729661a221fbc14108ca45e2090c0591dd902161208e9d19da00cc11c80851e2e079c1fb8f1f0e5235c41128ebf01e604846a240f3842e03cc73d472983ce013499083b50e823c3c37880dd06b21c7a1fbc23319da079c0268d71016e3c3c06e8359174a1c7a05bc0330742351467680d903ce0fdc0194085847233b474e804d0066147405b82251d7e08cc78f87291e1e1cb46a280850046085c73d81c70b3601047838dbb01b638ac39e8317264e078c776472d80664cac7d88e7b007e040c78347298066089475f851d0742351410b8e7b038e01046dd8e2b062e053c77640b7806608e474e8ced1ae21cb478f87491e1e02dc0ef81e30e5239ec7768fb326aa333c27990430b36147a05bc3b701ba013401993270e821bc4381871f016e0d540428f07074a35123a4c3b50e521ddc1fe857c876b00cc1d08d4501b2021402693270e821bc438194af016e0d2c1da8e2b020e102a396c03304721b8c7ae85390b16173c9b984e48e53077c0f18e7b1dda0afc70e471f8066244c0388d45004a4cac73d471386b20134019837f0aaa1d0478386f1074a244c6a243f787ee1bee1cc94b28c2b1bcc30a46eb9ac2085c6ae45e58bca3262196c02706591b16606802114b51a268d887bc8c7721dc0b84621a742189230acf0919c60d5c78045e599a6085c661458186420c8c3f04577801a3fba2acc0050679147e25d8b4d0331145663b851f18a5142e3108c9686ef4c4c7a143718a4a0dda199ce731a7e085c75c432f9cda3acc10b8d38864f3e8468a42cb826a1c7a13ec007029102fe6198e42806702fc1108032817f319405f8ebf1e3a00cc13e8712852707bc3d3427d8ba63c5c9aa821b1a8902fe019827d006602fc6328f1d1d7e090410d8d4526aa00f49de8c790c0613a43d38f171dde2c340f7863a817f00cc05f827d83e2319205fcc6504fa02fc01a427d80663afc78e82430436351463c804509d206d2067c027004634ea022c003001a02ba019c03304720112019cf1d008a00cc6a280cf03fe1a22067c0331a8a3a7413e8f171e3a0114067890f1e2e3c742e982271e3d033e676803503b602941938f0f047a1afc0a1403384fa3c7402280cf01f207fc019836d18c5033e78b850b1d3a076c067803d1f6235c416582930ba60cbc78f42938a660a4c2ac8ebf0f7e089c7c193211e3d0b2e67694b306b20e6c78740cf9e2e3a7473d82cb0ba6033c78f42cb8a16076c10c832f1d7e3c7c2c0872c84fb3c7402282011cf609f43aa42c787ba266a13ece9d008a09f430a80451e3a0804163427d840239ec1058ced004a3c7428a81db1ae2086475f82271e3e1e947cf41fb9d6e4c4469e41e18df61baa0a1c93100422672079c59b04f901f6195931f0ed9011603e8d4501e607840228143047e3c7410e8e7b006a008457b82cb0b422bea0a1c04501e601f46a28f1d006a17940fd404580fa351478e8045043a050c73d404583c203cc01a802100fa351478e821d1cf6011419989530eca1d22199c0a5006907860798035004201f46a28e9d1e3a07840fd86c5047e2bdc1998ced040a04143948f168667035c01a802115f20ccc1b886ed0ede15dc2cd8f068d8b351478e80350bcb166c05289590b420f9c868895c86e301341b84333806a00841a58c1f066507ee03e872e83c301f46a28f1d043a39ec0a18f1d00fa3514079821d1cf600d40fd8045040a1da47768eef0a5a3f02022c5d11a8a3a7478e803519da008c0228f170a16166c05294b311f501162f781e1008a0eb20fdc0a512b5078629181c681e701f46a28e9d1e3a078407981fb19da1e1c36285e51e3a35140fd874919d91e1e78e8e9d00fa351407981fb19da3c6c362876883f7078c7768e2b0bca041c07a8f0f1ae201e40fd8f1e8bcb38ac18b824c81e7078403e8d451d3a3c742f28ced0d8a03cc74e82051e2e079477680e30ecb0afc42045e59a8a3c740f381e31e2e3bb42f785e71e1e3c7c03c8d711c560c5c07a81a883c301f46a28e9d1e3a07842f28e9d01e61d9467686c501e61e1c74e47658366079c78b85ef0bce148c78788fd1e3e3cdc03c822f1ae1078603e8d451d3a3c740f085e58eca17943628cec8bcb077c0f38e7b1e2e179478f8e2b020e03d478780791ae11d9674e877719da09343b282051e2e07943d3c2ed1dd91d963b2824c8eef078c3bb41e180fa351478e824301e63a740f08ced0f0f081478b81e50eef1da477641e1806a00840f381e31e2e3bb42f78f0f01be38ac18b899f1346266c23191290f8903ce74e8e7b1e36077c0f08ced1e2e17bc2f38f0f1e3e01e46b880f30ed338ac18b81a88e933f04102852d0cf51c7e3ed805a885b) (ReplayFast.packedGroup 6 0x3d1c1298a0f024219246bb806484a73d1c51e883d146e0ae418187630f72415c14989f7286e1a3c2f14121a062033615c83b5019a0f845ec8776819b0ae45238a4d0c961fba04bc067096616942d683ff24de10fc48b8097195a513c7b7803f019a02ba04bc06707fe169423684b31e8e025c0798a030b5a049c04387970e4e44140b9816501362ebc5d883ad064a261c19f806d07aa3432043c5ad010e10d41928572812f00845078021124a019c93783ff122e16942209031057200842d2846d1e8e50dc04b909d0242286a04bc021149a0f5403685a508da0ffc2d684b31e8e0b6c04b825308360ea404d832501d20d743854253893a0e2c36a8cd902b60ef2090cf47057250dc01083ff0242185c17e412180da0ae401085ad0ebe1d8c80887b920ae420c0a88437235a4e6430084190a9243641ae85f10d0a0f542d986bd1499019e033825302423d1c145836103424bb40798433024e11bc30ec99f17ea2ffc4328a9e88df11bc38f8d2b134111be09380b918022fdc4328aa08867289c4948a2f145228b431b89ca86c304845b9806702420a2c16e836116ea02e407982e500022264088436180023d1c5138a31107624a45178a29142a28b41f08bd70d161de480080db02220b94079412180ce0484129c5cd0a7d04860ac82dd0516000401080671e8e0484129836112621c7c40a8927069a153415c868b08de25ec172811086c30ae4235843300da01941f083030fde15341b087628867008495b428b80ce079e93785a523a20682033c4b30866019a0c3c28b0271019e0f38b770eaa079c7a387690d0e019c517899f181a2fd40c38bfe80cf3d1c30e80f30c460f3c3bf89750d0e029403387d3101601948d493e5287d1dfe513892914522f64516461d8d0e075425592550ff240448cd81270c3a28b23b4c9a11822303c6008bd917ed1d560f38a0303ce0ffc3118b750ed22dca0f3c4b303ce10ce1f5930309be10fc60381a083cf079c7a38755079e10cc3bbc0211482298c49b8a4d14be2f5c15c90e10efd10ce7a3802103ce10ca3aacf4703ce188c01087550f321dda3aac0210f0e017c3cc8a4114c6294c5268a5f0eaa0ae486a4799804210ce3c3843300c91e1e52e8a6114ca28fc49a8bd914951dde520893714ea29320f3c3ff0c46079a370d1c12325079e01081211426079c0108707141d015e02b8f6e8297052c37043c39526379455842b188d6192c1e1861305611da632e80b901e51d968308a08870310041d6410d8d1a1304808879f027246641c0810d1535157622f81270aba05ca3aac3d308b51d2622f9105024e157213cc9d7139e09e44e642d5814a0b523a2c15916e51d062198a028e5b00845004729930e0084493471f927e008448f4713953200844e64703924a1bee0108974869b265c010892a850b103425580350c1a075406d828502961fe440187990f2a0d32086c5b302191bc655493b5178916ee06885bb287d1b8e55987f90dc62acc40090dd10061c94068845d15591bb64c993b512911b8e4a3936113211afe60988cf17691a269f48f3a8c8f0aec5b9418d831a05e22b7c54d05090516266802b052e15bc9b7832516ea3f8c5b481450e4106360b984ad031918de2a683c08bf7297c4e993b5143d16de49989c3128e233c4c845a7904e403ca2b446f88de036a189c40f062515ae3729076877b0ef42fd4543897e482a280d2c10f99139e0a0815f24b906360c68bc289c72a9c0368946816b02d486544e180422812245c02113e112065028297141110ce3438021124a16842198a0688bb16d41ed85dc886716d41ed85dd0fa21f4c3c0901120021af4a38843324f10ed60108a5f213a287a1b5c48b1fa61202163c02114be400c4e942938c2604a42db40b58e421c9c3c980b483cf008450441e18042271a0eac45d0c1a12ac27341a58042284a0a9c0a5024e054a030c2bb014a01820acc021141d04860108a1081e72d2428040db89564952067c14105d20bfc3b1905702b24e7205fc3d5149102e630684e0816f01ac03789a6814f01bc51e40718042276a01ac4ab0c1a11748634033810a33b40388035044a3afc0198f17049a08ac0778e9d01e63512019c033006a01c40428745267500d60428ced006a00846b880b71e1e029c78b835901723c7c1db85d701b502e61168e9d03ce1c4a053c0b71e1e33b46b880a7010a00d401080b91e3e0edc05f899b13323d6ca3140bf816e3c3c6b880b91e3e0edc04280350042517c5b540b980e200cc29c86e30b161394a1480bf0b9d02de03880850d7e0932038c07101ae021407140a7814e00ca038c0b7045602dc042803500423a7405c8f0f02423c7c0388e7b04023c5c2eb8745133901c667681db016e089474e81211e3e4c9c3a086f101723c3c0268ebf010a00d40108025019e01c4163899c824308cc05b40cf81de169a05ccced006602dc1128ebf0742351405c8f170df6135205cc033074235141008636816f02146768035004235c405b8e9d03ee3c5c05c8f1f019e3c3c2eb8359076e036e5f98f5b17f9033e05b8e9d03ee3c5c0f88e7b19da00940ed86888173150c05bc1db01723c5c67680b70e263c3a05bc0b71ae102e66768d710096076c04280cf1e1e036c78f83b726421d0438180b91c5605fc0d240db9ae22f540678f0f19da080473d80250066)) (q (ReplayFast.packedGroup 6 0xd6066898100ce052c0668067013a473c01a805b024e3d1c33a91050e42415c0888c19155a050465d41118cea441438e8f35095a3d1c9dc8aa709c62a4c1ea82d4819b019c0a58067013a473c01a805b019a04440be82e30e9a24ea088c067006a0274066805b239e3d1c05c840d08d626c44d48949097e0cfc0af8cb109ce0504882865f0871033602d80cd10561cc2066c05b1e8e033418a926f095a02e460d8c3907c20482066c05b024e473c7a3831524de02940b9871d0e421c8c79a8f670f261c3485080cd07b62f5ca6d80b3155103365f18827156d027601a80671e8e027406682d9062a4bb43988135024a26040528d010b86328405b82392879033604e803500ce033461e8c3b135e1a1c088862325da0ffc0ce8c37155a057c5db4111806a027406689af1e8e3064036806700b6049c0688aad033a49bc0a640d182be05043a440cd813a00d40338f47019a188c97683ff033a03444e189c1128e10244c840d1a5da0674088867502a22aec0688fcb277105463718ab508122f82088cc2b15723124625815f02821082066c09d006a019c259805b095a03344e189c10222067493784df09ba26f41e7844323c626443fc9456822316dc02d40cd806a019c02d809d1e8e033402d8127022205366c49307232e32f40368c2b184a09443c44111833a19d4882871d0e4e3cd440293b9156a0f0c55c40cd9e8e49bc0ce81270cea441438e87211e6a415c9dc8aa724ea32ea04ec03500ce133404e82d90585027601a8067022203344d989b113164cdc9da805b013a250a066c0350222019c066814b862a4bb2066c4b31e8e016c06684df079e12b40908127095a176c99b8bd08243306c5e7806d05a9033602d819d019a01b4052812702e6157439081410f264284557411180ce0444090862325da0ffc0ce89850dda052c2048972829724f40c3894482433d1c033811102420cfc25f846b0966016c2068127029649bc26f83cf090a192c0ea89bf0a9a20fc3dc8f67029a1e720a5c05b033a052c4e28d2b1295052e09384ad0bb625244678992824326a44d58989266e4ed402d809d128104460338f470242052c04b83d50222016c976819d00ca2f645eb8abd0ef23d9c7ed87d50b7504461ea806d067e04443908783220a121c0b283bb0162054404b8a9117b22a5a0a8c19d1695052e0908f4702964bb40ce815125da067431183cf02ae0d945558bc702be2ef20abc6f1185905466138c29154a1f645e0414b82423d1c02d814b220a05945e38bc51a1e2f020a5c71d0e4240443c990a1184e30b409c8bc4819b067406641219e8e49bc2d2819d08da016c09380cd00da0f54088872129bd0446093846b1ece415c3c9910302a2198c21a40cd80b6049c05281730e3a1c8479a879321424ec45544035941e019c2598f47019a00d4399831509be4bb41e7805b02424dcc09482b3022224b45238a4d00da1534325856a8223052c4988111126d052e0948613056611ac03680650a9a055c37284370cd50486399831525da016c51d8a35022218bc5204111856616d41584035819a019c0888035124a281c8e789c7012f0cfc1ea84bf08d605040598cb907823d943308482806b019c066811108d612cc7a38787006a24c449692ad126e153419f83d30c9616d441f86872376475c3dc8f67102211fc83b94a50f3500d601a80970bf615345ec83c113ad00d6235819d09be4bb41e7805b095600d4523856f149900d630684ab00da12fc19f803508b62f643ff81d8806b1834255840d08d6297c32581d5006a052c7e7411188d600047a38a3b147e24ac51a81111482473c4e6812100b64bb41848185001e27dc36686cf0566183c32485b30fce19a20c2d2ed06123d1c41e82e50259048625585a7142d04468dd880f21ba1172066c067062a49ba04bc9cf149a1f6450c40678966019c04b83eb2606137c48b843f180d025e0668021030a068497680f31e8e049c30e80cd004206140d092ed01e6019c04b84b31e8e04840888d5b28560b8c3a692a5153104460108111031a094c4cc4111804204444cb41218042050c5f9812117f9061606681850df5094e1e9833f097e153423480211346192c41f87b91ece19b4a52879d0e5211fc9c64185819a140c06680210002025c033818504a6019413c80f3004222640c1427980422dac1f0802117ae1de47ed910502ca2d5a129c0cd004210a20c2c0cd0042025c0338f47099a0444036818507c20634079802b046b50bc08d8234831b0f840368021095a063416a8bb0831b0f840108bd717b21de47ed910502ca2ee20c2c09700c9048609384ad07aa01b42358021176605940c787f522b21c84331932e822300842668bf317f22fb40158baf02ca04e4052880b1fb60632066ca03019a0684976809700ce12cc7a3811112621c7c499834d125a25ec0a082b90a9a150c71f864b1ab624da088c863079e06840888a3d0d8a29244ea806d030a1dcc3e38a62822344ac22082b9022250ac17181210602168c52341218572273451a83af060504461638777200609e2066c1210c460f3c2368001012e019c2598f47019a24c44998815069a24b42a682b9067e19bc41f8183126d0336090809700ce05647a38623140a0f3c23684b305720334347863527ea00044248110819b3d1c0668a0482432494000809700ce) (ReplayFast.packedGroup 6 0x19405d8b65142237ac11f8982817702ec03284a70b4208d4a3840bb8036069400d8175017604bc0ae80c703b20192063c4a7144a031c54b415d833e076450f8687094e119438c818d0f5618047ed833702ee05cc0ae80a51f0e263a0ecc13d1401067e2538a2517ca168438c87ab1fb64004351869f033e43a2097c01b017604ba063c15f25ae1eac7ed9105018e1e42097cbb9176604f450140c782360e1458c40bb83b2019405d84a7270a200c81f87192032271a05dc065094e220c2329385049602ec4018a07124a40fc0638f5d025d08a6300863326a6016a0ecc01b00ca220c509419f8c020cda0bac01b02ea01942538b670d0e067c09e8a2082eb119412993fe82d70084505401b80360be416f40b99e7a2c6200dc1750172521c00d817501720afc7e3805b03b2058c40c85b30caa0bc4366922b006a05ac00088171736234c1eb88cc82d7129422c84d10f563f6c0b58279144630bc54a416b943e30bc548401b82d605d400d81d9017219549158001103217242e382bf1f8e016c01a8251173e00d42b880650b4208a2128c03504a108a640c90f30cf611dc272875b062a08a470d8ded03ba376a128c6010c4a4d4c422416b82ea02e432a82f10d9a48ac00082bf1f8e016c00d81d904a22a14570816b11822e6a0b5ca1102d605045c0806f0e9109461288ffc83b305d405c8819062a08cc482418d894e1df20bac03516de2dd4501818d16ae11949ff87ab1fb63f8c0ba81d884f348c498b85dc83b31c643d58fdb024506360ec8b728247093c58c401b806a09e40c680b900362434091401b857a3f1c02d803500361804149828b143a32c4547428b8036180415e8fc700b612ac01a85bf10061e5415e8fc700b610d414542938036180415e8fc700b612ac32a803508be4abc34286a110061e5420f82bd1f8e016c093828b908a048a0c6c18d04f30b7c15e80b91f8e016c13c860105160a4c4178a1085270af47e3805b094a195441792d70f5640042df86a113921a148f2934685170b7c05c82790c62180415e8fc700b6195495782f3051620bc42b885502590a2e3428f4e84f30b7c05c801b857a3f1c00d812284a71eac128d001270a0192091c65524560bc40008122849f059436b41d98cba0762125c4a7270a0f5c93d41d981720b7a0cdc021031b00d45b7417f82fe0d420aacdeb130505462578150825f133c50240bb894e1d5c9c240b98172284412080b91402066c05c8035025e213c4298a5b13aa295c9c28465094e200c81f8f3909a2133c49983d7147a02ec0aa8a48825f1a2c0cd80b903b2129ca079093031a1eb4300860d0b423d9c82b805b1092212c4e98297096e092c09780ba849728ec498866707be10c20ecc03502ae08fc4974157806a29542d087fb02ae016c596860d062a392a0abc035052e12dc51c854d07c2055c3ea943e833702e450880b91402076405c824b006a066c52d8a57270a08d62538f6125ad076605c8a1102fe00d40d181410172076450e89271442503c3d6905721ea277415e82350482287a11ad40f0f5e43743d590010b420f8c34f8b890bc1076612080350172066c52d8a57126616841f1846508f1066e34581d5094e066a0eac035141504be097929e833f16840c6419b86360636a2c940e830f00b47224163806a2d7a05cc23f048202e20abc3e100da1ee47b3905702ad02e60328315017105465a287ab1fb6400432640b98172260c25785a102a21c643d587ad1fb640047b3905728ae34c434f899121d2183402d8297096e1cac4c44151806a25f205cc0a5017212a423283e309a21ed4387831102c603a40a78e1a817302e40a84185811e186a05cc0a50b4202e41f18e451a3e0e8471c40b98b42029401a8b9d006a02e47228d1f00b60e8414b8e3907c22dea0abc4310839054601a8b9e829b062c2c7414b8c46016a086c2ab13e102760358678806b00d461184750802188c0a5810d029a308c23a8441253a066c0cf8151004212b40938a9f0d7e02743fb4151984611d4507410d821a00d494e819f05b504360a58035184611d4220929d0336067c200862302a200845a4810d210a0b8c3a68a7a821b049c2568021253a067c0cd810d266a1fda086c40d024e12b4010840109662a24551816509821a3405a81770b5a1c740868a9c82a300d40a5929d033e280c6118475088210ec94e819f09663d1c15c815102ae416c84285b305c61a3c0a082fd1faa3f4c3af815d090e20e450b8781215e242c50c856d143d055e15c836a82a3308c23a8441087e4a740cd819f080212cc7a38713139220c484e89d71216274c3028d5b1e520f4c07a8f6f139d05365a48a50829700d494e819f05bd051653080211821048652580211801025e59c80971681044665c902707810276171908480cf4a3c99a4035896600d423a84dd062a00d47a3806705be2f9c16d406780ce027426682c2813b280c01a84752606234430b809c80cf019c01a8475260616e4088802112ea3d1c259847509b20f3c0108b6916ae01b416a8235095a2db2088c61700ca280c04ec92514260bfc1278a0680cf00d40338021010225d42dc809d11a200845ab8b6d00420e14319811b028902760108065177e2dda033c03508ea4c0c50880670e82284a033c8d1006b00d404e8066819b4c0c21f8752813b12cc1f5831509bd)))) (q (q (q (ReplayFast.packedGroup 6 0x34b2050c001063e0c8c05043378016007400c8013113600849ca431b80020fb42e283c486130e84a6843058b962f7a181c315010903161788ba301890c068b8919f101a180482b86c31f4d0bfe4f089e313d60f444f742fd87b60f545f942f3850e3c5a055c0ab0716106a173cc5518e5093e1278d7a85cb00b441042e1844e0c9a0c4c227044a062216fcde11c8a087468f42dd8c262c3a064d30f03a902f606480bc85b752c4838825a85b318e416a41798eba05e216ad07103b10b1e1f483388587415c3dc915c85673a3c66881e91ca50ac62b2947a855f2c2c34042ab992a324c20c8c5c832f065c22883470fc9065e1c683cd093e065a0eec1dd19910a9615d82af13f5060e0c18e2a8547139c4a5429f849600aa14ec06b00550a6e266802a852f33f467a8419194d0a4e1ad89ee835706ac4ae42918c961a1c306869d24ad0a2e1eb83e312590a1e2a98acb169e154459b42799b9e099c6e842538b16173a128c62d02d9092e128824a849f09cc6b9424b849e092a128d23d00b5093e148805a849701ac53c41b180422daa0b6c1b9036605b20bec2ef0a01049618882ec818f063c939406b82fa1c643d58fdb00d604941ec80c680d706c40358b17162506c60d8817d00d625820d8c17d07b225ca0bec23f004205f41ec8b5682fb06c4035c17d00d6006c2668e2b048606a20bec01b1c56006c03584cd006604040d44151820200ca074ceef1dd9021e6cf8fb680d70904032806b010e0bcc0be80e902a22d92074cdeb010f01ac179823f02fa021c4b940b9894216aa043c883130501ae0328239010e0f8c38c87b50e1e029445b80e900d62b42043c0870171027606b809c83f3023431d405983f2016211ac03d0c0508a601a8f1683b3006c73a41d580364e4a0cfc01b1ba90436010810c83370ad4323418fa9361a220c6c01b0bbd060e00d82c282ff006c443405583ea01520bdc01b111505e601a89a482ef006c151417580360a7a0b9c01b054905b600d829c82d7006c14d416580360b820b1c01b05b5057e00d82dc82bb006c48d41558036279a0a1c035293904f600d8f848273006c647412f84c618fa091c01b1939032e14392f2818b0bc435240b580364dd2043c0b5018a021c1228984810f08fc04389c2818b02d411c84a9047e031205cc0b9019605446f58bea819708fc09e815516c902e611f80b9130903164c08b1b129d02e611f87190f5640045598982816b006c15f862d114208e4923850b1bb9021e4af87190f5a12a415d854f0c161c5483e811b13561d3c02d401b80360b6401a812f016a006c05c8087018a056486f80cb0042282415c9016819718e4a1240c5803602e43479123016902e604380211402021c05c81590042187c50940b9810e0084500801b05b2021c05a91a700421a6c05c80cb082e109c804912f106a158205ac0b5010e008406281230605031601082b9141d02d609c808700363ebc8b580b505c61cb406282fe8273021c010801b05b2185c17f81238ece032c81f8417010e008403288ef0901032e3b3903f28590316010875f0ece3cd481f8f3d2066274205cc02105fe0b9c76989ee816b006c16c8427225e3f1a043c01b010e0b64501408780360b645ab80b9003602d435d80cb1612021a05ac0c500360b6406580b9016a048c8d29121134616f45fc4123a47a2c6205ac5ad0976059425484bd127e2a8c45b868d079e0f7c05a8713234a2c62065c24301730314254801b05b2032c05c8a8917661ca40af88b28173032c254801b05b2048c0a1818f116e3f6ca3187ab052e02e2091cdeb00360b644ba80cb82d6006c25d80c5006a0b640b284a901961c643d587ad1fb6048c0bb8639052e046c215832502ba05fc09c8a9c82bb006c16c8b728273058c54c40cb8e323d8c065408780360b642d68087284a2e9c300816c810f12ec25489a3031e22dc1ef8721079e2fe43c98087234a3022065c165095205dc87f8122818b006c16c8b57027212a400d82d9018a1c643d58fdb031e048c31c8243284a268a062c4a900360b640ba8165027212a400d82d902ba1c643d58fdb02f205dc091809b023618e425c842b063e03145b988991bc616b420180cb06760b8c1828196827305ac09c84a900360b640b987190f563f6c0c78823104a268c0c1812282e7059409c81730952006c16c87190f563f6c0bb8123023605ec0c68c0d0e2a08ec57b418d82e604e438c811b02f6006c31c842b064a12e43d682d902c62dca0bdc01b097218e482484410e9e0b648188bf882c70f7482b8f670e56199209cc01b02c612a400d82d9027205d638c87ab1fb6063c4ba413982ca05cc00d82d9095204e423084d30f521eac8088fdb02ee046c09186390972412421f8c3502f504e60b281730952006c16c87190f521eac8088fdb02ee048c08d863909721d3c8248bf517e610fc09c8c3517d905ce0ae816b8036058e16c8b5682bb006c16c816509521c643d58fdb049e05dc87f8b6c82af211c01088e6825f05ac5b740c789b605ca00dc01b05bd0206697821d1cb1006e120803501022e7c063801b010200d45d040c781020754040819b00ca02040b18035018e020411f812f14ae055c497412f8d0e00d40b28bb712f9031e040803514162acc40187251fc608a419b40bb982a008453240818176031c0408a10818f) (ReplayFast.packedGroup 6 0x6ec1678eec837705e4093812b13fa16e44fd84b307fe25fc844814b0c46248c03f860d0c82027467e412b824e0c442dc83ff02f200d4095814b116a0b3c18a8e6305ba06ec08d89eb13da277c16190d485bb00d448c928d0c8104ae18885b902f200d420b81350c82487448c4127862212cc2dc83ff02f200d4183897f24de4224311819d026a19045a480610256363c6dc81bb05b9018603f8061024e328c1818db880c329dc566896f00c22d4a183c3110b7205e401a875d060d0c5601a81151f6a14ac7c093d4822b00d448c8813026a045497343078c8204d40108b4916560c1a188c3ff0e7e3e1497983ac86071834799405399c23394666830300a6330a183c2cf116a36bc48c812713e90a4e01089eb05720a4c4f2417784c205da02bc02b13b1014602886e100f50146028805685df17f434c42eb873a1942134c26917f60f6c4cd426987c60f5c4cc420384d2008410142bd8472058a14ac75f0ec23cd4808900120162baa136c0211479096e19a90f283bb15442f0418d831a077412d426585d62c920eec02103b9096e00d8b14821b043450142598a523e5a127c23b038d086629a932b08f5080e1018a4507a628e2101c3dd07ae28d20cac5470431064e96182368313188c01a862b24063d020bec239017905ee1a8867e82df03e40ad41319d22337c77c85551df5030610182bd252e064404240bd807203042969333053202f46768eed029e36ea076cf470af9031605b943c8183031429480c1017a03b4348801281db00e40628529266602c404240c580721ac2060c0390f9d02f6447859b0fe610ac01c805b062e1f6a01cc0c1017a00e41888731031209b2060c0bd06220c54398801b018217e47c8824e8183006c12d40bd8072006c0e281c3213202f201cc23f00363e1418883150e6221dc01c803b049e097c1324039807207e4022887702f6006c7c28311003a0c543988879003e024412c818700361aa435583a5087a206c6fd92e4807300e418a801b003a05f401d82ef1f0a1cc418892c504c900e618a801b018a08940608038818b0c4418a801b060e4b1405e8731018a1aac13640c5862a006c18392c507e202f618887310036166c14a80bd25e64fac21588d701da016c10d812902dd030618a801d060e4b040c980c1032a124c24f8043088604c435583b08003000406241978002065a0bec00102f90dae000837686cf0004310436580020d9a1b0c0011e6d0d760008a8c86b700042bd4351800241521a6c00123ed04b6000812c868f00049f8433f80020f2a19cc00123d90cde0008e5081830004060433580024782193c00122810c8e0008fde86430004845431f80021f9218dc0011e8508660008506803f000400f40819052349c10c808086071bcc67142c999c6175c67242c789564dc20c4c6ab03110ace278941884f303e42884277853e27c2098c131026a010c6fd42739dc63ba47708e6319ae040c745426f84c600aa135c2271a5909a68858bf117f60f4c605424f849e09a4138888484d3386413b8dd084cb0994135827884cb35e46bd82651ae5093e1278d8684cf17fc4ed41e39cfe09cc79641dd803627c20d1c51b006207ac1a987392981067e6a481839d02085c760415783e231e2099c2b3113e078c0ee40fd80022f2c2d884ff0b1615a2076c0ed01fa3b1c1378ef281fb03b413a82671db103b66e28da304d236b2075c31110e102f611c8334816300d481740af805a38da04dc2171cd50076043801d1131021e0108834803b0074188801d010e1cc40db81b3037209b435583070d06026c7308ea904323b6a04dc1b703661c5c449408790fa007427f81b309e206e418888c1048216c403285a11db63bd41328e82803b007443e81b3037239ec76a826506163bb200ec893036e06e4374401989224b4a009c1d9033e3bf40e3400b80021ac41b884b508ea31a2000c837002601ac42d800b01da0c7c000811b085618e40098133249e2202000c001002601ac42d4001802604cc231800b00020c7c98c809b014a14d440f4013801603f4458400b81da0004005846d2605002e0d180130016055c099846b00020c841d0944b0b0216cc058801910ae4ffc3d490112336173442c4019804201ac1fb88608027002c07684b7002604cc000831f09ee13bc7aa82c708f651cc2ba81a9013638fc6638021010d002e00e80ed001600640d180af017a01dc0c18846803b1334076801300020c7c005801d0032068c05784b707de16040758085003620ca0d1c0ed00020c7c19184fd09de12dc19f4189862a0b7a099c013117903f66a980ed906e008444d883701da092c45840ed80020fac1e282330b0102f607e80ed0b01004e009800107de1414005801d017a1602050c35319e5004e0098336810f209447488e711ba021c79c40138016006400e801326820c6c27e84ef014204cc2d887510016004c000925b00f60c0c050831b09fa13bc09985b10016000492d80d305de006405784f7032a110c2299145039608e42c18311064d04ce0058019015e13bc09940a18016006405784ef03120284099c239067102860c4831b00160064057831f09fa007427785b11e82028425d805b0266068c11c81c70002131c18f83230822007400c81710fd61ab43538fa105910ce60e38339062a0fc219fd47307560fb42d843398312)) (q (ReplayFast.packedGroup 6 0x6cc24c806f00aa08bc1198c810da6019a087c0990e02032e00d86f88133006c0c6818102ba31fc62e8275192900be646802f0132057420780371efa0aaa04cc955005e04840f880410e0206cc0378055046606cc0178701008204840f8806f00aa08bc223802f024206cc020818109321b4c640823900cf126c20a8449069a019a02ac49b092e0152037c1f1040211142238ac7044e151a02ac099003d00be24b848d081e00dc7be83b126aa006c20780371efa111c21d802f02aa0a6433f8c7d19063224645866300aa26b462783570aaa2c040f88c7480ab07bc0f28c4f00aa31d2017c02f057a04f2017c01b081e00dc7be8137279e1be200dc01b007a3ec400d81fd007a071c275813d1f0a09ec7d68c77111e4ef49aa840f006e3df409b8c7b18b6322462b810f190600bc3a18c4e805f0c74017832d04fe1db200dc1fd081e00dc7be8497091a006c97983b0803707f4153840f006e3df400d828d051e057c0cd8021026e032c02d8af300de2fba0cdc40f006e3df409b80cb146e01bc4f2415f891a103c01b8f7d092e0ec201bc037191a006c86640638a46018a01bc4450876057c01b921f0a46397c1bd403782be125c222848d08760ec494080371c3a0dea0afc01b191903ae646818d02ba0554075815e82ff366c10b8d8e82f70214380908e82f30c5c1b8416da9920212060c0c1017902de27984e9016d05a60fc8f9c82cf05cc48c80ce82b317642eb8f1882a73b9c10d8d328283050414583db148900b60168e1682970a0466240b788e202da0a2c14507a60f7459e414596660f5c5974141851624ba00fc449088a105400f41278ce235aa091c6eb19fd04862948041038d046e2a68ad481e71b44367844109221372078c1d9001d036e25a843d1bf1034624589f4819f090405f40cd891600ac4fa40bf89162c5205dc85d18c9025e4b78a77012e2d4a05bc06902f502ce1318710813b12ac148407182fe0072034c16d0039018e0b6812280bb006c1b34053864e1ad2028c05300a212cc2dc83ff00c601744cf89332112052c0a9894701a202dc123895a80bb018c028892507fe0144031805300ba01a48ce814b12e901a6031805102f2260a031c06902820174031864b09663e6402990bd16ad01a62598f9900a616e403480f311ca29ea034c4b31f32014c0bc8b7500ba018c2598f9900a601a453689cb266e2a22034d19d01b6289a031c5b900a612cc7cc8b7280bb014c028805d096616e4034806313863e64609406980a201742598179138a3e6405d406380a6017425985b900c601a47cc8a3315fa12bc15d8071154629b46528bf9084603ca038c2bb146611ac2598e3509ce046c0798fbf08da0d7c5fc406980c6014c028805d07fe268c49b895f0296054c15d82a280c7014c028805d00c6091c4d1406380ba12cc7cc8b7700a701740d285b902b20ae432580531a320782029c8b900422494028c06300a6418c1ff8f730b7205e402e80b302a603cc0288169019a289c8ce8bf880a33dcc079906301ae00d40368e2119660f540288a2902422ffc8ce8c0280c7014c83183ff1ee616e40bc805d0166054c01a8063004238843f880cf00d202fc066406980421c1c0388a2480c700840a280bb0c3e288a029c3ff0c46014c0348f470166054c06b823d00fe02740318cf680d33dbc21f85a480c703c405985b902f201740a9806307aa05a40668aef00d22c12031c17902a604840318af081e302cc2dc817902a603c41ea812100c6059c09380f280c7017403181a481e302cc2dc817900ba054c0b480cd01e201a40d240f1819a059c07880f2824f04845ff80f185762c7a029c0b302a6035c1ff803500a6480411e80f1024e3d1c06b9201013a08942f241278b364c2c1d64053847a089406b80050456049c3e0924b007e3d1c1ff85d1006a066c37785eb00a5066e0598153013b035c1a780210139049e0598233045616e40bc8153024e08943ae83ff006a035c16681b1006e06ec0cd8566837734cc77180df19ad06c616680031a5a02d49bf80430dea159c139416794520f545134153833a49ba066c26d17e902ce06680b280a30e1c259805081b7192c34384c108d20a12059c167016612cc2dc83ff006a422478783d516fd02ce05980db01ae054c2dc83ff1692052c0d08f728167271c02e85b902ce02cc5078a130f9228020b3c0db02ce06c4503416782ce16e41ff814b140e46745c5416780ba2e3a06dc179171a036c0b34169947e00845fb4167896605e48448b8081b705e4542803507fe02cc1ea834b01ae01b467b85772556359a067ca4307aa28da038c68b05722f3406d405d880a01c40f3401f80ba007a053c281279101c62598f9900e2280c0bc84b30b4a11047cc907907fe188c03885b901e6029c067878f1541033e3068cb114f5029e1ff86230b72169403880f3096641e47cc8441145e1e3c54f4071849200842dc80a713d60ad403840a7857201c617c85b9006a1222031c5b900c60564034c0710e0e192c23582b51172008476985930ec6180482b89250eca497a031c687004216e40bc81e105d205040dd82b5056e21344288ed31a3210bc2e08761052a033c327811b08fa059c0b4900100c601a40538fbf0d461b7c528859f0f4506ee174802113d60c04149412b9a4a492a093c5b9006a049c09589d9054a) (ReplayFast.packedGroup 6 0x44c7a3897f18de135c0c8819d006a05242a282ad003e11b402880531bf206247a3800912fe4c0c1e784cd00ca0bfc56b826f129a0424561828701e1014e00f819100c200d406d805301d7007c0c8818101b7007c4bf82548197007c4bf92e710ee3e9c1fa936f032212c401a862301960e640b040cb803e01444bf92e710ee3e9c089846d0962064401a84c506261cba00fc06100de007a04bc035096a23b2037c2390389015e259815c808f0ac4191401f801225fc01a8061026a0c5c00f8167022a1334023806f1e8e170c04b8239044204cc02b409792fe00d4030819d026a0c5c00f8167008e01bc25984c518ca03ac2d881f90b1d01be397805380de16c2023c035003e1ac47a3801d062e002c09a8167022a08e4a5b82f2803f06744bf801f008e014c35383a1072e07e406d4053803e011c25980350511011e7a38051062e018400e88890c8a19041a884f508ea08e42c1401f9e8e007a01bc035096a014a00fc317026a0184004897f006a0144032801f0c8646142fc8037047201fc1438333044e088429f8597158a2b2c56183d1159d007e11c8035062e0c3c09a819d0012007ca58832f006e29c41328b12803f04d44bf807f0966460401a806100a20c5c23a809702be191404c8399008e1a9c1c79015003a131411280cb003e49f2084c94d014a2762065c0610c8a1a9c01a84c5012a323417540999a5a1ad42cc855907cd025e00e82af0d02142c32b80ca80c301840c88135012e00240288065013200d4030852d0a521ac429190cd032213ac27491571e8e173c535805b021204a43068b390b2a2d52094c29f13f5042609487b2812f01840c8805b033a00240288065013200d429685290d62148c86684eb09d225fc72f91571e8e173c535896d052e025c30c86130211025e18180968133018429685230cf60c5c9b54061813206140bc80990a4a50142d7818509d6063411c8060831b026429294052439061604c8525280a4dac0c2921d0229061600e84e909da02641ad84b30a4a1474a0284df07d6137422b936b1e8e01942ce897f006a061490e80e8830b3ccc59b8b3f0ef608e41434181806a1cba04cc0350e5e13ac01a809880c3190408a8035026a059c02d819d12fe410c7a380e900c227ea0b2c2011725057e27684f50af105761c483b8814302846788f2306ae3c9a050c0a119de0d6479240a186aa02820abc44b06f505568318f7c828b0514088415389264b0a09ec44508260652017c59703d600ba095c01b025504de10380f2807300e40b2412d881e5182088c0cf00c9043e0a0802104d103f6292812d06423fda079c041049903c6234806d17ba0a82072c20300c9038e17e8bfd07c22fb2065c32706361ad205cc4a1258502667d68c64810f088c18f407b9ad2357c64f85551ac901de78b8f071d3a155467640299a8a423c73d8225044200a42878d71180a3a72038c1531d5501be2c8908e80bb069c08e404180a20104121824101c5015643b81d4808309040b1402f83ca07bc65f401185ea1b4405c86cc80130044259802f001200d4185831701e64bb426e8227252e110469686cd0b360f9a008c041080200bc004803506160c5c0c28b511e8e4bb494b807f006a3e14676827b0d720042020c4b300120c5c26f402f80120c5c028802f028612cc01a84dd09be11041d080410a520bc417086d0805f014400480010a4a00bc9769373165900be3ef830d05663e5c1b040098012196c017800100a23d1c9f08441061225fc32c803505e24dcc1598239025a01fc292852901d203142f2822701e21b3a017c02f05e2017401a80550e5d01760d9852d02590156178823912fe0024220865b088e473c2648185008a07e425994d1260606d41c8931b09461b1c11b402f805e002432c803505e2076400786cf044e3192017c06912fe0024220844f000200d47a382f1025a14bc291823900fe03a41bd80c519d900264bf800100ba00bc00480550d9a003c033852d0a4614bc0e080351e8e0f9c2e18ced01d20312033c03518c9017618780550012061a02ac009005e14a428e8525280a3d1c25980510b5e473c000803500aa0ccc0748239245601fc2bf86c9161a27ac4ad80e5160d01562648877072e03ac0fc941f094602d4007402f805e0154028805d26e60aca02ec035036606dc9898d2c80ab01dc038402fa74e4dcc02084b3005e01743688055061e055c9aa836509b9017690c86950eb101567a386d10d960c3c1f392ed1ef900be0048041006a00bc69640418b623e5c34b86ca805f12cc0048035025a0c3c26f83a118c900261139298800311d40048001005d00de37393d4805f30c4004805108ea0e0c12686550d2a1a5c00783390c79005e01a84b5276d0046308806d15c900267a38475002e308c8e78035010e0024008807b036e06e446588db104601b417a837c802f00745f380510caa11d401a8017010e30c4981802e802f007427f81b70366005c27c84f10caa0afc3b580fd0b0601746968245234500be41188e110be044446d402d867e0afc128401b881e00bc02d803700aa073402a801b01f600b401a81a8805b01544aa80ca8037010420780371efa125c24683a900aa103c20a80ff283e006c02a803d00820db40164055806e103c7be8041092e12341d84041821e2554223810f024207c402080990e02))) (q (q (ReplayFast.packedGroup 6 0xd469e4145806a39c20a1c0351b6d050601a8d5e827f00d47444137806a37a209ac0351d1504ce01a8ccc825f00d46ca412d806a32ca094c0351dc5048e01a8c58823b00d46b7411b806a35a208cc0351ab9045e01a8cfe821300d474340fd806a3ae2071c0351d55030601a8cd2814b00d464f4085806a358a031c0351aad00a601a8cd6802f00d46a24013806a35c2007c1650cf6018c0e48012801b00d4006800f00b608e411f86c10109003e01a800f001a089c02080cb010a3c7c1028f170ba60192007c035001a3194397808f02de0212006c0350052021400793c7001a005411c823f05da4dfc097400f806a00a46468c8f010a098c0bd80f902b61c041d38017011a34942c7800f0bee0bbc9414029814a00a401a8085191e32340bd80f902b61c041d283a1074e023473d8f07008a163c0928eed03463c5c2f59042805300d405285911eae089c0208f9320863c5c0148f1e814b00d405283630182007411f816d278d02960be84bb003a08e411f82211eae4f1c07e80a513b6532409940a5806a038c78d8d45014a255a07ec0351e3604246a240e3806a0b64125401d806a38ac01a801d211d033601a8084803b00d400e801100e204e425d80fb10ee0c5c0ea82d50d4e026c4da40c7806a3c22050c0350245004601a8011008203f494e80fb211d004601a80a100222b9a050c071022a0e840088041003a011406386910141031e01a84bb0d66189c050c3a106d6019408780d300bd004601a908f002201c41d08862802300d47a380710082007409c80c70c4637e422084430022423c022931310ee507c07981d5041203342e180a0819b1a443538176814300d46fc843b074a10fc25d84df1e8e16a43598f9d068e062c18280a10199031e01a80e300e102861bc80210c2e0284502405f870e4a12019c0350559007601a801718ca423c2d680fb253a03f200bc03500be045c80684bb21a2005c00e8035211e031c0198c8d026e26d47ce8495023204ba02fc035022e3a9425d86b3002e131402f908f136a21dc12f94b4822f00d400b869118ca423c353928310ee0972071c3a1211d033e01a8e20819b038c4ba406b806a145200bc01d00d6007400b84cd019901ae01a80cf00d603f4573401d806a01c408b86a7003a005c2d6801f0976423c0638277081e34940b78032822f00d48478035091e00740388017074201141d283a1003e12ec13b8117207a37ec01d8145087e3ec41e3401d806a01c42d680650b5e007c00e908f07420e5c022811b010a323c64680fd02de1f040a0808d28ba0f1c2a08336823700d484780710b5a007c00b84bb053a323c64680fd05b6155c0b440c7806a323a00bd373002e30cc06340fd806a00cc07c908e802f00d400b931502a206a400bc01d002e050c2d480fc822b00d48474113827e2802088c0351e3d0346020806480d70344245806b1651043601a8cec821700d474e40f183fa03ca076c7351f060742075c3b70b11036e1aa908d295d032e01a8f1c8177014492140b1834e021a04ec0350c29026e01a8c8c80bf0004096404f806a3212022c0351e1d00b601a802d00a23d1c0328045009e15f438d4045806a017c016801f046a0afc37a804526721b22016c01f00a23d1c032809b009e00b423a81ab0612026204dc0351e8e014432e857d02363c5a04cc03528a5013e7a380c4807b00d478b4027806a00f4910885d03860da40e590cd03b63c5427685091cbe07c46728099004e48046b44027806a3c0c04c8e97009a009c18e836d006a3a5c0d68f111d721614044809b04623c4c02793210e7a1b643d0810b0bea0974767409b806a3ae40448f110b0a06b40e7873d0e8e1b64109810b04ba1f8a04cc03501f6388a04bc0351c45024e01a86b0810f00d47154071806a3192037c2bf058203ca033c26109f60852030c0350e5d016e01a891480a700d40194013808200d41008feb02ea148c009815f08cd004e1008feb0a4611dc33e86530025011e1c48842805f00bc2cb804714d23302023c1ed028d00e669b809b1d6100de0838186806b058c11c8038805736cc6ca85551b6d000600f801d006a12d40c48fe90a164d8c01580010d6a025c3588693000a023c314832312120d44113810701e6088419c854706860262000c475184600ac7f48001003e068435384b5003a164426282152586003400280930892021a000c02b0312000400f8035099a02c44548599000a24249448e79019900ae9b1802b006a0e8405d86b08057007c266800100563fa49b1810701e6007401a8617006e043402381fd211d011e7f484b508ea00d4262800b008e01c476f8c7d029900de00f8fe926c6041c0d0401f803e4dac01b8111003e002402984b514e649b41f5805b13f227ec4ff83d113ed016e004829a80a7007c976805b006e002401a84cd025200ac08889fd13fe168404e82c7054e0b8c18c403780c201bc029801f25da018401a84c500ce19040968643006e12d434892c3211d019e01a801f00ce12cc26f839925da0b2a033c035003e0474029c01f00c2487c02980cb00cd00de00f92ed00c20074320864309ea00da065c08f042a007c9768053011e025c3208061243e00d427d8711003e4bb490e4053874212cc26f401f80a203ac00f8053031208e4076846d1bf2103c26280cb0d4e0bac2588399084a) (ReplayFast.packedGroup 6 0x2608680d900aa06a402d810d01b201540018009008a0804090803300460442004ce1d0272016c2948201038e006c0d980331f2e3e2c3ad853903f214d4004847704b602b47b6402381b20154041804b004616cc07583b728be1bfc37e86dd0ee21bdc0548021024a044c36d811f0a6e075a08fc1b5025e0d5408f832880f30f3c1fe81dd0161016e0208053006601e4066805b000604340a380b1080e0154112801701ea03640e685550281051e03c805b021a00cc0a381cf02aa068602a80d9044a07320aac033019a041c0d04147806601e402d810d06ae07ac1c080f580aa0364112811a80f3016c0658003040203a411381470bde005c0858111008a01e407a8012828f080407480330702014a021c2010afa0d2420384731f45000e0f8822101d2000c01b81f1006603342919210807f0d5496580ea800707c429481c7000600cc01f81f1008203a4083801f00ca0ff405885510986025a01fd339019900ce0868033007e005a019c04300aa03640198225002500ce019803f00b5045e06e80df022d049e67b8147034900fe0aa8043073600fc019836d00aa092c12180dd2402049a0aac04100a63d1c12e8f7c808701040198065008600fc07f80fb00a6055410a8521072a0fca10ac0cb040a089c12185d904890636113817481cf014c7a380e71ef9010e02180650066032c11f81750baa0efc0bdc10705bd05d60c6821d02f5010e11d859a806708540ba80330086149c19d824f003908560ba8033008601041d285271f2e16c41cc8331067608f411d8214847b091c0ca81c7040208f403242158162166c00a820306b2067a0bac04300820cc4058805507320194037c3e10089002e037800a8067010c02083a5044a0e6419880b10066015412a80648067010c293804106620e64a3b82210476166c019404380820e94293821501623df419e8043073205d411294770442019412a8055047600ce00f8259006509561f0825519ed09662be936300a509560a383e1034905fe11d801e82eb02c4101801d048e0d645e5819f280e00e40a7817f02e908e6084821703dd08d66118052842b0e6402083a301a9051e06e80d9028d0356a5c8052816b03540108a44801702d400541f9896a014a0ecd4bb00a506a62008052834f12ec4614077873601da0d0c2d70259067608d8357039903d607a8086814b02940a081df0231063e0e5812906a6054201ac035026505567b9815482e3103c17b407380e602c20adc341016103c6a5c80b0800f001c07840bf800e02fa087c007021d0176003805c8277001c0c74125800e238a089c00711bd03ce00381a681d3001c07940e5800e068206ac00717f5026e030809b0725033604e83790161032683180b0818b001c3a240bd800e0fea05dc75903820762034c0070225002e034800a8163138405840b58c5a0002058c00716d101fe00381a880af001c5ba4055800e1c0a01acea106ae3a7a017c007016100b60038254803f001c133401181f6021a007c00701c9003600381b3036e0042004c1f90ce6158c19381e0800f00344bf8125000e0024038800f0012001c030808f0059003e004800700e2003c047801f000e468c02a400f8012003a00ac4eb299900260038057001a014400a800900ca08e408a80511e8e2f2c826807f0b2211341138221006a03a429f802f1622031409d8b06802b003400f8007242e00749e380150191015e00680071eae00741d083a7003e460431180b510ee507a01ac3710b6100b60ad80cc801f0184003c00d005a08e401a82bf000e02f400780d5017608542758057038d035629694c2800f001c028800c800f003406a802d047202f429481c7000e00145e58f93006a0afc04384c5033a11d42598f470b06111c0b8858e81ab00b411c823500b500b611c800d01aa1b04016810c81ab0994043800d0472067402080bd061e016c2948259179614fc0e38003000a03543c24265810e00340ce8239098a010400d82650a460d242be853b0a7a071c2398455000609f2132c239001a02f405d8041044e0194130c261019500d600f803484c300f42e9811084bf128c35382d284bb293c46440359cbe0332015c0350055095601a82c480f700d403d4251806a157a03bc03500ed05fe01a817e83f700d40fd424d806a1f8a02ec03500b9092e01a86ee849300d43574159806a0562123c0350bc9091601a8676848700d43044131806a04c2120c03506f908fe01a826a801700d4005423d806a0b22059c035016503a601a80e8846f00d428f41d3806a074a115c03514dd086e01a8606840b00d479f4127806a049a101c0351d7507e601a924683df00d469441eb806a34fa0f3c0351d2d079601a8e9a83c300d435941d5806a3a420e7c0351a75073601a8d64839700d477041c9806a3be20e2c03519c1070e01a8eb4837700d476641b9806a387a0dac0351d2506c601a8f00835b00d435b41ab806a1ad20d2c0351acd068e01a8f04833700d47864195806a33a20c8c0351e25063601a8d42831700d46b64189806a3ba20c2c0351c4d060601a8e9882fb00d473d417b806a39da0bcc0351a4505de01a8e6e82eb00d4683416d806a36ca0b4c035190d059e01a8ca282cb00d46da4163806a313a0b0c03518a1057e01a8c5682bb00d46724151806a3b920a6c03519d5052601a8e94828f)) (q (ReplayFast.packedGroup 6 0xe1c008801f0039004611382250791003e01480b1001e01541f080d0801f010400780270056089c0198011045605640324033879e003c055802b034e00a425d8035075a011c7d6402b804e0f3c00780290162007401581ff006603ec1728029007700d40494033803a02c425d809d085a00d40d6402b803a166c13c80cc804f0f3c00780ab004e0074100935506dd009e25d80258b3206aa007c5af001a010401483cf0976009c193802501f603bc26f805f001d00960138025079e2cec020849d0052003c019870101cd009e0158027093e0094008804100520f3c0cc80350066003a01acf7d0c724332019c01d044e45fa013c02b001a0f3c01984c71b9a030c1c3841500360d74013819880670104014800f004b009494e402b89760782014c029000604040434029808250a40328f47021d009e353809a804b04040014023800604140ff80e8804303ec057401f81d200560ff8002801328440108056800701040328015003e0024001935504c10056001803300124d5400a401f8066000c0049355019a0e84001803300124d5406680ff046208cc11380e903e2076c065807b003e0714060813302ba0c7428981af0b0a022429990d30e7a1d1c3b787a1042617cc1208283029605347a58166803f0024001803326aa03342f4801b0046487c09c802b0922128400f84f50d2a3db48ab8052803f000c004803326aa033407f80e903e2001c013801f0532009200fc033000600249aa80cd01fe03a40f88227007a007c014402b81fe0e7c095401f800600249aa803d0066000c0049355019a03fc07481f10046487c1188131003e0b44034401f8066000c0049355019a03fc00380e903e2009c00f876d1f060dfc09f814f050204ba013c03502a1007e01e801f03760a04012c14f0055008e0018227001200cc9aa80cd01fe03a40f8823300f608c4098800709da14b40e08027005200d40118024806b072c2aa81348053070c2aa81088047022401140258012000c0199355019a03fc07481c1004e14b40f880070e7a0dfc01a81e50162198c6a080c48047032c2c280270e8e1dbc10982d1003e23540dd401f8aaa0cb409f814b03a50026004822d003e002411385e700e21474021401f800600cc0114009803e0884004401f800600cc00f802380ee033200fc03b0012000c0748209003e023c8d180e90412008c0b580be804721dc0478066803f023c8d1826310e2223424a4009800600cc0be8071001206540d1801f004603ec0c240238a36009407481db03ee0e840c0819b009a0d5403e401f806601c400a8002801301c40be80030066007c00a8033038a00c428d816102c60024001802301d2076c10481f7074e00740148133208616344da816704e203b40df4023800603ec096401f82fa00cc00f80cd004600ec074820903ee053c02d402380e200cc00f80cd0012000c011803b007e01241aa80b1074e0352024c1a502ca022c8d1403f80aa03740b4804f02ca468c04683a7003a37da01dc0110005008e0d8816d004603ec0dc40238076015406e92010399007e03883a1000500561d080cc800700cc0868003120200540118017009200fc0bb8119003e012c06682030a3a010c1288355010603641db80eb0dfe1bf438287710dee1e34195832901520f9428b882e809700fc001801f002e0434024811901b2012c02a401f802a005c0868049000600fc08c80d900aa008c02c80650b3a084410f874b0fa608ec03c801e80b3008c2c88017021a0124001803f0232036402a803302ee0054066814520860d540fc81d9016100fe01f8059003d016e09481cb0312040c09a40598476016c01180590b22012400b8015021a000c02a80e901be03641108227024e05040af8123010a062c10781d10a3a410c39e81f9071e1cdc28c811d2836097a02dc0590092005c086803300b6015407481a101b208240f981410aaa046a02dc17f007f01640248017002a043401980031202076c0ef81bd01d2088411380a5036a060404181a9007e052202cc017042e008c001810d00d60b9c02d81ed03d2077c0c180e3047201647d5405b802e043402480030142036402a82170066070c28d890101b6080c025c1071c01012600182250229010e00e8f968047043401980031202032c040802300b60efc1aa8049044a045c02140498196020402580df00921dc43c5835504ae063202dc003021a005c0bd808100aa0364025c2250491010e124804b02f202040658221044e07bc0ba81df0e764c9a011c1cf043a05da00ac00300c200260198008800700cc02d8003001317b42f580cc8007005c019810d0006016c0048023002a0804074804308ee08d2021c04300a5005670e820101d252dc00a8f930c5a08dc07b810700c5008e01980cd004601b407b819c80db01b402a4023804603a40fe80e903b6015404f8097036a05040f381350a1a08cc112822f0f7a060408481d50eda1dd4298858707661f0c109855b05a2198c09f828303c9025e07481db00aa027c04b80f50236054407e8233045e06442c393270e7a1d1c109814f049a029c0a1409780aa027c1bf85550e7a06840e681cb0e8e070c119822f029e068c0e4816d0b0e029c10982d10375008e06b80f7039a046c479814080130434001803301b2015400480cd020e008c09b80d909aa025a011c15500a9) (q (ReplayFast.packedGroup 5 0x7d4103832501a2152c1f081db00160894113814502920694102819b031e00c47cf802103c50076068802b07c200a411380d10016004c0d882050b220072014c0130406090c1d281b08017000c0688013005601bc01580d10026002ca68802d005200ea021c005019d01060098044804b174412940238ba2010a00ec5d1003900862e880248037174401040198ba2006a00bc5d1003100462e880108027008c00b83a10026045200bc0710027088411382250056010400083a10022008401285090066076c00180170222004c0be810b040e028c0598f9e8003010400040438042080a015c0030056021a01fc21b007d00d61f08034807f21c40b980be806b00d4064403b808a00de1f183db01690076293801c801308941198251033e175c101400180ca000404c8008805f00dc067402981a600f2003c6550cfe00ec0034005800a00bc1d08029006600540384005805e001401b802e800b0144259806500de0012007c44308a2003a002c00501e100f61c3815b078d00ee06b8708806f035c03f403581ae0392019c0d701d100be07d80548057040402a4027898a05c2012c001089900860009476803f0004106401d800216c200dc001056500660008bca80230004154400f86ea02c2006c0750161002e1b980b0800f11dc058400587f202c2000c04100020074008800f004605a400180f9001e00140068023018e006c0d98011001602c425d924b000e04ac048808d003201942978f7d006a153419b80b701890046002800100210036002800100224d5400e400b801a002c002800107f201fc0c3400d801e0112005c0050002003c005802103f5002e0028001006d0016002870100050016000800f022a0e840224001801a00140328001018a002c1fc80b10a9a08a2006c00500ca0004062800b001e031c2a680e10161001600f84bb044608940028025005d0006005801f01d200142c882250446088411381b7001a003c0008027081616bc1a8813d275206dc2c885af06a20e6423b8323064e3e94a0d820702ae0baa013c4bb004e009626580bd0172112417d400b8016007e001800f003e0404067401f820a000a002c02b003e00ac1138065047600cc10284bb0a46071c00280248067008c015c0610053023c0b78002804f03cc067400b81d2082c001400180160002008c00f03f6008c040400d898e12ec0068387285200441f583ef004e089c1108223044a0f34222834500520db40cb802b006600eca324033801a16bc19381928057003402e85af064e054c19b4029898e12ec00285991b9a054c0d540278022008c00e4011870e12ec008801d004e08ec2cd8218804f) (ReplayFast.packedGroup 3 0x4c01580d1002a000c0008005019201043e0801c8003004c00080d1005600cc00181ff000e008c2938b3b0406008400a800d040e4f1c04a803f004e00ba003c013002a00ac019800303fe03440058009007a00040088019002e01cc0068207001e067c01c85d704a2007c0128007017604ea007c013002a00ac019800303fe0344005800900020064039800d0446006c293800f063e00d40098015005600cc00181ff01a2002c004801d807a00da00ac02b00660054068802b07c2002c00980c701a200ac1f08013003a010c101401d805600cc009801d23e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30113 : (runProg 6 (evenMask 217) (s30113,get4 s30113 0) p30113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h91 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30113 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1028 88),(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u102 Z2090 102),Z5772,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2946,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4424 u27 27) u91 91),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1341,(R (R Z5254 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u45 Z2307 45),(R Z6570 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3103 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u88 Z396 88),Z4684,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5387,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6901 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3386,(R Z7776 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4846 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1890,(R (R Z5678 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z7183 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R Z4006 u93 93),Z35,Z35⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5145 u78 78) u93 93),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2201,Z5805,Z2201,Z2201⟩,⟨Z2973,(R (R Z7364 u16 16) u30 30),Z2973,Z2973⟩⟩,⟨⟨Z258,(R (R Z4488 u27 27) u91 91),Z258,Z258⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨(R u109 Z2327 109),(R Z6748 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z469,(R Z4752 u78 78),Z469,Z469⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5595 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),Z6936,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4866,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u102 Z1985 102),(R (R Z5701 u27 27) u91 91),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u22 Z2749 22),(R Z7239 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z5164 u78 78),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u107 Z2229 107),Z5856,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2995,(R Z7392 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4506 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1454,Z5342,Z1454,Z1454⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6783,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4775,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u107 Z1815 107),Z5636,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z7005 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩,⟨⟨Z924,Z4901,Z924,Z924⟩,⟨Z2022,(R Z5721 u93 93),Z2022,Z2022⟩,⟨Z2821,(R (R Z7282 u64 64) u128 128),Z2821,Z2821⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4216,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5190 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6236 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3061,(R (R Z7443 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4562,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5361 u27 27) u91 91),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2486 u128 128),(R Z6849 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3327,(R Z7734 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4826 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1862,(R (R (R Z5659 u27 27) u91 91) u93 93),Z1862,Z1862⟩,⟨Z2659,(R Z7098 u30 30),Z2659,Z2659⟩,Z3615⟩,⟨⟨Z993,(R Z5079 u78 78),Z993,Z993⟩,⟨Z2068,(R Z5747 u93 93),Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1033 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨Z2956,(R Z7349 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R u1 Z206 1),Z4456,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1345,(R Z5258 u93 93),Z1345,Z1345⟩,⟨(R u45 Z2311 45),(R Z6582 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3113 45),(R Z7513 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z401,Z4698,Z401,Z401⟩,⟨Z1654,Z5403,Z1654,Z1654⟩,⟨Z2522,Z6915,Z2522,Z2522⟩,⟨Z3393,(R Z7782 u30 30),Z3393,Z3393⟩⟩,⟨⟨Z751,(R Z4850 u93 93),Z751,Z751⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5689 u27 27) u91 91),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2700 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5150 u78 78),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2205,Z5813,Z2205,Z2205⟩,⟨Z2983,(R (R Z7368 u16 16) u30 30),Z2983,Z2983⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4492 u27 27) u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1424,Z5283,Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R Z6764 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3193,(R (R Z7587 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u12 Z475 12),(R Z4758 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1753 u38 38),Z5612,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6950 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R (R Z7836 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4874,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u102 Z1990 102),(R (R Z5705 u27 27) u91 91),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2768 102),(R Z7248 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R Z4174 u78 78),Z88,Z88⟩,⟨(R u88 Z1246 88),(R Z5175 u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2234 107),Z5869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4512 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5348,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,Z7695,Z3252,Z3252⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4782,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1833,Z5642,Z1833,Z1833⟩,⟨Z2628,(R (R Z7030 u64 64) u128 128),Z2628,Z2628⟩,Z3521⟩,⟨⟨Z933,(R (R Z5062 u78 78) u93 93),Z933,Z933⟩,⟨Z2046,(R Z5733 u93 93),Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R (R Z7292 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3818⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4240,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1311,(R (R Z5196 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6278 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3075 u64 64),Z7451,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4576,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1582,(R Z5367 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z6853 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R Z7738 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z633 45),Z4833,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1873,(R (R Z5663 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2668,(R Z7140 u30 30),Z2668,Z2668⟩,Z3619⟩,⟨⟨Z1003,(R Z5084 u78 78),Z1003,Z1003⟩,⟨(R u102 Z2076 102),(R Z5751 u93 93),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u88 Z2876 88),(R (R Z7311 u16 16) u30 30),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,(R Z7354 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4469 u27 27) u91 91) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R Z5264 u93 93),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3137 109),(R Z7531 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1662 88),Z5416,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2527 49),(R Z6921 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z7787 u30 30),Z3432,Z3432⟩⟩,⟨⟨Z773,(R Z4856 u93 93),Z773,Z773⟩,⟨(R u102 Z1973 102),(R (R Z5693 u27 27) u91 91),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4122 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5155 u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2214 43),Z5841,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2987,(R Z7378 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z300,(R (R Z4496 u27 27) u91 91),Z300,Z300⟩,⟨Z1428,Z5300,Z1428,Z1428⟩,⟨(R u109 Z2356 109),(R Z6769 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4764 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u102 Z1768 102),Z5619,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2576 49),(R Z6983 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R (R Z7848 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4887,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1994 102),(R Z5710 u93 93),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R Z2782 u86 86),(R (R Z7256 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4179 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1260,(R Z5180 u78 78),Z1260,Z1260⟩,⟨(R u107 Z2239 107),(R Z5996 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3021 u27 27),Z7406,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z344,(R Z4534 u93 93),Z344,Z344⟩,⟨Z1477,(R (R (R Z5352 u27 27) u91 91) u93 93),Z1477,Z1477⟩,⟨(R Z2457 u16 16),(R (R Z6805 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3262 u128 128),(R Z7701 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4788 u93 93),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1847,Z5649,Z1847,Z1847⟩,⟨Z2647,(R (R Z7052 u64 64) u128 128),Z2647,Z2647⟩,Z3561⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5067 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2054,(R Z5737 u93 93),Z2054,Z2054⟩,⟨Z2840,(R Z7297 u16 16),Z2840,Z2840⟩,Z3826⟩⟩,⟨⟨⟨Z164,Z4246,Z164,Z164⟩,⟨Z1321,(R (R Z5235 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u107 Z2271 107),(R Z6314 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3087,(R Z7455 u30 30),Z3087,Z3087⟩⟩,⟨⟨Z384,Z4604,Z384,Z384⟩,⟨(R u87 Z1607 87),Z5375,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R (R Z7762 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4837,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1882,(R (R Z5668 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2673,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2673,Z2673⟩,Z3635⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨(R Z2887 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1102 22),(R (R Z5141 u78 78) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2175,Z5799,Z2175,Z2175⟩,⟨Z2965,(R Z7360 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z4474 u27 27) u91 91),Z244,Z244⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z6722 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3153 u93 93),(R Z7536 u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u65 Z449 65),Z4720,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1674 u128 128),(R (R Z5591 u27 27) u91 91),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2531 49),(R Z6927 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z7791 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z811,Z4861,Z811,Z811⟩,⟨(R u102 Z1981 102),(R (R Z5697 u27 27) u91 91),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2725 113),Z7217,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4146 u78 78) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5160 u78 78),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u43 Z2225 43),Z5848,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4500 u27 27) u91 91),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u12 Z1432 12),Z5310,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2361 109),(R Z6775 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3210 u128 128),(R Z7600 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4771,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u102 Z1774 102),Z5623,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2602 113),(R Z7001 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4896,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,(R Z5716 u93 93),Z2017,Z2017⟩,⟨Z2804,(R Z7263 u30 30),Z2804,Z2804⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4188 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5186 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),(R Z6136 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R (R Z7422 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z354,(R Z4549 u93 93),Z354,Z354⟩,⟨Z1558,(R (R Z5357 u27 27) u91 91),Z1558,Z1558⟩,⟨(R Z2482 u128 128),Z6842,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,Z7728,Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4795,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1856,(R (R (R Z5654 u27 27) u91 91) u93 93),Z1856,Z1856⟩,⟨Z2651,(R Z7064 u16 16),Z2651,Z2651⟩,Z3606⟩,⟨⟨(R Z986 u91 91),(R Z5075 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2058,(R Z5741 u93 93),Z2058,Z2058⟩,⟨Z2852,(R Z7302 u16 16),Z2852,Z2852⟩,Z3830⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4268 u27 27) u91 91),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1334,(R (R (R Z5247 u27 27) u91 91) u93 93),Z1334,Z1334⟩,⟨(R u45 Z2299 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u128 128),(R Z7459 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u88 Z391 88),Z4620,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1625,Z5379,Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z7769 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4842 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1886,(R (R Z5674 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2677,(R Z7177 u16 16),Z2677,Z2677⟩,Z3653⟩,⟨⟨Z1024,(R Z5120 u78 78),Z1024,Z1024⟩,⟨(R u102 Z2086 102),Z5760,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2928 113),(R Z7325 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1029,Z1029⟩,⟨(R u102 Z2091 102),Z5773,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2947,(R Z7343 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u1 Z195 1),Z4436,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R (R Z5255 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u45 Z2308 45),(R Z6574 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3104 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z397,Z4688,Z397,Z397⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5388,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z6906,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,(R Z7777 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4847 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1904 45),(R (R Z5679 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2687 49),(R Z7184 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5146 u78 78) u93 93),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2202,Z5806,Z2202,Z2202⟩,⟨Z2975,(R (R Z7365 u16 16) u30 30),Z2975,Z2975⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z4489 u27 27) u91 91),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1358,Z5276,Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R Z6755 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7578,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4755 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5596 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6937 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7797,Z3455,Z3455⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4867,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u102 Z1986 102),(R (R Z5702 u27 27) u91 91),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2755 u38 38),Z7244,(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z5172 u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u107 Z2230 107),Z5859,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2996,(R Z7393 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z333,(R (R Z4508 u27 27) u91 91),Z333,Z333⟩,⟨Z1457,Z5343,Z1457,Z1457⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6784 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4777,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u107 Z1818 107),Z5638,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7006 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩,⟨⟨(R Z930 u86 86),Z4902,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z2032,(R Z5722 u93 93),Z2032,Z2032⟩,⟨(R u87 Z2822 87),(R (R Z7286 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3799⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4220,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1307,(R Z5191 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2248 43),(R Z6250 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,(R Z7444 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R Z375 u16 16),Z4563,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1572,(R (R Z5362 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6850 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z7735 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u45 Z627 45),Z4828,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1863,(R (R (R Z5660 u27 27) u91 91) u93 93),Z1863,Z1863⟩,⟨Z2662,(R Z7128 u30 30),Z2662,Z2662⟩,Z3616⟩,⟨⟨Z997,(R Z5081 u78 78),Z997,Z997⟩,⟨Z2069,(R Z5748 u93 93),Z2069,Z2069⟩,⟨Z2867,(R Z7307 u16 16),Z2867,Z2867⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2100,Z5779,Z2100,Z2100⟩,⟨Z2957,(R Z7351 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z221 65),Z4460,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1346,(R Z5259 u93 93),Z1346,Z1346⟩,⟨(R u45 Z2312 45),(R Z6594 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3115 45),(R Z7522 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z406,Z4700,Z406,Z406⟩,⟨(R u88 Z1656 88),Z5408,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2523 49),(R Z6917 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3394,(R Z7783 u30 30),Z3394,Z3394⟩⟩,⟨⟨Z753,(R Z4852 u93 93),Z753,Z753⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z5690 u27 27) u91 91),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2708 113),Z7191,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5151 u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2206,Z5814,Z2206,Z2206⟩,⟨Z2984,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4493 u27 27) u91 91),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u12 Z1425 12),Z5284,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),(R Z6765 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,(R Z7588 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z478,(R Z4759 u78 78),Z478,Z478⟩,⟨(R Z1754 u38 38),Z5614,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2556 113),Z6961,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,(R (R Z7839 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4875,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1991 102),(R (R Z5706 u27 27) u91 91),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2772 102),Z7251,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4176 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1247 88),(R Z5176 u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u107 Z2235 107),Z5872,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4514 u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5349,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6796,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3258 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4783,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨Z2640,(R (R Z7033 u64 64) u128 128),Z2640,Z2640⟩,Z3528⟩,⟨⟨(R Z934 u86 86),(R Z5063 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2047,(R Z5734 u93 93),Z2047,Z2047⟩,⟨(R u87 Z2832 87),(R Z7293 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3821⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4241,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1315,Z5199,Z1315,Z1315⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6280 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3076,(R (R Z7452 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z380,Z4582,Z380,Z380⟩,⟨Z1588,(R Z5369 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z6854 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z7739 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z634 45),Z4834,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1875,(R (R Z5665 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2669,(R Z7141 u30 30),Z2669,Z2669⟩,Z3620⟩,⟨⟨Z1004,(R Z5085 u78 78),Z1004,Z1004⟩,⟨(R u102 Z2077 102),(R Z5752 u93 93),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u88 Z2879 88),(R Z7315 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5787,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2962,(R Z7356 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4470 u27 27) u91 91) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z5265 u93 93),Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3139 109),(R Z7532 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4712,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1663,(R (R (R Z5587 u27 27) u91 91) u93 93),Z1663,Z1663⟩,⟨(R u49 Z2528 49),(R Z6922 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z7788 u30 30),Z3433,Z3433⟩⟩,⟨⟨Z774,(R Z4857 u93 93),Z774,Z774⟩,⟨(R u102 Z1975 102),(R (R Z5694 u27 27) u91 91),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2718 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5156 u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2222 43),Z5842,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2988,(R Z7379 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z309,(R (R Z4497 u27 27) u91 91),Z309,Z309⟩,⟨(R u12 Z1429 12),Z5301,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3207 u128 128),(R Z7597 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4765 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u102 Z1769 102),Z5620,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2579 49),(R Z6992 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R (R Z7851 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4888,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1995 102),(R Z5713 u93 93),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2787,(R Z7258 u30 30),Z2787,Z2787⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4180 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1275 u27 27),(R Z5182 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2240 107),(R Z6066 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4538 u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1489 u30 30),(R (R Z5353 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6809 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R Z7703 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4789,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1849,Z5650,Z1849,Z1849⟩,⟨Z2648,(R Z7053 u16 16),Z2648,Z2648⟩,Z3589⟩,⟨⟨(R Z959 u23 23),(R Z5069 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2055,(R Z5738 u93 93),Z2055,Z2055⟩,⟨Z2841,(R (R Z7298 u16 16) u30 30),Z2841,Z2841⟩,Z3827⟩⟩,⟨⟨⟨Z177,Z4248,Z177,Z177⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R u107 Z2273 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,(R Z7456 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z385 88),Z4608,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1608,Z5376,Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4838 u27 27) u91 91) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1883,(R (R Z5669 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2674,(R Z7173 u16 16),Z2674,Z2674⟩,Z3637⟩,⟨⟨(R u88 Z1020 88),(R (R Z5116 u78 78) u93 93),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2082,Z5757,Z2082,Z2082⟩,⟨Z2893,(R Z7321 u16 16),Z2893,Z2893⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1105 22),(R (R Z5142 u78 78) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2176,Z5800,Z2176,Z2176⟩,⟨Z2968,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z247,(R (R Z4476 u27 27) u91 91),Z247,Z247⟩,⟨Z1354,Z5270,Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z6724,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7537 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z459,Z4724,Z459,Z459⟩,⟨Z1678,(R (R Z5592 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z6928 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R Z7792 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z812,Z4863,Z812,Z812⟩,⟨(R u102 Z1982 102),(R (R Z5698 u27 27) u91 91),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2726 113),(R Z7218 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4150 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5161 u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u107 Z2226 107),Z5850,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2992,(R Z7388 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z328,(R (R Z4502 u27 27) u91 91),Z328,Z328⟩,⟨(R u12 Z1433 12),Z5311,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6777 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3211,(R Z7601 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4772 u27 27) u91 91),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u102 Z1775 102),Z5632,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2603 113),(R Z7002 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨(R u22 Z894 22),Z4897,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z2018,(R Z5718 u93 93),Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4208 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5187 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2244 43),(R Z6198 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z7434,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z357,Z4554,Z357,Z357⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5358 u27 27) u91 91),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨Z2483,Z6843,Z2483,Z2483⟩,⟨Z3321,(R (R Z7729 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4796,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1858,(R (R (R Z5656 u27 27) u91 91) u93 93),Z1858,Z1858⟩,⟨Z2652,(R Z7066 u16 16),Z2652,Z2652⟩,Z3610⟩,⟨⟨Z989,(R (R (R Z5076 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z2059,(R Z5743 u93 93),Z2059,Z2059⟩,⟨(R Z2861 u64 64),(R Z7303 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3831⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4421 u27 27) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1335,(R (R Z5248 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u45 Z2300 45),(R Z6498 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u88 Z393 88),Z4666,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5380,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R Z7771 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4843 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1887,(R (R Z5675 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2678,(R Z7178 u16 16),Z2678,Z2678⟩,Z3654⟩,⟨⟨Z1025,(R Z5124 u78 78),Z1025,Z1025⟩,⟨(R u102 Z2087 102),Z5769,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1031,Z1031⟩,⟨Z2092,Z5776,Z2092,Z2092⟩,⟨Z2952,(R (R Z7344 u16 16) u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z200 1),Z4448,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R (R Z5256 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u45 Z2309 45),(R Z6578 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R Z7488 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z398 88),Z4692,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1652,Z5389,Z1652,Z1652⟩,⟨(R u113 Z2520 113),Z6907,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3390,(R Z7779 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4848 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1905 45),(R (R Z5687 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R Z7185 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5147 u78 78) u93 93),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2203,Z5811,Z2203,Z2203⟩,⟨Z2976,(R (R Z7366 u16 16) u30 30),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4490 u27 27) u91 91),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1359,Z5281,Z1359,Z1359⟩,⟨(R u45 Z2330 45),Z6761,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7579 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1731,(R (R Z5597 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z6939,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7798,Z3456,Z3456⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4870,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u102 Z1988 102),(R (R Z5703 u27 27) u91 91),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2762,Z7246,Z2762,Z2762⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1244 88),(R Z5173 u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u107 Z2232 107),Z5860,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2997,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4509 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5345,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6786,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3237,(R Z7688 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z551 107),Z4780,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z5639,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩,⟨⟨(R Z931 u86 86),Z4903,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2043,(R Z5723 u93 93),Z2043,Z2043⟩,⟨(R u87 Z2823 87),Z7288,(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3800⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4232,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1309,(R Z5192 u78 78),Z1309,Z1309⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6252 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3073 u64 64),Z7448,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4568,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1575,(R Z5364 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2496 49),(R Z6851 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R Z7736 u30 30),Z3335,Z3335⟩⟩,⟨⟨(R u45 Z628 45),Z4829,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1866,(R (R (R Z5661 u27 27) u91 91) u93 93),Z1866,Z1866⟩,⟨Z2663,(R Z7138 u30 30),Z2663,Z2663⟩,Z3617⟩,⟨⟨Z998,(R Z5082 u78 78),Z998,Z998⟩,⟨(R Z2071 u38 38),(R Z5749 u93 93),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R u88 Z2870 88),(R Z7309 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1035,Z1035⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5783,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2958,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z225 65),Z4464,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1347,(R Z5262 u93 93),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),Z7526,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4702,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1657,Z5412,Z1657,Z1657⟩,⟨(R u49 Z2525 49),(R Z6918 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7784 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z756,(R Z4854 u93 93),Z756,Z756⟩,⟨(R u109 Z1931 109),(R (R Z5691 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z7192,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5153 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2212 43),Z5816,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2985,(R Z7373 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4494 u27 27) u91 91),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1426,Z5295,Z1426,Z1426⟩,⟨(R u45 Z2336 45),(R Z6766 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3204,Z7593,Z3204,Z3204⟩⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨Z1755,Z5615,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6962 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z7842 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1992 102),(R (R Z5707 u27 27) u91 91),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2774 102),Z7253,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4177 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1253 u86 86) 88),(R Z5177 u78 78),(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,⟨(R u107 Z2236 107),Z5990,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3011 43),Z7401,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z341,(R Z4526 u93 93),Z341,Z341⟩,⟨(R (R Z1464 u76 76) u91 91),Z5350,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨Z2435,(R Z6797 u30 30),Z2435,Z2435⟩,⟨(R Z3260 u128 128),(R Z7698 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4786,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1840,Z5644,Z1840,Z1840⟩,⟨Z2645,(R Z7037 u16 16),Z2645,Z2645⟩,Z3553⟩,⟨⟨Z936,(R Z5064 u78 78),Z936,Z936⟩,⟨Z2048,(R Z5735 u93 93),Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R Z7294 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3823⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4243,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1316,Z5204,Z1316,Z1316⟩,⟨(R u107 Z2269 107),(R Z6288 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3077 u64 64),(R Z7453 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z381,Z4584,Z381,Z381⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5371 u93 93),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2508 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z657 109),Z4835,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1877,(R (R Z5666 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2671,(R Z7142 u30 30),Z2671,Z2671⟩,Z3632⟩,⟨⟨Z1005,(R Z5086 u78 78),Z1005,Z1005⟩,⟨(R u102 Z2078 102),Z5754,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u88 Z2882 88),(R Z7316 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3978 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5138 u78 78) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5788,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,(R Z7357 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4471 u27 27) u91 91) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1351,(R Z5266 u93 93),Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z7533 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1665 88),(R (R Z5588 u27 27) u91 91),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2529 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R Z7789 u30 30),Z3434,Z3434⟩⟩,⟨⟨Z775,(R Z4858 u93 93),Z775,Z775⟩,⟨(R u102 Z1976 102),(R (R Z5695 u27 27) u91 91),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2719 113),(R Z7206 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1190 87),(R Z5158 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2223 43),Z5845,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2989,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4498 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u12 Z1430 12),Z5307,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2358 109),(R Z6773 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),(R Z7598 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4766 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u102 Z1770 102),Z5621,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2586 49),Z6997,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3488,(R (R Z7852 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4891,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R Z5714 u93 93),Z1996,Z1996⟩,⟨Z2795,(R Z7259 u30 30),Z2795,Z2795⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1278 u27 27),(R Z5183 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2241 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),Z7413,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z348,(R Z4546 u93 93),Z348,Z348⟩,⟨(R Z1490 u30 30),(R (R Z5354 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6830 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4793,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1850,Z5652,Z1850,Z1850⟩,⟨Z2649,(R Z7058 u16 16),Z2649,Z2649⟩,Z3591⟩,⟨⟨(R Z960 u27 27),(R Z5070 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2056,(R Z5739 u93 93),Z2056,Z2056⟩,⟨Z2843,(R Z7300 u16 16),Z2843,Z2843⟩,Z3828⟩⟩,⟨⟨⟨Z183,Z4252,Z183,Z183⟩,⟨Z1323,Z5244,Z1323,Z1323⟩,⟨(R u107 Z2274 107),(R Z6366 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3094,(R Z7457 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z387 88),Z4612,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u87 Z1618 87),Z5377,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R (R Z7765 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4839 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1884,(R (R Z5670 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2675,(R Z7174 u16 16),Z2675,Z2675⟩,Z3639⟩,⟨⟨(R u88 Z1021 88),(R Z5117 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R Z7322 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4002 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1114 22),(R (R Z5143 u78 78) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨Z2970,(R (R Z7362 u16 16) u30 30),Z2970,Z2970⟩⟩,⟨⟨Z249,(R (R Z4478 u27 27) u91 91),Z249,Z249⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R Z6732 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4732,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5593 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6930 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z813,Z4864,Z813,Z813⟩,⟨(R u102 Z1983 102),(R (R Z5699 u27 27) u91 91),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2734,Z7225,Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4154 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5162 u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u107 Z2227 107),Z5851,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2993,(R Z7390 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4504 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1450,Z5312,Z1450,Z1450⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7602 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z512,(R Z4773 u93 93),Z512,Z512⟩,⟨Z1781,Z5633,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7003 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩,⟨⟨(R u22 Z896 22),Z4898,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z2020,(R Z5719 u93 93),Z2020,Z2020⟩,⟨Z2815,Z7270,Z2815,Z2815⟩,Z3773⟩⟩,⟨⟨⟨Z139,(R Z4210 u93 93),Z139,Z139⟩,⟨(R Z1304 u91 91),(R Z5188 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2245 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,(R Z7435 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z360,Z4556,Z360,Z360⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5359 u27 27) u91 91),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3322,(R (R Z7732 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z618,Z4797,Z618,Z618⟩,⟨Z1859,(R (R (R Z5657 u27 27) u91 91) u93 93),Z1859,Z1859⟩,⟨Z2653,(R Z7073 u30 30),Z2653,Z2653⟩,Z3613⟩,⟨⟨Z991,(R (R Z5077 u78 78) u93 93),Z991,Z991⟩,⟨Z2066,(R Z5744 u93 93),Z2066,Z2066⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7304 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3842⟩⟩,⟨⟨⟨Z190,(R (R Z4422 u27 27) u91 91),Z190,Z190⟩,⟨Z1337,(R (R Z5252 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u45 Z2301 45),(R Z6534 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3101 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z394,Z4676,Z394,Z394⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5381,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R Z7772 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4844 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1888,(R (R Z5676 u27 27) u91 91),Z1888,Z1888⟩,⟨Z2679,(R (R Z7179 u16 16) u30 30),Z2679,Z2679⟩,Z3656⟩,⟨⟨(R u88 Z1026 88),(R Z5125 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u102 Z2088 102),Z5770,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u113 Z2937 113),(R Z7328 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1032 88),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2093,Z5777,Z2093,Z2093⟩,⟨Z2953,(R Z7348 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z201 1),Z4452,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1344,(R (R Z5257 u27 27) u91 91),Z1344,Z1344⟩,⟨(R u45 Z2310 45),(R Z6580 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R Z7492 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u88 Z399 88),Z4696,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u88 Z1653 88),Z5400,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2521 113),(R Z6908 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R Z749 u16 16),(R Z4849 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5688 u27 27) u91 91),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2694 49),(R Z7186 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5148 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2204,Z5812,Z2204,Z2204⟩,⟨Z2979,(R (R Z7367 u16 16) u30 30),Z2979,Z2979⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z4491 u27 27) u91 91),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1413,Z5282,Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3189,Z7586,Z3189,Z3189⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4757 u78 78) u93 93),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1752 u38 38),Z5611,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u113 Z2554 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z7803,Z3458,Z3458⟩⟩,⟨⟨(R Z827 u78 78),Z4873,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u102 Z1989 102),(R (R Z5704 u27 27) u91 91),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u102 Z2763 102),(R (R Z7247 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3756⟩⟩,⟨⟨⟨Z87,(R Z4172 u78 78),Z87,Z87⟩,⟨(R u88 Z1245 88),(R Z5174 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2233 107),Z5862,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2998,(R Z7395 u16 16),Z2998,Z2998⟩⟩,⟨⟨Z335,(R (R Z4511 u27 27) u91 91),Z335,Z335⟩,⟨(R Z1461 u91 91),Z5346,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3248,Z7693,Z3248,Z3248⟩⟩,⟨⟨(R u107 Z556 107),Z4781,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1828 107),Z5640,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R (R Z7026 u64 64) u128 128),Z2626,Z2626⟩,Z3519⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2044,(R Z5724 u93 93),Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R (R Z7291 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3811⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4236,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1310,Z5195,Z1310,Z1310⟩,⟨(R u43 Z2250 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),Z7449,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4572,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1576,(R Z5366 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2505 49),(R Z6852 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z7737 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z631 45),Z4831,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1869,(R (R (R Z5662 u27 27) u91 91) u93 93),Z1869,Z1869⟩,⟨Z2665,(R Z7139 u30 30),Z2665,Z2665⟩,Z3618⟩,⟨⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨(R Z2072 u38 38),(R Z5750 u93 93),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u88 Z2873 88),(R Z7310 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1039,Z1039⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5784,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2959,(R (R Z7353 u16 16) u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z226 65),Z4468,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R Z5263 u93 93),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3134 109),(R (R Z7530 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1659 88),Z5415,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2526 49),(R Z6919 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3399,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z772,(R Z4855 u93 93),Z772,Z772⟩,⟨(R u102 Z1972 102),(R (R Z5692 u27 27) u91 91),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2713 113),(R Z7193 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5154 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2213 43),Z5839,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4495 u27 27) u91 91),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u12 Z1427 12),Z5296,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2339 45),(R Z6768 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3205 u128 128),Z7595,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z505,(R Z4763 u78 78),Z505,Z505⟩,⟨(R Z1756 u38 38),Z5618,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2558 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,(R (R Z7847 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4886,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1993 102),(R Z5708 u93 93),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2777 102),Z7255,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4178 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R Z5179 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R Z5994 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3016 43),(R Z7402 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4530 u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1465 u76 76),Z5351,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2456 u64 64),Z6801,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3261 u128 128),(R Z7700 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4787 u27 27) u91 91),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1841,Z5647,Z1841,Z1841⟩,⟨Z2646,(R Z7044 u30 30),Z2646,Z2646⟩,Z3557⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5066 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2049,(R Z5736 u93 93),Z2049,Z2049⟩,⟨Z2834,(R Z7296 u16 16),Z2834,Z2834⟩,Z3825⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4244,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1317,Z5205,Z1317,Z1317⟩,⟨(R u107 Z2270 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3078 u64 64),(R Z7454 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4600,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u87 Z1606 87),Z5373,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2509 113),Z6856,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,(R (R Z7747 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z659 109),Z4836,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1880,(R (R Z5667 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2672,(R Z7143 u30 30),Z2672,Z2672⟩,Z3633⟩,⟨⟨Z1009,(R Z5087 u78 78),Z1009,Z1009⟩,⟨(R u102 Z2079 102),Z5755,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u88 Z2885 88),(R Z7318 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3980 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1101 22),(R (R Z5139 u78 78) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2155,Z5796,Z2155,Z2155⟩,⟨Z2964,(R Z7358 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4472 u27 27) u91 91) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1352,(R Z5267 u93 93),Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R Z6715 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z7534 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1668 88),(R (R Z5589 u27 27) u91 91),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2530 49),(R Z6925 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z776,Z4859,Z776,Z776⟩,⟨(R u102 Z1979 102),(R (R Z5696 u27 27) u91 91),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2720 113),Z7216,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1200 87),(R Z5159 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2224 43),Z5847,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2990,(R Z7384 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4499 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1431,Z5308,Z1431,Z1431⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6774 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3209,(R Z7599 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R Z509 u76 76),(R Z4767 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1771,Z5622,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4895,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2006,(R Z5715 u93 93),Z2006,Z2006⟩,⟨Z2801,(R Z7260 u30 30),Z2801,Z2801⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4184 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1279,(R Z5184 u78 78),Z1279,Z1279⟩,⟨Z2242,(R Z6134 u30 30),Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R Z7414 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z353,(R Z4548 u93 93),Z353,Z353⟩,⟨Z1492,(R (R Z5356 u27 27) u91 91),Z1492,Z1492⟩,⟨Z2479,(R Z6839 u30 30),Z2479,Z2479⟩,⟨Z3318,(R (R Z7711 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z589 12),Z4794,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1853,(R (R (R Z5653 u27 27) u91 91) u93 93),Z1853,Z1853⟩,⟨Z2650,(R (R Z7059 u16 16) u30 30),Z2650,Z2650⟩,Z3595⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5072 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2057,(R Z5740 u93 93),Z2057,Z2057⟩,⟨Z2846,(R Z7301 u16 16),Z2846,Z2846⟩,Z3829⟩⟩,⟨⟨⟨Z186,(R (R Z4266 u27 27) u91 91),Z186,Z186⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨(R u107 Z2276 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3098,(R Z7458 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u88 Z389 88),Z4616,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5378,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2513 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R (R Z7768 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4840 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1885,(R (R Z5671 u27 27) u91 91),Z1885,Z1885⟩,⟨Z2676,(R Z7175 u16 16),Z2676,Z2676⟩,Z3641⟩,⟨⟨(R u88 Z1022 88),(R Z5118 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2084,Z5759,Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R Z5144 u78 78) u93 93),(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,⟨Z2178,Z5803,Z2178,Z2178⟩,⟨Z2972,(R (R Z7363 u16 16) u30 30),Z2972,Z2972⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4480 u27 27) u91 91),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1356,Z5274,Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R Z6739 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7551 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z466,(R Z4751 u78 78),Z466,Z466⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5594 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z823,Z4865,Z823,Z823⟩,⟨(R u102 Z1984 102),(R (R Z5700 u27 27) u91 91),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u22 Z2743 22),Z7238,(R u22 Z2743 22),(R u22 Z2743 22)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z5163 u78 78),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u107 Z2228 107),Z5853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2994,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z331,(R (R Z4505 u27 27) u91 91),Z331,Z331⟩,⟨Z1452,(R (R Z5340 u27 27) u91 91),Z1452,Z1452⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6779,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4774,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u43 Z1789 43),Z5635,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z7004 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩,⟨⟨Z907,Z4899,Z907,Z907⟩,⟨Z2021,(R Z5720 u93 93),Z2021,Z2021⟩,⟨Z2818,Z7278,Z2818,Z2818⟩,Z3793⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨(R Z1305 u93 93),(R Z5189 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6234 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3056,Z7442,Z3056,Z3056⟩⟩,⟨⟨Z366,Z4561,Z366,Z366⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5360 u27 27) u91 91),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R Z2485 u128 128),(R Z6848 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3325,(R Z7733 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u45 Z622 45),Z4798,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1861,(R (R (R Z5658 u27 27) u91 91) u93 93),Z1861,Z1861⟩,⟨Z2654,(R Z7086 u30 30),Z2654,Z2654⟩,Z3614⟩,⟨⟨Z992,(R Z5078 u78 78),Z992,Z992⟩,⟨Z2067,(R Z5745 u93 93),Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7305 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3847⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4423 u27 27) u91 91),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1338,(R (R Z5253 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u45 Z2306 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3102,(R (R Z7478 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u88 Z395 88),Z4680,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5384,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6892 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z724,(R (R Z4845 u27 27) u91 91),Z724,Z724⟩,⟨Z1889,(R (R Z5677 u27 27) u91 91),Z1889,Z1889⟩,⟨Z2680,(R Z7182 u16 16),Z2680,Z2680⟩,Z3660⟩,⟨⟨(R u88 Z1027 88),(R Z5126 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u102 Z2089 102),Z5771,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2942,(R Z7330 u16 16),Z2942,Z2942⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30113 ok30113)
