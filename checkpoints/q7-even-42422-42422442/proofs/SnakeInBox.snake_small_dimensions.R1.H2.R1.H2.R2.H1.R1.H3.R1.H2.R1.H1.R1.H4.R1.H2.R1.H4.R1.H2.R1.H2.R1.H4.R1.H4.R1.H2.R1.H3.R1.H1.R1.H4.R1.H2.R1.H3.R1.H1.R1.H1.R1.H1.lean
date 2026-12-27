import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 130852622024764) (lf 57349)) (node (lf 123705863954577) (lf 5829855753602429288464) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503777927) (lf 100067101294636) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209028) (lf 3408201) (lf 1153051257985663012) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 9371810759746200797200) (lf 128105521160329) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 9371873831031705026614) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1049465172316979368) (lf 7674728314962298044424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892706439) (lf 3187075) (lf 140750642249776) (lf 13892706439)) (node (lf 62126769446929) (lf 112160387203096) (lf 62126769446929) (lf 62126769446929)) (node (lf 679955) (lf 1080969471739166784) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 17180262412) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 1008900885470511148) (lf 1071986461069115452) (lf 10330573011789929414664)) (node (lf 1564735) (lf 10604183582) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 122606552743972) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 855765297221992468) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1071984265401319528) (lf 1597579)) (node (lf 417827) (lf 8264852992934283558928) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 139649520484396) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 738665108900970504) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 801734195516145706) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 9371873810140984098832) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523156041) (lf 112163608428616) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 140747017928716) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 1080971122617221136) (lf 1071957878330212402) (lf 88520417992841)) (node (lf 7852236851) (lf 8265042148516679974936) (lf 7852236851) (lf 7852236851)) (node (lf 9002984002601856041108) (lf 8855365009061525962828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 134148203708428) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428072601) (lf 1008906383028650038) (lf 1153051262549065832) (lf 119309428072601)) (node (lf 35738356260913) (lf 954849990474891294) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 116010826154026) (lf 1663131) (lf 1663131)) (node (lf 16779215084) (lf 1044916484390223892) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 855774093315014692) (lf 11074183301)) (node (lf 10846928731713944436742) (lf 7379472327789397770256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262142083443769480) (lf 8265096202707324796972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 1153014972222357512) (lf 15638257863) (lf 15638257863))) (node (node (lf 42332338626571) (lf 3162467) (lf 1098971775351881770) (lf 42332338626571)) (node (lf 59927477723173) (lf 7822131139562495524888) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 13825409102) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 17181179916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 1144003925751349272) (lf 130854232637500) (lf 12013756563)) (node (lf 105015777091763) (lf 1080947481506611224) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777815) (lf 9372026976508780085344) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 87970460172302) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 16107044899) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 113260972589096) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 17181597744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 140748629737510) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 1071957877390688292) (lf 11208351879)) (node (lf 26940786663433) (lf 105562780467216) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 1044936277747367944) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593089371192508422) (lf 3211631) (lf 17181376560) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 7527046284777389129752) (lf 16040386703) (lf 16040386703)) (node (lf 114912724066449) (lf 8855337980866691924032) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735787) (lf 93462515236876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 11274838056) (lf 140753327554668) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 774706005379743774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 116012436029452) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 855771900063236116) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282395) (lf 954868685058244672) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377182341) (lf 8855337967672552390696) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 1062965524495695952) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 936846589766008882) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 936853186835775550) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 8855121781696298680336) (lf 15100813465) (lf 15100813465)) (node (lf 40136939708425) (lf 7822239236948668891180) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 7010429355525432049672) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 3375437) (lf 936839987327270950) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 8855337954478412857360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 8855446061760190873654) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742763) (lf 8781587002582412951560) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3359103) (lf 140751447654448) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 131951596797976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 8855355999663247949896) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 12348522508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853246472) (lf 107213927415852) (lf 140753863868476) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 8265042151815214858270) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 122606552842276) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 828760197903564820) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3178789) (lf 140753461575790) (lf 1089541)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 119311039013061) (lf 8265042159511796252716) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399556) (lf 3490135) (lf 936842186350526506) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 1008885489422041104) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 131954818023496) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 101165002031116) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87970662170760) (lf 774708756306296856) (lf 1062947375842558002) (lf 87970662170760)) (node (lf 4093943829) (lf 7600977376260437671960) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 9372026965513663807564) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 936856480001851404) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7969822190145161576596) (lf 13087801408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223011888) (lf 9371954882630858309662) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510321741) (lf 1044951123436044330) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 1153025968144105492) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1062939679261065252) (lf 1105927)) (node (lf 12282306727) (lf 8264916043329066860560) (lf 12282306727) (lf 12282306727)) (node (lf 7181279307) (lf 1008900882584829996) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 882780298319101960) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 97860561813552) (lf 81000834017446539126980612)) (node (lf 11611226276) (lf 9371657641756916432920) (lf 11611226276) (lf 11611226276)) (node (lf 114912858317001) (lf 14228062292) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 90163980304396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677893637) (lf 878301993499017246) (lf 936853188446388286) (lf 1677893637)) (node (lf 105015777091751) (lf 7379454321087469649950) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 950352988990685192) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 78069352497166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1310874) (lf 1335416) (lf 1310874) (lf 1310874)) (node (lf 1613893) (lf 11275272232) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 122609506648144) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067233) (lf 140748898172970) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 882795691481989156) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 8855301946572114755638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487591464) (lf 855758700152324104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113809185431691) (lf 3441009) (lf 127550328635440) (lf 113809185431691)) (node (lf 130853293572238) (lf 8855211858086892765208) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353737) (lf 8265060184905422045248) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1098971775351734284) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893331) (lf 1144006675268616232) (lf 140750239547452) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 116011228725310) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 828752501322055700) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191075032088930599054) (lf 1080969474624847936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 8265060171711282511912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 87970057125896) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 104465953980478) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1098982773421408318) (lf 1335429)) (node (lf 106113677861009) (lf 6346391609265000529936) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 105564659515436) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 87970057420808) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3408207) (lf 1044936279760633894) (lf 92918464454789)) (node (lf 10994736873683535806474) (lf 8265060158517142978576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532717199) (lf 109964048269376) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 1153051256106614792) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898505) (lf 3506559) (lf 140753058463792) (lf 44531361898505)) (node (lf 11289920813158002606098) (lf 7527136356769936703512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762089264516544363790356) (lf 8855365006862502707272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 129754720993292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 12215148598) (lf 9003074061943710777406) (lf 101715094462601)) (node (lf 17114341567) (lf 7600977379558972555294) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 950352991003951142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 1153019371074240532) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 1153012775078117412) (lf 4630585349)) (node (lf 95119098552453) (lf 7600815242275805528080) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502109321) (lf 7600977387255553949740) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3318163) (lf 140748897255466) (lf 5033271307)) (node (lf 59926403964941) (lf 1143993478646005776) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 116561923440716) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749316948012) (lf 90170691190796) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 114359947894920) (lf 10939990040) (lf 1153025970157371442) (lf 114359947894920)) (node (lf 1387172460931350548) (lf 7822347312344609701912) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 974919) (lf 9371900865823608832078) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 1062963868517138444) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 94569274638376) (lf 141300197695649) (lf 141300197695649)) (node (lf 1040479) (lf 140752455024682) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 801730904363253796) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 801730897652367396) (lf 2617368583)) (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772278987) (lf 105565330604086) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 140746615554056) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3309929) (lf 140749434142768) (lf 1171471)) (node (lf 12819194023) (lf 7527028270378879615000) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573321) (lf 139653010145376) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 1062939679260966924) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 954870333990141982) (lf 1044949475108126800) (lf 14295408787)) (node (lf 135802102669479) (lf 756691606870229022) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 116009482878988) (lf 2023575) (lf 2023575)) (node (lf 8121131109) (lf 1062950676659535886) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870927) (lf 17046683715) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681115943859833552900) (lf 7822284270745919422504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 134155384815676) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17248952545) (lf 114359947362352) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 1098968476816998436) (lf 13745036271621)) (node (lf 101716168335525) (lf 139647641436176) (lf 101716168335525) (lf 101716168335525)) (node (lf 114362968260804) (lf 8855337975369133785142) (lf 114362968260804) (lf 114362968260804)) (node (lf 128108608430249) (lf 1062924286098374664) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671497359) (lf 3252619) (lf 17180360752) (lf 10671497359)) (node (lf 26941055115281) (lf 7084369463003828371480) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906966728) (lf 8265069192104676802624) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773485263) (lf 4026925068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 1071964470836232252) (lf 10671546515)) (node (lf 106115288604825) (lf 8855256897381701435422) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 122609506451536) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 9002749779680795328532) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 1008922875703066708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912811079) (lf 8855364989270316662824) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 74770817318920) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 129754721419372) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1044949473497514064) (lf 1335431)) (node (lf 8265006124671624741008) (lf 7379409277394614468624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99135164195684672269221896) (lf 116559775957036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 882793497022201864) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3539279) (lf 1062940778772791334) (lf 110511187435657)) (node (lf 129204227498123) (lf 7822347307946563190800) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297806) (lf 123158187999296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 801718802353078284) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 9664225296) (lf 140753461166128) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 9371810764144247308312) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 9371954905720602493000) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 114354578489356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 8707908152260916215888) (lf 101715094446217)) (node (lf 140200551833759) (lf 9371864810638310735902) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 140752454991910) (lf 1728715) (lf 1728715)) (node (lf 17248985325) (lf 1071957876316946452) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 8707628904894762926116) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 756683910288834576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 9371864818334892130348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3473761) (lf 882798990016872490) (lf 13624270987)) (node (lf 33538393350157) (lf 86871619387416) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388905489) (lf 139651667968076) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726093) (lf 10737909772) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 107764488110140) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8265096191712208519192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777875) (lf 1008922872817385556) (lf 1777875) (lf 1777875)) (node (lf 1153054011731804368) (lf 1099008059235991564) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1302683) (lf 14227767363) (lf 1302683) (lf 1302683)) (node (lf 140750441922720) (lf 8264961092519480180776) (lf 140750441922720) (lf 140750441922720)) (node (lf 2089183) (lf 116012436029488) (lf 2089183) (lf 2089183)) (node (lf 141304358953151) (lf 1098968479770247204) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 101166076100644) (lf 10134560903)) (node (lf 1384489) (lf 8264961079325340647440) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 101164197052424) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43432789811215) (lf 3244397) (lf 114361557975088) (lf 43432789811215)) (node (lf 16040583339) (lf 9371702677753190219800) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573265) (lf 7527172407557188288576) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573222) (lf 91263491948556) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 107212987891742) (lf 1062977067757174888) (lf 14295408773)) (node (lf 135801968418983) (lf 7379472335485979164702) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 14965669900) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 738678309751390228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777367054) (lf 918839888039215168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 17181696060) (lf 843877) (lf 843877)) (node (lf 1157564758318907584) (lf 17181179952) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 9002866882067200196644) (lf 40134926082057)) (node (lf 128104447402121) (lf 7822284257551779889168) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 918834387595395126) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 8560145008904202862600) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955787) (lf 3449251) (lf 140750239547440) (lf 113810124955787)) (node (lf 62125695672337) (lf 819738703118647320) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906933904) (lf 8855392024062220468288) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718439) (lf 127550328537100) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159239) (lf 927836092177694764) (lf 140751447654460) (lf 12282159239)) (node (lf 864792845495894168) (lf 113260301500446) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 17181696160) (lf 778333) (lf 778333)) (node (lf 1693419988264583256) (lf 828755799856988180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15100813471) (lf 123158389522528) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 8855446054063609479208) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 720654014831771656) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 104464342564924) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 134151156957244) (lf 90117)) (node (lf 123708011454623) (lf 6346364587667236257808) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 7379517379178834346028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 1152999579059339272) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432583) (lf 3424585) (lf 1153055656032239652) (lf 84122371432583)) (node (lf 828755251310133384) (lf 7527172381168909221904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 8265096208204882935862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110232232) (lf 1153029265873731592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892837519) (lf 3219847) (lf 1044949469739221040) (lf 13892837519)) (node (lf 11215908654132547092496) (lf 113259898847256) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 9372026958916594040896) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 101167015542796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275853262868) (lf 1080958479508570156) (lf 1099008059235991612) (lf 1261056275853262868)) (node (lf 35738356211743) (lf 139648580960286) (lf 35738356211743) (lf 35738356211743)) (node (lf 778315) (lf 1004400584444756004) (lf 778315) (lf 778315)) (node (lf 8523833459) (lf 936830091722620948) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1099005863165591656) (lf 1335443)) (node (lf 1351843) (lf 8855148803294062952464) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 7527172396562072010796) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 828752500516749320) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 101166478655530) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 8855391997673941401616) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 113263120072776) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 738671705165299724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 734173610880778264) (lf 1098979476094484530) (lf 114908697059465)) (node (lf 3422855189) (lf 8855337958876459368472) (lf 3422855189) (lf 3422855189)) (node (lf 1098995421161226388) (lf 8855446073854818779212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107217) (lf 17180360716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007049) (lf 1008913531129298998) (lf 1153052362060709992) (lf 119309428007049)) (node (lf 175926223028284) (lf 9371900839435329765406) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056347) (lf 116009885728810) (lf 2056347) (lf 2056347)) (node (lf 17181868268) (lf 1062930883168141332) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 882795691481890852) (lf 13221666949)) (node (lf 10847144912192706764834) (lf 7527046280379342618640) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443753096) (lf 8855392013067104190508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 801715503818473480) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 3195235) (lf 140748897353770) (lf 42334217707533)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 139651802185806) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 765702099425329164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 134152767569980) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1143997876692516888) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 1144037459111116896) (lf 1728711) (lf 1728711)) (node (lf 16846348531) (lf 1044923084010487822) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805797013) (lf 16107462768) (lf 10805797013) (lf 10805797013)) (node (lf 1614019) (lf 116559507521576) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 17181696048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881518900173848766) (lf 93469226172458) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 1098979475154960420) (lf 13355835527)) (node (lf 57727649128487) (lf 109960827043856) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820872) (lf 1062950676256882696) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9961593097067841052682) (lf 3285391) (lf 104457765879856) (lf 9961593097067841052682)) (node (lf 16040583311) (lf 7600833261072361553944) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 882798990016725004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563219) (lf 13087604776) (lf 140753864425588) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 9371720695450234617886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 129756532932620) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 140748226986004) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172896167502018) (lf 900812292504485928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 140752455336016) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 1098976176351641650) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1044939577892864062) (lf 1106053)) (node (lf 12953329809) (lf 684626316250775568) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874311) (lf 8855256905078282829868) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3391821) (lf 1044926379994775590) (lf 110511187370119)) (node (lf 1044936279962452104) (lf 900799098364952592) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912858300559) (lf 9371954895824997842998) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255299691) (lf 9002947931467330224136) (lf 8255299691) (lf 8255299691))) (node (node (lf 26939175854093) (lf 3383707) (lf 1062977062656868400) (lf 26939175854093)) (node (lf 11216124835161333628944) (lf 10201530392) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1744981) (lf 918844283200045128) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 104465953177612) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954929301) (lf 1144008874291871788) (lf 1153029269497610302) (lf 88520954929301)) (node (lf 12953575607) (lf 8855337962174994251806) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 1044957720103157796) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 801722101559345172) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3195173) (lf 747687701318516772) (lf 872488965)) (node (lf 1351717) (lf 7084306408210998558736) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 8855337969871575646252) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3539287) (lf 1044928579018031146) (lf 1006739467)) (node (lf 59926403964965) (lf 9371954874934276915216) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 13422755912) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 81367887151116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114358941237384) (lf 774702703288090648) (lf 1098976173398392882) (lf 114358941237384)) (node (lf 7852236837) (lf 8855355973274968883224) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 1144026463994839116) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 1062957271447273484) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7969822186296669536392) (lf 13423108168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389089) (lf 1080950780041494558) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820749) (lf 1071972721200316458) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 1153035863748902932) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1098968476816900132) (lf 1006706695)) (node (lf 11342766215) (lf 8855211853688846254096) (lf 11342766215) (lf 11342766215)) (node (lf 13893214411) (lf 1080958476622889004) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 936823494652854280) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270329483274) (lf 3178857) (lf 855781789896425520) (lf 9887797121270329483274)) (node (lf 15839109290) (lf 92369177608216) (lf 15839109290) (lf 15839109290)) (node (lf 123709085573325) (lf 139652204838996) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676941) (lf 882795691481792524) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704458261) (lf 10940039198) (lf 1044939579503476798) (lf 5704458261)) (node (lf 105015777091735) (lf 7600815249972386922526) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826967) (lf 122604673695752) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 936826793187737614) (lf 2007157) (lf 2007157))) (node (node (lf 1261716) (lf 1597560) (lf 1261716) (lf 1261716)) (node (lf 46734412161093) (lf 139649252048936) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 17181376595) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067201) (lf 12349341744) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122313) (lf 3473729) (lf 936838887815741476) (lf 1122313)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 9371810780636921724982) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205353373736) (lf 882780298319200264) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 87420906365063) (lf 3457393) (lf 129749620326448) (lf 87420906365063)) (node (lf 130854635782286) (lf 774702706844860440) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085524113) (lf 8855355995265201438784) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 140748897206284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 936856480001851452) (lf 10671562903)) (node (lf 106115288719529) (lf 7600878300367170224158) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 122608298491966) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 738671706776043540) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843104918) (lf 1080971125838446656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 8855355982071061905448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 765686706262343688) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 107764488863812) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 140750240350270) (lf 1597573)) (node (lf 123705863905425) (lf 6715326490739862650896) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 101165808287752) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3440975) (lf 1062950678270148646) (lf 110510650499205)) (node (lf 10994736873683535806474) (lf 8855355968876922372112) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 112163071557696) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 1153055654153191432) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 3539327) (lf 1071986461069115440) (lf 44533509398543)) (node (lf 133602945163411) (lf 7600923333064909127704) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 130854232637452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954912905) (lf 12214362166) (lf 1153052359242137662) (lf 88520954912905)) (node (lf 140200686117023) (lf 8265060166213724373022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827019) (lf 122606686961702) (lf 1827019) (lf 1827019)) (node (lf 17249034485) (lf 101165002358804) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 765702099828031524) (lf 2483134469)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595131529) (lf 8265060173910305767468) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 747672308961034248) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3375457) (lf 828760199379959850) (lf 2885804043)) (node (lf 33538393350181) (lf 6198817661073102192664) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434513) (lf 123158993305676) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429734148748914294828) (lf 93469226123276) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1204243) (lf 10201096216) (lf 1153051258925187122) (lf 1204243)) (node (lf 1499191) (lf 8855364980474223640600) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 8855446074954330406990) (lf 581655) (lf 581655)) (node (lf 1153054011731837160) (lf 140751447654412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080595987) (lf 13825761358) (lf 2080595987) (lf 2080595987)) (node (lf 106115624272032) (lf 774711502937882664) (lf 106115624272032) (lf 106115624272032)) (node (lf 778271) (lf 14966784048) (lf 778271) (lf 778271)) (node (lf 141304358985975) (lf 101166076919844) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 7010564478907416199204) (lf 4764852231)) (node (lf 12282290311) (lf 7084369458605781860368) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 109963377180726) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 828760197098258440) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 17043571204107) (lf 3342697) (lf 12348522544) (lf 17043571204107)) (node (lf 11476983951) (lf 7822176175558769311768) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595529) (lf 16107110512) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 1098968476816801804) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876933) (lf 1008895937332641822) (lf 1062963873617641552) (lf 10268876933)) (node (lf 105015642841239) (lf 9371702681051725103134) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 122606552645644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131093) (lf 1062927584633257998) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960965571011592206) (lf 17047249022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 8265006128515753967656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909216) (lf 17180549180) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952513) (lf 127554087092272) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 140748494700580) (lf 22541666230281)) (node (lf 92919941079177) (lf 7379562399781945344016) (lf 92919941079177) (lf 92919941079177)) (node (lf 129756332400842) (lf 900819989085880374) (lf 129756332400842) (lf 129756332400842)) (node (lf 132506789388489) (lf 1071931485487333384) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124972175) (lf 3375481) (lf 936853181466918960) (lf 113810124972175)) (node (lf 62125695672361) (lf 7379517368183718068248) (lf 62125695672361) (lf 62125695672361)) (node (lf 8265082710607389065360) (lf 8855365002464456196160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718443) (lf 104457765781516) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 140750642249788) (lf 12282159251)) (node (lf 105565532897448) (lf 105563719991326) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272217) (lf 17181179987) (lf 15101272217) (lf 15101272217)) (node (lf 1144050111280365750) (lf 1153011674492731412) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10805829785) (lf 1008922877850550356) (lf 10805829785) (lf 10805829785)) (node (lf 6912860231) (lf 927833890268758056) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 936823494652559368) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 130854233047150) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1062963872007028816) (lf 1597575)) (node (lf 303139) (lf 7526983229984559317008) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 123156845821996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 936836692550746120) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 3375445) (lf 140748628918310) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 8265069165716397735952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 101164599328780) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 13087408144) (lf 140753863868464) (lf 44533509398537)) (node (lf 133052920774802) (lf 7527172385566955733016) (lf 133052920774802) (lf 133052920774802)) (node (lf 1098997070630109380) (lf 1080973869785677896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577312605488242360368) (lf 127550328635404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307280490633) (lf 927841584031383587) (lf 8781695128555888640080) (lf 119307280490633)) (node (lf 17114325151) (lf 927828392710619166) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 116009885630506) (lf 2056403) (lf 2056403)) (node (lf 140754267570412) (lf 1098979474081218580) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 801730896981262372) (lf 10000343173)) (node (lf 1026913085091496068) (lf 9371702673355143708688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 8265069181109560524844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 765686706665242632) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3490145) (lf 936842186350624810) (lf 11476885643)) (node (lf 59927477755949) (lf 7379409281792660979736) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192781) (lf 116562057658446) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726061) (lf 104464342564876) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 954852741401444376) (lf 114361557975100) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8855392002071987912728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827033) (lf 9371954912317672259668) (lf 1827033) (lf 1827033)) (node (lf 1153054011597586640) (lf 140753326931980) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 140750441873568) (lf 105564391079976) (lf 140750441873568) (lf 140750441873568)) (node (lf 1826975) (lf 127558314950704) (lf 1826975) (lf 1826975)) (node (lf 141304358887615) (lf 140748495519780) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 855785095276511268) (lf 11208302727)) (node (lf 26940786663461) (lf 8855256889685120040976) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 123157516910646) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 855785093397463048) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794827) (lf 3309933) (lf 127555697705008) (lf 43432789794827)) (node (lf 16040419471) (lf 6715389545532692463640) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595473) (lf 7600959383852160712768) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503521126143666995278) (lf 93461709930508) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954846693886673028) (lf 1144003926154002462) (lf 140753059119208) (lf 954846693886673028)) (node (lf 105015642742935) (lf 7527046288075924013086) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 14160461836) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 801728704534691860) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 7527172394363048755240) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 950373883738456132) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 101167016443954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 1153025969217847332) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 8265006115321614434320) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523106831) (lf 9371864823832450269238) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461640) (lf 8707718961494147710984) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892706443) (lf 3473785) (lf 936856480001851440) (lf 13892706443)) (node (lf 35737416572945) (lf 9371765728147973521432) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609772716176) (lf 9371900858127027437632) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 129749620228108) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 927848737165393964) (lf 1062977062656868412) (lf 6715326495144419672198)) (node (lf 105565532782744) (lf 116558836432926) (lf 105565532782744) (lf 105565532782744)) (node (lf 761939) (lf 1004393987374891044) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 765693304540315668) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357598865) (lf 1144037463741677664) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512007) (lf 9371954888128416448552) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 639585917098639368) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 114359947362364) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 17181179964) (lf 90119)) (node (lf 10805780625) (lf 83572547584016) (lf 10805780625) (lf 10805780625)) (node (lf 1646665) (lf 7527091331768779194412) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 666607514862911496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454791) (lf 3457353) (lf 101166210220070) (lf 92918464454791)) (node (lf 1044936279962468516) (lf 7600959357463881646096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 8855392018564662329398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992018976014504) (lf 8560226073697495678984) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7600770206283894702214) (lf 3277179) (lf 1062963868517138480) (lf 7600770206283894702214)) (node (lf 11216124835161333661736) (lf 116558433779736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728707) (lf 7600977402648716738632) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 855781789896425484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 1080971124496269356) (lf 140753326932028) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 8855301933377975222302) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 122607895871524) (lf 680011) (lf 680011)) (node (lf 8523833451) (lf 1044916484390125588) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597587) (lf 3490079) (lf 140753058922600) (lf 1597587)) (node (lf 1368227) (lf 711647914015047696) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 7600959372857044434988) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 738665109706276872) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 93462515286058) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 954842293893496848) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434573) (lf 116561655005256) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 765693303332175884) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817679) (lf 878288798956634136) (lf 140749837844530) (lf 114909770817679)) (node (lf 7852154917) (lf 900803496411463704) (lf 7852154917) (lf 7852154917)) (node (lf 778329) (lf 9371954907919625748556) (lf 778329) (lf 778329)) (node (lf 141303419363561) (lf 936853181466918924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6789122479188201341064) (lf 12885426211) (lf 1153055660595642472) (lf 6789122479188201341064)) (node (lf 1441187619047702576) (lf 8855446048566051340318) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1126021966727823514) (lf 122606955495466) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089087) (lf 1098959680723976212) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 936838887815643172) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 7600833256674315042832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 954857687056285740) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 101164196954120) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 3228003) (lf 1153055656434892842) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 8855148807692109463576) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843385361) (lf 123159530176596) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177933) (lf 90163174998028) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 878296495940796446) (lf 17181376572) (lf 1220629)) (node (lf 101717107957911) (lf 92369580261406) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023635) (lf 1004392885984198664) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 140748226936846) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738679956) (lf 16107044931) (lf 10738679956) (lf 10738679956)) (node (lf 1630403) (lf 123156577386536) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 122607492366386) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 93469226270762) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 140749837729828) (lf 11208417415)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820840) (lf 1098979473275912200) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 87420906365067) (lf 3342703) (lf 107756703416368) (lf 87420906365067)) (node (lf 104465014505614) (lf 7822194189957278826520) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085556881) (lf 7600977398250670227520) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194347) (lf 1044928579017981964) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563207) (lf 864783498371137576) (lf 1062953972912341052) (lf 2080563207)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 17181696012) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 738671705970737172) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014166282383) (lf 1008911880586788928) (lf 105014166282383) (lf 105014166282383)) (node (lf 7822338331541218279556) (lf 9371846801737359360040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 140753058463827) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 140749435043890) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1062953976402378814) (lf 1138821)) (node (lf 15100813457) (lf 9371630615761105649680) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 819749698234925100) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 738678308946083848) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3457357) (lf 140748628820006) (lf 110512261111943)) (node (lf 1342096881098178570) (lf 9371846788543219826704) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 114912858267791) (lf 9372026953419035902006) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 1153035862943596552) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 3441023) (lf 1071984262045827120) (lf 44531361898509)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 7822347338732888768584) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 107764488110092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094462613) (lf 1144021519279570988) (lf 9003056047545201262654) (lf 101715094462613)) (node (lf 140200686117047) (lf 900806794946347038) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 1062972118612672548) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 7010564470111323176980) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 828753601907441700) (lf 1409359877)) (node (lf 3020234789) (lf 7379454313390888255504) (lf 3020234789) (lf 3020234789)) (node (lf 114912455598217) (lf 900814491527741484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812045835) (lf 3359067) (lf 1062942977795948586) (lf 1812045835)) (node (lf 33538124898317) (lf 1080943083460100112) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523123217) (lf 139651399532616) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148749317144620) (lf 855765297221763084) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114359947894926) (lf 878296495538143256) (lf 140749434224690) (lf 114359947894926)) (node (lf 7852236821) (lf 918817894920978456) (lf 7852236821) (lf 7852236821)) (node (lf 974931) (lf 8265096221399022469198) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 140750642249740) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 13423370312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744825) (lf 9372026940224896368670) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 1098994318964588586) (lf 794719) (lf 794719)) (node (lf 14093884496544365527102) (lf 765702107344224292) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 140748494602276) (lf 2617319431)) (node (lf 15503532199) (lf 774698308798349328) (lf 15503532199) (lf 15503532199)) (node (lf 15772262603) (lf 9372026947921477763116) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1044909887320358920) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 1044932977064558640) (lf 9887797121270128132100)) (node (lf 129753983303844) (lf 7084306412609045069848) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595533) (lf 131956428636256) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676909) (lf 936838887815544844) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876947) (lf 13087522846) (lf 140750240546878) (lf 10268876947)) (node (lf 135802505339063) (lf 8264898036627138740254) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 950373879711924232) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 140747018207246) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1310868) (lf 17046683683) (lf 1310868) (lf 1310868)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 129756532932668) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358904033) (lf 10737909808) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 1044925280483246116) (lf 13745036271623)) (node (lf 57727649128457) (lf 131951059927056) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 7822320307239519846454) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 936823494652952584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3482023) (lf 130849266171952) (lf 9731956871)) (node (lf 130854635749518) (lf 9371720692151699734552) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178546321) (lf 9371864829330008408128) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114734831) (lf 97859890708492) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893319) (lf 11544059948) (lf 1044942872669356092) (lf 10268893319)) (node (lf 106115288719513) (lf 7822239229252087496734) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 107762877620292) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 7010501419716539875348) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 1008918479804039244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 918826691014000680) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 74770012012552) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 114361558630480) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 936856485370658884) (lf 1138823)) (node (lf 123708011454617) (lf 86871082516496) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 112161729380396) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 87970057519112) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3457359) (lf 882796790993616934) (lf 110511187370117)) (node (lf 11611234443) (lf 918813496874467344) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 113262583201856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 87970459795468) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 774708755769425936) (lf 1099008059235991600) (lf 26939175837705)) (node (lf 100067571941522) (lf 7822284261949826400280) (lf 100067571941522) (lf 100067571941522)) (node (lf 102762974708232082422267924) (lf 9371900862525073948744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129454063665) (lf 134152767569932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715631349909) (lf 13087719478) (lf 1153035866970128452) (lf 101715631349909)) (node (lf 12819292319) (lf 8855355976573503766558) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 122607895887910) (lf 2056415) (lf 2056415)) (node (lf 17249034477) (lf 936849887495585812) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 828755800930730020) (lf 4630618117)) (node (lf 774711505958748292) (lf 8264898028930557345808) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668971721) (lf 8855355984270085161004) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403045515) (lf 3408225) (lf 101166478753834) (lf 10403045515)) (node (lf 26941055082509) (lf 6346391613663047041048) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 131955086458956) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 10737811468) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 13087473688) (lf 1153055656971763762) (lf 3422724115)) (node (lf 34638307680295) (lf 927825094175735832) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 9371954909019137376334) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 1062977062656868364) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080595979) (lf 13826023502) (lf 2080595979) (lf 2080595979)) (node (lf 140750441922744) (lf 100066832859176) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843423) (lf 14160461872) (lf 1843423) (lf 1843423)) (node (lf 141304358985967) (lf 90170691387428) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 9002812838871671652388) (lf 4765048839)) (node (lf 15503646887) (lf 7379517363785671557136) (lf 15503646887) (lf 15503646887)) (node (lf 15772246155) (lf 112162400469046) (lf 15772246155) (lf 15772246155)) (node (lf 66527500755017) (lf 7674647250169005228040) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 17043571204103) (lf 3178861) (lf 104465953177648) (lf 17043571204103)) (node (lf 16040419495) (lf 8855193843688383250456) (lf 16040419495) (lf 16040419495)) (node (lf 114912858284177) (lf 139654083887216) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 140748494503948) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 1008913529518686238) (lf 1098992670636671056) (lf 14295441557)) (node (lf 135802505322675) (lf 6715389548831227346974) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 122606955347980) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 140747018305550) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 8855301938875533361192) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564843680) (lf 17181597756) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248821441) (lf 129753110380592) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 8560145024297365651492) (lf 40133852274697)) (node (lf 128104447402149) (lf 7527136352371890192400) (lf 128104447402149) (lf 128104447402149)) (node (lf 129756131049668) (lf 9371846809433940754486) (lf 129756131049668) (lf 129756131049668)) (node (lf 132506789388457) (lf 140746615652360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892722831) (lf 3408249) (lf 1062953972912341040) (lf 13892722831)) (node (lf 35737416605713) (lf 7527091320773662916632) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855378520966094717072) (lf 9371873836529263165504) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040943823) (lf 107756703318028) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 918828892922937388) (lf 1044949469739221052) (lf 10671546503)) (node (lf 105565532897432) (lf 109961766567966) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564270233) (lf 17181597856) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 7010510426915794632724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829777) (lf 1080980471888609364) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 9371873823335123632168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 1062924286097981448) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 134152767930484) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3244315) (lf 140751448309840) (lf 1204363)) (node (lf 319523) (lf 7600770206279531741200) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 131952938975276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 140748226887688) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3391829) (lf 1153025969352065062) (lf 110512261243017)) (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 12885884992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 78069352218636) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 878307490117713936) (lf 101167015624754) (lf 10035389090457605750796)) (node (lf 4094058533) (lf 7600959361861928157208) (lf 4094058533) (lf 4094058533)) (node (lf 972894631594852500) (lf 9372026963314640552008) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312604388730732592) (lf 129749620326412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119309428007061) (lf 927841589735833654) (lf 8781713142954398154832) (lf 119309428007061)) (node (lf 1144019871287656606) (lf 8265096195010743402526) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728667) (lf 122606955397162) (lf 1728667) (lf 1728667)) (node (lf 17181917428) (lf 140749837598740) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 101166076002340) (lf 11074084997)) (node (lf 1026915284114751620) (lf 6715389541134645952528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 8855364991469339918380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 765686707470549000) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3514795) (lf 1044928579018129450) (lf 13624500363)) (node (lf 59926672416781) (lf 7526983234382605828120) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 123159127523406) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 114359947362316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 1080953530968047640) (lf 127555697705020) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 954846691940007960) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777863) (lf 1080980466855444564) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 140753863868428) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 109962437656616) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 129756532932656) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 101166211137574) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3195197) (lf 1044936279626416164) (lf 13355786375)) (node (lf 22542605918217) (lf 819734305072136208) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 882806691161735176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789794823) (lf 3342701) (lf 129754720993328) (lf 43432789794823)) (node (lf 12819161231) (lf 94568200896536) (lf 12819161231) (lf 12819161231)) (node (lf 123709085556937) (lf 7822320312737077985344) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573198) (lf 801734195516096524) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1071986466035187820) (lf 1237015)) (node (lf 135802505322663) (lf 7600833264370896437278) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 14965768204) (lf 5973385241) (lf 5973385241)) (node (lf 8121147507) (lf 101165808386068) (lf 8121147507) (lf 8121147507))) (node (node (lf 88521357615255) (lf 927847087293972544) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377247941) (lf 7822320299542938452008) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 1062965523690389572) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 97867272781874) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 1153035864822644772) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 8855301925681393827856) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 7822347328837284118582) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461608) (lf 8781505937789120135176) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671480967) (lf 3506553) (lf 1044942872669356080) (lf 10671480967)) (node (lf 62126769446953) (lf 105563317338136) (lf 62126769446953) (lf 62126769446953)) (node (lf 696403) (lf 8855446067257749012544) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 130849266073612) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 954857684640038947) (lf 1071984262045827132) (lf 1253401)) (node (lf 4362575917) (lf 123155906297886) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 950352990869733412) (lf 761931) (lf 761931)) (node (lf 1693419988264484952) (lf 101165002260500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 123705863954585) (lf 1144046257687216240) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 9372026945722454507560) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 6567680476157833232392) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 127554087092284) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 882809991307231294) (lf 548871)) (node (lf 12953329817) (lf 7526956208386795044880) (lf 12953329817) (lf 12953329817)) (node (lf 57729259987013) (lf 7600878308063751618604) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 3490121) (lf 91263492030502) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 8265042144118633463824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 9371900852629469298742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 8707800026287440527368) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3416479) (lf 1071971067906097200) (lf 1187857)) (node (lf 11216124826914660876304) (lf 123155503644696) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990867) (lf 8265060189303468556360) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 140749434142732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275853262856) (lf 94568939716652) (lf 140753461166140) (lf 1261056275853262856)) (node (lf 69823350956063) (lf 7527172388865490616350) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 116009483075620) (lf 1007699) (lf 1007699)) (node (lf 1702429936633921642) (lf 1062930883168043028) (lf 1702429936633921642) (lf 1702429936633921642)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1071986464424575084) (lf 7158066364012550996100)) (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 7822320301741961707564) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 7010501413119470108680) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 882798990016774186) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 8855446040869469945872) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523155985) (lf 123158724870216) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 81367081844748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114909770817673) (lf 774702701744513048) (lf 855781789896507442) (lf 114909770817673)) (node (lf 7852154901) (lf 9371846792941266337816) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 1080976068808933452) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 140750239547404) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969714099905612644488) (lf 12886237248) (lf 1153052362329145452) (lf 7969714099905612644488)) (node (lf 175926223028272) (lf 1008893186003435550) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 950363986388828202) (lf 6510321749) (lf 6510321749)) (node (lf 69827243663423) (lf 140747420958740) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 882795696851320965) (lf 3326251) (lf 1044925280483147812) (lf 882795696851320965)) (node (lf 88859811120682653817520134) (lf 7822194185559232315408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 9371900847131911159852) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 74770817613832) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 101167015542832) (lf 9887797105876965343236)) (node (lf 130303739125925) (lf 711652312061558808) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 131955623329876) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 101166075904012) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677893651) (lf 819744752982736926) (lf 882809992917844030) (lf 1677893651)) (node (lf 135802102669491) (lf 7084306415907579953182) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827015) (lf 1004393985495842824) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 101164599607310) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738679956) (lf 16107724912) (lf 10738679956) (lf 10738679956)) (node (lf 1663171) (lf 131952670539816) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1099000916571226162) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067249) (lf 1062942981286101034) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 855774093315112996) (lf 13356032135)) (node (lf 26940786647049) (lf 113259361976336) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 140749837500424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 3375473) (lf 114354578489392) (lf 9731956875)) (node (lf 130854635782310) (lf 8264916047727113371672) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178579089) (lf 7822338327135587500096) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735783) (lf 1062942977795899404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 878307491728326696) (lf 1098982770468175932) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 14161281072) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 6567779561946705330196) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 1008913531800387648) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 7600977385056530694184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 639585914816921608) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 12349341756) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1071961175657136190) (lf 1204357)) (node (lf 15101075617) (lf 6198817656675055681552) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874309) (lf 9371765739143089799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 747685508200841224) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3359055) (lf 882806693175001126) (lf 84122371432581)) (node (lf 1342130966025822242) (lf 7600977371862391160848) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 131405666967695) (lf 1144014369366933558) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255266859) (lf 1153049057083326472) (lf 8255266859) (lf 8255266859))) (node (node (lf 26939175854089) (lf 3473791) (lf 1099005860212703280) (lf 26939175854089)) (node (lf 7717969971) (lf 7379562404179991855128) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632900) (lf 8265069196502723313736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 114361557975052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349911) (lf 12214255651) (lf 1153049060707205182) (lf 101715631349911)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 1099000915631702052) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 9002812830075578630164) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 7527028265980833103888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 9371846803936382615596) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 747672308155727880) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3391835) (lf 1098971775351783466) (lf 2885787659)) (node (lf 59927477723179) (lf 9372026932528314974224) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 113263388508236) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 1062930883167813644) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936836693155233928) (lf 10200834072) (lf 9002866889763781591090) (lf 936836693155233928)) (node (lf 7852040213) (lf 9371864807339775852568) (lf 7852040213) (lf 7852040213)) (node (lf 778263) (lf 8855392031758801862734) (lf 778263) (lf 778263)) (node (lf 141303419347153) (lf 1044949469739221004) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7969822190145161560200) (lf 13691543628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197744801) (lf 1144001175227400222) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 140751649718314) (lf 778319) (lf 778319)) (node (lf 14093884494345342271550) (lf 90170691289124) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 828760198977306660) (lf 4764803079)) (node (lf 100616656707719) (lf 9371720687753653223440) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 1144008871808794668) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1062924286098276360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270329483268) (lf 3228009) (lf 1062947375842476080) (lf 9887797121270329483268)) (node (lf 15839109284) (lf 7379454317788934766616) (lf 15839109284) (lf 15839109284)) (node (lf 114912858316945) (lf 15033368672) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 1044925280483049484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235091) (lf 927848736225869854) (lf 1071964475802632260) (lf 117108257235091)) (node (lf 101717107859607) (lf 8855193846986918133790) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 1004417075240370184) (lf 1630359) (lf 1630359)) (node (lf 8121131123) (lf 936849887092932622) (lf 8121131123) (lf 8121131123))) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 7527136365566029725736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 129757338239036) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358904001) (lf 104464342564912) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 40133852209159) (lf 3522881) (lf 1062939679261163556) (lf 40133852209159)) (node (lf 10920940892388331913224) (lf 9664659472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062963875027697860) (lf 8265042165009354391606) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789404841) (lf 1044909887320457224) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113809185431687) (lf 3506545) (lf 134148203708464) (lf 113809185431687)) (node (lf 35737416605737) (lf 100065759117336) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353681) (lf 7822347334334842257472) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 12348424204) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 13087637548) (lf 1062957271447273532) (lf 12282175639)) (node (lf 101717107875993) (lf 8264961087021922041886) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 116012436684880) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 8560027921910960783380) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843072142) (lf 1144027565989544014) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 9371864816135868874792) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 101164196659208) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 127555698163816) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 140750643003460) (lf 1204359)) (node (lf 123708011454609) (lf 7084261372214724771856) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 113261241024556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 855771899257929736) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3490127) (lf 1044926379994873894) (lf 92919001391241)) (node (lf 15772000427) (lf 9371864802941729341456) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 116561118134336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 78068546912268) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 10939924496) (lf 140753326932016) (lf 44531361882121)) (node (lf 133053122240674) (lf 8855301930079440338968) (lf 133053122240674) (lf 133053122240674)) (node (lf 134704738771093) (lf 8855446071655795523656) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 107756703416332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119307817394325) (lf 864791194952532022) (lf 1153049061109858372) (lf 119307817394325)) (node (lf 17114325175) (lf 918821193455861790) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 1044957720237375526) (lf 1826971) (lf 1826971)) (node (lf 16846332141) (lf 1062950677062189076) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 765702100633337892) (lf 4630683653)) (node (lf 1026915284316102818) (lf 8855193839290336739344) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035209) (lf 918828890037256236) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3440993) (lf 1098979475557613610) (lf 11476787339)) (node (lf 59926672416805) (lf 6715326495137909162008) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418185) (lf 13691191372) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 12349341708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1812127763) (lf 864780748853870616) (lf 104465953177660) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 9371873814539030609944) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038938879508502) (lf 9372026966613175435342) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011731837136) (lf 140753058463756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1270031589404983306) (lf 14227767331) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1153027620231119008) (lf 7084369471799921393704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827023) (lf 14965768240) (lf 1827023) (lf 1827023)) (node (lf 141304358953199) (lf 936838893184614436) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 1153019372147982372) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 7822239221555506102288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 113261912113206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642341) (lf 1153019370268934152) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43431850270727) (lf 3195245) (lf 107764488110128) (lf 43431850270727)) (node (lf 12819193999) (lf 756688308335345688) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353743) (lf 17046683768) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 101166210138124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 1080971123556745246) (lf 140751448506448) (lf 117108257235077)) (node (lf 100617327796375) (lf 94568603549726) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 14160363532) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 8781695092272004923406) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 864783495485456424) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397715736690848) (lf 17180647484) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303419248833) (lf 130852622024752) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 8707718976887310499876) (lf 40134926016521)) (node (lf 128105521160359) (lf 7600923328666862616592) (lf 128105521160359) (lf 128105521160359)) (node (lf 129756332400836) (lf 7822338321638029361206) (lf 129756332400836) (lf 129756332400836)) (node (lf 128108474212521) (lf 7674701293364533772296) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 3424633) (lf 1098982770468175920) (lf 10671480971)) (node (lf 62126769446957) (lf 7822239225953552613400) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 8265096213702441074752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773452495) (lf 114354578391052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282224791) (lf 918841537910636588) (lf 1062963868517138492) (lf 12282224791)) (node (lf 101717040758936) (lf 112160789856286) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008925627771322520) (lf 17181179999) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693419988264583272) (lf 765693303735009300) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12953329823) (lf 116561319755860) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 9371900844932887904296) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 140746615259144) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 17181376672) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 1062977066146562152) (lf 1335435)) (node (lf 352291) (lf 7822131135164449013776) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 11543707692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 1153029267886997542) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 927820696129224720) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 139650862661696) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 936826793187459084) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 918841536031588368) (lf 1062950679075455026) (lf 10035389090457605750792)) (node (lf 4094058517) (lf 7822320290746845429784) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070630109332) (lf 8265069198701746569292) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107241) (lf 130849266171916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349897) (lf 927841584031490102) (lf 8781713156148537688168) (lf 101715631349897)) (node (lf 1581121) (lf 8855392005370522796062) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 950357389318963242) (lf 2056395) (lf 2056395)) (node (lf 17181917420) (lf 855765297222090772) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 90163980402724) (lf 13221568645)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 927836089292013612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 7674611221371986198536) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820593553129611) (lf 3539297) (lf 1062942977796046890) (lf 909820593553129611)) (node (lf 33538124849165) (lf 7600770210677578252312) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 131955220676686) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 129753110380556) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1080971123154092056) (lf 129754720993340) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 9371954879332323426328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 9372026969911710318676) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 87970460073998) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 112161460944936) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 129757338239024) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 936839992696242214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 1062950678135930916) (lf 10134610055)) (node (lf 57727112241189) (lf 9371765723749927010320) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 12214796342) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 936849886690279432) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961376916589078724614) (lf 3162479) (lf 134152767569968) (lf 9961376916589078724614)) (node (lf 16040583335) (lf 7379472332187444281368) (lf 16040583335) (lf 16040583335)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541540430) (lf 101166478606348) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080579607) (lf 11274616867) (lf 1099008063799459948) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 116011630624780) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 87970862825492) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 927848738507571264) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747289221) (lf 8265042157312772997160) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 140751649931332) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 855781796473192498) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869320014209030) (lf 3375433) (lf 9003056033251550101540) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 864770301345923088) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 8265069186607118663734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 1153025967338799112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955783) (lf 3539321) (lf 1062957271447273520) (lf 113810124955783)) (node (lf 62125695639569) (lf 109961363914776) (lf 62125695639569) (lf 62125695639569)) (node (lf 680003) (lf 9371954901322555981888) (lf 680003) (lf 680003)) (node (lf 9372026984762366017742) (lf 134148203610124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261021641035644936) (lf 954857684640227372) (lf 140753058463804) (lf 1261021641035644936)) (node (lf 173727132655660) (lf 131951999451166) (lf 173727132655660) (lf 173727132655660)) (node (lf 1007709) (lf 116009482977316) (lf 1007709) (lf 1007709)) (node (lf 1693419988130267224) (lf 81367887380500) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 106113677910161) (lf 1144046259834699888) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893165191) (lf 1144006672785539112) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 639585917903945736) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 129753110380604) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d048d58e870c2a08bc90080391d0218ac927c5190eb146ae114874124ba001c714821b1a9a353c312924f045e480430d860f23563a0474283470786010c28c842f07d1493e0038e29006637ca121ce351c96090c92752638d0e1ab2930c0ab02160312121c83f1066001c714821b0666090c12085dd0c7200140288e891c02498c1489260a4c7001c714829f24c30b6c71f524f8452498418c8741249e3a2a930c007027a480292fc21b053e0a32121c0071c52086c19983431c6a096c121525d868a04fc18c525b8ada154a927c007249e38a292bc61d0cf9493e1958e6ca4971c7c33f524980ce095a8f3c04323cd233e47888ce8ff7240c3fd5247921623ca3edc7db00111f7e3ef800891b323c446c430ba4a60c2a8d7c223235d48660c387ed8fda206a90ac59f08e5386e34386331c3508ee111823a9c371ab42f288d51202230211dc6230475382e31488dd844608ea464c6430cf92176031855287d70f0c1f5485380ce154a420c63d0cfd20de3fd87e99206212a11bc62d0283088c11b40078282001a3f0c22324311f762f288351206230a2f1c2232429178609e922089271acc19ac7e911b90c3e48088328283087471a814104e2397a003c007028108f611180450c5e08ea0a0c1411d16088c7368321065a39547058041027a08ec2f5831a8283088c316823b001e01047058e6d063e488472a41338c7a19f2003ce5f0282395412c8e4b04e209f471a8e850c6e493c11e8231106e0b1c7368e87063e0c8430487111c163a2c1878133000e0ef42f182451d0220cc8f387dd08b22354357430f8bc20c3c121831190661f7446a86ac8267392c13e8e851d0e1c443048df31cda09c471a863704b235346a78335048620cc41a87dd0fc22124420885311860c14183836f062217941d0810b02661a1c73b8e0102b63a241a5834d09250cd6725827d1d0a3a1c38882711c6a18dc12c8333066a39dc42087dd10660b5c12280511c0121064248e1a906f493c13e8e8504e238d431b81411caa096471f9249248e0c3c42087e1106a091400388371d0e182442e4837828239547368321249508f60a08e55047a0104705831f1cd908f60a08e55044608f43168e8b064239b23f1c7e3106d21761478689108e17943f488c88927145c28c8553087a0f1403184930c8e100a0a0ce4b04460504705804124ae08f431186291d0a3a1c388925b10ba0aec736485d84b20c1442587e110ba0dfc736428f8d120a3a92dc1411c16088c0209257047a17ac8d58e4b1cda0e8472f83411ced386e182839f1c3606541ba52598d2a1a5c2d25247a48e392a92bd2570282382c09e8223062a0ccc72f9249a49238fa92bc1411c1604f411182c724420c6c92ac7470f41494e4198901109149460bc836682830514736832d1d16088c91081410395493e6f98e4b057239b2926c849060d492e74587991d19492612c8e4b04e209f471a8e850c6e090c41a87e11082491e6f99245815e0a8c1465243906a49064818840a47f088c11e523da4621fe291dc3c3008a18bc1f352398f761f6291bc3c3008a18bc1f45235843a090a919c2230c4608da918c901107d48be2a08366a45b113c239522ba3c6072a914c8db0fff22c43ff52278ada147a912c7fd244723c443a52218e820c6a11ac2230469487e11180450c5e08e290ec8d9105b23c4416521b8d4202f414d52198c5a1d0418d800f047923163f188c50bc9485e357883f1202235290ac315062e003c2f5823ca42715ac2e852119216207a907c63d2391483631e867aa417189c3cd52098a6e208447c88a4a40f1d043ac52019c5239b41948e0a9f43481c9008fa1096e128454e5207a40e3e8454484a51509481e9038d09094e3442903c4bf09663412902c229240706ec18d5201898a12e42568d209f432a3c54984ab15053dbe7d08f6f065a41b27d0c32b065e3e828ffc04d0c6e09125d9cbb30cbe30b28fec2890506188c33d51fb837a47e605e85a4a3ef1d7c3be91f5874e47be47b88f910d12e362da85cb0b921ef42cf8494971747bc5a48b8d0cba2e2a8f9c8ed110947c62da857109d61742075c0eb23d147be8f78b510cb62d3a8f7c65f0cc22eaa342c7310d071a142f38682a3db16d4281856b0aa538ae131825b1c5547ae2da84cb0896125a8f4c1b903d1475e2db91d6885f10bc2118552a2b347a438a871322b147a686d870f21b91d0e34d86fe8887154c2d287430c0a1e443b941bf837e07c40e08026887b110c29e843ca3cf0f0c28c862b07d51a76111862f04791a6e34e869b0b4947962ba81aaa3c706ec0de8026a3c315d40d651df916a19ae483889c8cd319ac2ec8668a3bb111c233489788a612723f5c7eb112d14be29a852f0f55476e2db83f70896132424b51d98b6a13448ebc3f7093547562da84dd0b9d474e225846ea3a316cc2b4815f03b2473e0c391cd903e242c40851cb8f56209445e8910835f1dc430241a5835e15040d241bf82e206fc0f851c98c3e19ea8e3c6b90d9618128e2c6bb0d9a18128e1c5690ef147061c191b8a37f05541028579834e06a404b83728a4b13f429285790a2546f62d685570b4e170a8ddc1b903d546e60b381d4a36f3a2474387071c9546d62d684c70ac6171a8d9c5a90b5a12f48d8c5630b7d46be020823ca35b087c14751ab827a0c628d4c21b045d) (q (ReplayFast.packedGroup 6 0x220a9d1d2c502fd4e7635f939ca743159c0c3539fa712061a9cec6b50c094a663e39298a737128461953998f120e6c9ad45d38b6a1f442e953978efa23cc484c90b0b6224243d55395a4921df2949d2930a5614a48e553938b6a080497a52dd8b721bac3de854d01ea4b729c8c7630ef94e3e352879e9d1316ec1cc8e888a2313f4288538d8b7615cc0fe85d2a7171d4c93352038b66480a40fc5b3074e2194434890b11f2207c47b81d5271314d43be53878d264c5a9c2c19f1c994e0e32e866118554e061e59196a6ff0fbc20e537d8e3a4d3647b88f911d14cde1c3875f0b66057c2b4934d266d4b462d992d0a6f7057c0c1451f8a06147a9bcc4ed025d4dde3a5877ea6eb01cc0c351b98b660e248dc5373834a4dc60d3816f06e54dbe2a781a6a6db47cc40b536b8efa1b5c9acd35911f521c63419024901f21c440753699216223a0c4c2fd05f6292a0bfc1890a5605fa40dc81b0b5e120c4388898a6cf1f44984535b8b724d6a9b2c4df08ed4d8e9618868a56b140c95a51ab8a0646aa9b0c8bf26bf21bc1d4535d870a0e8a9adc7c70dda1f029acc71b26af23b447553558d8a1e6a9a9c65d0ef94d461ec851aa69f404c1d09004a69b242c43288f310220e9c3be826d030d4d2e26991d6a42716cc90951cb8b62472a99ac56926694d269928778a4ef16c493b5331871a4cc29a3c7d307694d1622585a4a687053c013534185c24cfe1bd8366a67b1a943d0531391e62044989533b82aa072a99cc561237a1d4c92e5337903e24240ea858f0f554cd60c183619d021de21afc35f0aa20d82999c15f24cd4b6e96d8774a397472c0ea53318ede4a5a997c15502de15bc0d452978b721f2c94b532d828a0732901c1d524060e9a995c09923c14ca62da87d725e94c9e8f181c4a64b19ac47a5323811e020c01353218fa60eea98fc7530ef103962dd81b903d203ac072812324e6069a913c503244d4c7627e83cb0a1d215e4858856a6371bcc98b526d89fa169c8de875324d94c6694388f29147242c4518536a62f1da43b68604a62b22ec45b88bd11f223f440a9313a3860cb40c15311a5160e9a987c58f24f54c3628181550a3f15bc28f530b8e961de2984c5b509d215c42e75307863a3eca982c1452607169c3a9926a90df21c4437530186e63fda97fc90f112b23b444a52fd8372072297dc6c525f3139c23952f780ea061a97ac4ef0ba94bce3ea85d2a5e31f242e952ef8aca4bb632d877c8b7f157c26085bea5d7141c2d252e98c8619fa954c50325514b9e01d808325cb478c0e452e381ee009a970c38b076d4b7e3c5879ca5bb136c24d52db8a62107296cc4e30b9d4b5e0208026a5ab03d48ed52d392162424941529d90ca21b448588bd103e22ec94e81d4a5a349e40af88bf03aa209e4388826a59f13942e852cd8b461e72965c32b20ad4b26410833b10b323e442c52c783064b1645b92c391f22052931c90b24c54b060a88026a427484c0ea52bf90ca21b448588bd103e22ec0ea85810b854af6190890b10ae0cea93ac38524ea4a0a900d20112114a06408928103054a5694a881ea5771e443c78604a573141c3c78748a56f140c28f52b587a6146a959c4cf089611c2958c06b030d4a860bb92a0a55f140c28d52ad8f121e72955c8bd11754a662dc878925314aa60aa851ea54f08342e94e558d261c7c72a52a5827a0c52951d1cd03054a860fa91ba81530fec2a940a7814e002c054529f8f1216e41cd87bea49718f430e924aa53b14ac2e1529b8de61be430252998dda1ef294bc7890f7d1b8637086e70c094a4e2d89292a52b242c45952638b62498a949c5c31166242c931c81f1212498a075c17501d54a460e080e503d14a3e10481c6a4cf157427e9266a51b46f41d1928b917622f4436489d89fa15740af814b03062044409890b120e207c44e81d50b02144a944c8b3250f242c48452858d8a1e7a941c5b10ece0e143d55281828a071a93fc8b3237949f60aa81c6a4f716c43b383890f5549e62b185c2a4ef1eac93ac909121621941d1527382a6053401352718b6a174a937c3f7088149b68ef8512910322744838880a4d713f42ab851324d3477c8de52678a26060c932c89d120e204a931c1d50a6a1eaa92fc63d0f79209645e8824a4bb1de4924c8bb117a23f2909c3a32407207c900c90b10c946de2da9212845f00e411751ad8ada14728d5c3d30a393a2e2b48186906701f441989010fdd1936326864b0aa53a263b787be9d0f089432692489d0b17e42fe92029d0323f473bc8bd1031395630e86d2848739b41218e55000e0c747144e5f81761692121c2431cbd178611485e085231a341484b8d8a7a14fc5c6429181660a4271fc3bd08c60f4271ac2290e820c6243bc8b110ed386e2f586d29c030fe42204d4f8c7e18126a6c70324c523263818e1a907f0fec01347e9877a14341e742439c96001c714824304b638d412c8343045209a4742864304ae019403380171a9a353c18c85eb0e8a154c1bb85750d01090e72582430fd238fc41f8e6c8fd3392c12180071c520b541688e891cee39b415987e90e0246dc3858e850c3a09dc464483f800e38a414f8e811052240441f8e87016638041708e890d1a46b23f4ce81074220ac3f483049d0f001c92f8e288487392c1218901105239b4740c0071c52086c159832b1d16) (ReplayFast.packedGroup 6 0x491a248c69b0922115aa22c3f7092d510e0a59416a883111c8ee8109090150ce3a59432a87f113c238543d82c2061aa1dc3ef090150e62c58480a86f00fc1f254358cb64b6aa19c3c90a1d241e0bc8906a7874ad41e993c28d8304c404280910d814b063a587a0a3bf477c28751cda39a074a360c44b2566478c239812d038a1b0407492c107d150c6288866b116a170aa0bc5a7282d50be288866b285b22d42e048158b560f2c40a8510a85711fc38b87eb8fd623baa14c171004d509e0e980d1025150962b185c6a84718ac1f35421a64a143aa0fc447090150762c68480a83706e40e254198c1e46a2a0bc5c1116a19ac9f854158b82477c289541381ea126aa08c40d1145503e22384650e0611faa06c24905d9502e1248366a4a3093c92854098e964f9a9fbc8a527ee4ff41e4874b0a45501e1248288a80b1a7c14d53fba7f6061a34ec0450d394fee96193faa8071e243df5401a492171a9ffc77b0a62105a9fec65b0efd4fee45b85c6a7f3484445985c6a7ef220c452865b082e14c43be53f58f121ef29dfd3bf0f794fce223847ea7e31d4c28953d1881a1df29dad36908fd4b9e02183e6a57f499428852a787024a76124835e88d711ac2d252798dae11fa935c62107c5491641787ff019d47fe03e87df0fe146fe1fb84389c7f029401d803f0a4138ae01d803f0a3935360bc890b80ba154a483c173004d2416232847f26d22222481c5af27a1240610292e681cb07ec07248f98ade46fa47bc5ad257d23c62d6929c837f16ec0df48ed8aea4ed2472c5a724d522762d9889c91c7081c97e48df865a49e20c4c2ef031108be30d822e91af16d495348d38c123532463c6131c7d230e1308e2a918309948ff48bd843e4912147c21f051d075e2d981d68483087412045c78b5a171a122c21d04890a3610f828c8527087c14943cd877a0f321e7c3bd079d0f461de83d08a2b13f428a44818b5e1202289c4fd0a25143e27e850e8b8b16b42e247ab8b621eaa0edc5b303b5074e2d981d283b316cc0ec47ad8b621eb23d4c5b10f511ec62d887b0890f16bc24344858b5e121223fc5af08fd120e2d78482903b22f440e4887917a221a3f9c8f10fe5229e48188a68fbf240c3ef4873920621ca415c903105522c648188d6911b23b4446480d91da203241ec8ed107921ee47c887a914b23e447b488b920e2292431c9071115215648388548b23242c2c847e790c61f9a457c86311c922b643188d290f3218c43c43f591620fd2403c8b1100d1fd645887f48f0f238c3c345e5920217923edc9010fb522ae48088de900724044014787920a1e1a2f2c8c10bc922a646385e4914f230c2f24591915a1642452c8af0b2114de453853690fb22ac29b487b914a14da40ec8a90a6d0fd643d83f48fcf21f41fa41b7903a06da004c7e700111f963f28008a7df18dc123c21d048d16fe2d685bea7db059c0eac5b303a917062d685c0a7d7007418d413f8e8204fc1a28318a56b15b495a53e9837207cc0b581ea8f5f16c43d753e78ec6470a8e0c5b32381497e2dc925ea59f16d496753938fa24e4a9adc78926b54ca610b9328a54b08a495251ad8a0646b2978c5b925e14bce2da92f28523087c14840eb8b7603aa8f4c5bb23d1481e3169206a44308a491048978b6e225a1f1c3c307c50fa61e183e88e93141c3a441438a12050a11cc2230471095e11282568bab16d42ea45d18b6a17422e7c5b50b9d148e28185228a3b140c28e45218a06148222bc3c708ad0f961e183e487cf0f0c1f344978b6e125a2ebc5b50bad100e1e284028537089c14d44998b6e126224ac5b70929126e2db849a893b16dc24e47c58b721f123dec5b90f791f062dc87c09c53001c714431b84520c6a18cc22906310c561148314862f08a418b41ef8b7607ba8ddc5bb237507a62dd81e883d716ec0f541ed8b7607b23dfc5b90f7d1f0e2dc87c2917715c445d52b98ed24ae290dc227243547562b891d4a7cb009c93993e382d2069a97ac5b5041a4bd21b0c75f06c14f862da820d09de1f442ea53df807e11c29eec177072a07c62dd81f0a7b7169c93353d9a2c641941959144a7af057c9eac14b03054f4e1fc8552a7a3074c2c68480a79f0fdc26a8440a79b005c0ad53cb82c246c62b185ad030e4b148d853c98ac648648de53c7889611ca90cd219117d4a862dc839925414f1609380a6a7871e6423b53c18be619f29a8c5030eae4d4292fc76d24bd4efe3ab87550dc14ef60a5938aa7771d7c99c53b382b2071220dc66108354e7e35a9316a5b318fc34052918b6e0fdc2a95279865e416246cc5bb252122ee2da84dd0ba1221617f871a90eb236443a48818b6a4b6240cc6230cfd205644084168a3716b493c88bb116e22f447c88fd102a4e7a20dc50300f215a49d985350a62061c40b881911da22f444288fd08361dfc1e4874b0a354ee64768531110a10729cfc56900f219849cf53b7887a10ec30f86410cf9170e2d685c2a76b13b404c81a70a9e11029d9c5030ad219849d8877d0a6623ec47e88ed117a221440c841b02fe0f240a2851ca76315a403c8661275f061c740877ca75b132c23753ab8b66057c0ea48eb8b7221a443588f911da23dc475877d0e361d6c36a87bca7534b0c0c35201a4020e9a923c145256d223e923888ea74f1e343c58604a74b168c3d0488391f2))) (q (ReplayFast.packedGroup 6 0x614206877aab73316cab48c58ab6f1d8c3af8c60ab6b057c95193aaab67010c1f5554d98be1d9c66b45258dae2c0a204c4fd0a4a1454204818510221fb445188ff2a9910262048413114623cc3bd54a380ea528aac1d5b318b256cc6659583160956ce2b09568ab0715840b09583121a22dc3d595b18afe170aac1c5612b054a263d792890b8156be0b38161158d2ce62ad8569167156b62d58512ab57190431f8552ab4f569c24b55a98b4e144a69cd5a91a7215842b48565164156a62ab855d0ab22c8269ccb3d0ac634e2ad3c2e3092940461b890112b4b056c0dd81c8ab4718b43ac55a18b564c969928512ab33218c234552b8afe52ba965c61f2a5540461b58041254a0eb47f283ad07024044acc5135a26a5684965912cab430c841929072a26b420c89a91889ba3363c6e855698ea6566a6e3d5690b81363e6c783211b8d567e2d59266ab3b1d7c3b18a5eab37169ca575011863a3eea801d2c723653f8e0b081829ba3400c6e88fe29fbf566480883211fbd56667fc83ad2009565e2ad95958ea6564e2d594aeab230f2c288558f8ebe1d8c643558d8ef2562e92485c095f71d7c3b18afaab131d7c3b18c8aab0f15a445292c30efa14d40c14fb981660a326e8c31d1f71371e1958fb09b1f363c7ee4dc589ae17526c7c3251f69360e6c18dd11b120c946e24d839b1e371c1958d829b1f0c8418e8d8eab0b16042bf91caa26b0c7489a5583a586060aac0c161266955fe27185d4a48315c49384e95a482212a6fcce951bf2045479f557d87ee134c220557b898e1712abcc38302ce23dc1d15577813a0dbc0b791e0aaeb13840955523aa46170aab9c3db02b246b2ab8c49b0a7a173aab7c3350d5d55b627186c5242a4a128e9c6c523a555ae36a8732aad324244595295a52a551aab3c07302fd5596362846eaac74b0c45b91bcaac3139c095555f801a028256fcae123aa2b7a004c879001154e605b8026aa5718743d14ae59822083c572551789ae1bbc39c55158ede553a572cc1115ca306c56e8c19266254aca8b93bb2a2954ae9988c2102be54e460f4ae787164d1a572cae72a56306c0fb955f15ca2ad456d955b15d9557e60c81f716ae55760af953baa7646f2aadd1bd2ab351ac45955578676215c4085555899a1262aa9c4bd0986308aa95d2ad0f961e243cf86250eb218042ff952aaaa30dac1da554f8dda1f0aaa6c4070ef5552e1e48470aa9322fc407811eaa8f169c2e05545a52a46f2aa1c75f0ee955062a881f0aa7f01d432d9458aa7b094c013553b916e4b0c9ea55398ebe518aa9bc85b10b22094a9ac90d261d54ce3af8778aa630924142552f8ce219dc302552d84960a0aa95c391270f4ab43c487cb0f3e189494b93870f8154a63a592ad8f964ab2a93c6250eb1549631286930c09548e92493e6aa4301cc8d8551f801a48aaa8ec07329ea23f473b8186aa3748941e655198dfa1f12a5dc0d92976120aa8bc1f716c154560fb8b62a79703640e94c4187160ed2573cae715ca158c6204ae78aba155c57346f780e64f2a378c6f70de21812a89c62707cd544632d85650ebe111c1f786d708fe5434449550f8806154aa1dc0d9287551ce449890d28e55436452877c903b207447e550b879211d2a63d4c703a5542631583e2aa0f209c47f550591fa540e95585c2aa031b1435f83e6a9ff153422054fd8c824722a7dc16f035953e61fb8494a9ef05b40d354f58cba1dfaa79d2b70a3a1d2c1e493fea9e3162c23454ef914a220c9ff54ed840a02640d2539f8d7e4e7aa75c53f0aa2069aa74c6c509ce1ceaa73c551035153962d08472a9c70fbc9f954e18b4e155c25a83cb285d537e02183e8a9bb4acc22594db87d2189c23954d983e2535e07b80fd004d5356a4887a0a3a713348e952db80ee198496d54d3849601a2a68c097034923660b588d901d649caa67c62f07d553363b19338a9971b1426f922ca993225445c54c78a661202a62c4a327e5530e0e994c18362072aa5fc16d27c952f636b8485090614cca5dc58d03a503960b580e4a9731a4c36954b78a9a1272a5ac7890f8e519a0f5c39903d552ce2cf87a0a963225448787ae9037057c06c881b030552be9a48512a95b0514a4954ab8daa1ea2a54c6ef0929529e23f94a5a5fe1ea2a51c15f01b20604a50d2c328a503fe07f91e8a93f13a42b885d0a93b06e40bb839503d5526e3a5850ea7534ea4a29549982ee1dbc1cc8362a92f0f240a2851ca92b05140bf54938ace1d2c29183c9289f513c20c54918b3e11d2a47c2510ee2193aa46c76f07321f12a45c06b087d52260af8569088e03640e98821104622949618895030612040a2853126164adaa43c057014151de3af9476a90b057ca41c0d9120552063df87bd07021b540ec848328ff225441140a980be02a2a3ed3a70b49510e2b19442a8f7060ca3cc5350ef151de36b87a8a8eb471c226846ea8e711fca38c58b0f5151be2c787aaa8db2044a35d211250e4c3e98791b88a6f14dc8f9841ca8d31f243c494678ede51961cb87bea8c71d4c0a59334a8c315ac2e746e38c0a11443718494a8bf22c4466545d8ebe1ea2a2dd27b26324f9aa2cd43d1d024e42a2bc03b0141515637e8498a8a720844498902a8a350f474093e6a89f14cc0c3544d807e11daa25c0572893028401d81caa88f1d7c3d552478e96) (q (ReplayFast.packedGroup 6 0xacc15b9164a083410487a82c121c550562ab9414a70f203c45f52958aae4a5294bd2970a8a14fc3e587890b72516cb1b8227270e0f1c1e185a50a3a1f2cb2456378f961e24b1b85b9252e14fc2a2945b2c964e1c4b6964d84460b22b25c3c70786169428e964983860ee2b22c5a92c7558de14e9645270e1e243e587c1252e1e7cb1b82272065591e26585ceac8b0a743c487cb0f824a5c3cf96370d26008414d9032ac87085497956419d660a9c758563fa0d63c6415a90e6a06f0b0c81b563d87260ddab1bc6930c5258dc91f4f0385463c0a905c75724164abaac5d58b0ef940ae132902aac77158432e93950b8544ce8689057056e44ca011c023004a4c5ab1cc629028158de0088013262d58d698791a8ac6715ac938463f8c7e1dcab18c439050210eab17c1f725f958b62b085c2ac574efc3cf56298d7e1d5c3cd56278afa1702b12c6792af9588e2d485c0ac4316a425d85c0ac3f158c26180750b8e4b14a1e561d916e46ca004c009079d586e39d848f0e6558661128223050d585e3288afaab0b0104022851caab3059c3b1856107125614a00d5590b854bb63cf93bf0f394b8e45292c325c546ae2b084c128024bb20bac56d256a46ac3a5814502e9585610e82210679584e9ab8718ac23566445a560f8ada55f2b06c58508fd582e1fd843a883f15a432d8075030e4db420f56098ad2060aa9fc5692a7d4b8e2b492e327cd581e2c5847eab030f2420f52e3a48e060a0bac7632b0105c60b8941b237606e40f6815902ea4b8ab02c4ed0cf21102b01c77926321ea2b00c4f92bfa13daaffc453004d57f62b691aaabf71a5c22b55f98ca21df2afbc5f10cf557d60ac81ccabab0214ae1c0ed02514efe3c4939f277d56fe12582e4ab5f4c5c3e1554d81ce03b4013531b837a06ec048c091010a009a454c4e10261112695d83f58f7e4c6c3e0404f8b0a111c22488a31152013c1fa55458ac6170aa16d109022a3cca8eec5eb062d3d8604d812e83df07fc0f74f5f8796169c8ee886328592ce62cf846e95f715042a7843e914311bc2cf935489fb55149f640ef87fe03bc24b43939ebe0e4c1b895bf09fa3d8457d87530b4e052c289866b11ea22843f6947a95f70e4c7b085a71ebe1d4c1b895bf09fa0dac59c87cb0fa62bec3bc88f511fa19ac955850f0b820f2458484bb095e131c5808b032566281259ccb391ec20dc47af839306d6516cad74b399ec20dc47af839316720dacaa683912b5f2bec99c554d875a0eacaea4fdf8bf21d627eec09b1fbd3ec63af959a9ec32ce4aa68f609eb70c7c19d4f599eb63d64191831f1f693d6e7ad8fdd06523ec2aa6c3ab03993d861b58f5f06e256fc1c98b392b5e2dbcaa684fd2b864c2c7b055c391e623f490892ab0b86160462c8b7b2372332aad7c7cb28b555363ad92972b1d3d8627e92ad2b1e1de47b083b127b71e7498ac5a303953d860e38f6103760c9c19683151fb9499e98a85c29ebf33241c98b3906e20dac5858c5f16de05840a585a70aae3d7c1d583b124ce060ca2d88112b5e553442b8f9f06420cea7afc1c72b86052c7af816102964f6c1908f5a872756fc1c98cceaac713b40984393ab7e0dc458395bf16720dc41b595f707262e745b7c1f7283505c60b891ba87270e4c1d68b6f2be90e4e0a583932bf23d840fb8b7c9ec33d84a0d956296df05740b08b6f03ee46eaafcc3ab1ec50e4ea2d839316f957de1b895bf09fa0dac0e7815f198a1d4c0a592670306160440895f524224eac1c0945b2ac557d61d694630eb64a5cac455f384160ee2af8d25d0b8557be368879eabdb1b4423a55eb8cce01f4af4c7f511a1579e24784f6abcb128caf1c447090557863a59334abbf1b1c3cf55bf841e56faaeec59f0f81576e36b87aea57b4af4408542982ea50a293cc4b7088e0fbc93c55d981e207b2aebc4d90ba93e3618e8f8cabab052c7b141ef871e03c40f7481d903a1df2ae9c78b062d574636a87bcaad71a94ab545378b5e0fbc29b55cf8cb64092ae6c4e50ba9175e2b884e90bad572e08181eca6934d2428755c987de32eaae3c5f90da557160dd84570b49570e0dd8314ab8306ec0e355bf967207327accf5f063a3d62adec753081156de1c883b8a547059c95193eca9470fbca51558385360b6c3c887c4a61f20b43fe4fdf8cf213b421e4b3986e205141b58fdf07560ec410781f728b6558c98795b72b062ce498755bb8d8e0b3aab1d56318be56be66b83891701558ead784fd2ac54e2e2d3815f271556be3b195af19a256e699c8ccaab5f1d8c1c48b3926722dea819d0332b7256bc85282bf1db556e614f82b505663b82ad7c2a705523bc2819d5af207e3b141569032ab5f56bc76182b9206d56be15182a11d9105ee09c817aa15f43bc77f82ad215d4f3600593ccaa570104808c62d247d3f7e80892fd1fbe1f541dc5527801a00740ad545ba55a1e2494b879f0e7e549a7efc371028a0dac7ef930f999e317c66485572b5e54ac5854fdf86e240441dc87cb06d6516c1b592a5028a15847ef930f2ac54cce2d39332aac731843af95b8a61f15843b187792b3623cc6659211250e4c3c5bd552baac6060a7efc74b0ac21d4cac78ccb2b722dec1c48fdea8b7051459cd5891672316c5838cc516fa33443a9952b28b513f62b08b38881313f4204889b114219ac45187ed11ea) (ReplayFast.packedGroup 6 0x590a9a8c56d26a103ae0fa80eaabff126c24c83ff2bfd5be60dc81f3038d5bde34184fb2031496e281925aadeb12a41f7847eade7140c248c5a501721242b78c20d23e15ba602e8425080524162238904abb3111cb3553f99fd20e847e5529783ea06e4aec43b7841607344a88013004a056c1db894f8faa58ca1dbc3b707230e4494b43b78786082c0098951004a17fc18d81c9036258bc99083c70bda5ba4b6f92b308e21b4424f923f129e5bc43cc83b7126a0e044df93ab0ac64fe24a7c5f50bf61bfc4ab895d129e1b5c83056f18bfe0094b77c31b1ba15ba61e1820b039a004c4a8802502b607240d881452c5e4c84b7483bb07661e641c092af129a15542b689352756057c41092c3030201acb76c13102525bae07a84f0add3082c0099321078e0f142f696e905960b3c1d982d905ae237424e812d0252026c27856e98bda004cb73d23f0bf6008414d903312dd5b861e183c50bea17b42b696e092a30f0cb2685ff0bda1d64105895103995b768af913f0656417ab54c53f06c94a562fa85ed0d0238dc33e495987860f1c273847092a35b9c0a282070786593400985ed247e2374b548371012e0eec1d9813102520e3c24f872f01ea1b443ea84f1265605740e48381036226fc4a896dd252a27da4a8c951282e2562b73c5ff004a0c6c1038dd0ad53004c2f682cb059e23741b880972d520eca9d6c3c3078e4eb2b72c56b255d5b8e1e383c509b203d424b56e1887210ec04d867c92f725ec4c686d713093d5e32d8f56adbf0f0c1e38474923f0f0c1e3849f097611bc48f519b878659342ff85ed0392168c3ac87a0a3334664881870723355b764dd94178ac2505ab6dc4e108e15b1e2d181c69eaf1b5c06c8f56ac970724845c5a30f3d40be2d4964a9c6f13b4b6348c39c3e422c461902f04ce38dab6cc3c3078a15d421f56d78f565b5629a81d4ada7168c10581c6ada308ac15582c1054d5b3e1c583b8ad9b16e428283c52d8b1dbcb62556587860f1cab2564d8ade5932b65c7890b725b261e3850503721692b08c5a90946111cb089546ad8f0f0c1e280990aea10ea845ce1f1c9a411c12e908aad8b05bc2a95295a52a0752830d12120c20c748a040e981d2114c24b56c389b208342ea51bf89a646fab60c51907d15afe2b992f0ad7b16dc2da96bd2d7e30ec2568c28ad7f12c42618c24ad7b16dc2da8a49148a12a452052d1a7f207626dfc57f0b1e4b426c6c3891801362630f86809b0336246c082b3058236fa6c0cd8105763632b5dca7b19d212e466f552d810a54b2b5cc6e90dca1812b5bc46d24755ad61248364ad671f643ce56b184920e72929c05124a5230610e88c0ad5f016c04f56ad844e0a6c2fd80269b13373c6db82b71b115aae1c38b0cad530b5c09456a79b165a1e5d88d53ad0e35646ae82b31aa55a1eb438d8105723622b52c269056a2ec2b43c2b5057e36daa9ec4a92cbd38862b28e20a75f188c13f8e95807a08e26a5c2791a9536ee3fa882e9b6717c43694d9585463a526c9c2952a7936163ce96870f4135ee6d98d9504b636126a5c64300b6095a6a3c15f275d35166a28d931a9609746c04d459a8e096c1308d449a8f351c1338d7a9b2f1a1c3574d8b9b76362c6bd82691b2d362e131825b1b1536ee6c08dbb04be364ab51c5952bbd5a86202845909e15a7e1c3838516c95a763ff9260ad371ffc062569987122dcab4bc04d2d115a56415884b060d02ce0598292ad271a3414956918e1618cc333568f80a25a22b46c38717955a2e0288244ad1318e412256878d8e1f62b42c0510c6e0912aa3c5572a8d5a0e3339681915a20eab3fca31094628ba19cc57324e10cde19c8535066d59f601a83cd244a031ab3dc02f2351487630a9679243a1aba74ac0af1d2959e601991a8acef10b491d4e958d1a0c1c74a8292aceb0144b3a40c9860e20dc06456758c6e494e1839253048959ce05782929f1359cc7c48329209d59ce18f831d1ed107fe1c781feace3081c0e6566f8ae6084c967566d81b212c49fc81d6acd70fbc254848083ff07fcaec56698aa21ef416f87be9a23344468484a91a41341625d8d04accf12942558d069a0b12bc2608d049a23128c25a8d10accb048c27d56638866188401f83e8acc30824a4f413b827602d4013565f8abe171a464c6091191597658792b5162153be2b2865b29dd596e36b92790ece52c2b2cc56f011e055c0d356579de240fc16190eaacab00fc310843307cd594e8a990d90e224542b28c6990c520b1c36950278cba196c5ef5021a04e3f5c3889020ac9f0b1cb1c56038ebe580ab26c1550a39398682e8e6104ba4242815c5612056171ab09d357117140aeb0988b89ebf089cb264e2f8c4e18ac3d14e21896a3d7a70fce2104d2098c1368e1e9c433884135825f1c5d3b5676a964f21e138868158e20ac9f413415f8f00a707412c15f8efe9dab3b5483982b51e453b5615982b91da93b3e767906d1e360ad48744ecfa7063be41598ecea7070afc15c9046a07310141e64bb397624e0c5d98c4aa06f00ec05242aba07240dc77082ab1d9140de1589036a0733c7483782a9217d0a9e15382ad057e40e2153cee7054e3b42b25c56109765632b24c991132a4c5a92bc71f24ad58de3c4879ea8b7064c04f50f58032006c98b507783861692820d04121ea41dc15d9066a1eb)))) (q (q (ReplayFast.packedGroup 6 0x4ac695897c515dd58ae3c4962aaf8b15b4913874b02be16a42b085c3116e4b0c45288b326d2484452884bd030e1de43bb806b0a621944abe948518ad4ac657787d325625f0e3a593daa56316a42b085c3116a19ac62c814b2b5904be0af978f116622dc90892c303a60344958812e8d6f1adc302522f8a7e48babdbcb69156e5edc50957c1896a12f452a57b780ea5edabdfc38b0765364e1768d9305d55ef606882ecaa2b01acbc647cf871a1f3ca8a57bba73e1e7abdcc8b72586220c45291b1292651e2bdbc5610b5212d42e088b711060f2c20c853323615ed6ab992e494132824b178c9aaf67128c6794c8d8ebe3232bd8c75323bd5ebe2b085c3116e2294961947aaf5b0814abb9370ae535ca467055f18ac216a4af84a099412326abd5c6272b655ea63b18778af4f0f2c8ca57a580b6028a8efc4b50796477c2e057a38ebe57c2074c3f7252203a448357a1893212741fb84faaf3f05149bd579daeee331a5b8d23b0a4528265b88a08af2312d45444b7196e2081c1b6932f2f223332bcdc8a52e655e462d49791028a59c2bc8c5610b8622d433593f1198d2dc6bc88ba516e216a42b087630b8622dc45293390ef22e7cbcbc74b26195e46666979107223352bcac38b2f2d28265048b7eaf1b0daca034a0996125e345048b092f2a3332bccc569030e1df4035865105115e5e10583b2af2b5e3c45b92c3114a057c2b493312c125ddc0a28cd50ebe1de4663874b244d5e4e0a281ca941328245bf578d999a5e3cbc88cd5255a1d2cbc65791aab23172bc5cdbf0f5528265048b092f164ab43a5978d199a5e3e2d49544af1b22dc45293e718b95e2e6548ccd02be15a42d484b52cbe46c445b807525865e2c9bd820b26595e2e557955914b528265048b09195233342b484b52cbe5e2645b9787a5865e16996937aa2774b14aa24a09a662116410584fb19522c240af85692276282403a8187258622dcb2f8ccca27712d425c8aa6941315945538a09155e16a428d815f0ebe28dc933836b22755e0e0aa974f2f0338ac0d3577f8cb65432bbecccb195a5cae3a9972aaef7196c32e8a2caef30e0c630569fad3e2e0abbbd7150a6a4ef2bbac57109a249baae8c86910d622949ab87790e321d6cae857739fd217348a45771870e242429591f6aedf062417a8bb0aedb4df43be576ba2c23f2abb4c2fd05ee2ec2989c15f0ebe0e1c9899763a4224a1cbb1576586fa0bd41d454518706057ca2893e711e623fc908886f2ec95d9e08781d8a4ef0e1c909858f24ed5d960ec810f074d49ee0b08183254620442c7928724f553c62bf94f0a627219498983a2a77b16ac9de559982a2056401353138ad24c4a484c75f070e0e9c90188650b1e2422405c44701b2074c08e85812b32202abb1c3872ec3511c2c793aa8d531aa435388a6aebf3f34baed0f10b9a439abadd1850b9a45da8b0d0d90b9a43828a9d1610b9a454abacd211250e075c2c79446aeaf15a43be4d478ad2351aa01c7c928055d56376839705d931ae3b1875f18d55d4e1248907052a0b92b0cc1bd039157161e285050aa5007600e85092b894f8e2f785f70cf658620a7c56f029e4f8aa10c55b28415d46ba891110e5a445aba8c7310e5e442aba7d64d0ade508c95454bf8a8252faba6c0ed04a65b622bcc53f0aa21dbc2bc4eff9dfe1434753574b82d2050aa73c53f29cd5d260b68068a9a703b41fd94d2ae8f17bc2fb95b32e8d4dc62ba809926e253b2ba3c67d15f55d161e58661232d114e0de8453017d5d0e5ef8bfb2e831d7c9a4573f845208941b2573d8b460722b54c16f2d5206b2b9dd0e521de14347bf536f8a7a4dbab6cc3fb00d14a5604c92952db15ce6220843b0c420faab9bc15513e227cc9394bb98aea069c0d4809d06e529665dc82fb14b15cd60dd8229063217fc8f157338ab64c7a9dac5752c9a055421681a6953712fc25d84a515354dae36b80810e36149c9da88e68fd7578c3f5871a81031d7c9b5407f80fe000404047778eee14a43bf57318ebe5cbe36b87af25fe578ab95c5ab0ab65caab96c7530ab60bf432e9359a6b253d2b95c65b07965086a10877eacb35934954965928455ca63b19348ae4f05bc04b836f0359585e1e49616ae4b0e5c3b7816f06de502ab91c0fb112d5c860b6808b034d5c7e0aa81cca69315942d583cb0ea64d2294fd2710a7e4a7a7efc5e91fbd511626a9444957f12d455d849f0976128c5628abf01ea5c7637791d6ae371e243df83f50a7e482ab8cd2cd03915c5e2b884d10ba15c562b4814b2b295c4e07a86fd09355c46538838514a13d8636b84a50e311f762768f608e7b1cf43ee8244ae1f16c494388a30b0e511a0f4c4d90ba214f42a084970b4207a2b86c5ab2b215c2e32e865b159d5c260e486c727495c1e04d9562a43b0b0c90e56498ede5922b3ac20524f9594e1319674a2b34564b294fb18ac23ec2ac1c0b72b0555b63e8956cae0b15a49ba54518ad2514246cc1f511b15c0e2b494f4a8b315a4a2c48158ab220529fec55f27f95a661c29698ae030a8cb394d119a0a3442b33c4af2ccd5b0630f8132a8b700eca2d54158b4e5052a1ec56927211f9e2b4943c877f0efc3f352578c565b02117c63d24ad07ae0bb81ea8437086c11748c7806a231ab7fd211275550be2ab85a7285d5bf62b5851cadf7082419c56438ae6) (q (ReplayFast.packedGroup 6 0x5f2c8d683c323c6241c127808d06ca5b643ad80d12a0d5f2e38084fb07ce456428e82750a7e15041b256ff8ad21de4b7f88f29a270a2c141864323912da63cc8d1316d15f26039865d28b15f1e32e8bdca6334c6497757c384a60da2be0c71d26ae205a1b0c65d0efa0d8447e57b9861e0902245c48b0b495ede1679619044657540135081863a4202bd8d5d525c95e8e14a9598a2ab1c0422c84fb2a464552bb3c04102b55b4e3af815f27615b3e0af9334ac570364240562382be1d7c99a561594e20e2452855f380ae027a646c763191957c612495d386be0d9c0b9831aaa6b094c1b355298dfa13daa91c4b72a454f2e0af93caaa0f15a40af87792a0e076a1a9c35506a6154aa91c4bf150d510612482e49a27189431385229907156c2b28d1293430fec22047cf8ada589219ec74b282901be03787cf13420514641833ca4f7556458652518946588a641c1672f1e4b14b0449a1960e1f3c2b4806f028a320c4d08cd09907059c3b1952926692cde2b489a0958318a491f49a1871249ea3e7c06f13422b045778a0900de26845608ae70fa60dac3e7875f028a565c5829441166d1f3e3e78b0c958315840a2978f116e4b0c9bd49a3a4a2009a4d0cb0700de2824a9193311346268456097771905548e0af814518b633441c5875f2eee1f4c99a8cc52aa251063a581510f461e7436396390f165102a8ac62d11b9510618d913495b31f4caf943619cee4dea037c06f16fa0d840378ad914112dc69138b70a5b72084a9a52b1a5865c12870c3ff09392da691383e70a452b6658381670ec615a44df89bd0fa65c546628ac119a20e2493d953706760c7c8b4914507570eac8024ac18fa658ac9564ab7847e5e621b0c06f16fa01bc583806f1412316c3e78b6b02be15a4668875f2e2a29ac66287d3156e329c913874b0ef20d8447988fd178a484473b836b2aa2061c87083812ecd2ade2b480752762061c5e287ed06d623fc8a28f9d065a1de2509d3150f3d283665386611789251e2db83f724b5161633085ab07965082280c75f27610d862b48a6b19a20d84b8244ffae46126c097c101004d01be50484590b52158409783330ec601bc27f8501157612d449285c1158222dc45287790e96251a280c5610b5254143bc97330e962ada27fc5610b5216142808a0d0b8222dc45284ff27cd283625a8b748a0316140b087630666158422c8ad9116e22949f3874b0a02251e291923b0fa61e74ae991348b0b05843b183330ac21404913874b142514062b085a92c7a1f4c933914480df04bc504806f067913fe3a58a0c867b15842d485c30ec615842d488b7128e2294a94877880df2da42b0978f116e4b0c9bd87e7005a22949f3874b287a1d8c0b388b310ae585445a8863242216a4a0085ad256212d4037840d0826228c2c4858509fe14040e9846701560c9c3ef833d106a2302958d2ad19592da6bc788b7114a4f9c3a58333244e58f42b0978f116e4b0c9bd88a527ce1f4c196914495b3588c8d984b514312ade9138ac0943f16a42e14a138b52548a506c7d32da61e724a3d4011619248eb5c8734825f248c55c8923141204bc4a485610b52283450984b50b8222dc45292c30f9e251c3bc874b0fa64f6a4a3c561128d284e2b08a190fa64cc48d98b8f116e1d7c45297c30ef128362b085a916d2284cbe097b7236601d4bdc8b6c928f14d43af92f7144d248e504812f12462bbc5b58aff0fa65f0c2d48561096a170445b8883114a2cdc2b087cf071628343e992db2aa22b62492c5610b525ec2491c9491412248cbc788b7258622cc943815f025e15842d481870f9e249428d807514e21d7cbc5894714512496531978f116e4b0c459928702be5c14492875f2f162ef44a3c3812f8d24960af970517ca0dac5734923825e25240af85a92f8246c43eecc5300ea2942097c12f0fba2adc49289230fa6251cab992272562082c50f52b18e964cc455fcac90ebe15842d48a01097a56324a3d331159216a456089470ebe15842e0979b116d251e25e8abf14011f7609787dd128e2dae105956a943f2a840e392e50772165c0bc83fb069a496a4a3c947244e4cc43a585610b525e8c2b085a9144e12f48d988b7114a1de43bb85350ca254848d8951516a5251e4a38949841607324a3d331128e12f4a218b7a928f289c50f89418ebe5c523eec94712922504509820b256255cc55092e506ee03b43ee49418ac216a425e91b3288622cc45a88b716da4da443188a5258615b491391ad0e960f243bc87770a6a14c4328818700d655f4a208b6a825f2504105812f2ad71f4cb67429f853e3eea097c94109da2bbc1058561038e06c409752b1ac7a2a86105932092834ac4be4856d244e46b43a583c307920f64550875512822cde3af95f092834cc43e985610b5228344a085c3097a22cc45b921126d22294b5c87790eee14d4298865129061ce42698b3695431d2c2b085a902be5e3c45988b5116e48449b48863114a4b0c0c387790eee01ac298875f0ca255f43e993312f962a8422384a327e655ac23257cba662057c25e9705290a2b9c1b58bf4af934ac4be497cb0ebe5f3699c8b04af974cc4586571d89a65c72be4d78f116e4b0c452815f25621584be4875f2776061c3be8a6900d601cc328978d17855f260af93bd2662332abe3c7d32aa15f1603586512f19) (ReplayFast.packedGroup 6 0x188414555b7841e56dcb7f92f30faa54d42b8839308b256840538acb140a2bfc03b8e8307962c12b7fc45926525bc459d8b230faa54d4ad0839315aa1a0cba255b7841e1164a9a83932b6e4bcc3ea8571014e56841c996ff2dba29a4b0a8a62adff28a4b77ce1d00ea2ef2b6ec0731c3958561e580791d05571e0538e1cab6f54d41c9820f08b24ca4b7887d52b4256dcae3875f2e2a331aae3c68317fa3474ba28d3eab4338bc1f15535841e541e3ea83baa55b229496d8c5aa2bf1d4c0a595a129e9456602088dc9b07360c5835133aa6e0e2419d4f958ef223cc908928728de4eaa6c1c22f1b05386e0398d469b075ddc6624b3f83760c6259bc753198926060208ac0845f420411743b585fe436a1b1c13d063508be1cf81cf00de2cfc105822f0e9611641b192ad0f461e841d883af0b461e2c0e5814502b2054459b831b06be09248ac82cf2dba1aac60d4363967e08bc3a5836307624ab43ce85a30f16072c0a2815902a22cdc18d913506d6382a1b1cb3f045e1d2c22c92ad06c6051459b838b255a051459b81c302b20ed43ca89810d9a360c46e82c72265360e1648145166e070c0a88159137a140c14a8e1b1b060d7c2d282d305aa0f1c6c94e1b82a2056418d85ff0e8a5664483953493030564560898086c708bc3a58459167e4ab410592b7244e2dc429e853f0a82072c2d1879d075e0d8c46f8b3686c716841cf81cf00de1c0422c84fb06c60d9c70d82c905a6125c54d88df1f292cfe59f822f0e96457a59fc22f0e9607340a292ad166e08bc3a581cd02b2541c1b58e0b167e0eb41a09134967f08bc3a58b3f137a0e7c0e7806f039a05440ac950706d6382cb0a95c72dee5864acc89070d9a094cb778368adef1dc43b591c4addf094c0ac8e0b02a21c0422c831b068e17cc33e81c90b2e464481380a7118628d425f96f6ab8f5edc0e6515fae7a1e8259fd507167e26f4afa89bf25ca57541bb4b3fabea541c117874b073e073c037845906d6457c1b595f5255a1a947058949028a0544ae397190d9a0b241d682272c2a4b9412980ed05da04b409486d5093e01ac04383e7204e4abc38b855511de23a473b88a520821df43af8b3eac2b17fcb7755c7abea1c044df95c725ca00541c5825301da0bb417286930535571e2f785fd0da5541e1d9822f0e964ab40e6814507162cde5838cd1166e316a8acc8dd26a245628c6c78d053508be1179081841e253a7cbc56b256e508cb7e49a3885a38ac1f3422f87223e5c0a2839f039e01bc117908113460dacb0a49a39f2e05144d19081ab125b3c58350418ad2057c0c249a398820e2c820822f1f2e05440ac839f039e01bc1d9908113460b2a840cc1b0d56420488a82f914d54206a958793130141066208f9708b20e7c0e7806f20821b340ac879521020b1c46e838b231946461fd925aa31b0ecc0e1913384925f2c2a5854906cd42067cb8459073e073c037822f20820e2c0a881590592268e11382952c2a09241af831b0bfe1d144d150419882054438090230636056456087950f3226046e850238bd6571a4c0c5030386306c8198d5324361692117c98104163e5c0ac839f039e01bc3808459045e5f54952958906ee408c82081c9059e06c413d812901a2541c5835041a0820eb43d1952b18361aac899908123094106bea90412a5609f48c890f70e224632811c3772faa082c81195d5137e3d7c972502384162b0481191350eae1b4c2fe85fb0d261a64b7f92e4a0470eb43cc912f22ce0c7483c422f93023e5c0ac839f039e01bc1b5915f06d6082c0a881591c165f5c0e482c9044e0e2c1dc8799045e17fc9028dd0845f4b9407681291b26021c117902720455f5e1b5820b2f6f306c0ac8e0b039240cc0de952d8d320a6a4c0cf97073e073c03797dd02b226048afd7df046a5f5a4c0c3b7041605440ac97b71302450c86f915f0576306a4c0c1592a5654b44c057e18416592abefc20b03920b3c2d195150f412606972822720662602beec3b7041605641dd87992f2a4a948a191232fba382cbed57dda1be5f74b0c95d51ebe5662beed14303923c54aea81bd05722604acc57db863a418a70dce851c3648128acc70122b13e5e1c88f96afb34a1ca2357d798362f14355822d05e64122820d7d52082306abeaccd10712316a7cbc39f039e01bc4a48f972c295f4e90281caac2b2c1c0af856914d654745e24f979f2e25241b59589039a0ec4583856902be1de447988fd242239dc0c381cb03624eac0e99615021e042478057d1849a1812be5c2e72de60b92b7fc0ed04960ba27cbc3911f2d3e763e596369f2f0e7c0e7806f08b22524b7f97d51f3a1d5c7cb8701059e08f48d6915989f61a0c8ac4f97873e073c037814118361aac7cb4f9d8eaa1e648a28f9d03964814be856ff88b225240e6839f039e01bcbe997d703960b3c2d1823104661e7c1d78b71039606ec91081b12f96562458396ff2c2a15a40af877911e623f49088e7703a6061c08781091ddd5f2e111835f2f96093c8d683c324553e5e7cb913f0652417abebd7d3073e073c0378c1b0d56072c2d181bb0f4248847cb913f063e447abe9c949073e073c03781cb0b4606ecbe987992fab489c8aa57d38f3a48847ce91452fa30c7c89250659f3a45141949064af9f434c18f90c6adff06c4be795892dfd5f3e11181bd0362))) (q (ReplayFast.packedGroup 6 0x4bc466a51538b564c7237dc6d72bc6226444a8827121e074c2c7945c8deb1944035977489ff269c4d4815f0ad216d427f8c9f0f921e24adb8a612eee325c281856b2c66518490593a9093e326c20f938f1922134464a8447291203640d894810b4a1dbc98b83750d2e454a27fc5690ebe5c5464b856b2fc629849d48c9b097e13fc64a86d729120364af1858f294913fe0af85690ad65f8c9d48c9b14c212fc20f8c912ae64d44281875f134e26a42da971709a21bec37a92af256e1e841e4814502a2070c35281830b4a20444098445250e218c23284ff0afe52aa37ac4d10ebe269c4d4815f0ad21d2c3aa87792a3a23f45dd8e77030e01acbba952f08a21bd4a7c46fb934e26a42cf93a70df653e29d4ca6126ce1f4464894610972135c9d457e38ebe5bc410693e11922174464d84d925de3254b61c8f326d249e2adbc7890f9215a4b78820d2fc65b0c46b96330baa14fc24f87bd0daa600c9c798052b6e5cac66d580599ba33bc32d844711d1600e67c95b719e560061e584b9202e17248ca57ffa6a219c49d39573244e2da43aa952f08a21bd414b86a2affb1fec3f857fb841a0732be0d7050cba5f02bfcc869074d5fde3b783970f893e562b4875f070e3e5227fc3f709fd5fd6bbb8a68aa9f1f34aa757f3a62629c28ecc0d10daa4762935d01524d640629dccd472772205a5c6c7cd0dd6135c6e28b8d0b9d1b8637087cd0f795fc6483876f23215fbe3e69308910f221c20e441f883e5fa4bf6c3c90e965b92bf5c3c908c95fa62b480750cb65f9e0c38e810eed4ea60af8a611922325403a80d907de4ea2bf2c4d9236d5f8e3e692f4afbf187433d57dd8d8e1e82bebc76b2d715f561c3838319155eee460804d10655ee61e483cb1fba31babdbc5a103955dee3ab92b6aec31d5c36687a0a85748449439760a59308bca158c99160e316c951c56902be1d8c1c1974707464a8c0d881cb028a582495e96cea547057c95193ed063e4b22ba3c7630ad221944348857114a4b0c19d93e7064e060ab76c7890f8e5716bdd9298a24b4a643e38769062e4492ab1c78925321f1c9cf879aa85708bc0e7845928563264583931319a21e243b78397296a1f1466686fd197a1294b76822f19322c1c9898cd1285652d4666876f0f120e5c3e286fd0de616e4bbb8cc50a061164ab181b10b4a124422b80bd28820dec5e282fd21a9558e3b78789072e1f1437e94b5199a08bc64c815f0ad226f44df845903aa480c41082fd25862f140c181452ac65712b9fc4d523ad5cde3c487c72bbd5bbe03f804d2f721fbab76c21909ee4022b6ec79f0f3a1d548e255c9837a1692a86c09b088150ae117940b07021e243b787c50dfa1b549ad85b9160e057c2b489bf137a333465e8447094a5ddc662950d028a056440d960914d620443f6936911fe120c9f980d107da14c41f7877d194e19749a8925b178a0924ba9923f285554361c0822f28164d6c66687890ede1f1437e8cbd094a111c58389bd137e1b542dc856908b2558cae495c5178a1974a8655c9894a26f44df822f1932073c10c8a6b27020c0406c8ca70cb61faaae2c249199a32f425284470daa50aca86c8e90d4a1aac1678c1aa857194432d82870136329a474c717285623a4298950cab6f111c2b497150ea6052c29895ad08fe564e44a889eaac72dc431695238eaa4a6aa67c777269a1c5aa05cc99070e33429f2c38318b54f8e03c8186a70355cc0e281bd23c6418e48391909f13450c194906292033e2482c911d06463e4a117c22f2c862402970c5ed0bea19f28f0c22311ba17b49f2519b8bea17fc3b995c4a32f17bc2fb867aa2ab17b42fa867aa2a356ac33d5027837a16740b7973f2b8a35349394901845e4e040aa890107220514ac48d129203240411782071a5b0db497049018f9608bc480836d2b124e040a281551a27565c662495182da5d1c9724901845e34b43e9839f14124e0468995630f96562448089510116081cb0c94ce92a3409c3419154920325440418901003e533a696cd13045e081c9c0839f0fa628243e584592ac607240de8d2d23c2409c34196ed22a1455622c915189f6548c8a84d13a7021f2c11782072ac656240e481bd1a260224a674d13845e1f2c9c09563040e07240de8d2d23c2344a696d58902da533a689c22f040e07240de87cb07664e041c08153029a465c1cf87d314124f8c68989bf23c6575469691549a274f8c0e487991a26466c31691e30eb2092ca0554cf828a533cb9b855b2b2534b601394bf049606b429e974901a2040454d87531a765cc469655639b0608baa73d61924e5533e3a99736a81717cc8fe5381ace208ba8cbc2072e3d457e2ad94ae9bcb162c2334d83840e5efa438c871029a0924698c36706be1dac18d487182de539ca0545378132558a117c22f1b0656dc29b87d5041e4bcc2b887011a625c2c4384d31872654d229bd5b7041e116429b92f30faa15c4ad095350726029c69896dd2ddd34c638086832ef6465c53483cb14c52fde02294ce8a6f5bc42b495b70e02083c22c87d52a6a5bfc2ea83b92d860e4c24f86831a6214dc9c0915f177914de3808683194a057c32d8de517ee14da698d3312c792fde0af85690b661d7cae4881c8a6f196c2b48bf71a6201e429b838b2b1d4e0632d9380adff0f9402181cc85170f941f1923b007e) (q (ReplayFast.packedGroup 6 0x316a4f9c20513e627c4bd84cffac9a0f0c67f4c6f98de1b8468c81551906051469d85ab0ea6144c33588f5141a1dda69dc6e11a3205546624c6f88b21b8468c815502a60f946418145040a34ec66295950ec631bc3e397b9202d34eeb9286e09a3323ac3704c6f98de5cac6444d1389da1f1c21e95b323ce1afc3cd4b2387ee1354b9c428b96460a2c5354afb82de02741b791e485171b841178891051633443af83871a322bec0a28d1295f71f6404c8575040a073cb9093712f5a53b40d389bd073a05a47d489bf062a44c40e2832323c641ec13e804515f5346604c8575040a116471b84ed11da05140a995972e7227c468c48ed840a4dc433c88ec9a330fec972428b994e1b84102889105161d7c9a48cc4911f0dbca68428b88b234ec68c875307964d24447958906de0a2c7f54cffa3c659d2591c22f14f633fc11786e1112233dc3af88eb028a565a475c20503992246102971e911f10142d583cb2e861984a1046e1845e4b2444886e12902106c44787c9164623ac57f85712482173c24f8b09060251a41ba91609647106ca4086e1111e2c8c5c68565160a16ac3a9926a96472c24b958b04911f2c8c44791f526ce2c343af838723220c04a2883a716625e6c43451918ebe2ccc8c88b3aa3eb2c9c58e8b1f0ebe0e1c8c8c0d92e665d644794b23911e23ac5918b0d160a1d7c1c3919111e65cca591cb27163e2c8c3af83872e660c048fa48eba6ce2bfa447cb0d2e822c12370c88f0dc2520420d8aff2fde1f24a30849f16120c04a3483752ed5223e20d948111d61b8457f9367111e1d7c1c38b0928a22c0a475c6e1083623ac3e4946109a22bfa475c41b29021b849bb8aff111e0e1c8c88865074e0c04584488f88362c32370c56b2902041c20d8459080a23ac37084f529121f242e746e18836520447584050fa2500c3c4962929361d2c3aa8b03126224d4447875b0dc1500e4758565080a2c343af83872806526c3a5888f0ef223fc43786f52eca2b8aa4dc7d10ad65b9495b879b02b25402a01c781288e2c0c48788951e7d23ae25c856526ee52243c487c929360c0432d88eb074e0e04a01879f0eb61a94bb6549ba6ee2c22a44cb090602196cbb88b0ca6ef1f4426b94609f2f1d2c3bb490582a2072a448c22f11224b22474c7e30ff9224620d8f97140a106cb78820d27c252243c487c925e258cc2ea853f0aaa127c3de86d515fe224432d8905088e0fbc474847f0d4a224c3cd88a526ed2416b958b3091232ccc59d844707de16ac1e5847f120a2244352866b29361e6aa44d6f108362bfc20d9488a94b230c5d85489a9122c343af92ef2d862c0a8ecc249050d46463af92872eb247643d74f979f2e106c5024f978836522410684d91f2e5bc422c8aff160a196c25b9190a9134f84584548188362bf2a29c57109a2173aa28c4bf28770364b974f8383b251fc7c1488f8aca3cfc4478778a7ff1dbc1cb954ea77f143c44f866b23e623d49ff53a98cba1dda98ed1f50ef11a863508456a4d72c1458183cb1e7e564c287520b914a51e28c8c3cb24d53e5e10697e49f07129c2404f3f8972111ca1d483f8cb650f21a2c3450aa520562b592b6901715c41fb84d108751f061e2883e8e3b0e04bfc46fb85ee0df41d446f58fa2577a206c40d10f513fe25f80d90df5107e2d5865b2b222054335853111ea4bba20dc4ff0836107cb7885710dea1f243c485cf0f3a1e7c24f874b0c4a1c7435287890f9215a418094512ba20e9c1c094030f821a4cb24471da54651a452846f58ae25bc40af97f3097e0c0448489cf13a61bd4951977718c2332c9a8871d0b9e13446618447291206c4405881ba74e5b72405c0d902be15a43b883f904aa072c0a2960910364b0c3f686d528a623fc32785312bf11c760af96f12fe60c0448497771996140c9518c610dea274c4e784bf0ae216d438e880b244e1e840a286a52dee5824be0881725862f2c9ab886904921c641d386d507020bb417380a92f45202ebbb8ccb0a06274c4e784bf0ae25bc40af85690b6a073c22c874b2a3a2f2c124975f2ed6202c661948901b206c42d28f831e7e17347a54f83aae602e422b8907020a1a848c8834d2f95202e2b883f709a258c48f397ff1f065dd4194827b20891c76ab993510f2a4e9c3b883f923da241c14a82ca883f106c380815f083e1f243c4879d0f3e1d2c312871d1f2e1e243e484592fea51843aa880b09e93e5e0af97e928a2235ea348c529017245c48d86f125461ef43b78a508e3b1a9410688d72c66175429f849f0f7a1b54a67865b2ff632940a2959e883f106c38e815f2fe612fc1808909195a107cbbe471d8836057c989871c8fbb23cc977471d841a15a422c8cad2efa196c25b95f5236e3e5c26c8145198658241f788170fda47cc47f84172fda1dfa37ac15f18425fcc06182f90d565d9425f886510d221ac90892c326ae202c745871d0dea330a20dc41b26ce4c4c66a92a32751106e905931308361f243c4879d0f3e4c7495187dd2e6e4ea6a348c5ca63b5fd448b891b277e29b220dd31d19aa273c4e98cad0fa21b1cbbb879f0f46332c3c5878d0eae15ac20d96b90c0a2f2c33787328fbb057c95193a92eca21a49618e8b28d21f729d4d46918014c760af931d2fe54e3e3af9276a63b32b461080752eca4d8c745520b841a4f84bce856b2626) (ReplayFast.packedGroup 6 0x1dfc551489f9bca08fc37082092e2e15cc2e8816f276a161444d83870ebe331ca288cba91371b8411f82092d7e1614665488d871231422c2c22f0b0a22346f2889b14ce346244dc6e1047e0824b8b91f1045e2cdc6f28585111a31ac44d8a531936314444f8c9494a74584529489f8712514244dc22f166e161464f488d8b0a1b8411f8573045e2234bf1888d0ebe1b840b78585047e15cc10485d12df608bc22c87d1113e13d423c9597028a06a41b7889b14cf5cac648489b8ea6226a44fc22f047e1b8410496fb0ae617442c2888d0fa2127cb8b95771936325453086d70ab62eec3a99190911b161459b86e1047e15cc10485d1045e1d4c4468a8109d65c9c2778ce32e56320a446c753166e08bc2c2855b0dc208fc2b982090ba2127c4468d03113e338cabb8bd929ea23d4335932d2b59223627484d719c633d41e58f3f2b261faa3bfc44705fa19749b545858ea6161459b855b0dc208fc2b982090ba2127c44685d314ce227c3bf875f070e1de44799211250e1eac2c791b918a51dfe3bf8c7494cf156c6468a66911b16142ad823f0dc20824b8b888d18de1d7c1c3877911e6484494387af0f561b5c2c791b918ad31be2c28b370efe3182446c6e1047e0824a4f85850efe31722c2c7530dc208fcb7d8b370ae608242e8888d09de13acb93868509b2156c24f8585113e31bc3af83870ef223cc94387af0dae328a637c89f0b56156c5f282fd0cba31bca1084631df116162ad85850ebe299e3bc88f50cd61fac1e58ca88b0b34742c28bfc911b1d4c7d4888d0dc208fc2b982090ba2127c44f8a631f522234370823f166e156c104971714e21d7c1c3877911e64a1c3d786d714cd3ea63a9888d06022cdc2858c7f1f525df263fc38718fd3ea6370823f04125c5cabb888d06022cdc2d5855b0ae6174424f8bcb1986197463794f501b2508447d8463101a0472446cde514da1b8411f8b371bca3ea43a9855b19aa0e1c4468ca89f530824abb87530ab633543af8387263a0bec5e34de58dc208fc3e896fa9a335ca46344c8399c216145ea4c6f85fa44c259bc23f0dc229663e496fa913f16ac1e5865b18dd226e5ea8cf30b0a1344670428b977a1974654423f8dc208fc3a5930d198a1d4c11fc23f20f61b84145876307061dfc65385650ef223cc662921127da06c499d477f8706320a145cc5b0dc2226c6f2823f05161b8412c8ca7141a12e42b2858500ee1dfc7d48cc48fd7156c2d5850e847f1b8459b823f051641ec17a83011136306cb9b8ccc847f1b84145907b0fd64f9444f8c5b1906059c3b1889b263a0e9c901852710ca06c44de89bf178a331469a921110ae0274ab98155197a076419f833b07ee1bf4b9180d1047e0c3452c4c8382ce1d8c2ad85ab295e34643bc4a59ae925d2c013489f8fd6226c145907b0dc20bec44f874b261a33143a593e5074e21a4452855b18b64e444de89bf0cba558c666489f85f64f941d38869114a2194908889f0eee316c32e8167199a076406880d9269632f23f5c6e114b21fac5e28cc502aa2bea3f5c28b20f60bec52c889b0ede1b842ba96cd02de16e44de8cc50a06593492d929107b20fb41fc8cbd2576036425384470902226443783a707021fac3e24a5991360a2c83d8c830dc11fae17d86d514b21bb437e8ccd0fd632f2641cc831bcb5c945e24c83990632263c497f699071b543768a592e5a33323f5c65d01b21faa44fc2fb074e320c434852b0a4e227a641c2fb074e4c7443485350a62227e4528d350eee197444f4a59894e12fc44fc6ed0dfa34ca44dccd10dc22cdc22c86e1051641ec52c822f2816379444d964d2476322417a8301183656ec666489b9906329c662888d89721d7c2d583cb0a1e226c44f888d24224a1cbac91f302121eac20c858f0a6607526f2c6e11bca2cde3a5930d166d37963af822f28162964145907b0dc2116463f8ca705f615945e287791a7623d4662866b22a5223644d889f250e22346f287aa9e9b3c0472881091e993226484816718b52966370857514b21d2c9548b3694b308bca05828b20f61b846448cd10aea296463f852b0a4e0c0417d8d35199a2f1465e8c8b813a5892644ccd120f61b84145822f281631fc18082fb199a322c5e24c7f8ebe2424295931c94b35f54ac4857514b231fc6444f838ee24f4a69ac0d9088e3e0a645c09d06de19e4a034c89afaa56243bc931d114a0c0464492db1a8131fe04e86792afa1de4479921118fe322c69a816701b2076263fc8a511e64b6cbac80d918fd2966bea9589020e1de498e88a505f6296496d8bfaa323197417f9358a2c31d7cb9988a525b544c6a7a865d26f941ee1178c989fd738ac0d54fa991f659348f995809a7715bc0aa974f1c56254268cc8f311fe215c437833b063e0e8a145c28b14d5344e31383e298df15949df495182de0dbc0d5428b92a20a2a4f9c20502aa4dc24f8c575040a0554ab9972119fd25463708c6f013215d4102822f08b227cc9b8929502aa054c4f883732656153cb9c84ed12a127c6370822f18de08144f9937102aa051404c845913e2156c2d587530a2619ac47a87770ca2344c5e294f51999344e3c48d1293e31dbc370816f18de08bc10289f326e205542ba8153029a16e44f881c92c3216743e0855293e71b8463782052aee224468c814502a627cc2ad95950ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x22a465940e791ae40a414f81cf01ce1f6447691e1873a404c71bc3872ef123b607394df0ac25eb4abb814524da332c5e18cc705fa1974bb840e7a9be23b48f092a51c6e02649bc80e701da49cc2f782232c51478647694df2aee054c71b857501324de4a8880e723c249cc11485ef2c5318043ac8dd0a6e321b42c09502853f235ca6f8789053e216c9b89577280e316462e8c550ea612ec9969414a6e315849b8814524da56de2b08bc32a9e331c62c84af2fee171c36a95b71171537e4f989f12aee216c4c853558f121f1c97d86c509ce4d542d084770c56537c0e255d18f8e1bb436284e70e6d40a646b90292ba158962b781552cb2584e0e285a125f5574665389ad135632b43af95592672314c652816f1f5215bcb2c502991ae1e2414f8ca71952158442d8c532ba25fdc32e82fd0daa1bf4a2885c71f93584c38d429f82fa041c38094b526b61f1c37692991fee3f64814857906e6066412c8e1d00fe1fbc3fa830f109e5a5c1838fc105a209c414f8fc8abf30e1c65655d198a65c945de55b7a6ae55f24d9c7d109de175246bc9b323e2235c57f559f845e2c6a46bc9b323e2235c2de822f19421394096813101a201ac8e848d787060e1c46b8cacab2b19e43ec53df82be480c1d381b110d20714961979e96430984b4b49b393664f7c5905593a8424beaac8d31319a14f7e11793dea80f026c45453df937e26f465984e1039207344549407279a4f7a54cc17915314eceacc922693672c844d9810710b62bbc9d996ab161a1d7c99c8b0526a255ccac887d91fee404c1bd834904b2026c7e096ef1c395646b83837b159623747e582ef2b762b729d9d3b32b222c2242dc561070655e4686832110b556463c485b9126224d43b797f70dfa2c0c25781cd2c32051464694171609563e80e87bb2011560612796d8aafb197417e871aaac70fdcb89551d810e54460bc974c93672c84899815f136654443ec8ff706f6026c4e989cf115232e49de8ccb2baa5ed2a88d70706f62f2c7e582ef18425c240e686c729ef0b3c951c0412a2926ce9d9856129ee171c24f95450b0246f4bc79511095e4a8c3c4815f2a9e5b84a8e814526f6204490881d301a226cc62a91db18ad26ce3c485b90ede5fdc37e89b32c323232aa7cc592a47294c65d551d8f124d4491395fd2dc21d5462a89af22c154463c489c7138632d466392a3256a4d4462e950d8eaa4582a7bc5612f1153b637d814b18315156a919226a7671f1c7fb970706f52c866538aff27662c8489994ed28aa32b2a76d787104151560af97892a8a5e3c2e385811942127ca2881d308960344a2a53b396424ecc65391bd116e4b0c9eb8afea7672c846538ca515fe4ecca71c49f2f12171a9d9d133195a538c3e387890d8a4bec9aa85a108ee07149d99256a9c7328465687c70f124b7480e84a319452c862b085691641536e36482cea9a305bcbc154cf80c2095a9b6c18526da4dfa44cc899104e074aa57c2810261526e1178cea903b15a43b1881ca913153429f86792a1952063b191aaa8f3196c3308bd4a8a3514426084a9197d514665184af195150ee04b8130a7bf16849ef91e2a5f3168497c54218b420722a0fd54d0251501e9f2813100ae04b2a01c23d08e94f962d091e307be11c29e9c0870251107e25b841ea50315a4bb19280a77f56c4a2353b581ce04a29bed4db08e14dae1c1816724054d7e27291b6a6b30924baa534b89ce11da995c8111d154b2662c95fd18a64aee26093f6a5530514ac3529589c617420c4c1892ede5da451b43a585ea0e92935c0790cc25f9a905c0d103ad47d6bb48fd2808f0f7c02351b987b6011e7159585008d464625094e2a2c34a6cbfb515384921dbc1cb8366a26715841c3875f02be5d8c6df8c839166320c8e551318cc21dda83dc3d32c99418e9e694569f5359d42b781552c9a06f40dd83df004e4c8ca7b4f3f87a615b43e08087087537963f196889a5f0f4cafe943f1919346668c8d090cc22faa68cc65d0cb62f6a68ac4cb0ba13236ab990632b31216e3b181670676216c955882519193436bd488f311fa48449558c8da382320e2c085c298eb1b242394c6f8ac256325eec869114a1dda5ecc7530eed2cde62a9725177d2a8e9af88fe95331dbcbe14a678a5651e2529c6fd2fed28ce25e877e913f3f6470e82671f75226e295920a8eff0364af146e185f60e9a2c2c373265513fe251941e847f1584abc422f8dc208fc104971f09fe16141178c9689ff1614370823f0ae608242e8849f1bca5afc27f971f0efe13646638ccb14a632923bfc6e1047e08242c284ff2e3e5afc6f2889e89ff1b8411f82090ae61dfc27f964d02aa55cc1e181c72e425cd48f182231eb113fe370823f04125c5c8f885730ba216143bf96bf1bca127cac7889b1466059c6658cbb09fe29a2519cc8718fa295c1c3943a9137563c69f8c85154634bc1c3816725b644cc69a938f114a149c19087788eff1b8411f82092d7e11642b9816f0efe5e0c6f2858511365c9c44fccc7194a196c44f489b8dc208fc10496bf08b215cc0b7877f2f0637942c285d1093e331c51984d91136332c529d5111975226e44d8d0d17ba345422382fd26d528ce44d889f94d20c04bb88cca9137196cbe3477f8dc205bc6f28585047e15cc10485d1093e47c4b8b9577276a226c44f8a331532) (q (ReplayFast.packedGroup 6 0x2c2432d8bf9045e2c045868b072ee2139414f900697f3196cb5585652a0a2c324afc6ad01ce257c66a865b17f208bc6688cb909ca46dc14f8ccb1842052c37d958710d12fe666a865b0aca16f456a87d9116e3fdc81288a52b0e09f43bb832f1f75207e2bc881e97df13042b293f6903f207c1178bef103e08bc3568bf906ea3fdc7e587c91c412fe640f822f0f121ab40738565080a1dbc7e48fd91f961f246598ccd27be196c75a83811fa61f14aea827d0c7a2fe47d797df05863f527e4c22f28d2388665995d5199a0bdc5fcc9bd137e306c0e481cd0da216848f1804308e9207e35680e717f2207c58491ab0ec62bba40fc789103e1014bfb86d50dfa2c24a28865b1f92597a40fc7890aca1014bfb86d50dfa388458494510cb6207cb2f500796120bdc56e4e21880a0e845848b0328a2196c17b8d7515ba2c043688fe71ffa09f41674bf981ce15940af8bf906ea3f2c71088a711ee05141d181c703760c547f4c31f1fb538861d08fe697f31e242b297f70dfa4cb4202937b2586514445b965e97df2c1c5808bd98f92573256ac4c10b8d28363bc86c191e64efc47e45798d5a1b0404b89b301ce15940e7857915aa502c1178a0d2b120e7470b8cd117b2105480484e719652f66956877c95ab15e44d995d1045e32ca2bcc6ad0d82039c0e7857915aa0e7471b80971c2e10140e6815502a62f642098415200e402427383e497b3404c805873128752b5636086ad141b223c1b7809702a6053412496a905120a0c91086752e1248fa2bcc6ad012e039c20287890f8e387494c875b0af2283480b804324ae54043cd4a0d8aca104420993952cbd1b0636086e7039e38dc1ce83751fd1257e0af840d03624a02453d5b526f6160489d46c18dce26cc3608cd126262c1a360c0e70dce1ab42b286c112be44cca6f83a3126224d41be88a715b92586227959892bf273c58689d302be229c47b8c2106fa0e8a360c381070e5aac0af82490d82127c27384db2cbe32e466188b31aea0fbc90893690daa5ef448146c182be1594202813100d63a2c96188b70b8e5e3c25486c0914f07240e696192b7657540dd92d68d830e1c4e789d319861b0465c47bd915e20ea373c7c71fee52d41ba46b18a3a508c95b46ad8dce1ac435680e70f7a2f14b37822f177d1ef63de965f116e22945e393fd0e964c343a98bc2903f2ff440f47bd89822f1a373c6b10dce26cc5e246e78dce1ac43de965917951ef6aac8bb48dcf1ab435880e70dce05bc5ec89b30e0215942028ad50cb2195450687bd2cbe22cc45b88bf250e229443783a707462f2c3af87af288e1de44af89610f021e143c1874b2c4a229c3d09709178623843628bb10db62efc15c8e208f7b127c4d98bd915aa19442b284a9096a1ef43af8bbf0d8a1cd436a87af121a22943bc874b0f42167c97d47bd97ea1ef45f74ad58aca2f14a828bca8f7b112c97d46e78d5a039c2dc87890f8e1dbc96e87bd0dce2b545fc90249aeb0fbcb2f88b326d253125fcc16f1fee2fe480e87230f3d2fe66ba8415081e387480b81a32dd2154a56ac40515a92f661c0838726b62f2a40fc8b3116e4844452938903a91ac607384050d621a0c5fc86ad01ce198481287d90b7a59bc1178cb92ee20bf465a46b197b22fe407386ad039e0e7471b87010cc2404c80587250e561cc4807900d20121ac4a8c8fce8d631a1c33085652a0a207c17784a9096a1b74b9186b097b326cc5fc80e70cc21ab45ec93712a325dc4668551993660bbca8c8c1aa6e319842b296ef103f207c9b883a6aa07540c43656ef82de101417796eeaa0b1d7c7f9877d0afe5412b77d625272e54660e697090d8e0b3c0a99514a72f30849dd8c189fe71d7c9cb4bd98d5a05bc4d98bf901ce1984202940b070e589466591bd17b222da7f8c041046936260e481cd0da216840a987a124ae11d256ac7c70f122b525fec1b103912fe60738661080a2fe43418bfd05fa3f4a5fec0e70cc210143418fef06e61dbc35696bf0f122ff4b8983812a312ff64e189c7199a1014a2897072cbe3ea445b8cc717b322945ec4bf98f121f1c8128ad5a4be1a0435f861f0f351ab63568ad515951ab656a86ad13665bbc0738bcb0ebe5d8c47992ef178d2b5607384050d5a26cc341866106f63fba206c15f0aca16cc3af9763070e472c47988112756161c3be8e8b081a2082356d6ef01ce101435687d90d06409432d866117fa2fe48998ad48d5b039c356837b1f962b2c5838ff70e02101433082ef1fde1cc4392872b1fda3fcc7f884a9096a1a1c35888d511561b6c3188add1b125c22356d6ef01ce0dec356926ba6262f2a356cff702be1c042b28661266e4ec49358fef0ec21c943958fcb1fe63fc417786870c221b64356972391622382b77c37b01ce3fdc3e396eeae2b471c3d05713872e402aa6ec4cf29b95c1e2788d1120315bbe202868306f63fbc32d8661178d235e3e38ff681cf039c46b91f12cde16f4b6ec22f19415b0e3ec8ff6aceb23cc2bf97d8acb31f1c98056498132053cb1493b5004d4de604c9378a9bf1584a6f563182ce0e0c0ec56298aea055c8dc54df90ca21b49dfd28725564efaa69c229044a0da2a44c6fd09e14de60b694d2a05304a409880d1093e1202476c65d0e35161627692990aa252242c2429f83921b44a7240e781ce08bc46b90290132) (ReplayFast.packedGroup 6 0x15bc2de8585080a53422c2c0e725ae1614073888f192616a41bc89f3162e2c8c0738c6b159a12ec2b085c1116e229481a4b23813213b4a1d857506e64dcc0d6854f2e72010c21d4b1793e60de42ba80990ac2039c0b781a7028a2c5c6768ce70ebe55a258bc9f306f202642ba816f034e0514073815316462c5c3af9597192d2c5e67d8cf50946505a4f9c37901ce27cc4ec89f093e7039c4f98379162e16a42b08acd0976170445b88a513e24c348f08996962f14dc1bc49f386f255dc4f9488f81ce32422c2c0e725ae0de40738585012e026466c85a9111e0dcc7fb87c7162e3fb2447c0e706f2161404c8cd90b52025c4ea8083011e52d467f8fec8b0b0de40738d7919b216147de888f18ca1d8c7f0933919cd3f864ec89db26f259227dec0e70b0a33ac1bc857513b22f3c9b9814519ee27c46734cf78ac2169c3a99325275116161bc8cf72aee16126bcc37901ce35e47de888f1fc23fbc0738acd097640a40a29417192d40a62b085a90976170445b88a506f2039c5dc90290ec6039c81ad733192d40a645b88a5116a19ac63387530fd6585c3bb4fef98c6338466e87630ea640ba7f0c0e706f235e47de888f162e0de40aa83790ade039c95b874b159a40bc3b1899713e12c5e6318ce10ec65e5c817488faaee5c9c4478ce10ade051458b941719b93ef66bc85a901ce3f847de8fec91db33e44768bd09f7b039c56685610b5212ec2e088b7114a22cc9b483790aea4dcc0a2941706f215d40738bd10cba054c3be8b230a623ef46774fed8ac22f346708cdd162e1d4c2e0924927513f861bc856f02aa4dca7dec44720513ede25d97b29af30de407394b50b0a324267bc7c7296a4c0266fc65d2721258622c930b2cb91b9e3c487c725091456270809b256a0f4c3aa843d0ce251d4a974409896e49e436b844707de224ca53858710f50de61bc80e7081214543738afd01ce16cc0af856912c25bc427291b71f79258638087d901ce32646bc94070ad2039c7f68c912d8e196c56a81452b0e22da373c0e715fa039c373841b19251b9e07392d70e021f6464984bb1fc2407228ac37901ce145457e80e70dce26cc64d46e781ce32640738d1925ba325c64d84e725f604c42c9859f010a269c4b045158dce4dc428a4bd999265ddc64b46e781ce417a204c3790dce3edc5ec84090a2b039c57e44099f6e501c2b4815f01ce1e247db85b90b663fb466f865b1fde33dc0a5875308121ddc29888f311ea23f49b4866b1cee144c28a90410afa0f2403592b3205233c27f7c9e513ce057c3c485b91fde127c2678cf12baa07340a2959926da01ac9da4fef93ca279c7f74fed8ad2057c7f6849f0b8e22cc45b921125864dec0c3814500d607140d894269fdb4b74073903519ba196c2609019295e3fb296ec5a702961d4cbd7503581ce269c4d48fee9f6f039c7db85bd201708bc6494fb781ce2bf407392d720163edc2b080e720693ede7f08fb6a55b09241414fe18ac2538a7dbc0e7255a08a411189d90b5212ec7f08fb706460c94bd752ad8e025b842b080e7255a12ec64952ad8b72171c7f688b706ea4b0c3b7937b028a4e02805c0e725ae158496e8b17898212ec66c46e786f2039c95686e72666402cae88b16a667574467e500ba80e15a4073933320164b762e388b7258615a4bc2500ba5ba402a999d35519f21d4c0a59332a5bb1e244ea89e909521f1c96e89dca017127c68c87890b723fbe4b08085026134664ac89ea92c3140c9f281c512c21692679c4a919e51b9e07386e715990fae31383ea959b2824675437986f2039c1bd8701159a16f4b78822f1a321f2464984e5259e46dc2aa8afd0b66057c7decc9f1922325c3af814b2b79346634195cd1a32456a566c37b0e025b0c1bd8acd01ce2eec64c87010cba3fbc34184e11fda12bcab18c94959b039c96b856101ce0dec3808fbd159a2c4432e85a909763fbc2e18fed0d0610d421588b7114a4ea43a58753255e2c527dec56101ce3ef48058bce9f7b158438080e70cba3fbc7de9035a65a40d27dec6830f1255cc9a888dd0cfa3ecc3b6863d0c861f147de838104ba229c70981452caa46b282fc5bd1366526a58ccb192ab22bc281ad37b258622dc4af91bd19cd0a7e0738cfd17a64b5c27386c525f60a7c23b921b182208f41168ec720be0ac481a437986f24e229dfc1450e965b3a9c4c0e7271226ccb788b1717aa340cb698ce0a7130dec0738afd1fee1f64ac9937181ce4b5c2b08c9320175e24bc748d7ade2402a1bcc0e726e20de446b8c9aa6e3039ca5a8c9aa5af08bc67452ad81ce16f44d987c92b9a526a940c4a32039495e7dd825b1f8147863a597a8a01f4f4443d4bdd89b2504a40fd25f0d5b5f7c8e4879a8af31d7caed40e7a01e08bc5ee86ad103e15e407381cf23c2495cb3787d928163fdc809836f0739495e65c8cb30ebe15cc9779727114a4b6c62a51e1845e3334b378cb4a01f2f74356881f0af2073c2de87d91fee0dbc8f04bdd903e15e407384050f125afc8078ccd0cb608bc4de89bf19663ea46c48cc518361d4c5ee86faa01f207c35680e70aca403c8d58ad50ec622dc45293fd0e964c343a9972518b1403e40f86ad0af2216c806d72518b9402e27281c90b424df2804c475200f010c92b4fc98fb24012710d4df0745257ebc7822e903f207c2bc80e712be))) (q (ReplayFast.packedGroup 6 0x3fb40e5450f8b4e143a3c2c30105ea302a0b1c24b2e91034e447885b111e034c102816322662bba069c0d302c71b9c63040d394a2223c1c381cf0b7a01bc10c86c50ac2058c99d8c59237a1d4c0694163870e15840d885a12cda11cc2668c5681a722cc06980d52eb1034e3af8701116622d445b9211250e5d6433588a5288e1ebc06880d901a61dd42c7857f0f0a1b5431986db03aa23840b1906b18fa266c4cf850f0a2600dc3ef488f80de4a14aac8c9f0f8e223a942c06f18a140d68f0930c9f7b112c26684729a8f0bd417d8bb08bdf1b2497c406f8b7a073c1cf82070bde1c040378d471f7a2c026a3d0352ab21d7c2de8207073e073c2f7870100de082c2b0815f1f7a1f4c62a8a6513be2efc03997051a8e20449618651250e22dc2e185c70afe127c3d486d50e7149e633c8438a3f305440ac89071a6141ae2259554a0834adc291853f0a820f7c1b38253245540d62de8207073e073c2f7870100de0e4465c8fbd8bde257e3e986c5250a25943d145ef840e257c584820712be082c2f785bd073e073c037815f0ebe29b468e8561196a25a48f88ca89a3b4b7466345ef82be16f4103839f039e257c0378391041615845578d2925ba34fc4b48d1d256a57f47cb874b028a34dcbd785810bdd3e5e22584c90b0925a6261807527f5257e4af82071f2e55644b48aee952f0364a5e49698ac225a426385c71f2e1d7c4af88b7114a081c1058931126a5f34817836b071609247de8a9715fe196c3ba874b245e4ada817d35315953ef61c5824906be3ef43aa85e12fa53ef61af95730a06489c95a81c302a20c6c698878b0a96241c8fc97ca9f2f257c1c8820716192a5e1af815102b234c418d81790be602848fe49698416081c502895f82be0e44105856112d23ef44af84c7236a22dc452888325863e5c9bd8145152e1d7caac87790e96489c6294a97a36a22dc961856102be131c45288831f2e32b42b692e318c1257e0af959d20fe40d42b691f1205e057c52f8a9725c622dc4af4fbd92d20e4496e8fbc92d30e44105896920813e5e03a8bd3295a06025fac0a70d06230a4b4c15f0ac216f47cb84c7236a22dc45292c312d21d7c5fa937b20d61de25fad1b5116e4b0c452856120fe061c3be91f100d61944bc6828a92d757f42f092b492d33e5c0af91b5116e4b0cb8288a511664da490884c70a0615842de927920fe061c9bd806b028a41ac3bc87770eb614c432894852f1a25ac4b48be517ea55cc2b6929102f248aa835c1450e960cbc196922716e213ec8355279a36a22dc961856120fe4dec923c1452bfa32b27cbd02f1f2e28a483f865d151a15b47408a6512be22dc4529587248e5c0a740c5612bfa4ad40a2874b26f63a049d4502f82be15843af907f14c647c4532895f205e22dc3a592c32f3e489a8f8d5fd256a0514af04f9786d6057c2b0907f151a47c453285a90976257c8d888b700d6229496182492f1a4dec1418651028a3e5c5b851f1abfa4ad40a285e1254e229a83fc5610cb62b5426088b725524fda820c20b2082057c8da88b725865c14452907f0ebe057c2b092dd030e1df4be28bc2a0ff0e4482fd2dd1995410696e8a68a06b2954aac8a8c825f03ec0975029a8563182804c6d11fdf4e940e54fed8b4211d27f0cc532ab232b27decc591b1355646654d798da2072c0a2950b285d14460a2954b0a2133fe2b0937a93cf279c635c4b129752c8e06c8b2297a701d4a1a4b23a976279e299848493cb560c17349df8716554247cc44b0da21e7c3d18473099223e22f7c0d90962057c2b085ef03a634a4410921109024b0c45983ef2a8e347469f979f2bf912064119211112a22ccb13848093bb4b2c3994967829650524b2c59f08e6137c47cc5a30b3e40240e5488f9352269c3c495c48bdf12c42d485c1116648449b485ee871b1dbc1c687c28bdf111c06c94c68b0b0f4c238429f8b521a9435a829f088e128c2e088b5116e218c9618465292e4dea1bcc79f0f3a1afc3ac4361af6e11c214fc9dd13be1812116c56106c102661bc888f01ce161404c808f0106025c2f7966f11f206645e98661080a31ac14f8c11046a1c04116868320b923e6b3789e513ce4c9a2f7cb2306f2223c041808f0132161407388f90bde025c0a29479080a1a0c0cc808f18d653746088cf31af2505c5e882f321b517be20284e70d8a4becab28477089e0fa42f7927291f32c8c1bc888f012e020c04780990b0a039cb099479080a1a0c63594dd038a304411a8cf311f2478c4f18cff12cd23e647c8964911f039c1bc85852cde223c64c48a98daa3222447c1cd028a2c8c447809906f2039c0a9814d1b1222a4a0b89e1283d36262608c9a9af3505c67c4cf3898233ca67fc7532a8e49248984c6b8392168c6c448f98bde18044f087590ea608b483f48a9a82e278a447c58509ce04c204cc585111e0de404c88a88b0b0de407388f90b0a15946358ce90ae65afc4d985d119da33ac24f84d90ebe33941f786d72efe51ca2c2c8f901ce16148f8822f19b131ae47c822e96475c7c1bc4b1787fa154a47cc0e7192616f42c280e711f227ce4928c9691f3039c64989f306f216f42c2856101ce12d42d485c1116e229447c8c6b162d23e62b085a90b7a161425a85c106f2039c4f988b70ac216f447c81550aa24a6495d8acc962f4c2c98649f386f2) (q (ReplayFast.packedGroup 6 0x2cc4488844b288a20949054525870e1d7c45992872eb21ebc0688aff1612476c29245858e9656a21eec6cb01de44cc82f40ef886203bc1ee8b0c8a2b13842b683d32bfa4ad428a943f276e021cacc43dd886203bc1ee907f19a90f7606981cf0b7a01bc10c843102be03bc2b083dd0b8e127c6568f970b0a5b848f88cd50b261d6c25789ef1a5d0f7645b92c3248e295a077c503039e16f403782190d961584899875f070e275c2e185c70b0215fc24f87ab122220940eb80d113aa2b54254893f127a2ccc2db92b3089603bc1ee83df092e478c1fe947c93ab1b2c1c3875f0ac201bc0e785bd0432275c2e1857f0f562434452913313a9275e3af91330ac222dc45289d523562c224eacb0915fe24d481789310a29258666a893ba0fe32b2218c1cf0b7a01bc10c86cb01a625848de8c6325f61b142cc85930896332c27384770ac2170c2bf8581237a2564899875f070e24ec59891cb288e54f40ae8911163e20941ea81d701a255d42189663084a1cd4beb855292c3073c2de806f0432139c36588b50cd6318c36284770792258482f8b0c92c315848998b050ea6143a470c38707451b2e03785610d9646f42e3896111c208143738a7691c325842dc85610d96171c24f91bd01a601bc2de81cf04322c5447089e113c633e43c48ad5095e337467792b3089603bca7c83d707aa478c97586f091c316e43d285c7093e140c3c489d511c22b546798d1913d24acc22580ef07be478c2d249d58f121dbc9e1946491c3140c24f89d713aa33842578cdb11c22eda58ac1cf0b7a01bc10c95d112c3158436585c7237a01bc58a820512c21b1453bcb0f20f631a24b0c49f08ee11cc2258a7712c20f4c53984b119b525864b08a78962b1b2c03785bd039e086458a8c6d0ac2171c8de8cf915aa12bc66e92d519dd31b603786cb162a15846368ad5193531b658a85610d96171c0378c911f2e32542578c9a962b073c2de806f0432158436585c7237a127c36292fb0b3e16843d081cb0e9605144cf8b152c4633ea634ca79098e33e2587cc6914e6131c6704961896233ba365c6cb0f122c3c202896101a601bc3738c6d0e961e843688c112e4a51e434196391d9d31b603788b7161e1b2c37388a518da034c4b097250d972c3c4b088b7114a22d433580d300de15842de8c71192e1d4c28795a922622eec0a283c9039606ec7f686c50d961f6464292210eb21dac6404a77898612a453b4c7180de269c5878961116e2294069930d0ade59340aa83df0e960f0c8988bbb18e248aa642c77722c6104c0cf8e92990305bc1b796b498fb17b42ff875898e302244a84c6da8f21dda634c4c3098229f2587c06f01a6258458788b7114a22d433585611922325c2d387530a26143c1e4814515f626743629364933b267464d446f8d8a137c2374c678a0e1d62587d64d07a632424ced4f5177525860378af712c201bc0e785bd04322674ae88c66933b01bc57b896100de22dc961878901a61dbc2dc88a50ac2140c4ce8145038616941e3844f161e4ad4646874b28f624da587c56126f62c3a4b0c06f193e01bc57b806f12c2318c633cafd20fe326a631c06f039e16f410c84e70d8a4bec2d0899f039525863af88b715ee4b0c45289609817220c452856f29e5302604591e494b703d4267849988961262470c44b01de4f92069c8e110b6034a4cdc6d10f41034e037899b040a2bdc069856100de23844cd820514b6171c2578ad52ab2140c4ce81c3176e3e5c0ba8b12976f338c66d85b90f124d1252dc8b7114a4b0ca408a5b15ef325c96e8afc94b71d8c4b0c561133a05149bd8960933b57f4648499b81a601bc2b0899b237a171c56a84c7095e29cc53c8f9714ed266e0e785bd00de08644708561116e229481a8c97132f1d4cbd440d381a601bc64d48e181a601bc2b088e1040a266c0a2899718ba267452d88b5116e19ac9618a5715ee2bc62d393f0933b2384102899b028a15844ce86d1133e127c2e388b72586295c577499f88ee11cc28c94b2933b034c4708205133601bc0a2899718ba0dd44ce8adb05ee0df4869499d80de034c4708205133605144cb8c5d0ac244cc83f8a57114e4b0c1c08869116e171c24f84af133e3e5cb7093c319022674b8d499f98060df4605499798d226644cb8af1133e41fc63185151d022eda4cdc06f11c208140698c090ac231744cd8a5b116e2bbc96e92c893371584afe899b15aa314a4cdc50b133622da605cc0b0df62b6a605d07f07520bdc6014c0998d22bc496e8c672bfa41fc6314a5b8ac246f42e38ad515ee127c2578c6d226631f4ab18c8694af057cb04499f95e24e2c633499b8ac24b22470ca511336073c2de806f0432034c470814502aa070c4cf84c718b21b446bc94150b3e4b024cfc56124da3212470c99b0da2073c2de806f0432034c2b081cb201216847f6874b08e60f2424f85c7116a22dc3358c5d11c2143c62c499ba50a073c2de806f0432034c2b0899b14b628f437d886d255646f456a8a5720f629524cdd28501a615844cf899b098e171c45f886f2eca30024cfc0d3250a073c2de806f043205140c98155032a267c26385610b8e22fc43794172eca30224cfcc0b190a0df4a0b8e59022e3c224cdc7850ac2302c1be83a910da4aac8de85c7190a130cafe8c7091c3593498695fd07921d2ca778c52911f) (ReplayFast.packedGroup 6 0x2294961815f14ae3a2c0a2806b005a27444e692dd028e332c3608445244e15b48d6874b07921de43bb85310a5a1d7432893cf1986128c22393f31206036c06e846503a21f943438787111511162b085a90b8622cc58692dd19964da465689610a36111493546c1a9824eaa222c3810492111417686d50dde4644661444581a203d4aec8cc2853f034c05f806f0ac216f43af838729be1454360877907461d2c986829f0b52170c4599287288e1e043ce87a10fb21b1c1be9396853f02fc06986c10ebe15841c38515088a08143bc874b261a537c1d395050ca2556403781cf053e1b2c1b7809d05125ac472d8f0b022a2992360c3870a2a537c3af91330ac22c04a828779074e0e8c2d4874b0b8622cc943837d288e1ebc56e87810e161e843638b08888b034c1c385150ebe02fc03785610b7a1de43a586c1040a4c343f585a90b8622cc94394470f021114b5947eb8ebe4ce465846c1870e537c1d1875f0ac214543bc874b22662c042d485c311662bfc943837d17f2511c56e8b090f025f7228ac5610d8111162b085a90b8622fc43788b7114a1d7c1c3877907461d2c3d086c726720df4523897d12fe111214fd33918ed034e05f806f0ac216f40698205053e15d44f18c930b52170c28a88b3116a22dc90893690cd6229464b87532b5a1fac0a283c915f62eec3bb865d0ca21de45338acd0a621d7c8df892293c70a7c2ba85610a064c343a58c930b52170c28a88b3116e05bc9089369114a1de4533875b0a621d7c9488923950233d425e9482853f0a7c64989f319210a7e2b0930d0e96324c2d485c30a2a22dc69d88a517761ddc3308c9081a702fc03785610b7a073c10c80d3192616a42e188b3116a22dc9b48863114a4b0c57e815f17b233fc14f856d028a061c566851d256e01ac25d83c90e9656343bb85310ca24f3ca078c94853f13b42b085a90b8626a44d388b7258622940af8bd919fe4d442b68145030e4adc035874b0eaa1ddc32893cf08820fe414f892281a701bc05f8c91192612d42d480d30ac2327c57e8af70ebe057cbc793b1116e31bc8d88bbb114a4b0c3a5806b04921df467f8651028a2dc414349e19b7e057c2b0875f2856320a49ec4d52ac51b2e3658cb929be29943708bbe8d970e1c65c467b8c8a1dca339ce370ac2216c33985a90b8622cc8148aee8ce731ec8998af48a2b327caac8c50832f19cc0cb40d381a62c64bc788b3193e2234a1544458ac216a42e188bf10de22d443188b3250e12f43af83872eb2371ca8287af074e1e0c1efc8c9021653c20cbc66d0c0903be1c183a681a733b4aac8c64817f02fc10280d301de065c0e187892fee1bf41cb876f0f7e57442dc83330ac20f7c8de85c713c6127c9e1945087bf1b540a28561116622d445b93690cd64b0c52b83df15e22c121efc5030b4a11141e3893116061454b7a8afe832f03bc06980bf0f125fdc37e86f32ba215840e585a1037a065c8de85c7093e5144239847107a60f5c3688ac1053640cc60c4197817e072c2d080ef01a601bc36582050f125fdc37e86f30df21b54ae883970ede22fc45c886f26ae0f7c0cb867b0da240247f684730c560b3c270804507d119ee45f886f116e4b0c33d92dd16121bec56e467b960a331ca768a56832f065c36890090eae1d5416582270c09065e129819687bf24f44f0425393861bec4b64197832e471c30287570f41065eafe81cb0bd61d543a4867b2082148c3d0837b06860f7c560931b050d02fe06986cb01de073c2de806f043202fc8de85610b8e1e2419994b52e4a5fdc37e945120f656da05fc0ef0f12034c0e785bd00de08640b7876f072e5fdca6989e902a605340ca81c3032e0d9cb66825305aa0b84013844f017d27a607780d30f125fdc37e86d50ede0e5c3df81cf0b7a01bc10c9725296a22dc45288b50cd61b2c19985610396168452d95b70b4e1d4c53389e9117e21bc4f74a5ba61a58043cc847293df27bc53686fb147d27be45f886f11664da4908976518d6305a4f4c6d1201250cc7f649e3998e12bcaa749e1938e5b7c4da86a5095e1c6249ec9c72dbe0bdc368896e88630ab485840ef81a603bc1028431127a27845388ccb237a22dc452852599aa131c3a9941727fa4ea40a2852493c310c449e86c5199646f445a866b0b4e15843a985130a1e05141e4888e93af0bd408e493d8d960e1ca6f843101de08140698561127a1d2c3a99505074e29a432882f505f64e5c5e1900906de092449fc193051124f61c3875f0ac231fc99c877914d223cc47e97592556044c2e34525995a2bec5e5443181a603bc10286cb00de15842de907b127a1f642188cad0a4a171c56a84c3155d149683d930d0e9610c4656964d0792055445988b7117e48449b4893f10de14945578d3711f25d9462649d5898e171a49fc4c129dd24f607782050d961584218893d0b8e24fc2618a70927f10c483d8cac927b034c36580ef040a10c4362964d07924c343a5907b02aa22cc45b921126d232b42928fbd1985149644188a50ade158425483ef18161064330806b12a228ec533948288634c343a583dd8ac21d7c1c38a0c81df1b2c03785bd039e086421880ef07ba2c342b08525127a46f456a8b3a927b0e1c3af88b3250e1ebc36a8b090dae296c5814525870e1d7c2b085250b8646f42e385810afe2cec58f84af0f56)))) (q (q (ReplayFast.packedGroup 6 0x22662e285c70afa22624cec387132712c43dfc0db11661efa288c1070b7a073c288498f8b7a073c083817d0a2308641c8851092ff58f41ba497d8f924a7a4b0ce372d3d07a610081e892bf155cad4450f8aae143a2acc5592e1924f62ba97208b071c94b60404f8b06013a49cc56324cd24de2b4947a924757d4972491f8ab6566a3e1c4c7123d14b6a5b87c28a2302fc49c8511116646f46644511817e24e449b852d26d248445858cc912be24f40af85630b4e22d422591db099219ac0688511298514b608385bd1a7214b445b92c3161633240a58922927302fc49b89391166257e58591b519a524e649b80bf24224da449c8f97127b335c6698cc1098e2a5a49cc0bf1956157c585815f12d124de0e785bd020e257c10c49239616248c0af85630301248e65580751615240e1c386d70ec11dfe1c386d70efd1efe06c84b10f7e171c2c0857d0a4e075ca3f962a913314ac44c48ed8b02171244cc0d91132120a445c0d909621efc2e2838111661f1490893690daa279a3f5c38724c514be0eb81d90b1e14ba3f2c4c32cbd1efe25885c501b622ca3d6c7310e5611da240c8b309024da44814787a58e171a3bfd1bd11661d8690892870f5a1ebc2c796d48ebb0e1c432886d11ee4a1c95595b10a5d1bee1658e0b05911b2e15e8ec88d830094009815a8d534b1c8da424d849a0a22339d2c503011616a9589810f4114b68de85c71a7a131c55245259d3e04547a54445947201d45f142538c4609d497441498ac655e20a3c8112586484445b95450b024eaa074c56302be0e243b394011b7e16048e540dd8aae161206dd369242203640ec81d70a665072069c15f03b102fe2b080bf01a61e2406e802d040a036ca5a80e90b52170c45988b926d24d5cb9297f70daa1bf40a384bb2afa28a43bf8bc0828f29b45198cbe81d3216c65a97f70daa1bf407484c7095e2a3a074c5610b8e22e49ab957d166d036e42d87890ac203a40a385a90b8622cc45f921126d221bc5288c5d097a0c041d3838101b61d6c29a85310f8a520c37e8c5681b7216c2b0933901b5051e42d8c5481d3216c2b092990eb64ce406d85c30b52315206dc8b7114a1de43a5930d18b100b601680dd039e16f40378219020e216c0698789017e1584bfb94b50dfa1b5412984450b52170c459936901b62c245828b03097603a206dc5610b52170c45b92c311664da40af92dd1d16295c68e8cbb2b6e26e44db8147029212ec6ba93f32bc6036c12c805323fd111658092dd1961094e06e80bf01a600b43c497f7296a1b5437e83970ede16e42b084450b52170c45988bf11724da4437935704a62c2449a8931160612ec37d8d7527e6578cabe8add15fe0fb40688acb2ae65d4c92d425381ba02fc06981cf0b7a01bc10c802d0f125fdca5a8561088a16a42e188bf10de22dc96188b324221bf436a876f072e1efc0af8e8b14ae01ac0a2852d20fe1bec12981cb0362074c068812b09e24d44ab99227235a2da43aa83c30596089c8b0425384a6304c4b785248a5b32fc4e389c3094635d46548525aae65444915444596021bf42b089af136232d4657907f095e32842e39351116e4a6c961875514ae0a7e0a2922683a3158457840e9a7e614c499c402d81ba073c2de806f0432216c06980bf15de00b496e8c58805b1584083885b18aa16a42e188b725862bbc52b814502be3a2c0168993131e26544c888a5116a218c0748c5d097641fc6299573127a489c8d6922b18ae1d2c1e48049088e4ea43bc846500fa1d843ae86a90fe103a61ba8561253244949ad875b070231542d485c3116e22fc452886f0ef20c841d140dd81a602fc03780dd040a03a42b0829f0b52170c45c9357116e22940e887890b7a5c94bfb94b50daa1bf45668fb7088a1d4c4ce444594f22f4417f88ec853f07442de8ce7237a1d4c45b88a52e4a52d45e793a9159907460b78789261a15bc3ab87552d9a1dbc1cb94d322c103a603780bf0ac2324c2d485c3116e22940748c97132e3142074c06f017e03742b08c930b52170c45b88a5261a1d2cbd48c5081bb01bc57b81cf0b7a01bc10c80d30f1202fc2b081d126a215b414f80e912722c4449b85a90b8622d443194b5127a45845898fb70eaa111c06e40e981a601bc05f878903a20a7c9a880e92f1e22dc9618cff028a489c8d687550786269c8b040e981a601bc05f81d1053e1dbc2b695730a06073c2de82190ac2276c4ec84450b8e127ca5a8acd095e03a4672444593b2276c9a88789116e4b0c67f814528aa5fda14fcafd0ac2324c2d485c3116e15b40af92e318a107460378afd01a601bc05f85bd03a252d4566907f192107461ba8c930b52324425a8afd0ac2170c45b88a50b7a16cc0af907f23622b343e392991b961d6c80740dd8f424abc35297ea81a702fc069829f01ba08140e88cb9088a15842d485c3116e229445a866b11664da4908857514e2332c42d84bd26721d4c2878c610a6a14c43bb83c90a4a520c32891bf198511162b085a90b8622dc45288b326d248442ba8503261a1d2c686877914ce31843ad853102de29c494884bd2906330a0e8ccb903a232b44928cca83a3158465c85a90b8622dc452930d0e9634343bb8c611a7632b43308bca81bb0a7c06980bf00de15842de85b3039e08643398cb90b52170c45988b5116e2c34908936910c6) (q (ReplayFast.packedGroup 6 0x20e28dcc5a50f121d0a8d3c8ab0db51fa62b792ae806f00dc3f45163853a1a72123c04d0c6e09941235143853a00f411a5131809209127c5c63700a23e2a896c5b50b721f62895c6371f153f1e01f95129f8b3f1c1544fad88be045c54142a985523eb415f8fc485530ab41548fb49f8f0a747e38981039944963f7830f11813f1e8928fc7055a3ffa892c2c505623f127e1c45f15053ace7598fc2a24718a48d78b709d673acc15c82a31f893ace75c82a11d653f0e7e18eb5055a3f3288ec55d20f70584a9d506b82be15a432d84c500ea4ee46415057a01e03ba82ac2130131414657b8c82a01f0584ba34d6f82c24b8a489c541201d209e1c3876087cb5d3c1f24823841235ba0f4c8271226208c44a80d90dae07a2827c529030d41262b680a6a083515c0e250358fa6577a817d0db270a3f4a6e3c20501cd23c60aa856f03551216a5884848b1723c4aa3457d8ac212a42be966b26d22254459890f0b8215fca23457d8ac21d7c2c5857d1b8d40a60b581f3201f03c48f440ff83e606e493e40f98b7652748cd40e583e635bc2b980e50ba605ac8f484f501fe03e493981b9251d3f969b1817e8a5b57742964fbd8faa17527dbc2fb023d080e10192f29f535254a494dbb81a21bf46dd4fa5817e02627cdd6f902d63e3c0a9814d29ad3e5e0af890896334b0cbfc433d893e0cf246cc1b911b207124f8cb1913e25d3a7c9c6d129a93e46a108474884f154c21381ac86bf08a4112835e93c718344f14ca18c721a346504f8f83e647a27c5c2452d0219927c4c38702be34d27b9c75f0f5d3dc63af8bb69ed702fc1174f698736040c3e2859f0b4612742a781f09ecf1d7c79f40ff82da03fa4f2c24926b21bb44f24f63a746170a79fc75322bd397e90d86991cbe0a6a442c65d11093b4627b92b509f13b3e259808097ab141c18d41eb837207aa53ec7bb05d10bce17a892085e3062460882f117aa0be451542f185e20bcc53e4ec99d6a04247084ec5a44a0332761c4132cf93b062dc96c49d3f02d40dc81049d17089411382e889171d7cb9941e783ce122a70dc65d1c353a261808fd89d0f15cc109972693b3276446f8f889d030cac8274e3786422a9270cd059064a44724d7c4b3135d372e0d0818f0aa5320630a82c32cf11d1e25d85c48baf1f5c2eb4489871e07dc1d9440382de3204abb8089063617cc28387470aa61694244840297b303445ec4dbb899612626bcc1f925f935c61cd93e89adf15cc2e84d6b85c61ce2478ca5711651d76432875d11e24a1c63ac52928dd1dd61ca8c748b7f15843af865b0b7e59d43ba4d6989be401a69ec6d72c0534ee0fc897c9a7355043e24d379c561ac2697d3f91fcd34767f38f5d065a3fd2059c6890165346614e86d29a1b35ac6b4855299f71b2423b4cf59d0e095c032855299e718e412d925299df0b1c9d74ced99e633b4677832b063a3e3a679ccf319ea41c4193905099eb0c7c196905499e73d9c7b583211ee133be6768f8b064a3e92676c32f06520c8c8954ce79fb23d140858ec085570054006809e854f0aac15382c5055e3b0a671c7071b2d33863828d9699bb06640cf81c6886b10d43414bc180622f0403e4cdb9076211c650c245000a0a4a643c6210d0132162b885ce9907159c97b4093826204b40e481cd0126021c09d4c7f89c255ccafe83d3287e054479f959898f7041c03a95c698ef0e3cae548d789ca235c0e481cd0b42010c23848d7a6be235a63ac177020631c60dc81f08f37116428583cb2dfe3862315cd1307ca0f8c021862b2d8e1e6a636c7d11b8931ae1ca93e884bb0974133908c98d33d8c1918fe498cb31946348f73063e415a634c329063a3e42632d0731f4e0c8c8964c639cea104c8b94c0b87f210fa5fcc70b0e22469a5e7c00d179d2f66252973097a31b5c52b4bcf816e1bea5e0cdbb04352ede2b0958a96d308f446e8623087d2cee0ab954c823b4e1c08e428d851a490c91a4b378042007c00a820b12452cce70582cb046916fe2b0865b0b7e49243ba4b318ade055cbc04b1f8e820c5a266c44b099a31d258cc2051f512c563c487c71d112c4e025802b021201f2588c60d11820f34439883495f7067c04f46cb8d960b5c16446cb8082382c16b82ca85830b043654af78a5614cc20e4af18ada46e2566c30123ed2a9689197db22852a066b78d710b4929e62dd96c894ef054cb384a5b8ac2171a52bd369250e07a2523c20706da4cba519c03d047527ce1349678814b016c13980a493df40f482e8263205907b60dc81ec85830b044f782b3056a3c724f7c2c11df60afcb2b42c185820b0c15b8ef08d9727bc3658ec5058a595a365c2bb0d9527be8248ed1057241ba476c64d2a1d239e3c487c90f390cfe3b3833e913306e40fa81c8904b5ae439947b18b5212f42e2447f91ce23bc9b492ab0b8a171c2be852708fd161e1cf809889071dbc3e241e9890a120c298947081e703cc0f441db8b0e1eac486891110f620942c481da8b0f163c2c3920903b5121e25889af116623b444c41d783b2075c29985350b1a163c24392ff0f6127a6107927093cf07e48dd49e388260f324edc2c7158127667c98f9b06563da24e8c30126c255ea4e6c1612e8e0e8a297c3870a5d14462888207017e32724dcc6fd191114be94392110a5d26de64f86d7193526be9b492111645) (ReplayFast.packedGroup 6 0x4c4c527458780ea159c58c818689c70e140b841db8312035c20281db13661ab45b08b5516be4a9c2b287630f5e2d6c3ee8b6312e61f54608858725de2ad427188f292e716c406b83390baa2ad426c816108122d723eec7c90c5640923d7c9b316be2d8406b95cd2cde1f543e48ab51822161c5b146ad983e16cc4d980d70b7a159404c87d52c8647fcb1985d52b9a1ebc0b387630fba2ba45718ae10cb6102481286ad15d91f763b193b11fee0e4c5d847af845e30122c3c1610ec64bbc479928726d215941c2897106aa5c3c36a8b5d07da2f72271d28726d226cc5af8b6101ae5afc2b98b630ba20d5426c8b5c83b7062427185730ba65afc06b81db149a284451e8a4f2b3a1f7452541db8ae6174424f85d32c863044b5f85bd03b62d5462e8c0f181a1ebc1178c07099630120edc5730ba6590c60896bf01ae10140ed8b6116c62d7c9538565070a2b320edc5730ba2174cb218c112d7e035c2c38c1f02ce16cc2de85650ec61a1461c8c4d099630f41f780d903b51a163b1830125de47bc07744e383122b7427180d7080a159c03a868516c22d540b087e728b21d8c3f692a70fa231b46bb8d73238e2d72342c4e301ae1014342963318f625cc4bb8c4b1fee0e4c7448c1092ef138c34280d70baa25e44bb86ad204a196c60e497992f2035a342c0d70fa21f244bc897689c7035c2de8a4d1422280c38e8a3d0aca138c2ea87d50fa21f246088a4b12ee10342c3865b0d09138e0af85b3149a1d8c06b84e30996292c522865b25de0fbc479881d28d635cc3e48a4e92f31a9c62e906b18191a9e0af946b0d4d25de6278c0f149e2bb4a9f8c4c903f25fc7fb458787060e1c60741898312161a315c789103d161ea348c208807110421e83d70f810d561f784ab0dae581ca2e41a980ea196c26292ef11f623f48f98e7720a106260c48add0352100c3158c1106aa161c60f46858b1e3fca1aac62b182206240d4840312e60d52315c62b0806035c20281890faa57344ef8c7b147d18ae2de81a9080606244b98c3901ae18ac3ea8c1f045e02648358a428c57100c06b8405035216f4b198685188a30dc1e5862b202d25ce06b8405039e1c043e893e118da25cc03a8e1d19ce015c74f9040880706a42018c1f0b7a08bcab68c148d0b08bc60a44038352083c608820d06ab307460f8a3f06023e5a0d4d2d703f22d5a0c4c209293a2d5c0d4820901ae10142b985d31766590c608838706aa41542b2818923ed0d5610480d7080a2ecc41196fb0d0a30448fa8c4a869b0d342a941a98ae608240b7836f035a02240d4814d02a6092474385d301ae208c2da85bd1a62100c3b883551ec2168c2c289790996311c8f18989045e25da4bcc7a51d3e25ec8f18979130d25ee2fd86ff12f525e620287a50bfa465c4c18979122a1bfc7ab4f6184120722623c987045e25d261ccc4b045e30d24bdc97b20c1100e0b7836f035205340d6902708052f663e88c4a92e716f4508871d2afe292a4b8c75f26323dca495c20d01311f76a3587dc924f05843b1943d28221f9a48fc39b252d21663a98763123d1cf6413927e8d4f2044641433f82ce54dc19f41ed916622dc42b92c306760c7c7f140e789661eba06bc0e71176035c2de8a5903da30e439e8a592cc2313445d86a7187107b606b80e72c863044b8b96f12cc222ec42c892703da29643534927982230d45218c3116b60c0436b816b27d247a41718fd690b3208c24f8859186a290c3d78c3090b3208c24f85bd045e312c51f8c3f0f5f0e1c0eb473d845e313a38eca43045e2932353d7171842307c5ab8c1702d64fa48f4838117b10fce0b58f8e83db039ca4f8c1c81cf035c07396431821039e06b857301ce174c61540e781ae208c24f8a59185e30b44b8897301ce2d640b580ff01ca47a461384cb01a2309424586d714ae23ca073c39f01ae208c24f8a59185e30b42de80e7045e0e1c5208c23099630940ebc6d703d203640eb4171a01e0e9a06bcc1325824b1c0b888bb0ae23044b78971715c6280c18085d1093e249c4958ae10b7a4bc45758aed045e1d7c36b8ab50f5e243448788a510b222549ab95e327e61c6c7b0957d01a2035c299852707e6195c35391e903da05dc1c08adb2f520cfc39e833a82e34b1c45d8571258216f4b7897170ba24bc460a8c171822127c51f8301259226344c58c4f045e2d8ca4e8c0f02c25ddc62392e30e3a05c2964d2d525921d7c3b392e4a5ab057c06c838703d20762964d2d510ca1b5c18087af121e2254af180d125920e9a972cb61293a30323d7c7af070a300496bd49d16ad4b5636b9369250e240c52b93f301a214c43d792c9870207b45ab52c7a582527c45d8c35258e4bf45af52c795d2106c62552c1982615c49794f8987de3e2295dc0d9095a0fbc0af94a11905497eac290108d5b1e2492f9271248214fc9fa87270d594a9e5af8b610cb62d62476c019003e0414745485390a623b294fd553148612d452052918e76549439c528f84160eea942cfdb260e3f9a936c211264142463b4831693c700c44f15085a12209a4842526b80f24e82933c59d0391498e01d815aa48f05849ba522583ee0e3c0b8520b8be61a0237bc4bd0ded4826b1c82370f4547fe10b95d6a3cb0e4c1079632a3971e249764c29985212a49cd4c299852128c61151c787de21f28dfc0df100e))) (q (ReplayFast.packedGroup 6 0x26405f89be813f26a403780f9139626d448d809f137e12c43df8487070e0e0c36a89d31912265204fc91b1352027c49a92bb135a1ebc4e380e70f92274a04fc5730b7a08bc1048a591362274c94a80e7138d01be04f806f01f2272c4da89bf2df608bc49a89b123aa26b495d892b1235027e03780f913963e944e580f9017e1062037c0f91396027c4df818500de10620c2c09f137e03e44e5806f030a027c4df89b503fa26b42768959250226c20fec1851396027c4df80f9136a07f449a84a90786407480b84e713620f2cb2689ba83fb12a40fe89b109ce40720fec15f09520fbc2b085af078649446ba88b3116e1b5445292c31ae61b7c43d89950ebe0e344e9409f830a4ca40c2809f01f2073c4da802100360414b2189ad12360364009801b126a02840fe418581f2073c4e589b50042006c4e38215028a15e44d691550aca12ac32d85d70406041448d80d9294606147a14203842e080a2ebc9cb0af203e44df806f040515e64e380f9139626d429089bf0ac201bc20c86b713624944459928707220ee44e983810af114862b889e88407080c4e34215842a272c4df80f900de073220cc0f9039e26d4010801b020a246c06c8f44842b271c4e589e9041e15c4101c9ad22aa573a0c2c215126903e64a68a790f12272c07c8935040626a44a68419137e29e43c081f90ad226d41e183c513a614842a0815d02ee174c4ca96c7138e0e1494181450dae3fcc48689710ca24b0c0c289ac8a43253420c89bf139603e449a89d314f21e044f38381288e243445283c30ad21d7c3bc874b2dca122c4dd4203929a106410189be81f3253420c89bf14b203e21aac893121a0d52237c76302c2228a20cc94d139615844da83c3078a175c49a8419102601ac23785c3116e1f9c3a58927137615b421f85210ca24aa2493c93525ba272a3f3c9cb0ac226d423785c3116e22942dd83c52f52470c4ca875b02ee496c3f3446f8ac20f0c1e3846e902715841e183c7102611be2bf85a90b4e26c44dd92b508de5b2c3a589c71a7a274a409c56107863d8c0a291ad0fcf4b744dd4419926a26b4254965f116e4b0c44188a507de15843f381f5123601d44b4841902fe299c2868fa913751f9e254965f116e4b0c45288b30ac216bc1e186df132a05dc0f591bb23d2274c1c088128dbf1f9ca1e8927082635b22ebc94d139626d40b593e91f1e0e0406885d7135a15f4b6589d28baf25342ba81f3293a25f204fc5710786004c1e2801b0bae1b7c274843b042e085404f41d78966075a0f4c4b303d114a625185a90a5214c42e094c927e527b62c493ec93cb597c41388b293bf01cc7db49898aea0f0c1e28439087602749704987a06652924c2c27d22b10616a45818493070c041d3497d8b7605ac9f4839b233525ee2b692ae8f5f0f0c00983c5003615c436f84e90f5d25e61e183c72bd925de2ba8ec092e7255411789ec922b5884a649190903b058440e491394f207e4b9e490982ee31c2440c3970ede279240fd0c321e20a948c2481381a215f23eec4e719f51ebe04f843a8f0b5bf4a9596e48dbf0f0c1e2857109d249e236ec55723bd1ade1e183c72db50a9eb6882a68d5b2a947408e188d4f12c42578a8883fb01d470140f98ae607f40b580f88c5709fc519458b8b3616542a944858dba177436f438f8d861ada100c76f0fb106be3a08b1f2442574c01281ae83ff1a24b8040dd828a03720f7c10b1bd1076e0b09609258a58b20e0d1dd11b903c61c783330b7603c40ff81ef03b616740e085410aa233d42f8864905360baa0edc0f103fe0b9417681c1280906260a2885881cb12bc36b858a81af076c31580e52726080406b86a70d0a06246258983130a03ac2428c352692248c6214189831212161008913259d062610086a70d0a035c07993930d5a1f54608848503120e146274485890a3082356c201122649c2353c20112f9121697788f326d24a1c1aa8c168313313c6258c3f2cb630da072c18903b618ac35381f90f921f442da80d70d5a15cc0b585d123361e1461087d518220e142b985d1093e05ac06b84050f921a143e88f8f01a21ebc625898701ca132c61f83ef0dae12123d7c7d5182205ac7c780d101fe15cc2e8849f01ae10143e887af1306310c072848b099623cc61e9369250e0fbca1c92828f5f035c2b283010cb63b3c0818c168f0b127c0b584050d0a24545268a4f149603947c792ef099603444798bd114891ab63ea80d70f921f4456e8c110d5a28fa353c1890d4e076a101c2030a820e3c4f3471d82c2161a353c1f90d4d1ab6356868503523072356caeb1896313c0b08301070a161a353d633271a207a342c7670ec6313a315c1891801076e0ed820f16ae076c0c4820d147e0824106862b18022b7460883830b7a1a1411793130d4e4d9c3e88c21171a4a6429f888118624aec61146a78b7a30e462687c923aa30ac03a92bb23a236ec61e468597b21a14625936718591a160b383830b0e1a9c64188111026484443196312382042c08985810b1a1a143528469186e1b1462546858f3e1e24610462b982216f43808c1f045e18ac51e8adb0f0a30148358f971806303c3e491d48c5716f4117870118221ab43e486850e3a47543158a410cb60dd48ad468587061a1418080ef201e2b7a356c38302ce1ab418080ef1212403c57646ad9406) (q (ReplayFast.packedGroup 6 0xb8c77f8ae485c7227c3e98edb1dd61ccc316923f007a0ee417181289db73bac316923f007a004c76d8223113e1f4c35a820b077604c41c982710e4630a46ee86050a7a14fc3274ee99dd25f42775c69d0fa61e8c4c08eea9dff30a46ae4431856243c42188f009dd73b6c291839315413ba61e283c700de136cad34ee7a1563be415690e89dc3439477a82ad214d3b6e3e992089d830a8c15c90bc9d17104c68342b18562430c15c8eea913f3a2c44f820b275e04c244fcdb716d61f4c8198ec11762082c44f4ec195423a2c140820b026138d6403884e913f38d46a5889e9d7b0f141e3849500dd3a2e3968e8984161f4cb254e879d0e3a2477782bb1e213a2616282b921b93a1e8698f09057a44fa740c3c5078e01bc26d94a89c6f46343cf4db78fa6082cb258d9d0d6a369614d80bb039136763e986c72fc130ee6ae873298631cdc31e873a98531e2c3aa879c984b30a461d8c31096a30926aec6ef00de5ae26acd0af1ab23c8415190c09ab30ae41508ee89aab5f3c7be42b185460a8479142af855e36dc6ac82ad1b390abe1578da505723552157c2a305423572152c2af054a38dc15182b09c6f0a9485f82b91dcd0a9615d82bd054a3b82300c6010ed6009c18987489c6b495c7ec4e1d807a2b0270cc56f1bb921c60b788709bbb1a746ee4de985463df26f0cf79216e0c9c8594ddda4be4aba6edd5ab0d0136ee9f5829a9b6709d49194daf8236043c292467d8c4619f204fc09f24e136b603a8b489b57131caa491b4823b131c08e91b48f1f1e3c39f87c49b4f36a40e44da3ac665bec0ad4d1d9b5634746d185e11b4d347668e8dab9fce3f6c942831f06423d749518ff49b53168caf74da79fce3ecc1948f5c9b473f9c7fa832b1f6536862d094029b3f367c51b84bb145d367e26384bd17d534766cf8d1d2442003ca8a4d9f80820d8c2f588dc981305b46044d9b865a5ea26cbc75f0ac231bc6c9c57f2c05364624f8a5a9afb44f486d83a1229535de24881f09aeb05dc1ca94d8902b5b9497388149adb159c44192c3289d353e3818d969a93184c01a83cc9a7b123c27a4adf95be1fc2684c5e71b65341e1328cfb80565eea37fc4af2039106620c8ebc889301bc22486fe99eb3e8480e47918f1e1e4494d95ae99cf09441b34c7f87f2372a198c22b066131b61b59530989b0dacaf84c479ade22da622c00f01452f56170909a953b14245ea4a9995322a746f04c43822a033a61fc42d286d30f60858306906f20dc1834c3985a20a22615c2bd1b9930563098c078e0e1a1c23186ae8fb7098cb4245df80a2087418787db0bbe5a2a602c26311d25a122bcc2850af22ec254cc45f153122be31c9234908f1a34b49870b0c66211c45786d895f700f413d8afa980721e440080ce97bb052c5344bd9861e2c825e9c1212be52d762ce85030a1200f40ad819303912d56b4193ee863709f411d42779b46141c284831b1b3e09dc6be85030642568c6d64b19a546072a13bc27704560b22588c03f07d52b8e307825f0c6e199a4f4c70d060d1eee30e872d0cfd181e0cc92628683104c4f442779b3636842818da3056609dc6d4826917620e4c60883a11b4e3684284831d0656367c6d683411c6909de6d182b31b5e3684283850304ee364412d8bb105020e4c6a48c11005e0e846d387bb1b562c8441a882b23520cac30387591b591eee39287bb01ae1f6213bcda30566368413b8bb104ce35246a58343063a367a570c04b021e01f256fc7fb018d2b56b478839100e0382566c41108be28bc33c8a8285630a8478e42af959a0ac476d82af1de10ac616282b121492b3677d90ad055a43aa552d2a3255d2a762318dda953311846ee4a978986131c6844a898a061692533c575013a49ba526ca4d097e12ec5434a4d9506131c6834a4b89725e9a520c4111f591ab63568e1915491ab671b86ac851f0904921828e947b1a34b4b9243052528ce015811700f9280e3b58d4e93e73bfc77a49ef8c1218cc469945f0ccd1d761c3875c93d300c458849e78ac254124b4c56712d126d62b48fe28def16a437b41638112058a4cbc2b513e51ade35b8c7e8dbb16a436e401f8042007a01cc61b007102ce15280b2806f185c01b40a5807a02923dfc1790f7d25f61cb8a988d435b8c03740bd817a1a821e0d3ad00dd013e1e0804e92e315945e949639d16364a204c5b1081125662cb9026924f15a4ada455b89662a5a20fc55b083d229e2b19002912715bcbc1488d8ac6229a00fc01f2a3d21d62ad899690db157c56a48138ac64dea3f3c09b2c091efe046958087a30e1c446403980720f423d9c30126d60e9c2c0886d255655ea3d7c27d2a291ace3068463118e1c4443a86b28dbf18548d445d7a0ba099481645798bae15e44f745d7a10a40b22bcc25b04be436a296c4a3153908d60a082350bd2003414d4419a036118c80a43d78c2a59ea1c6d021071a1c1c385901e871b3f543818fd285db11cc27c83d708e908568d485d92d15080e2f593c083fb1bf47b4418587361bf4081852d1ed21ecc69c40f9a67a40aa04fc53f27e901be4e5818513a61d7c04f806f01f226d42fd85f503fa26543ea87d3137e271c37f8561095e1b5c2e388b3250e295c1c5947701a215fc17682492c76258a0fec9d32ab21f544df4185813e1f2c037409f81f2272c04f8099041a) (ReplayFast.packedGroup 6 0x45e485684b9196d42b69848caaa157057c117938f19714296b7d90609b5b567c59246558caa2dca32ccdad157601dc5594655a5ea2854b7d92f506664c2455c8b7500ea39d4053824921e2426c17a8b8104b24514140827b22fe41cc32a8659246a20d441596791e45420e6a193ff20b136b60398dac9a87350c82c49cd87062732830cb0b045e2c026a1d6fb20b93496692822f1a8541668308b7ca0ab2aa46b5c22f15210ea682c902d20aa420c1d4900b200a08346b58cd3215629ba6b5c22f19721d7c6b58b00a017402c64e43a996e642941068b7f17022ae42b490ad0ebe285418081a907522a8c5ba88650e96514c943879d16f21e04a3b50ad944e42ae18090f0a14b58cc92095a122e63cce7998b7aa10b29bc7b58a64a1074164816908320a9281e505822f140d420ea34905ca0e3052c2ae95aca0c332cc1178ccea0bb0dd48a2502da05a415282cd6fb20ab40145be8ccf1ed632ca828ca9109ee347c25991789efb4c4c6694bcd979a2dd47be8a14979b2f34b4695f9070e01e45864bcd979a2bf2825cb7f20963352818d0311971412e1c38c9aa0832a541e58a8aa0630e1c649502d841e4012813c2d722d1409607a882f2d3a3d52810d23d2d25407e304912aa03b0ad47da4aa184c240c21d5d01d15420eb41d5501d9fce45141d79136894b1b5c2524bcd979a28ac03c8a72979b01d40398bcc936f26dc64a4aa1954245a280dc2970599400e86982b520b13fe67b98c1c99cf1dc46734ff5920e251a7edc7572a1935de2dd8d769fb30e748a64fb79c8e04247a447bd8c7209143de86d89f67544c167493f832a24fa450c6d711413eb63a593a89f3b1b54a474c0b8d764714a978c0a95472a8c3bc43c18ad60f0c03783c1255e1e64b234f8f870a403c9ae4f7d80ea01dc56549ef8e0627ba19fc389067d2596364896492b306644ac4f3f9d7a57fa764c7d30771353e3048d4e813f1f2404f4d4988c635224cbc60f132d007e00a801e808f15bc0234df986be47e2213c575084d1e6e202879a98f7101463d4971898a25c20f3c5b703cd106e0be841a92b3066c4ac446f8ad211ba359c2bd0d6524562af891491b307cc46c4dc782963cfa3b5c39f1b8d07be6fc8ec9021e07ba371c39f06ea3f9a2a6c7710a9a1dac3714e038216380a767c65d1d9d1e1634e878483fb1dbc0fe4f7989ce48b258bc5b70ee22c5a7b9c7c723953dbe1e283c712211e463c4977b2a1a4ada1fac79107e93da69d386f48f670e0c3d94e3f8a06353471f4f63a646507a023c157008d3a16742869a9ec3128caf294c90b893d76037954c9b0b168c6c24f57870e2e02645c57519153d161c28c5a8cd319a4af4807e8e87191c3a14f438f024b4a799cb7507962dda77fc4cb278d3bae9a78fd89dd30ac48784edb8f121f12769d3f50d764c5a744c6fd00de4a6a6dbd451199a51446539451095632f26cec075095a047a6b5c15f24ed34de3648734894b1294af145af8b5e1d8c32d84ab25de0fbc479881d26d25832351c4510d4506b60b681ac990f3c0475081131e653126bd084f698833c241d88f229867167c3ce4c278faa3102606d22123112dae2b0853696770b6c0954ae5822a3f2a56cc75f2c752a861d88ff894af1b447ce4987865a54ca488c49d00dd22862578a568d7b1af414b82ca8d0b43c41d88fcc8b170e142b183a30b1649d20d1c5632506068c0b0890d12224b0c95581870236171a320d1cf01a5162e2bf95028a6f27541bcd28b13050d760fc85d486b71d7c0d4433b86024d82108c39f1255068e90092828323097c71840f186b60d744294091896a597a047c5631ec5020e04882111d12020c39681310106024493683710a6e3a2435f86810c8217cc96c88a10fa6023c0cc81910346162c358837881073a24363809124da0dc43e99639010603c479e911b21065a948d2430d8ec62eda078c7d30122590c108853724da0dc41b683b90702228474486c72c72020c4c380f1176244d43a992a5062e3dbc6148661184d03c661b8c0d185a31242d4913501e2157c25a830d16c217040b388b310ae0cec1c88684930f3a24363809124da0dc43e996391da924b6496898705660ad47904987a70643ba496d07120960ae476942dd9eca0cb482540839d12024493687d304221afc45083b90a6e020c2f9875909b6053c2fb85f5026204a43918b3b26de53ac16e864e89b715bc0cc8d368107020c3e980911d121c8c10883b91ad604b2041ce890f2e1b1c048926d06e21f4cb1c86b50d7e22841b6873909b601bc0418227053602f430280150176141c12b96a70b49020e3e98739012249b41b68e890d8e0dc41089639125a533c12b8083025124b61748123130d1dce39f87729143024493683710a6e1f4c27394e90d8a30c445049298bd6482a450c681190e187c45045378122084429b40919b3a024244fcac120221e8a171c26305c50c2e02686372bd50b8e185968481232b641c08949028a36dc171903301ae1f4c44f94e915ca02444468c33045e3122048c20b16d62a843e981c912fe30a41bb81bb21161ad435f81bd15b236dc1719033113e24a4496809095cb082c5b58aa10fa607244bf8c2906ee06ec84586b50d7e06f4b178ad91b6e0b8c819889f12862514048c0911dd20a1a171c89f1b6e1f4c1cf82231dd618b476d82a50e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c41f8849f022a06dc8c28629044600d40f28dd51ba6375c6ec86510e5a594486180af018a1ff43fc9223246259ccb4985db0d1e1a448c383cd079e18f42d485572a8e22cc45a88b90b2219ac9ab81b10e2e072c0a285130e961e742cf93a72372135449043f1880a39d408a81b7230a00d41e49179087a117c06787fd0ff2488c91883cd0bb659cc8619651052319e4b2741b7806a0af42318c031a9102c679190f1022a00d48398ed504ce086c5e0882f000a5a6a01ccf2321e22aec01c9173247650dc01f965520e63b54ba7917f0066265c41787ff24c2290c7aa91790246521a01ccabb21e23c8c1f8841d007200f40588137853a2b02058c03d0e0202c48bc8723230e04dc3fc87ff2462213c0db82911eaa015c203845b8246028a203c259060d0a46314829121860c1c1638259047106de083810b200a3d5402b8afb228904de01e803524c23d5402b81230146030613d9144816300d48558a430ffa1fe49119231016245fc306840f079902c638f8cef230e02b686180af2d2500e620e870107e23c8c01a8abb21e207942de90731daa186c2498829105e20c4415882d246222ac3ff8877115a212c9308a431eaa45e4091872d0e4613cc8bf918708f209a431996910cca101c183855f006a49847aa8dd31bae1f9480288b3116e02fc01c85a908b60304b4990c305ae45a4242875f0f4e21ec2c88137036d00e601a8dd31bae033401c80ad0162169c2c8868b0db5124e839821b132e096412d917f213618743218680883b0fc47918abb21e207942de84932ca2430c1588b8722f2107427d4b87815e00d408c8a4321661fe48bf923110325a4c8c344939e4600d487881e50b7a41cc76a8493105e1ffc9308f55148659948bc4a43823242ac06744938436265c12c825b22fe426c30e92e887e33c8c01a8abb21e2461415e861308c62e1c8bc8c0d0e020fc45218107019e124c4004a43a30a184c87882bd006a07942de84f314863d549308801066a301c3779186948700f402b961b04fe028a1f8cc0d170e45e47918abb00d6079416783f1083b049c80243f1a30a118c87882bd1846157c38091790c2616f452184f302161f9423c8f55116e123cb0d8883230e19443438c07083a23541f891a6981b2e1c8bc8f23230a118c30990f1057a00d455d81e50b7a13ec0838123024e033c7aa81cd0ffa02ac0a292232cfa231c2af85a72a8e22d43358c0d0a25206631e8818981b1d2c3d14b879e464614231861321e20af401a8abb03ca16f408c871319c2033c8c387fd24463524207917f0c7a2e1c3158f2321e2461415e82cf0dde30925c3cc35059e206613f88189577318c8b9923b181a39d48788c6322e648ec83982671daa0f0c5c3917915763c8c0158115230a0f5c41787ff24c203147aa80af024a430c0e696ff044e010c0a8954c98c72e1c8bc8e7521e23c8c6319185204a1c04857c72d0e4645fc4689186a04b3c8c8788e75170e318c8c29179157600ac08a81e50b7a13c423c90252ca2430c15880af018a1fe491888032d26461c2478f5500960382812cf231cea00ac87890731daa099c30d90252351342e791802b21e204548398ed504ce186cb1a80ce98c745e4015811503ca16f415e861308c6033c3fe87f91002488c401833513c6301c8bf91870e4e13c423c848f1eaa012c05580e0970f2aec7918e7521e2079424f812b026207d41028c63170e45cc91d907304ce303468550ad800a28ca685d0730e02127c79191850e6e118490e82db0d12430a5c3c41108be2e1c0168d0a98c703d46884abba1e23c8c73a811503ca16f455d8c6322f213ec39687230e0245fc8c3826d11a245cc91d90731daa3e9eb4a899691a309b408a8d95218600ac209860d2d220c2c468909b0fea2c4c1698f5498c743c4791811518c645cc91d8c0d8c4e544c83992e7001e3e9c1978c0d18c93f0e85684bb2f21318e2088fc295773c8c73a90f1022a07948c282bd215e1c0455d917918c645cc91d907304ce5a541eb4c6383ca39d485782bd005604541e484630c262a0c0678c63100245fc19a8727180e461a55dcf2321e2461415e811508c24a7c54182cf08222aea85bc19f03320732859c40f21653386067922919c142ce22f860d2cf93b0e30484631d8542be2de84fb22f2045c23090ad9526130454150ab88c2117c8c28fc722e50ea61d487f8a14b11842319179210b10b48b9508385b63d5282ec0ab021203126d6c1151e45343e3218818957748ec8b948bd9b5a2aea31dc40509e50ea691888bc80ab18ec02a824483cb0ea468781e4a0a30c3c92641e5875241440f24655aca6426a0f2c3a903ca29ac1ca93e90eea05dc0dc81f101ee03f4583806f1bb245144de8cb3197a333c253977722f2331427995730ada566428e8d750842050c1a3925a83cb19541d4905d1e8a45a40f28a6b1eaa43c40858f22a0bb40140fb8c9883cb0794802465587524e6432a4d4398c645fa32ac3a90caa343e0fc9004896f599c68784b71a3d195632a8d4320a20ea232ac655075141460fa9004a05b12dc5484f459e8a334232ac65502060fcc3ba905ca01706e40c24d4389ee45e46a18d23154e129c6994d4389ee45e454d90508cab07dc80243a9875240b480290591a86420c32a900b25ea421498490a5215642b46558cb719ae3e2466050ad89ae) (q (ReplayFast.packedGroup 6 0x20c491887ff066a07fc14842b180f610dc02d8d4b04f245141a180ad18c90a469308ce30d0102b60cc903680f743c401c84591cea0a442ec80ad058645e408d8f23056201ec8bf826d082a09047aa82d319f6426a120c02b01562b7c589407b9cea00e487882910bb202b414e82c322f23c8c01582b1023611646e98dd70ca236cc84d804d04c20c0c8c3871f05b63d5409580ab018e1ff43fc87e30fe6200c02a8241146601ec070881d09562ab2181c261009a3c8c59088390fea28cc2089173243e09f48a242c3853a18a4111803908b211b48b98f23056200c408a86990586461c39182db1eaa012c05580c70ffa1fe4911880313c645fc31e80e108f20b6422442c380723c8c08a846d22e600c4296917f0e5a36cc84d804d04c22c8441c87f500fa10148a2827d0d0502b62ec82911cea43c401c8459060645e408d8f230056033c3fe87f90fc61fcc91880ad079a45fc136841514660b0c20343cd80720a442ec90f11cea0c0c791802b08b245e408d80cf0ffa1f8c3fc9231015a0f3486196730bba126484d804d04c2091224cc71f0c7a1a4c314822305c209d492582dfa3b60b7c22443cd8bb200e414890f11cea0c0c791802b08b245e408d80cf0ffa1f8c3fc9231015a200c16382db1eaa04ac16a804b0156426c06b826114920b0c25480e0815b3c8c73a90f1230e2c8484d80ad230e43c473a917902360b1c1698f550256126423e8a44860700e422c846d22e63c8c0188115019e1ff43fc87ff0fc6488c3f99231109e278c8bf83cd213601341308b21230e0c0c86196730bba09121e6cf2308da45cc22c864304ea1eec20283cd0bb659ccb2790c28bb30a4473a90f1230a3c8c15e802b0072116408a80cf10020cd43fc87fd0fc61fcc3ff884f246207fc8618459057a17648c383039006045401582db1eaa012c05582d52136098412085df00f60c0c06f816103660e0c90945d999c62c846a786130c22426c8bf9173231209d40229514852339d4878803908b241cc01782670c163c8c76a8d0b022a45cc067846d0ffa1fe43ff9179105a1f8c918884f2cf617642ed860f230e0a4416d82d51eaa5a2c84d460f822a27a2305ce7521e241cc133802f007211648c282b70dbe20bc3ff8c431e4514b638588d089e710ac91d44618e4e206220ec60f0c6e2b8c46588cd061e20ac122800123510fc63758a8c87af1c8ca5c43cf8062183457095e92d210d461a8855285273f0c10fc4bd152d07962968a9281630c44590406185a6426a024c10f060d00e67918039080a02c48b98061009210b401f965522f245fc0f289db218602bc87881190e2a0fc47748307109a212446792310526176c2ee866683cb41cc76a80b122e60124b2a917f1e4600e4216917921e2046413487151f4d0126058917300c2087c02290f113b60ac4791803900c202c48b9821f008a276c86180af1cea43c41f88115044600ac1e1840503ca45e4215917f018a1ff43f9841d00fa182c024918923ce48aa0f2c0611cea087c0589173008a43c41f88f23022a00e4015840503ca0f3c42783d70ffa1fcc5198e0b009a4514138909a87e3096470543d7819e12ec183421f9e4639d401580b122e600e4202907321e23b5408a8267043e41cc8d486192312479c63287412fa50f3e01587ff0fea42b406242c380564174bfe8ae080c302c48b980391e464614030842d2caa42948bc917f0e1e0b0c878873b02322a4c04d823c858745fc8c291790e1e3c8c83982c3059e1cec61a4061a30a02c48b983c3007210147918e7500560f3c111804517ee43c408a82bd07ae3d541f89179085645fc13687110c120c2c84d80612456566405b82cb0d390fc673a8f23007202c48b99185079e43c415e83d71eaa0454317804517ee088c01583c3080a118406787fd0fe6237434e8259059628cc05b80492b3248aa1ebc0b122e618bc0228f23005600e4202905d0ffa1fcc589825911b90f3e73a802b080a41cc16190f1022a099c1eb821f905e1ffc3fa80c5000a01f2058c0391e4602c41f8803d21e206dc8c28137007202c420283f11e4643c40db91850d1610dc8bf860d093e00d41de81e50b7a1a3c861821f015e13cc2d486db1eaa048c33291870e161a343199693108e210c4679223118a198c1e787650e9a31ba36dc03524c21a463fc92311f711a3e01e89da8d1743c4791917902321a2c14e8ee9275e59448bf873921660b6c0558f548d17117c08c80350b22033c2ed860d0ff245fc9188cef052359cc86141b7880a42943098d49057a06dc43b859109e6042c46d9179015e3d5414890c28a2702ac2894681a30e420c86143f181623c8c01a8039080a07942de90730c360fc48c290f11daa16448bc843722fe265c134882f10621ffc45692612d223d548c381230ccb1c8caf34591806a046422f951b019d144e08690b289e700d476283cc87e341cc01a8405214a3524161887710f2236c40080cf019a02bc05590c31eaa0a448bc811921e10a4621b82db22fe353c8c340b1879200e42028f231cea43c408a80b1036e46141f88ee92ca21c04857829108790fc67918039080a43c473a8115006a0fc48bf826d0c1a10743fe9261018a3d5400280af00fa430c3fb82db115a5a448c3441d84da233c3f9969100fa2b848c38407809a2f547aa43f19e4600e487884051cea) (ReplayFast.packedGroup 6 0x11923aec3870eb9210e2b493e2908312c4672475d90ca1d7490892870b0215fcb6b48379f0e43fc286911490630e649f4482f80ea3ea2415c4c3097a336240fc399121113162628075114a220c961881e905322dc44192c31f51207e7d489709013036406d88090186275a40cc567103120767018df6903316ac0a583cb257e4f5a401c651104920068308ab887a325841e847f98dae1ef2050c56b1c561fe405047ff852a114a3fcc05900ba47b23dec5690ebe371c3a98d928f772b241178b2e8ecb15cca7d473b97ae02645a34739845e32c21c6cd3d07191c9e2f495f68e473f3c75d81151c2d1bae7098ae51d6d0f4664f83d12d322d9a36fc38714291b6e25980da8d2712cc5e8468f81a2034a346c1130232379a345c1171d2d1a26344807300ee2c92344ca8b00f2282a32aca07140111162228ad686a312f45164303860619521a7c34f06a11a060f28aa68ccb129c25e8cf085d71bf4037822705d512866888d171a46128469946638376169232ad1751cda104c8b5461ba74e1d248e244b79a0a12da30cc03d11b918561518f188c2306e41ce460f802a557a305c00f0629177e6c38db5056a356a255c4ab039917767558f170a1a3c822edcef1022e439a2ecd39f27e914b61548eb889a71b3476944ab839606e410c4499886e4f12066c0cd207e391c13590e8858709d421b803d2f49091612282c289271a1c3de40cf819e3f32242c7892bdd116e02c890a889300f4a8a4279809a09e2203d4910f3d0f3e3118840816717fc1e38e8901650f362628a4c861328bc5ed807515a10c0e181916d082a39aa181c40f082239ba179c4b9097a2f7a0d7c229035d0bae16c83f485bf02ac0848ec285873edc77842b78446116a158c195043107c6a1481f0836f046c08a8f18819f06dc7a040cb807a5aba03dc0ab00f5000e0658003019d0856082821510b90a4617989ea84f300ac03e4245848a37c40858dfe848b043c08a8e9c844b5bec29080a6842b017c082419789a601bc0cb41ff941e28d405f8a38836f043c70a40cd819a3894136906c819b09a41338e6e8183067c7ff40b3878a2442051c413079d01ee015810901990186025811101c100e603d80a3036e00f43148039053a030201cd0f100c245e40ff917f0e2a06dc05980a300f600e422c8f230232085486180af0752032a10ac629007a0b1c16d82391eaa09cc32a41ff880e06de76a907321e206dc8bf806122f200e422c82b6836f41cc76a90f1007201ec05180b303fe426c12d806122f211640db90c31e4600cc08c80cf0ffa1fe441692312352176cb8041ff8e3e18f430e8693044a09e492582e105bd06de059806122f243c401c84591e4600cc08c80cf0ffa20b43f182db1eaa0b5484d825b042902ce051807b0166038e14e8e1d1da902ce030917921e2461c01c845901c602cc051868f00f5038e861868d1e4659cc08c80af03fe2112059c06122f243c401c845920e60b0c839806122f243c48c3870d01663d5408980e319e6426a071d073016601ec6a580e305d60d248a240e3a30e43c47aa806122f211f4089870d0072116416891691e4602ac06587f90ffe200c455884f01c612141c38308816701848bc90f1230e1c3401c84590166426c12d8f230066046441b80ce8167461c01c845905a6430c791803301650336b4788e9018d018603d8061014600f409b80a300723c8c2369173006a43c422c81b7218602bc1d480cc836f01ec03081b7230e0c0c8bf80a30c5200f401c8f2308da45cc01a90f1058e0b6c11c8f5504e64984602909a836f028c030862900f600f401c8f2308da45cc01a84590166430c16380c1818208e2059c0af20420332030c0a300723c8c2369173006a43c422c90731daa186c03087fd105a488c81c849280c301848c380a300723b54791846d22e600d4878845924c203347aa80af036d018605180391daa41cc791846d22e600d48788459016645fc13489970c6620a4417830f0ffe49840668f55000a02bc861824500c102ce05180391daa41cc791846d22e600d403d90f108b210dc2498829105e0c3c3ff9261019a3d5400280af21860b4c84d825b2d11028e878803908b24614224917f0e22182405191791e460af408c8291230e02cc84d82630c6e594c15842918c12353c67088db000607fe3ff80ca836f0b6c86140b3a30a43c41708f5505aa430c40f80b281474614224917f0c1243c438881ff00f600e422c8f23057a06dc1e691870146426c13186370522430c16d8f5508c3042cb2940a3807a016c13980a309ce2ecc16a82ca879b461401c807b03fe112479181b721e20af48bf871108b21a1c3198d4f11aa236c19a830f246222ac3ff8851079a426c13187db194222bc36c83051eaa430c1c29026879b00f401c845900b609cc1e680a31eaa041c05580ca836f01ec87881b72109116e3168d5c889307fc203c62b00f50f3602b845a860710dc23042c3a2fe0ade7918119006649144cb42b19eaa0b6c86182918d1255bc66d41ffa30a43c40ff91790e2641cc15b86150072116479181190066033c67087fd1002461c416833519021abc12d86890522426a059c689242e02ca0ffd18521e241cc01c84591e4607fc84d82b122fe1c44134921d0d0e1a248c3829185aa430a0ffc03321e20adc30a803908b2096c36f8829105e))) (q (ReplayFast.packedGroup 6 0xa2c1168bb70cc316a45bb464794661974560871685db082c1b68a77033a06348cd8f62832f58bc0cb42258e7e154a0cbc225206a1f4c36387a312ca1e2cb9b89dd032e0e4c5ea875705da2df43a5897f1702158c3a587810cc2256c4ae877a85db08943e986c7206a1e8c3c5819717aa0e4c3ab82ed137a26fc3bd42ed844a1f4c36387a3032e0e4c3ab90350f160bb432389c913961dee9d3866f1049191e11290350fa61b1c3d1896521165cdc05f8ec9038e0e040a289e119fe4b0c5388435ac3a32e2176c9dd161608940cb836b2e6e277421a4197844a40d43e986c70f4625943a5878b0f1a5cdc4ee892110060bb45d48ba715862e4c5a68953144225543238b9d0eae4e9c6188825093e01cc2b489530ca2065caa18b8911f623f48f98e7715ee5c12323c14b20e24994ab342ed93ba08944908803206a1f4c36387a312ca1d2c3c5908b2d465cdc17682cb044e55ac4bf89670eae191c5a88a25172e46cc45b92c32f26559a323c74b12fe158c3c086470cc31d7c3bc960311fa1b549558d910e6d191e3a5897f0ac62934513895d17324e9c8d98a430ee222dc0ae8535114a1dec32886610e662e3c323925a92cf1e8c3a58c7d0eb2179c96592910e66127c36a8a231b2e259c5d04a2392ce2e8a4bfcac7157e2af24a7c5a918dd24863e9820f2c6655ac4bf4803844a40d43e986c70f4625943a5878b2e6e2774165822712422c1c82a894f0eae057c6688ccf178a26fc3af85692e0a1fb447f88030ef5253e0af8cc519664ef46674921844a0bb43e986c70f4655ac81a896513ba02fc5e0815f14de1e6e65b8a4317910d6e2d485a719610bb64ee8376844b0e444ee822507260dac176908106b62e0450a8b7f16fa2ddc55c8b6520fe46cc56f8b7486b70d6c305905886b70d6c82c879b18ba20f6aac8cd48f3715844ea88b7258622942b0843520fe33fc7f081450ada4adc6b7874b124110d693d8aee86b72aa447c42ed8da209bc1d895ef14261e8c28c949084df1b447c881c9039a14649d2422593ba0bb41ad826f041e253c9798fbd0faa15c421a82252b422e2c3cd86591d1d1e6e5078a25143629a4ba28a1884df0d6c176839113ba1e6c5118ba9174e2e945618b93169a1d7c17f865d0ad201cc25f877d2eda23ec352883d04de08ac1674a2387220bb41ad879b13ba2d141cf8b81144628b65048b949447131c32e8b47157a2b242d48f708f3728845138a0f144a288c50d875f2c890d6e176839113ba2b34595820f129e4bcc7de87d50ae210d4112879b17962b2c5e38bc906b62ef23cdc79b165e0a2c516479b9612331c65a8ca900e61e6a516c2ff14592cae56682ed072227741cf905916ce2f2c5658bc9177e1d7c0af89691806229c5de874b028a489c96e8b2a96cf2d9c6698b8716152d9e5a18aa10a6a1d7c5b38b0c85db2ffc10782ec959b2b342de820f17fe29bc1178a64959b0e444ee8c04955329c4537955914a123e66038aa885db1b445ff83b12bde23e4566859f05d92ffe36881c917fe0732602ca7114de29b45028a2914d61d7c96e8ad9235608b453485a914c60514afe8a64980715845a18779249227524eec20718061f4c36390351d92422c3d182cb0f1649f416c89dd0eb1300e1c88a7718060e7c1b8836d040e590c6024c079ad62882602d059180a05140aa8c0d1686301c5da8cf718b130366648cd70aae169c4f14c0790b236245bd4c0595ca071c60295151eb130169d28e0b19d9300e103837103921b44b388bffa9ee4e92192d12720ce0c948b34bd79292082c0cc86ca97ab1f5c8f24bd18fae58ca592c1552ae62c925e0cb0b176702fc55c4b9b94d6316c668946d248d2cbe6648689165d2e1e0af8b678ac601cc90c91b496a72c145838cf716112d1e8da8aa1116e14d49584b43941232d2597ccab0f3632da595ca691786386c6634b25927a478a572d2a52b820c524d1c4bd1345182e66b8b81161603a462f41c18c16070256fc56d188d0a2e12c828a9543158432e939513a92a5e3af8e1a9527010c404425d952e2a4c12e8aa0959b1e8ca8a82ce95834d343be47bb8f762d0a55dd0f91cfe04547934a97952638b412d8e389527394412e904c951b11b41674a4d96a602fc5ff4a4994122faa521c5a91485291689d8812948712f4a904a3394122caa44dc89b116d28b67e983b122210c8e8338323224d282e6cd8a0782c226d495e93349403158c0af92192a8919ce2b1815f0ce65512145c661051527a615e90e693c7170c4598b8128d6317a4ebc0171889268e2638b9481cb03945cd40b38bda02ca4cbc10112c111269518449034925c655c92dd1701258e9d387a092c30ffc0b14921aa663182213c683040618fc21349118e06441a365c6cb0251242e1e49490921301cc70348e980e60bfc6d54809a4763eca36fc4a71011176636f8a60883b1f1c2ec42418212090212fc25f0839068e1c281a2896f268c61f44a1896e12821e6c1070799198e284866291b700ac82e40a384da028a468c2bd18290f863ab83e0819709cc06548cf822e2b32185cf6f12c50996132830a90e30dbc43848c587163132457c17d18f521ee54e8e848c0316a47b045ff8bfe180243cc2631f1521de081806f29ad2176819952d0581213ea068249280a0b92423c56d1add21166b688b687c30f84291404f809e) (q (ReplayFast.packedGroup 6 0x1f2c1c088990ef62c345c18147030233fc2d48d2a843f039410581c903763d7cb0c80ad076e29dc7b141818ac6051caa2815f030222cc03592110d1e04a2101c0f51eb907661e192b300dd06be10f8293150e40b45534173963e4b7c18b41638da257bc6d481cb29221e8c3c58e2f249d0396056833d184e058c0fb80e5199e03945c080ad067a058c1038ae701ca0e7c585815f035e29bc2888cd3196e1e6c8da88b324224da42ad8cc103b208cc056838b06be272c21385b715ce334c8da88b725864a742b18969030e229c655806b02965e3466481732dee280c14b887b0d45076665b85a9255a01ac50041af867a4cc466b40e583b22df40b1833d2662081c0ec8a6b071602b45738203160e057c072875f28c6191c66240e584920e2c056929d06be4cc44fd80e50da21af41678233035e109c4cd4203999a29ac5838203152e2f12101cb0717f6039470d807305160ed4368875b1c8a080c16780cb2ba507660b180bf067a0e2c0568ae7073e076494e824904de0a7c516895725ba1b445cf86bd05960b3c14a82331bf206bc804429f84de0cf40ec83ed0ac2058c05f80ad13aa22dc45292c306260a7a213c78b274e1dc446243138ebe09241c580ad253a0d7ca99877d2f321d2c328815d18da34c46738233004a0c4c8e28962853f09241c5929d0ac22b9c99892dd174613144b58b99084e1d6c29a88c5114e1d5414f4427a58622943bc97990e96057491381511a6109be0b18207176507661f68163040e02fc056833d15ce4cc41cf842704de076451686d1059e08f47f68b191f2507663af856113aa22dc45281d9168909be0b1833d2662081c0568ae7017e0fb42138a4d168e09ba213cac915662b143af8aa087db058c05f8a14879b15bc11e95852a2a1fa21dac65d07690cfeac282ce867b058c0fb833f16ca058c1078163067e0cf40fb8b80867b058c0fb83ed079a0cf41c8833f17062df4056842716fe4d1c3e986c707021e8c28a9408884f587c8da88b7114a4b0c9f389b516ea1d2c0a2922711dd0fb60b1833f03ee28521e6c163067a0cfc0fb8ab8867f058c1e6833f041e316a19fc3cd067a058c1c8833f041e333a19fc163041e2c1c2b48b9b0ec6059c0568cd125b60cfc45292c3156e2f121e6c1cf067a058c05f83cd14ba2be42b1898f18f216a41c889e3191d0f360b1833d039e02fc1c88cd701d22f0219ec20702c5075641e8cd282c702b4a9a8163091207520ecc56926a507560568197832e1dec82c416382c612245c080ad2642058c0ea83912f7e12241d9877b1706268c1c085bd073e28b4330875f0ac24a240ec8b64861b1d7c2b08bb70afe3fca137c39f145a295c5d641d98b820c320eac163091228520b1c0ad2f7e02b4a9a81d502c6333a0eac16318be109c0b18391039e0754a3588b30f6230341378cb683ab058c1c88cd682c702b4a9a816318b602b4990816318ba109cb0c8391098e15842e388b324224da494381d90ab60cf44ca899118ae2bbc2db83b30ef60e04bac8761288e034436a858f2f4207542d0815d038e0f34939896117690cf63af881d2f1507660b1839118c1058e1c880ad26420e7c0b18a09199a556469486d104de0724b9e81cd0f42539469f81450679058e21380ad02c608bc1d9877b1965058e3b181672c320e442d984c72ab2158452d88b3116e484445292c319be065c1c093ed03b206c42c480d1038e228c0a283ed136a2c344e789d31796058c9394427884e29bc1c881cf015a0ecc3bd88f914a25564538477b8da20724b9e81cd0f4253947c882cf0596401c216842b18724a8a213c7d50ef50f3612c82ff0cba359c2138fd2843f087c1e649218ae606b493943cd879a345c25c8d2282e7251c0b99573124204bc3ff4921aae63fd2262cbad098a2e3a477c97116f5221e1178af4904b1d8c6e38b7a903b0e040cb4559a65a1562401cb2524f91dee05683ba8ce73d3440e810f022a3a82323d059199a47c40d48ca6891302b424445c18e163f2a1dcc6ad254a27621d6c08d134106b604481ac86ef029c5e9945b15e10bb624782e685172aac17f8d40832f0ecc056c197041607242cb8f5f12922264056839306d60dc417697190a2e0e44aea828b12450bb6056836b032e082c57283932bea07240dd8f5f05da1e64167827b061704a4a0f80f500dd0bb67af95d5124601bc07a812904f63742116c15f045902b60cb820b015a0ee45eb838b06ed02b60cb8949015a1e64a7b40ad8faa065c1058bff113202b482c40e59a4a2ea2056c1971292082cb0c8f5f0392165c0dd87cb274a1b348ac82c905da1f541d68bff028a020c44c839f06ee0c2c2b180ad2bea00ec094813101a203d4169849f06b6170445b92c31026191c5d08baf01ca2eaa323c35b168a387c7b88bad19ee2e8a116d1cd102502b60e481bb0b2e051444c815b015a5bdcaa68c8d025201ac323822d149241fc5de4647970232dc2d48672815b006c1e1806f12f603d40568128845b07240dd8597028a2264b7b954d191a04b424f86470ebe08b2323c93b16850c2e0e493a50d4a05147af9619126a5bdc18595f5007604c424f864715ae505c569464796a62c2a185c9350376165c0ad954d191a04a4096830b1c7e01ac24f86d50aaa2c2c5658a330c8e1974298875f0e2e2c9c44388ee851705ec8cd422d9686) (ReplayFast.packedGroup 6 0x60e60080d70ac641ec0c1428b843a088419b418382c208b406b856318320a2c1b281b903ea071c0a28183258622dc2e185a92d9625d4075436586ca3064145822d01ae158c4a1894516b616a42e188b7114a3dcc5b0943d1ade15b495343659832035c1018c11070622340a28fa5051630dcbc788b3242253048e0428b845a080c60880d70ac60a2c7f181452bfa072c0e681b103720d9405f91c1242222cc3738c2d10da312a1b2d5fd045a035c5ac86e716c241fc5af428b81ae20449619211116e170c2c086e72382226406b894316be1adc4368b58845b080c0298c0f189e304406b822d25ba3062116c05301ae08b4527889910b62d8a116c05301ae587c617856d02ea35bc21a420380a60e4461041f782c24f52029cc1f06ca30641d981550516035c0298c1122662b72029c1f707660e7c1b28c1902aa051414580d715ba1d7c2b085ad02be33fc49c92c30fda0dfc2c0857b116e23fc43e8861045a296c3be863500a611ec20583be83ef0ecc1b28c1902aa07dc80287d31fce0eac14582031b1a28fc56e8c1d06d62a5c5d843b58eba23821d9c1cd03ef07dc5ab80d7017e307a101c20305150e2eafa89f08407035c10183899f4a307a101c20312910ade70c8f588407080c14580d7017e0d9460c815515d6080c1058c1105160e1c15b42038516080c1b28c1902aa035c1c4838b07662bac06b809913ce0dac5d880830cba2ba21c5c365183205541c4828b01ae0e2c1d9cadb2ab22baa1c5c365183205541c4828b15d65efc04c43898516080c15bc145111a035a145c1f716ad080e0fb8b57070225b41018365183205541c3838918222b74600815f12de0d9460c8b3712460a2ca8e8bb1183e1404609420392da0d9460c815902a2080a0fbc89903ee0d9460c80ff15b907de15b8365183225b40fb81b918ee01bc91242b781ae158c1b28c191822307c3af82b707020e1451f896f12da30040bb877518e2305c07e80f70962171c45b88a511064b0c8e1882f0e960e2a15bcc1f18221d7c06b856306ca3064a6f85150746470c3a5896f12da0adc60081770eea0e5460b8c7101a203f407b857d07174ecc60943798ebe4c7a1b3c5570b4e0de42e1436581ae4eec60f435f8aae557206ed13501ba319206bc0d718350d3e0af83870b0d0d26a268402867f01d43f284c3108903ae0758922867b0514409431387de12a42af815f0902597a0abc15704250ade0b0832d0642555c7f1406780ce0d3a154c99f04ab53940e540cd8ee217cc2f8816f0ade140c0668e19055209541b282b72b5615e46dd9032856f1dc40b785030ade09541b38b170b6a16e46bd8d53176215e4141866f0ce2025cb5e84f91bc60e2c3ec42a984aa0dbc0668e190ade0aa415b8313067a35146c581990866147219ec0cd1c320dbcb4382a886273864b438d451b16136c3628682856f165c6c08bb119ba3512154c36f019a38643b885f70bea011c0b7856f0a0656ac2a9840105520b045d888c3033248aa154c047019a0dbc281856f02de56ac3b8855308024c343cc8e190bee17d4915819911863b545d840cd8ee217cc2f3816f0ade140c06682a90a3e1e841b185950c9a0d941b79159059d0aa61548093019a16543cf912d0a8e17ccadd83cd0cde0adca4742a98ade140c0b78771008e154c20085f70bea0554915428d851a440c885870522190a36146870f0e12444a146c9112209084e8cc870d0e26467a0abc70b0e2a4672072c0e50216044c78740e59e9e046474d40cd8ade140c0b78b170c62011c36386d1019a0f34b28836f04a203943cc81571f0656ac3588289127e025c27a8cf482af096414e83331aca36c46cc80af0519033636882c9019a039636886c7012605bc2b785030a3e1fa45498f830b2a44b43ce40cd808e1e5c154856f0a0605bc58b80bd0ee217dc2fa8f830aa61694358840101764d0a023c16f0ade140c0ab80472c52561428f80cd0426039458b95bb067e1e642e78039094241f41948faa81cb15bc00880132b0a055c1f0851f0eaa03940664213819a055c28f8755002600442b78213238a0cfa109c5030ade05bcac280cd166258a40238b172b7613c410984f481cb18148e2901a819b055c1f096290a0605bc2b780e506de0aa46ed851f0eaa0db4ac28e2b267648141898c11176203344618349067a0d7c1d98e05063e390a1d9c3a104d2389a1afd02f074239e219ec33d06be099c7c2831f21990d7e82383a120e90cf6136826b1eca0c7c81d43138ade5614006885c861b158455142a98b2e4cea14fc2a11d4a1434771429385720ab47bb850d214d0a2e049884e84df0b1488b421f9d6a3ae41598eb081cb15bc07241978c4648320c0c2a92c8214b2072c1571fd502b62738d3681270394041818101260394056820b1132065a0c0c0e5015a085ca83409381ca02b41cf83b7251e082c4a487cb0766051410f826f2f2a0e047af88990ef60a4c0c0860b039206ec3af809326720a7cafa8923040657540968b8b0619024e0e481bb0126127ca21828b053f0d6c4128b6c8303278407481810b5231e2149c5bd052628cc5a04293961607240dd8293053e2c14afa892304065754096970b061b127c186429f8ea621642df8af2852707240dd8093093e505c582828babea248c10193d284df087c07280ad04160ecc4a48145251e)))) (q (q (ReplayFast.packedGroup 6 0xafc15c903c8be7190c33e45ed9d6a0aec75f45e78bce3bb41508edc8bcf0ae415690a0853f0a7c15c82a11bd517762ee82b9055a428a2eeceef05423b7a2e3ce751c820ab46fb45c1aa5a38da14fcded055a38ea11ac0932c7208d415240d781ae0a7c15c82bb1e563ce42868eae8b7f024c11b96390b7d0a4e6ac82932e7617741518f7b0a1a42e22dfc7a3274a0ec40e4429f906e0b144f9429385260a7c4f945ad9fe2073206bd73b0bba0af47d1916f0a1a460a009c01301ad1626009892081d7004c07545878026200a2bec013103504be009812e8af7004cb8a45798026186a20ec013083907c600981f08abf004c7ed455b8026302a2a6c0130a9915660098f688a6f004c3c844d38026134a296c0131ae9147e00994d887eb004c1fa45118026280a1c7c013071d1416009939c8a03004c7b944db802650a2264c013276513160099160894f004c98d448980263232240c0132dd911ee00996f68887004ca5f443580265662219c0132ea5109e00989068817004ca3e413b802604ea201c01312451006009952e87db004c37843e180264e9a1e3c01324e50f1600993168787004c91543c18026478a1dfc013088506fe00981be876f004c8e243b380261812013c013004d0eae0e689810d3a3e421c8c66b0ab1085e10b81818b6a024c02992f30faa14e40e681c90b464b34845952b1cbe06021c5c01329cd08b6009822c8713442c87482c51df10b7616e903e86d704646ca43399bc20dac193833886d737a4754433b85a604a219ccf03218d079619c81e50676129c2588d2286771a0419cca9b067212bc2598a9086732a6c54784c71a3d079669981e5097a348219bc6c700a50b3619d89d4852336a402941eb844e088c7af903300a507660fc941a830721a49618865250e48449d58c7526f502ce00982272a71020eb1c82a480df178492a83628043004c0e481cd02a6478a00dc1cd02aa1584bd488f50cd605144af88e316f5004e2f680130036024cb73401b9352272c00d8021137e0f0448989b1045e2532010c021073e272c48d8fa511322532010c9cb003601bc1e183c700421d2c04180b3135a46b40a297af0b5226c426484708167272c3f2889b12d1020e00d83c32c9a24d2010c01b0786593449a801b0786148c0a2897b135a1f9403a93a2803701bc059801b09ae060a00dc01b13a600844d4838b016616f4041806f1396246c4e3822f060226c47cb84cb104624d2059c0b3129a006c4e980211352076401080830166006c03783c3070e0a440f591d312f2271c02982f7137e0ade1c3875d074d07ae05981eb06d50a4603783c7078a127c75e95a70dde1f6487c90130522086402989890da206ba0ecc021010602cc00d806f03b20dac15b87c3093e3af436a86ef13d6255c4ff873d13e90ade0ec80b306d6006c1c589d303d700844d489bb03d61cf445986d5059a14ba0ecc3c300de474c010801b0fb231f43d140218042004c04980530bda48fc42e4083802617ec2f681d9066e024c04183b70da60e4c11c82b6866f07640598337041a0dac4e58fa512990cde0ec80b300360cdc1c4833906d60e2c7d289ca871702cc4a643899d021a843ec43378d820732059ca7925fa4c540f986c080371e2403785b70a0a0f1c2d281b12d960cdc1c8801b016625e41b540b3929a01bc30186fd01663af4bfb80d1093e0e24459921103a60e2c0b38998871747044ca438994b6551c4fb401b866e26fcb65801b129900963cc82a48037014c00d80250042004cb568eb3017e272a1b5c97313f10cde63e88e6859b03447b742cb85b60a9215bc2c100a50a9615282a78596014a148c29105f20bdc48e4203841234520f5c35b0b89060e3778ebc81f3325c64883cb1925037616682a700a5035e2dc97f080a7080c51f80531842035c0c18891183246f445a866b01f2081406b93310f9629dc572889f01b903e619b80f900a607ac15b8aec83d70e24029836b131607ac4a1438980a62634b65894486d7236406b836b183246f445a866b11d605140e88b6086d7081444c95f5128a250c4f842b7923e2ad2116c2050715080e07c8203045a2b740f5c78901ae07cc07f96f903d630640a2858515ca363c472422d840603e4029898d13163e6c576420396ae060c10180d71802307c3b180bf267230645728155056d080e0c18203183e1e249988c11045a52d460e422d81ae158426389d516d622e41c0935709061b54b9288851761060e56e80f9830603e460893310407014c61040f9873e035c07c8203071228fa101c0f902be08b406b856311ee060c0838203074d03e60298c21030603e41cc8b56845b060c06b8053070208b4610876f06d628fc76d86d50dfa121c60b436b845a0e7c19bc38901ad08b61c080f98306014c6108b57254203e4101ca3f00a630846a383011102307207cc18300a630849508a3f040622dc96188a502fa0e7c06b85bd0ede08b460e84c70f1212ac60f8edb028a24dc36a874b01f108b60298b151841080e4b7896d00a6308406b91bd236a3fe460c418384063044600833703060e0c5ab4183840608b40c18c01066e304406b856306d6250c4a28a112dda14dc5af436b82c2035c2b1814711ee061c1d38a3f06cb043c08d92d0866f08b460081832732058406b8a3f183a307c4b491b525ba304c45b88471831) (q (ReplayFast.packedGroup 6 0x2f9a167ca9f143a4cdc51842c185820b3a2a7cf9516010d2617d80731ca10046104971e801f0034008800f06911536020813708ed149615286cf206511163bd92370de90ff6347847687c7083446b40e581ca3bbc7a3810d21b10a168eb89d71e7d001e14280070d1a1a2c6fd438f84620b3a184c22f197103d626b86ef01ea1f44ab8428d8d76072a142c28d0a490a0e32c8309045e111210fcbe516922f8c7cb8ace81eb03d405b879b115d086e10d821f0572407210dc21f1f9a0afc7d740f582060e3c07a889b05a60b5c2668093171a0f4412c84d710460dd4141828521aa416c8a49655228e086c785438f844e1bbc07a83e309ae0a5c1c785eb0ab10f8e1fe825e871f0e3c1d986750e69097e337948e81eb024c44d810305a60b5c07a8101016e1bbc26b822707c60b3c330854d11c6097c1c783fd0c9e1cac2e7837b245d097e26b86610a9a024c12f854f267d097e04986ef11d6135c3478b8d0e0212542d081cb28b610d4bd5880b1252545c461837b11c22eec5e68d7d0486388c72e8e31081e097a475c4d701260dec91785d084b7383c708825b1c19238e26b882287c7024c5c6810307a20b5c07a86ef09ae0f8c46cc3370e690f8e44f80930d1e1caca29866109ae51841b983e30b9e15cc0538f0b1cb623648a448e1aee63c2c72d88d99482451a44dc4d70dde02dc44d88c58f360b1a457c6ef113f135c44dc7d10e6d224679882bb1ded0dc63148370910b191c23b4833809a20cc590468d8d1a36bc003468d9b5e1a32440cc9d193202fc5b9487d85b604b243dc05115a921de14b82e6909f29a453983cb14e918d61b9837503320a1a22fc5bb0c69086e08c845f109e086a430c40f0c1a164242ec11501891a2e089810d1bd90a36088828c8a4b149408d868a8e8b1d141b1484fa61e000a29dc53b0a96069a423c125043121163b783688fff5bac27d41c583720fcc0f980fd01ee0712302c24905d116fe08a8eac8a1f334c655971d1981102e04b830a838b0f1c0e243df8286009a146cdaf0a4a042477b42138d3e0a6a0abc28d02ae1c4410943a58be2113420541f185b207c21b8c6230e690996306841304c90db61e48217a4d2143a103c6471dfd080e1be83a483b307640b98c9b19aa2c248998cd283b305cc0ec8cc71612052c1b641d9873e080c0ec8a6c840716f40eacb4319a505ce101821702e6006c10381d518b9081e103820286db334c9818cc6840f0db46c141738406081c6968203042e081c1dd817318ba0dc42df8c65028a05546698859198d080e64d83df0c0a073c3ff82092e3e412c411849f0b7a14842b98cd319aa331c117848b196a23cc10180db197d20f61f083b70f411ffe3ec83dfadf600e466687ff107a1ffc6698cb50b520f7c07f96f9028a33547b38cc687bf2dfc82585a90ac21dac2e188b3116a22fc943886310de0df466a89c1138a29b41ee89e7074e209cbac9447097a1d3c1ef483d99d6282468047ff82c60df464d45ad8ebe1584506429d853a16b22e0c29d0b81020e14e808287570a741d540538ffe014a41bd76100a520be14e885c8afb15f402940ad815a014a0b1c16300a520965498052903b2a3402946cb8d96014a049c09300a5202640480528bdf17bc02945798af2014a40dc29d1d29200e14e8da4890b121402947ed853a39523f4c29d1c310f5e14e83d68f0b0a743c247e19b0a014a2adc55b00a515662ac805289a7134c02947dd853a227a35ec6bd00a51f5614e8d088fa7369c02947cb853a37723e1c29d1cbd0bc614e82f08f370a74a96438f871e014a3c8c29d24651dee3ee80528ec30a74891475d853a52e2389cf9300a508de14e82368e1f0a748c644cd899a014a384cbcf00a51bee37d80528deb536c0294585853a1612378c29d20211b4e80480528da31bd402946cf853a2602366c29d204511ee23d8052886710cc02946c9853a4eba363c29d2c711b0e14e952a8d8356ec02946bb853a46ba35bc29d243d1ac614e921a8d470a743f045e3853a178a1dbc3b700a51a8635d8052846308c4029469d853a48fa163c2c700a50a5e14b8052852b0a5402942998532014a0a0c29d028108e614e82388d1f1b24029429b853a0a6a167c2cf00a51a0636780528cfb1b3402942338466014a330c6c300a50b2616480528cbb266c02946478da2014a31ac1771f0518c671787572dc914865368ccd041a085c66992fd01322dfa10bcccd041e085cb2187d50a4218c45568b411a3622bc8f295348c63333410b820f0faa3ef497e85212c8629b45848ca916fe08bc95d8cb5099632fa0ecc20b0126014c59b83ab10b9006e00d8c6b0c6a006c4718d0118ba1d8c9f4838101fe33e4b99875311e64a1c3188a5903b2340c0a287ab0afe457a318c01b0c6a238c6808c5d0ec603fc67c973311fa4aac0b581f319fa2164aa3814520522ee4587401b8c6a2e1400d87d51749006e31a8b85040e1f2c5d68bab0c8e317400d874b0ea618c2323ca47173e59c40a287531f6118d63028d7116fd18c69868b9e8c0b18145d683f313fa5be40a9814d10ed18161cf87a50c0a1f6230dc3f301ee03f40f583c72df118165bf83f303b203dc07e81eb078d17de2fb83b10c09182e15d8f348c0b0a740e6973d0b09180e2f3831f1eee0ab475345fb863e3a922fbc29d113e00342e084308beb) (ReplayFast.packedGroup 6 0x1424bb3445d9532357c6b1845d1ac114e695187a0854314e428182a10c5e319a2a1c5030a0e568a29cc2a122c6140c5fb859b0cb90e4e1c98d5b1ac60aec6ab4393872630ac6da439385720b146de42ad852a0a92150c59d0396088c2cd85070a06150c29c804116ba10fc5b486230d3a1d642ad87a084ef09dc1568d5b0542355a156c2ad054636d2141c7c30f2a3b5210fc3930506087c00689da85070a0c320c5f50125180e32085de85070e4c34c809310060ec41418ed48bf74c540e5852b8b3a1f0a1c9c1870726024c36186610d0a179c29585fb01261a141c981870d86198415c86028d0b14ac0c3839301261b0c0e690c3076242d2295c1870726024c36181cd0a561a141508c408d0b14ac0c3839301261b0c33086031de1198635180928a57024c0c383930d860ab415186850d4635521c9c0930a4a024c0c3876117ee0a4c65881cd041629a406180930a0a0e4c29543398672378433082a321bd198619c8f148cb33b8415182b92171195677082a11dc5149e77285271e3519066ab82b31aa117d632085f5200519067778f0905663b1a30ad0e7057e41122fbc2b31d9517ae85d861521cd17260e6973d0d861e822e3cd9f199a2fa425f8a34892f0ffc08084968b5740547df8341203115e602081cc8abf1c3c2d245418a7a1504034455983ca2a021ddc629008208e214ec7d7041e0eec1078bd10fae0e4c049829d1da9153e517822f141d14ae76f8eef05423c22293c2a11df1087e34c821e875f0ebc0e6426fa1e209bc78045058106061a146c7a3066e1afc14644b9932e0f1a03bc79d00ee1e8a256c38728d62194370428d851a3b52232c6991a31111e2d48746874b3f941d3437982be0e1c1d3920310ca21a42c792872586413c3d5436b8bd20e921a4cb33030d0b3e386836a84cb00c413242c981da56fa141c5f7012508a6104802083ef15740fb40eb83ea03aa07dc1eb07c1014e07d8052843f0a6c0494187a0660b220c1c2290e820eca07ac3c10b4903c633e857881b7024c3f040a18f12157a03bc78b0a09006606d87d1261235e45ba80db0fa25bec6bc8ab901b603d403b87d1261235e4ab6807501e20284ad080190da20bd4799910080331f44984956d00ee03d403a80f10142568406d92f51af25bec00c81831e663a0a0c1c3370c1e1e6c21840198f1a1e2c2d1859f0b36568403a96fb0b6a1e8c7998e83202e512400b801900ba015c0c185c91a9a1dc41d9862d20c648846324183a32a125c25684b91721028698496fb25ea55b42858503185218c440a81eb02ca1dc433780a11d1e37dc0c18797262a3a449738e830d6639420c1c5b50da21e7c3e185c682cb14141f0879e81e303d46bc80db16ca01d42b3838502c21c740c382f510223d0c36840db81e2036c07a83870fa24c24ab6816505ea3e5c66086df196d059619b87a30e963e546608cb71f1232aa078c0db01ea1f44984956d0b7a135c9bb95a101e25b7465540f180ea03c465b8a4b199103c60af838728564caa06dc0f50fa24c246bc96fb2ada16f407880db09ae4ddcad08b01045e12e4bd38b3c81e355b42de88bc81b71f4498496fb2ada036c31888150e9603c42a78b2c81e316f4117818281b71f4498496fb2ada16f4ad080db0e722cf206dd56d0fa25bec07a8387043e036cc008387165a2ca406c975902c9036e2de956d0fa25bec14182cf00ee03d41c3821f04b2173c24f80f1165a2ca406d816591e60de2078c5cf093e4c24b7d87010b6a16f411785ab07962cd46ef918b07de036c2238d3501e221fc444846502ca427c80f8416859f221c57c421fa6125becab685550a56149c2e784d7059e087c2b28182859f4c242b4856719550a0e3e88333070e35e4b7d87a5073e0dd47ec421f963634d458e4183adf62c2a07ac7d126124bd46bc956d0b7a03d450c8a83045e2a2a07ac7d101ea4c2497a8d792ada060c5348631102a1d2c5378f951429060e3e892f501ea55b40c1931310322a520c1c7d12ada03d497a8d791436250451240f5a5ea35e4b7d956d0b7a195203bc7d125ea35e4b7d956d0b7a03d432a818301ea1f44b7d956d0b7a01dc568822f15ad01de07a87d1261235e4b7d956d0b7a087c03b88bc843f0bec3e896fb26124bd40538e50830703d43e896fb022735e455c40f59af203d45a287d125ea5bec98480f50226029c1a44113adf64c2497a80a71af20e7c50c8a0f00f20dec73340f581ea0b3c3e892f52ada16f40898183145e08bc51c4183870e1f4498492f5266e087c9d581b105060e9cbc9818285071f4497a9309070e4cdc10f80d302be0bbc545856700f249ac4088817104e47cc36a847d26fe194419b8732843f057c41092c324d62a2a089c38701ea0b3c06c80d32422219437080f5059e1f4498492f51af25becab685bd01b20e1c14191d117c63e245f640f58fa25bec98492f5014e35e4ab685bd09ae3714a3085cf0aaa03d41c3815f0ab217ac1418e8d043e044c320421f8f4a3e5c10f84b917d917ae3e883488ab3029c534855914724104ad086891d05156699b8f6b145d03d63e884d728c25bec98492f5014e35e4ab680f5143628645348a0f2b42585207ac7d109ae173c29e80f52df64c2497a80a71af2196437784950b3e171c36842cf8fa25bec98492f5014e35e4ab685bd059e0d245a58bf3045e))) (q (ReplayFast.packedGroup 6 0x1e1678e8445013609fc91d917b22de3ffc09081271ea6144c8bb44619e3a43ac38087851ce209cc13f909922f611843c6cf5302423ffa3c3c25904fa09c48bd90990eae09e23c2cf1d04660e3c2228107227e09f4138917b21321d5c683477b85c23d4a3b4d17b04ca458c8b74765a3021c948c24757880a104c1f3916e8bdf45bc0519180888b0b0411187570ef617bc022862f11ba072c7bc87650136021421a84448ecb116408387571e3a000c3fe87f30ef6011431788dd04b20a9427391771ce255843a282d322f6426420a82788eaf458c9a5474784c21bd23a2c27d227d1ce616a82a48deb0b4c84c461585aa4262159c2b32c7d0ec636187991da90ace30a82b305723b321a8cb75195632b48998afe85e70bcc1a88a2f09862fa21d7c3b1075d1b7e1f087a08d5b0a6c006869c8baf399486f81151e29110e28194eb26de14ec2b784430aa509ae1e285528323398413581911c4509ae13585d68d5312fc25e8ccc855b02bc15646a3894614a4637461984f61862332c177237518d631a91a323421c1c88844758d62458c23a463597f2445c38187112231181e29f94fe84df0b043c2820d04dd06060c080108bff135cab680bd0b6a17ec3cb854520ed09be0c080110af2083ead281cc8303083c0c04225844a09ba2f9c2b91e6d17b60ab81728b7f38242df8f808ba709ec40d455f8d62157a2d5c7550eae0eca2cdc2b91be9162615d82c51bd914ae0948c488a4f43ac8bd870b2301148e2938ec11dcd0ebe0498eb301260bb410d81c9037a2312176c2ed1ffe3f5415c8ebe85db0bb416285ec85db3f3415e8eb8846b2fdc45d92368417024c2c486cf041614ac0e5420b875e087c2c4823501261b3c3cc81cd0762007c5b7820b22c604dc2f1852305260d84005803d14d21774122810504920bb21d7c58901261b3c1d745898582024c0c3852b03920ec42fa452b8b46165c295457390fa1cd22a7c03d026d150e14a84348a4b1ca459d44f585a604aa250c5630f0d120e3328ce888ab158c3544449840a1a8a20cc04d082600c4892807c8817158492e87e4871b02ac06f434d8a06319a192c0b900c617fa18ec39510ed0a1e1cc828685ff0f143e242eb8f8a120c84842e584ea17ca156c02b10b90a1e0bb8844844b089479d82bb1e45089615e82b92309063613e879081bb06f422a8a8880d3109c42240178f12005c951837b06e60634a3397f7072e1e6406e82d50bc2211200bc0170f320a9400b87990f12089403482d705b65fdc3c7837502aa1d64ad1861f0c6901a600b879900d209f4160406983d6005c3cc82250f8e1f24034837501420b041cb81eb0d86010490382ad108901a611281eb033206340ca8155029a054c14386c32c32508420583c700d2265cb6c937d104a128412184190b5508960d682c084130ba491c82e4833b0b5c16d8eda802f07ac3c4946706ea06540ce818d0b7258dc0aa814d02a612043128fdf0eb20fd41e2850707024fd42a982eb0dfa14943239619078e1f04aea80171f42563a0d6c2712545019e2138368802308240d6801103925fec0dd90b703d6054c18540118412072400882090b4606f40e68585105d00460d685730412174c4118a590b6a586400880670dea054c0a6818d03d6009c00b81c90b3a0d343084067917607243238f91039a4e941608519246d004641182090022019c40e86471f21019e0d68a5904124fa417f83d106de05bc0f596190ae6174c41185b500ce11ec85b937302a60f1c00b92670aa5019e160801185fe07ac00893e9041258642b985d3104615e437a8449078e005c03382090af206b452c8e0b06de0f42033c8230ae608242e981ad029a0044303857906362fdc21f818d27d229640b985b5044a1e841e8859b00ce0e34ba442258b6a089217fc2092c3206b42b985d3104616d418e82230af2004437a818d078e0c94224801705fe0896ad185430449112645d8647246e3e4217fc223078e06b40a680110c0e08242bc831b0ae6174c4118bf7002e10fc27a8997041215e49f48a590ae6174c0b985bd1c160bfc03790e321960c8487b4325841206b437a814d0022181c3918a6085ff0bfc192431d863a0b02192c3010a9e28e218ec1eb041258640d685730ba6208c323831d02de0dbc23d90b726e6054c36f83c6863b5bec3cc820915ca0c9418e90790642414a18ec32b063a44ba034c1eb02a6053430383c700d25b6400b90071f2108a673e89ef1cf506b60f596fb0b121e64104857304520b040d6844885ff0bf417f8a608b13162437a820915ca1d143b289590391162610486ad03921bd40a98209037a4e942c48e0a8deb08240e642278446089c06e46df802e34321ffd0c70642434a00bc01707fe1f0427a46158c2a3bda351c6a314fd1b4636a8053025e4384013451f82ba147a359c0fd01ee10d425546a383e6082450b80bf14f519663cc82c0896b1f24b1b42f385e60d4425a8a348cab196432a42ad855a109a346c5e905351a2e0dc852c8d130df444045d98bb229c21a8cbdf06a22f6a342c6110395180e00682388af720acb5d42df9c8e3bc487590e91e920b7c8724341a1ca391c8748341210d151630185df05720afc6bf4185830a0e6c3c485b90f421a9481586d51db634e42a287690eda03dc2d2857b2bf5198699c8a688ab7239453445098a06) (q (ReplayFast.packedGroup 6 0x1ed43d0805b0396005c89f405ba9ca10ac7f6404b8e4a28dc51a8583256a29a48de88b926ae1c5c24f84af278e28c2024c001230246148bd82590b061c9409986210e2500de01b90ea806700cca0c4037a30a00048c0803722f61c9403e4037806e3d4c00082cb230100de22c80290002460478e82a500061ff43f187db0c2900a60009181059643ac7a9810b1e39000601b8001009243aa000c0290002016c8bb804b05821b5401787350e6e1b2413a8e710d6e3c743d688cf22dd012602d91770e1a00a402582c1005e0e7c51b40298002016c8bb82c1213243ac3868029006e0124738913f04fa1da2024d0990052031c1604037a1d6016c01b9176805343ac02d9177005200de08c8f1c80530b0400086b722de016c8bb90eb0e1a012c36a802f146e1cd41b886c9047239c401484111065000602d9177058200bc78e80370002045c7388fff00ae001657d913e80030004024909880033c7402d9177009643ac3868307109a212c3f187fb2d12000400280c48093032401bcf1d00b645dc02582c10daa00bc7a980ab08fa043443d9099006e39c4875870d009238d40304037844600f4139803680b743ac02d8e7101be44fc02d8e7121d6012c16086d501c209f4138852721322c84187884908890386025802f1451037e08a8f1c81930b4c15240c1a30a0ebc89f405b854a43ac02582c101823c7406f90990c7244fc0648f532d16042c05588350ff6016a064c02f00ae032206fc2c11e3a00f4875804b0daa00bc13997a505861014216917b0a4e45bc3069691115a214461e82d31ea5030616080c1018f09ec89f40c1a2860b0202dc2c1018a000c01a84592cee45ba025d13f0582012c7388619058203047a990eb1e3a042c0258e71018e1b54017862322f6149cb29909900b6032657d8ffe818f09648a1404b81823d4c8758f1d02160a9412c82c1009609b4130802b227e45ec84c86230c860b444c281411f4609640608f531e3a02ac16082230daa024c14b83b3018e0d0c0e040c7a2ca00bc48c9129044204d43ef880501be073c2ec878f257103060608e7121d61d1c15240c185820964017803d2be6030489f40a5833e44fa01bc285146100be16090eb006e4264017826104c639c4315917a805f0e347a9805121d6048c8c0968f106a20e43fd87f5100e0294386917705c639c48bb838d1ea600bc0838f1d025202ac0158b132eb603842028479018e13c2052c38d1ea6048c8c0968f1072201c028863921d6041c9298f1d0156038423e9177014a03241718e70819343ac1c68f530246460408386390ed2494a052c38d1ea6048c8c080512d1e20e440381071e3a02ac070847d22ee11e43fa802f0d9239c40948b1300f65d6cb504037871a3d4c875802f020e3c7405583cf086e00dc1cf8be11a1e45ec0648e71014a08147ff40c98056104c8b7923b0d6e11640644037879e10dc1cf838d02465cfc20282a51e3a3d4c8c0802f17e211f48bb84e109d60b8c5f580bd0a56333473885a9162617143f88461116e07d410288730d6e4b0c5a78b0922de204c11b8037230510de78e838d1ea643ac0919181005e1c34293917704ea343c20284371ce21e442308b12879f048c01783cf05ca149a1e7c25921d600bc1e78d0f22f609b4738913f216e02921e7c12321d60e34017973f079e0b8c738826d05ca45ea1e7c12323020e347a9802f22ee11f465f439f84e244fa091c1230e724262091cfff073e0b04091818d227d048e0918f1d024e39c401590eb04c20e347a982c1073e00bc2308ae1080a1d141e744618fe21fec46d4123873e0e34091812a888b1da4183439f9ffe45ec1cf8e7121d60e347a987db061e21241318107024e45dc78e82c10e2a0c1c289916f0c5e174c89f439fa1d60e347a987db10721fd441a87fb04c6041c78e82c1005602ac5898e8b080a45bc91d80c788b2031a1c6c4451ffe04847388f1d00560a948bb90eb020e0e348b78411073d0e367ff81211ce23c7401582a521d6041c1c68405073d0e36152838d1ffe0a94160923b08b23c740908e7122ee43ac08386f50e1a00ac130916300610e7e16982db213246041308832871b0b6c8c0407d8c7a1f648e487b50f4100be1c6807d073e00ba1c6c38d22de01f473885ef230a45ec39490eb2302028c7a98445824a3ffa1c6c07d005e0e341cfc4f505490e3622284ed0a4901f603e82e3824e3ffa03ec07d0e6a048e31582c080fb1ce4017c445213200bc738807d22de59548bd90eb04c618dc2308701020e0b0435b92530f1901f684c807d22f600bc73890eb05c63d4c09081230ae60a92171c2630c1a18dc0178e710e02041c02887db05c621e441c883b073e201c4568667081e45dc0938f1d01320e3203ec2c1213200bc3158e708063032418380051bca2132017c02f04c243aa017c461088a00bc03e8405006245bc292d23b058100c6380810704ca10448bd85ef22ed00be018802f0ec901f602684610e02041c03e87f7115a14948bd826515c61d968b7823d20dd149608390eb10661d92230c2c10e02041c23087851ce21eac8bd852504e21da484c47ab8f0a39c41528f1d21d6096422281070cf209d491d909922de17bc8bb812b08220b6c13c918117b21fba2f7c731230914963c28e71054a43ac222865105120b4c7a9812b09da461491d85250bdd) (ReplayFast.packedGroup 6 0x34413a42798126329c7d2889916e9080e04981b9194e07ac30d8279194a03ac6548203070a314c35993dc840703ac5318aff03721d7c2b094df0a2a080c37083a3066e2ef44c3838f140e314c482852c84f31d7c99c8ca684eb22846514243831229a208ec1b90666328c9508831103e13e4a2580d119121b5416d82e11b6e329c5318aff048611fc18088e9023a01b438c908921520b14147427381263e92136c1b90b765234b79881e846f1cac396823684d3439c723841121c9099e2098f1a84c739ac2318df084c300f41604247925a0cac19682dd05723a8a120cdad21e108ee14a8186846f45cc73a841122f108861e083de843f0b54144420b9e465d7408a8e7483ff024c24184bd108107d63a5836c83e3031462d41c1841a0c2a0d7c15f0ac60d94500418b857a0b1416084ed247643c439882ed0157049c09282de814f02ac053800082870df41da402f812604d41c381cf19ae3e9405f85d9005e32e4099837d05ea3f32099c09303921f4c32381cd1f22036ca728d690fb100be04981cf026a0e1c66b8fa50bb202fc1c084bd0f6222dc45f92c310de5d9401787d91dd500be1c383810e020cdc77581331faa3f4439887291fa63f5c31988d30d0e00ba099c387066e0e0c630838107420bec7fd80012d1a1cc439488711ffa4004586813313dd04d6049940a8267057c64141238372072a012c0250cb23b52012c0250de200342e080250f3211d2012c025086104360c581ca81c307ac00a800d2a4e0f0a06fc4f10b421ffc24e40cb8dba0cb4a70400589ee0012064c2b9057a0002049c0c9012610c406480930b8200343ee8ed481930ebc32083af01263a1c10f820b0d9e1ae43cc801f05360ce2063c5891c9d031662f80bf16c900160f2800481830004355807f0e220d02002c005015702ac4f48f1881570b144484005800a029e88282b91e6102963d086c3039501fe78d82bd071101a622795c880973a24025406197765a345a2405b80b60c8c7cf405b80b63db418f905280b70ca47c6404b878a3b6a014c29d009612d4014404b809600a60148a6080a31afc19b93092ada15acb1988150f9617fc0c34029803255b46bc85bd0051012e6bc8b8d0dda23b420e40498ade412201bc39700d100ce34386390d5e00beb9186d880570144249400f804e0f041758142800300048c08033001d00a65588309144d003e00284b522ca0014014802f01823ffc0fc85d8800b03047ff8029005e298401590eb000a46140009181005e0bdc00787b50dda006c89f87a1002e12aa007c029005e29ac00290eb05ee0bbc0158227230a00a40009181005e00dc502801b0e521c94377917703e6283c50e84a90946286450d857529960eb400783c7078500de00091811b9a373c017817d043206e434d800521d6089c8c287d905de00a40009181005e1ca439286ef0dd245dc8bd803705821e841f0862f22de2ce4b3f913f04e209ec84c84191ce100de3a585ab006e156a015c001230200ac8b2803385b20a92015c02f039e08648758005230a00a40009181005600cc0248449070e44fc37682b1033e068451d895114bd00ae0178029005500ce1788a6105ee0e1c8068aae80570e0c5304005a1d600cc0f9802b04b24614024800500024604025917b0b06016c738826104ce4264172906e80b7460c0178499014e59548bb840522de185c2c88f1c809700bc025404980024604017872521d645ec136826304d201847389099019641ba019c02b230a00048c0802f043200cc39290eb00c245ea019c02f043200ac014803314c205cc17e90ea806700140009181005e00cc8bb86fd03c900ce0009181000a00bca94402b800a46140148001230200bc015804922ee1ca427b8033145628d45078a2f146e111c45988270dfa28ea019c02f000246048c28005009245dc0198f530e5200ac10c84fb080a05f4014809d1ce201fc3f887fb11b63c72024c02f0056086400291850002460424f8049035e171c0f28a670dfa5652024c02f005608640029185005200048c0872521d645ec02482f3071e0f94ba7916f14d2213c207886114322a0c54396110e7a0fc45424049800246048c2872522f61c04017821902fa00a4202804900b628d4603809d0cd239c202dc40502fa00a4017967f013a39c433480bf143a128c50d40498432322c0ff402b83e600aa01bc5ab17b900ce39495e6805700bc01581b90582032c84c803d054a43ac1138f1d039e00a40009181006609fc8bd803705b63d4a01bc0ab00a246fc3ed4033abe60aac0f8402b858200bc2558f1d1ce200ac0148001230200cc3fe88db018a3d4c05782db217d00ce00287f3008205147388f1d005e00a4502918500024604152803322f61c9411d8275213209e420284fb035e45da019c7f30fc639c40148001230200bc0198a35145e16a42b185c3116e4b0c7f182470c2900ce3288e71005200048c082330eae1e1c589877b0511001601480012302116401b840500923c7400187fd105a1f8c3f9805b006641bc05280051ce2090413c8f5305c24262002c02f0196426431b9131005e0012052c223080a00a40be807f1ce2064c01e808b0785016e024802f00b60864875806184da0294738405b805e07cc875804b858209b41318e7101964262024c049000246048c2917b006e00a4017804b2b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x6440f581cd00760f0402b805900ba07041e2845b0336083c92d8049025a522406f41c1839207ac0e6803b07820eec16086c10322165c2ce92fd01b60ca40e0847b08b6256428b820e83830dcc1e88437229906460e483bb09ae0b040c8867d0392073401d82c1037606041078da30ad646dc3238659096e4aba0c8c1c90776135c0c381bd030235e40e681c104b60cec20d81312de213bc19586831a5e0644222441b830e004c0f78723020a0b6c1779717013e2fd4030433b8d960b5c10a425b86760b4c10ac1ef0025070626b82c10302002c0e086250c4e12a20e0c1eb03920eec0dd800b0382135c2ce85a31af206f40c08013030e16d40f782d70e46040416d82d305821a640f584f5042a1f142b880610836096a27ad0f508f60f4226bc1cd0af24a8c46e8579030218bc254d6e5041d0eee0de81cd105e15e41dd82390d1a0a92251c32908cb1e243d044298e5618742324237882643920a1c23702850ffe383870321d10ebe7399171082645f21d1ce33212a104c84b4303887a0c0c0084235a36e08d2114c2291cf109b61ff90de84d7104c008424383d600843c485b92e3e090c0e486470cba16742d08f91039a11cc7ef900707aa1084214826a8487005400581f9030e04dc37887a083f31e6c0bac29b1fbe1e82086c16d078204340e440298b0a072a009ca6f048628140fc8917005229ac00992dd14a229a40758a6d20fe00442b681751ade299445b8446802707e448b802914d6090c50287890b721dbc00992dd142a29a458a850304da29b4034907f00221224afe401383f2245c0148a6b048628140e7821925ba29a40758a6d20fe0044ab996190026100a014c029051d090e0fc818114d629bc1218a511062285405f97250951090e1d7818114d629bc42d8a152df203fc12141f994de135c538875f03f213d405f971f0cc107e61d784d70ac229c43af8a0503f25c4452894df0a2a282c1d141f989ae0ebc5388a05226628540dc92dd14d2245c0fc93dd01fa03dc25144f5942a245c0e244d794d607e60fc8a70896b191c16041f9875e060450281f9262629ba0fcc4b503f2285225ad2fd142912ae046801087ef0fdc00844a9895229a43a984a914d246f445a866b265a257a254cd1d2e3e0caa251c43508550a9e14b82a6890307ac24042f78ae20042014c3af1a7628542518a6f005216f453682f7045e09d453244a3870200a41d78a6d03022814537849d8ad212d435288e70e961f2498e83a70eb621a443593f5114a4d5c36a87770e32196c24f8499990a00420f6c16103d9124e323806f0395120e25788a1116650921d4c343285e0e72156c3a9055911fe16587348127024c2bd407d812601f223ec0930d0908260498208802f024c00b446381261a22230c09311011126049884681f3024c07c444581261cea1e8c09307a101860498060886f024c308442b812612aa20ec0932095106e0498bcc8833024c81843f5812626da1f9c09326810fc60498fc88403024c10043df812644b21e7c09308350dce04983728433024c10c43af812629821cfc09319290e760498c96871b024c64e437b81262eea1bcc09313490dd60498c5086e3024c649435181262bf21a1c09319310d0604989a68657024c1bd432981261f62191c09316e50c26049839c860f024c67c42fd8126327a179c09319350bc63e8879e85df1bbc44f84d705de1cac38f83370b9e14f424a85a118660ec40e542ef8fa2545a175c29f08261952171c09306e90b7e8b18186859f0a7c6f88e471c7a0b3c73942dd8d8a0b668b182c08587140c1509236855710f4008429d8b3e1e7a04ec09d00210a3e47384b50f9218941fa4285abfa0042101c2970b55026604980988287350c397830281d707ac280401181d632a40f584810021047621a81ca81d703ac0088b75123e03ac5ba80110286080c57f8a63023a05840758b75042306e4bc98454840703ac5ba8d710021061645b88a523c206120a1cd3b194d03ce988942481d703ac10180f3028629541428ca7042231ca142c09301d603cc0a18a551f4a31ca0fecbfd09f9050e101814310b632aa0a1ccab0126329c079892b14c503ce00880f30286329c52c8afe8287080c3d9811d81d6314a079ccab04060c040758c530706415a008c011195903ae0088cad195651a40758b7501e651a465385610f12298c4ea8a532fee22cc65186d5135d03ce655809328d2329c0758fa516e903ae07592a114c503ae10183010e024a840fe84f905560474873401181260a14083828f0286329c4d98521002226ac6558aff01322dd407980eb19461fe465242859956024c16c8701051e329c0a1820300220a1457f829d09c60b0a16cc28f194e080c00c8ca8851f080c2de828e85a30ccc50386e285875274629428584060a1465442b180e60de2155cca70d4e1dd4651429d84062dd47cb8afe828732ac049829d0406050c0088b7504064c4c57f429d840607e4147c14319550a161808a6284ff1e8439a8781295509e60a881590d1509d63e484848407024c648414384ea050c3b5902916e9050e1018b750f4a09d43af8ca7017e556499c814318a63294099816f1125080e13a8203012607cc1f987a50e021f640818701194e328c27c86fe84eb1e94653835104f2329c0dc820315fe298c18091b509c622cc62993dd0eea) (q (ReplayFast.packedGroup 6 0x41c19482a5052a1af428482310466088c22c83c500de00ac0138435027216e42bb84a322a2214c00b828880571e9412c93cd0496142c4be84a305c647f480382890c7a01ec0518e9b1dde3b5c78987070055028e00187fd0fc6488c4638e5d21ae423c590914e80f7424c8ae8f511cc601ec7884085807a088c0e4857903760c2a041c163044a009436793da808318a48ac402380460104442404da1f6104c8814041804615341b04023807a0104a7281cb0046013480392a30cf202b2026c041242a1e82011c3e300824854a7281cb08e6113402681c9007a0814022862f02560a943d090070a32056c16d82d70106080439f8607004618fa041c7c506510136020829d08e501063238045026d00f6111803d0082129c70582230082129c6d04041807a088c0e481cb024e01044ed847708e608f4227809b010a10d491b4041854a072c3678646807310fc00840358b9a0ca2019c04d0066000412e8039006a0044041822500824d2c0c5873104ce3c5a020c0350106028c02680330072035c27880110002097415280ed039a04947f7804100ff53f49078727112e0a6a020c00100fe02ac209804081db028c019822505821b0c25140d7a922030601287a0814700cc137804c810700d400880390066000412e80a704d21044020c2bd1e2d00d601980350072020c1814035807200cc000825d009a00d4176804101070b040c68e868083000403f82a5020e049405582bd04b63c5c74e8ed901460b5478f4035807200cc16082a5000201043c8803505aa0302020c03900660b04020827d04e20302020c03300021aac02684e1054a00e4020821f0069010616082a50c461aec34e800d15e232c406b8fdf053500e616c80338322061c02080392d6e00e400881910286148c01980ed0826020a01cc1910082061c3148277055e013427084ed07ae346436680390f3249640cb8049038606dc174860504e209920dbc041009a13840c8818709da13ac01c81970c52346434a87d507ae08e400582e904ae5fdc1944197832201040cb804c828701040c8804d032e0104396804d028613ac01c8191030e0b941044143808206440268143032f0494759414383220104396818704a6065c17440418322061c8b180410322061c3678360808307040c881870c5207ac0db804102861a541f080110cda34620a1c5eb04d203b420880839be20a8c71e404183821fb40c885eb036e0104008826901060964167841101db3c5c15190b8810701040e08191030e18a4041872b0285020e3ea867e808306440c3808301da06dc0e0804d0322061c3148277055e07ac13e8fdd1a321b3434b85a500721e6407a8041240a0ce2076c04d01da04aa0e0c303036f0b7c0c8c1910c521a64356419180721e542ef8d530f85050e0088ed52476050a0a0c7950f85013600981910482004c08c81c1046e01342368191042a09141318025036e061c1578eb31ab218a43ca846b03be08640e187e905260b2c7bf8327219205042f1836f21a50b2e17a82f9060d099659f833884c7127c2e6975f022a3ae211bc0130382091415280b7004a087638787a08383004c12281c1054a02dc38782c1023208742f485f90b8202943d085c903be173410c87e90eb108760098245038204b415241c1802609140e081b7030d07060098191038208566da81151ab5070600981190c52064410a82af0382346410e879924b208dc0098ef101863f143b081c317ee0a4c658423780260bd417c81151d7217340ea421d842a10c20e0c1910382046210ac01302320644b2881c18e5e09020c8c2451c8e37c412e82a3000206dc71e412d816e0a6a026c46d0e5a1cbc02640b189be0042026c4df1a86004201ac3ff21da1c448be40339c8e08dc8744031825a1cbc00087290e020a9416082150062004c0c88033006a43a487686870c120c444604035822a3c6c78f86090d0e02c2019c013048a1c047238e6f1ce6182431b8687009a01140198809080a5a4416b88cb115a39a418788ab10a248d436c8385060900ce34386370c121c0422c80330d5e0b5c46a83351cd20c3c42887a70069013673986870c6e1824723821d1cd6098c0e083bd0066235419a85e5061e21443c18035a46a49d418240318e02041c27384ed247600441d183af009a391c6f88e6b04c600d4018404d809a0b2c874826521c90b2e828968884b73c5c1328f1a842b04b439782c100021ca403f821500220974209825b09ce062c91d8f1684bb391c15e8df084b7004c397800100fe104c12d811505b23c5a12dc2d921c90856000807f0c121c0420284ed00260b640c886370cce232c466830f116223040e0ce471cd637c44688e72832338cc84381151db104b6181812d03220b7c095847f036f02dc3cd419b9aa616920c8c12d0256236439082ca815b0b74056868f16760a92096c013023304640db85da8233391c73681191be104a65fb83eb0581037e0be807306563962030c88f246e0b0202ed5c3002500ee0e6803b0af207242d192a31c161e8201dc1c907760b0433e81870d321b040c881eb039a00ec024805900ba03b41c5832906563fda02ec1eb0322061c0e483bb0d820b0434c867d0076012402c81cd0676096c97e80130e460184194825c80b30f140ce40498252085201dc1c907760b0433e81870d3212d4360859d0b2e) (ReplayFast.packedGroup 6 0x14071800d0d320a6c05d86b1000a1e542a78545033500360c3854f000b001409382c0800b00140198005002e112c2db80230f2a198c1118003002600340038471008a04ba006c01700460014012800d09960ca200bc025004600340018013002e00a401a403388ea0a92014c02300521e543c982a5016e0872014c005018200a40018e9f001604da00bc005002e008c00280290f2a4852012c789000a008c3e480250f42000c01992fd03e61b3c2154033800a008c3e483ab08c600ca00bc5a122c611c2002c023001a000c00980050c52594468c875d055e09dc34b925900821f2400b804d000e53e405a8eb303be0864082857522c6582a026c005001a594415782770c52346492c802300821f24001875d0d2e312427b848d002e1e646ac86cd006606ec0dc804d12ee0c6419085e6809b08647594041800a0034b288023008201342e68eb28083000c0098005001a594415782770c52346492c8eb300461e648b181c30ec20a4c1658cb101863bdc25f8cc6800b0034019800300260a940568005016e0b6c387804100a2029c08b811b1df63bf438280a503720b5c20e8ef280a3008c02885cd05d90146020804d804600341944041854a001405b870f0f420b6c16b819d0f1e14fc36191630a3a568a002c003001a008c009800703de1734002804d0b42312437e8040809b000c0098007001a008c0f785cd000a16dc1c982a500821e2435885a48083000c0098007001a008c01ac03503dd008e2188003002619cc05b85c0802f03b4094400d802e0a94160822700461e7c3d1878b0e1e18b40b2800d047219bc61d40238fa2005c01980ad054a0b041c98003002617241be84630b7606e40f981cb0abe0d4435d80e100ea4d440084017802e1b14019837d00464d9c3e8804100a25182020cd1301f20102011c0030d8a005c0198ed50e5e1cac3cc86bf0026091c01182b3008602ac1f340178d6a1b1400b813700160034026872f053610c2026d1630006004c00380230fa20bbc1ae8104804700cc009843d009a0bd415c80930109005e396872b04461ad435f80330d8e458c0c686bb0cf219bc00883b300ee1d0402c4003802e01fc30e81eb00061b1435a872b0e5a008c33c866f00220ecc03b8c290e820ec4a8480c70066028c13e80599aaa0ae402c40c78d920a0448040599e1e3c342088dee804701fc00b80030e56187476a80230861000e02c8505002e032400b807f0c3a1a640018d1880b301fc0638059050217d202cc017018e15146a9807f0286083476a818708521e542fd81c308d61a640f5861d0256016419440c7802e01fc364827d000600ccb2885dc809b10f400880c7025a0134725412d881e105472440c7887a031c0084127830e03266a985450505010606480410bee3bd2064cf1720d20ad4872407f80fe028e2a28017030e354c141407f802e18a403f814100fe005c0648431014613842769650819301fc09384ed0191049e00b8799006601fc15086290286028c27096511a320abc92c916302b6070c149837d0739028e03f843d0792028a076c033002248ecb2882ea81af077407640c7a206393420890fc80ff005c063854f002e000c29196510d4a00cc03f97510e5e17ca063c0170006004411580c7081e104c06b81271c520a7cb28872f1ca20ae46fb41278a9e005a06bc0170a9e00ca063c0170a9e028e00b800322c600cc32a965100fe1cbc79682b9220101fe00b8699025a04aa00bc14302ea004400b82c101ae458c09380a2802f05d40088143041a0b041528225002e458c36480c7014e049439884f100fe128a0bac143041a0b04152822502b605d427683290f1202940de81f882eb0b040ad818b0d920a9409580b70e1e05d20c5c143041a08140c582a5058208941948789014a06f41098c8905c63a1a0c5c2c109da11fc095809b2285049e2078413014e049c056803282b715b43e5414383d6086c01d81c90af206ec253830a8283026c40d41298c52594468c87270a4503b60ef81e1037d03268b1843c81574d9c24f8033087a010c094960f06fa07fa051c0a30156032487240d7871203243058f1a818f00cc0558411015b031c2c4859a8157028c06482c521fd028e77a8f2b05763c5a042cf291be63cbc21e826a810715a4767407d89a2004203dc66f0cea0cdc36f406f852e061a030c3fb0f7e5d24171404185720afc821403d9cae434408a8f06806f3a6408a8dfc805715d40084023918a180c163401f8b4e50c200bc017000608f444794910a71000e011846d010a049427384e1007a041c00f81bd118a00ac020803708b200cc6f88e3d1bfe1a440014041808200cc32340418082195432340418022094c20985230c8d00de14f86468057007c0de88c5010a008c092808307c6139c104401f802e01040e540178046005c01e803301061384008916301ae1b3c0e5859d0b2e050414f86550826148c13e85dc802f008c0428125040a020c1f184e709c2004424f803d044622641198231002e072c00f83c3036206ec194824b0a821af401b807b058e018495b875500960e04037802a80f729f4164406f839606ec18a825908b20b8c32382891aaa01f403d870722823e6418f9120806f00dc9108647274900ae6668b092cbe22cc90893ab16fd005e3238023010a0494102808309ce133c270803d07c6))) (q (ReplayFast.packedGroup 6 0x11041d6800707c20edc2d58547064a03d2006c00f17ee0114317823d063648ec2b682c30446001400680350066380493783ad07c203d405e82a4806b1e8c84591e7039500ce91d8421001a008c007802905c601145fb822300660804251925b23ce05e41e14033a4761084011800f00520b8c317823d044613b4394825f07c21e848f3842a801b01140078bf7063600a491d856d000a151c2ca859708821e843cf91e707be071c276800c804716d40078bf7008a18bc11e831b247615b41618223000a00cc70083ad000e0f841e18023086900ce2da800f000600a4171804517ee0c6c11e923b0ada088c01980350b9a479cb9e96190f4211ec24440338b6a2fdc91d856d001e000c01482e305861084012849f2de2004c00280450c5e088c2be92711f06109c0bc83c323ce0a54105803d0642446c74990c5055a3cf2013c5bd19721eec5c183cf19ad003e5fb80272476003c11e862f0446000c338875507660edc1534027801e13cc317923b17ee088c002800316e208f433c86710afa0f841ef87a10d42001c01383c5065208d401981c3151100ce00186a10172115c08080b90991009e022823d247619e43178bf70446000c338857d07be0f845b8856d058610bc0548139004e008e05c80f4801f18bc5fb82230006003c2be8005049a08f2007c005004608f43cc8289001e0a941698006801f0014011823d05122fdc8f38223008a48ec0148421001e088c01b80330b72496c03283c2806f17340e64033865213b4215400f8512192c2d585490aa21e4c06e800f0ee6093c1ac8220801f152406e85510f6e1ee4125800e8047088c317804524760014011860700661e841f0864b05122372019c22300061a8419b83c5065213ac2e686eb0025008e5fb80450c5e2dc4111923b000a000c01b83370f2a0f7c01f842124b604e401185cd00660122011c005008a2fdc91d862f16e200dc3ca8003066e0f7c011803f800615b41118e01088203c41fd813d004e06f454480b9000f001c09580128047000c19b8bf7008a2dc4111923b0842496c09c80230067017c019802680472fdc91d842124b6000c1638337008a088c0148005009200fc0028bf7247615b49e78b710052088c00181c3151208f4afd8289002a008c1ab825101e100fe768821908a6136a01bcb7104461e842ca87890f160f841b183f924b604e41fc925b0ada380401b85cd0092017c01f4037854a15b470083f9065213b439480130c9e0b4c12285d704da0c8401b810f1ca500d61e181cd0b9a0eb2014c005008a0b0c5fb923b0c5e00a401a8b710eaa0f342b68223008206ac604854b02d2009c152800323f60a643c4879301f6100414486490099010601480410b2e072a020c005044601141618bf724760f340148b71006a01043d7827100a20a943aa856d12a201dc34f867b00b101de0028223008a0b0c5fb923b079a00a45b8803500821ebc1388051031e15b44a880770842372c3b985f1009a0a943aa82590ada1014001879323f6173419487cf0fce00c422b8013151201fc23e8b3f07a208a42df831f21960454782407f81ae077cb6c40778e6a17b2028c2a5000658dc02885b90d3e1edc02ccc7f0b55014610183f90eda193a026c7330c6a05ca020cbf72476088c2c3403f854a02cc024403596e21d541e6822300061a843cb83b708020fe401a853b127a053ca7581a50092009c13880b50922193a01acb710eaa088c00183b707f20f3435084010f320b1c2b680350446000c6e190b11e0202bc01f810d0c9900fe6e18e5104b20a248468dcb147a191488c403596e21d541118003076e15b41e686a1080238041fc87970f320b1c19b8951080a00d4138818f009a010401f404d8b721db42a940418b7607ec9c68553002613dc322867303ce0b9a01fc30907a22aec73f918f1e4e341c84e403592a206ac144816b2cd2192418483d102e6463c3859192806704ec05c8016805305545fb40178f3a0f7c5444005800a00fc1f2808b002e064c0a681eb2c32009a00bc005007e0f9404581eb0785001600b8005058100961a38344802f3f1c212842d007e2c4400280170f32479c832879928c2000c35081eb0b5615b4281833706560b8c04d847b08be009410c925b1f7604fc6344017802e00a404d832a805307ac00182e308f60cdc012925b0476109a00bc0170771008e95b889902f5005e2b692b7002e4f640f58003010e026c28183370f2a0f7c21a91fb0691005e0f5800308f615b42818337004a116c92d8177084e00a4a30879523f6061a002c03f000618bc1618bf7247659dc2128005058e005c37d8619011a008a014c219080500962da85930b2a165c2db800d0ab1008e0018337004616d42db81e51b91008e00980e50446008c92d83c3080610d40f180b9043203d43ca94608047004c00180e5066e15b4111855108f60f041e18435017203d41df87950c8a518424a81e522ad005e0018005058e48ec01f809b069100362dd85b504310016152923b17ee00fc1118003047a02342a183c28007003415282c1000a000c01180170f421c3c307815b01c1005e011800d054a0b0435880170b9200143648261044e000c3c986c30c5a10ac1e1823905e217342e583ad014e11cc24b8fa08047003416085c9000a09841138193262a0f0c3d080890c5a08e200bc225001b) (q (ReplayFast.packedGroup 6 0x333c084c003039e416409a806719a2037419484cd197a0364bac88f309163314986964d01321d2c2b2953280cf26f407c905900ce2c1c086802102da01a612180e480cf000c07c8ccf16fa0d0cac88109068603e482c89bd0b721b9c05680290f12035c009838f0466316c1a680690ede0e5c26282490e82019a084c343178a042458380f916fa057c6679059266e334437380ad0052003c3a5970311fa39dcb048843028a025c12a4109821a00ea06ac3870eea2df2069c12b1966003c00984bf00122df418084e319a2402c094833302fa0b8c86c4071801e04ac0098009060201c46bc8b83093a2e02038c013001e0c041d3812b201e333a004c30107060e9c8078ccf07060c041d388652422034c06a80d110ae0a2c43492c310ce218c36d900f26d606d40d9858d0b0206c438e81cf06665e4c9bd83a50aba01c40888109001232dc00d8f25025a0c22004c46908ce184c1de8008825b330437e83f70935027e07d809f17fa56d204fc5550ace00fe01f85d08027003c095809f01f2004c07d812d199e1d8c82c80ad29ca48540e593bf0f4104b600980fb070616cc07c8ccf20b2025c08b883f197a23cc1f7921113da11ba009c383039a07240a281b1124e56d42b3803b0116004c01f8cce813f03e4095800f16fa03ec0018b81039a50840a280a716ee027c8db85d116f6107c17b409f97021d8c2b48161022a00fc5bc85af08121b5404f8b82814f04848db85d108e611c417b86810086029a095c12b025a04bc1c1885b111a05140e581b109fa3322097c0f9223a2dea096c00f025603e4096812f16ee038c04b907f170104be2b19621116e2e043b191ab00be35ba096c00f0ac60e0c42d888d028a072c0d891c1242222ccb10886d00be147404c8cb6825705840078455028a16f40be812b024e0732095c00f02c2084208dc1450245003e0978cd5001e31740978173161204b466682f3026604aa007c11b025e003c0dc812d199a04ac0988cbf0652037425881292211046e09b812f02e62c240f58145001e06e40968ccd02564f7409880fd01ee10d419480dd06b604a4047811b285904de091800e82670e143b385630b16068c0f695b08263040c9ee412f801e0e6c007812f103e1e24a46876f000605dc0dc82e106d22a742498d76825f04b4666812b001e4fa45848c5d02c206e48058cbf09625e4c250406d8c6e01b403a8b54825b35e4007412b81f2003a019c0331a39041e083863a8253041c27b4105820e0412093c1070431004e0988012812f025c0094095812a004a045c08b002504962738012824313940094117899e004a08ac4d90025043e2778012821b081400940fb841a004a07cc899002503d60aa844281e316a435140ed8a8e1d0a072c00302650116090804481c702b4154401f8aae007a070c5fd06d50376001816281b7000c2be40b78006036a00bc0b7002d035e00184b48193000c10340c780062212061c0030d8103060018712817b02b423940bb80061b4a05cc003076d02de0018290816b000c32e40b3800620da057c0030d4102b600186468157000c19b40a9800619f2053c40507d100462208010814b10e400840a38876004204dc3db002102661e98010812f1384008409589aa0042049c4230021023633c80108117026c00840878ce20042042c3d9002101fe1ea801080ef19dc008406581160042030c0950021017e2b6801080b30fec008405787f20042028c763140d011602b8376804708b400940178006191c20391d50396401c3d1400f85e6003c66a800f16fe05cc7be8b08801f01145bf80030f121f24666800f161201443d080290cfa1a8400b81070432270c6698cb5078a1aa42d4802318ba0e0c0d780f280a301143e48ccd16fe014400bc01719a5014602287990e961f24007878916fe041c10c8051199a32d466986a90b52253c3ad876300463172028c74b199a3e4421583c90a32085c6634045808a1e743c48051199a05cc58480030f46191c5bf8cb5079e334a028cb7f008a1e743c48173161210740a3833d27b501165bf804500a2016408381d880b301442de804502e608645848b7f039a051420e888c80a301140b98b0916fe334c3a580031f2a08bc0b18cb8808b000c24287890e962dfc0228cd300a215841ad85c3116e2294bd4946718b901460f58003090a33341478381199a06041178b09113a32c2022c1eb00061e2441b857d0df20112026c8fd1cee23cc42b875f0ad23f8c0b083851eb63e3a022c00309a658da020c259200a3f9c13d827104fa00c201fc01109d6004a01ec5b5008a08d421385cb02ae4544288842e806f000c13a403589d20042019c097002500a6001864708c9006e26e8010802f09cc009400f82e6333400d8017001e02fc669400f83d6000c3c4865d0c8e00847c881cd200e0f4c2f0897d001d005e666801b0066075401a8013002e00a466940358ed6334a00bc1730f12006c666800f0402005a019c5a906b6349c014c0bf2e3d008e04c8013002f222c5298cbe801f317466994cd198d0036001883c800f003c01482e317ee0114317823d04e20c6c91d82c304460014011800d000e108400b91e708560f0c0e6812500c1005e00182c7066e0b8c1118b710066164c2ca8597002d00ce001847b24b612241a581772c321124a20400780061a842b682231c02) (ReplayFast.packedGroup 6 0x122046c01d00ce2c0c1a8806d01f22ae40118aef00962c0422388b312063224586406d80ce2c0c1a8802315de00740468ab901ce01b4243408d80ce2c0c0258b01003a16a41a8957b11664da40118aef03724f7406884a52bca01b64548b0c80cf01b40338ab880db0d440118aef00da26e4586406d80962c0400e8351088e22cc03683f70a5e209c06886d50936025418082b680db000c0258b01003a12ec498835100ce2ae4036808d02b202440a8859f0f122c3436889e481230d4400e804b1602008c57784bb0b522c2c32d8bb70ebe294c586408d803a012c5808091116e2fbc585406d80ce2ae400e804b1602024445a8b0507223dac585406786a2008c3ba8aee8097012c380803300bb0ca406e404b80ba012c55c405d80ba00cc00e405d86a216f40118aef00b7207c0dc87890052072ca4685e105b6526414381ad030d012e0568033003a012c5868029161602fc0e68f91028a146400f8b048097073c019801d0f4a016c025812701c9016e0568033003a0d4407193c7160a1dfc581404b86a2127c08b809716061b5c4f2403386a200cc586804b160203245818d791572039c028c0fb0242508405e404b961616f41178112806716f469d8037100100c60868031216e00ca018c10d039a054c0f581c90782043402e4023809603e40188333003a008c02d8ab90ac604ac2408b8107a22e0c02885151b35016e011801d10b62c2c09580e90902335a011c04b03d603e400e810d004607340a2805b0706216c0fe8cc880b700745bd88591701012e02581eb00b601b40e2806680db0e0c00e806d1992556c1b380ef19ad01b61c1801d0ec655645b5800f090256e2033c01d170253345bd405b80960074199971f01fe4c340aa964d0e962c7c02d8b810ac21d8cbd4840b11fa026495587b116ed016e00e800306660e0c4c980bf0f66330400784cd0902001c184805a80c7026405884768097012c00e812b1262003c18084c70f662ae40dc8063161a2c2c2b0818514b5018e00e838516d62c2a025c01d0902012c0b089690266335c031905e80970ccc17181eb01561204001801d006224bc4998b0d16160e142d694df13ce1d2c190874f0dc21e841dc8acb0f1608cc18b8d5d223e2324890401f91ca007c3a583c9018100c6025803101fe00c400e806701f201b40078b0b0ac20b32036c01d00ce012c0758b0b161a0e14710406780960074095858b006203e40b0896900c7017c00e800301d6335c6b788b70f62509465c849f01320ff2018c01d0062018c55c812b0b1612045c14063806200740a4823f161500c602581550ade4c3419981eb163e00c44809585079a0f0c044816d11e100c60258155039606f42cb801d2e3e07ac0118503033e00c46e582450232018c246810480630ccc1b982592e3e067c0f58023261a1d2c0aa875b0e7e019c00780eb0156030c31f8a1304e200c2033c3010f660c345c0404b86660074025806700da0f44946406d803a155cabc85a70902003c0958b8113a22ae408681890399019e5bd823f1991012e00e861b00962c14095858b0902332a025c01d01f2155c94691bd059a0e1445b800f258612040fb8b0c803b333c0368c5b0686019c00e808d160e04241c080d503721d8c0b09463198a140c2dc89bd09021e2406980b3016a03843aa804a8213403c4c180ef8902003a06ac06d18b61d8c0468b0700ce0d0c1718b7d024e0e0c4e68ae51fd20b42046c34300da316c00e80670902003c180861b16fa0e0c0b3920301de06c443481cb114a055443a8cc480db01b45e2801d2e4a01b45e2801d049202345be8287153a0924143817703720e5c0018789191235dc37986f901ae00a41198182811b01b45e2801d00ce26f40e79059024e000c056802901420e3c107406d803a019c0368b07199e120400797c918b61dbc12c832b1a3a049c0bb8399103e0fcc644406d803a01b46b88b7c80db01b443488a5003a073c66790590dce00a47d6800e80db0d0c0968b7d00da0e0c62d801d00ce1e246448ccf20b2294c36a80b5197a1d2c04686e7001d02364d788f3275101b603386e10685013617d82b0803b0d0c033801d178a0bec6688ccf009a01b45838073266e15a45be817702620e0406a866518e232f41958083001e02ac722826117a501b6084812e809b00745e2834300ce0bec66889bd18b601b42568b07038a2df200ec111160e33441a1801d16fa4c4c667401d82222c1c1a18cd10372333c2b4804d00da05dc098838118e203f407b811d02222c1c667804d00da05dc1a18cd100ce15a4098838118e2034406a8cbd0492000c3af81b904b226f48e188f311f61a4c406800f1b3a02ac046838f0a5a04d400e86d50dca1ba43de85ab198900762dd8733063a1cd43c980b1003904d600191150f42443c3c089ef2c0504764de8753023a3312098c75f263a0e9c3a58865250e511c3c087a10f3a02ac194406d8686316c7a28170809b04445838ccf0ad20d0c668806d18b63d147c7804d1b360142036c00300ce0d0c180800f01560e3c66785690ebe06e412c89bd06660e54124852d026a0e84098890d114a4b0c8e197570916261c3a88cc502fe05440368f748263333c3af94470afe371c098413582625ddc0a58753091632cc47a80d710aa0cc2098c90519890446088812f96fa04b64de81c48223)))) (q (q (ReplayFast.packedGroup 6 0x4cd2006c00f16ee12fc4a582f7001615a400185b50ba201f45bc8081010619445a287f916f6100c2558059001a00e2013c0011af2007200bc0fb01f2002c00181cd028a005c5c08f57013d005e07d81cd2842029c0a281c9036200ac07c8019001e002c3af840d25de2ddc452841f06aa2dec5bc8115236d001e000801d001605f46bc802700a2002c000801d139e335c6bc8b8302fa009cab6800f0192330c056801720d60c0400480d90966006c630847708e601fc2cc844d089e0a9406b8f4b05b600f2000c00b0b7a158c01180030002273c66b8c61005e2e0c07c81b903960514023806b00e601d45e580491972287c25e88a7116e14d44529587238619443a5804b0156030c3d187a10466001c1f082ab00ae1ca4a47404b8b7a003c19483010f3a1e8c3c586a5017240ac02b8f9c8093072c0a285bd015a007c665806300b9011e005856302fe023c96185a90b4e22dc65c8ccb13aa1f940568063001d00be2de80bf005e4cb44464001800616f4011800b0ac6000407c804722661d7c5b2894b26722dec0248b770b52287c45988b7250e2294a99975700961d2c3288b45016e072c0a2808f00d647641198007255e14f402f91ab001e02ac14687a104fe0f84394825e8097096428d8ad900be003c061823d154a1472024c0e301ba0494194404797023d5c00581471b7e204c1af81451992072c0d887eb252622cc2d49425196e010e24f80e28003002c0be8001008633240238cb700920d7c5c04049837212f400591bd11664da42de802318be01243ba93dd1982034427f8533094101260a5800a808f16f4072801f0236049a021c0010b7a008c62f80430372272403340438002002c2b185bd02fa049c5c08f5701ca057c65b84bd0b5228041b280f2800316f4011800b02fa44cc3af8001024e039402384bd129e1d2c05b81c8800300045b583810ebe002c2b191b5116e2294a99874b0352010c0dc81cb028a11540ae8c7101a2040c24193391975010e0dc800b00be4abc95b81eb008605140a8851f08a9000600780030ebe002c2de802302fa4ce400082e318b201243f284c300ea20a42054049a6723164055805f00c6315425e894f0e964abc00383b880031d7c99c80ab044e06e43ba93dd01a203dc07e8001098612c425e8cbb195e10d4142400181561d7c00585630b7a509445988b7117e4a1c452880f2a665d5c4ef874b0ca21e8413f87810f16511c3d4800113de041c485833e800300041d0832d06423e1c1b190ce808f2ddca4e8c54807f002c0af93cb03a60e7c06883f723d500ce07c8d79003a131c40f82db0daa1c6435282a4806301e443684c10cbe22dc44192c315ee49aa016c05f0a6d00ae17b803e801b001c03780850a0647649568093010e144401285ab001a0f843a4400b805a002c0c0801c80431b5417f400b805a008401981eb02de16f4005802b008e07cc00a402ba61a05542b78e2b2e3e1d540cf81cb0786481404483cd1201002e025800b006631ac5c091bd117e00c40248069033e21bc2d3816f00562f2404e915301960ed466b404983d60122025c1eb260a0734034892500ca01841e140338b7a002c011899118be01b40198c58804300b42de800b00460084036804b18b101b62de800b004603fc062971e809716f400580230042317c4c88033838a031499693028043002c01880330b4e46f445f886f009607cc0108145032a23940f5874b26062e040158bc9000616f4b928249005e0a241b3807b001d00ae2de806c804300cc0108753004200cc025806908b2142c045802b034253841e580cb11be2fdc89c408b809607cc5c085bd006646f445f886f0b4e002c018895101150086019804b00d211640f985bd237a22fc43785a7001600c436e802b12a2008405f808b979201b617d83a7011600ba034c1f300d201b405680bb03ea223a036ccb7017e2dda025c03300960734034c145003e4c0c65b404b80d200cc2d3816f001600c4025806d01171e243b7888b14a63302036c5bd237a22cc0178cd713260d9c29780d1019e032c2874069806605bc0258c6b1701012e9818925028a00ac0d3403382de16f4019961903d601a4023c04b008e31ac5bd4069abea03d2025c0691961011e0f59619001616f401885a90f625c7c45b88bf19922294437804b0e96011c665802f016e267437081c7197612e45e140478f121dbc023404b8ac20f743bc8ccb0eb61e24023c88b2a4500ce0f98015261a05542b7977b008e03344a881eb11ba00cc2d5402197022d140108b768067000c03740218f6212f44a788b70ebe22945c193a901dd005666480bf16f5002e2de803308c24cb4018800b06e21ec445a866b2e3e0e740e8838c8017012c1a080210016005407a839d039a051400f404b806616f42308341009358640e683c70332022468e403386820712016cb0b06a2012c580804900462bbc00e8033001e24c42408b0d01ca1d7c016933915722c140dc806784f2072a025c3510092008c577801d0066003c499892f1262000c24080ab161a2c2c2b0875f143e22cc45b9287114a122c58295330efa1d2c3a780b70f421e04a2387a9070e232455c93dd01fa03dc00084350742261c7c340498066003c2de8d792ada2002019c03300962c0400e8067160601b407c8ab9011a1b5448a860101a22c2c7b5803b0116) (q (ReplayFast.packedGroup 5 0x5c1a085b901f206e469d8399103e322402d81770396007406886d51aee5bcc1b88145098e180428383a9073e0f241f6848f0152117200bc00b071a0dd43b1856900020034007801723561e2400c839d00be35bc45b9621284a010c1b8401980161d8c8d581610ad20de48de85a7279222cc45a88b703b6218c452943d27ce195c329874b0e9a143405a87a106e21a9425d804e802f00741c680011a760c8c008c22f006e0dc2006c481000100163e680048003002c006801d002e06e40008011001e02ac001838d068200641c7801b06ea1a2c96e89050739006e055800b01f2006c96e839c8037002cb0f806300be0dc46b788b70f610066005800d003a005c07c80010022003c055837b00e600641ba81612c3e1bdc9e4837100c60e7200cc00106f6002c006801d002e03e40dc8003071a15a417e834102fa52743ba93dd073e0cac38480fd09624b74a12839d116e011421a88a501be261c48440178022003c006801d00020bf41c6800b064611844f080e508325e3c2d488b7114a4b0c01d800b02be1d7c2b48cff127254cc19780411f690046006801d0002000c17e85b1071a1d7c00585690e020ca4008832308c2057c4f080e507e235cc1e8841906fe5e3c2d4885f116658ec3f188a306f601541248fc080230034380832900020e3400880dd06e1004600582fd003a03e4263870108b200441cf812909064424068810b190d00462d4800b03721dd40e58375028a076a006c001071a00346bc8322801b000c008800d001e16f417e800b045e0dc4064839f07ea07a495d84b3164600fc44a858f121e51da008c5bd01f203ec19181cd284208bc0538370801b002c6bc82ef0fa20014191839f2576001e08780fb0ba9001601a84988003000400e8007001a35e44e4801d0016005c00c800f17023d5c0eb804d001233045e48c5f019232dc25f8019001e0c041a7800300a603242da82f700fa0fdc2e78db921e600141a995a7010e01dc2cf8451076614443a485530f320e3c213400d80020074003800b002e006400783010ebe3e5c0d48027001a032400d8b7901c61fe45bd400d8016001c000801d0032003c00b83011f2e009c4a584e316ca1d7c0d482f70ad2000c5bb84bf001a00940088b7900a60fdc00286512eae5db447d86a5101a4d5c38d86d50936125406881010b3e168408f87a100d6187c0e580a3086a56ca008c00f16ee12fc4a5800b0ad211e436b80810ca236e488387f916f60014076805903860f0404d851c800b02940028010804b252c005875f03520bdc2da85cd00fa2de4bb5975f1b821fe45bd863101b61dc402b8553004a0574868831f0642) (ReplayFast.packedGroup 4 0x4c01185bd0012002a001c01f028a005c00a8b81000632dc0058019003a16a4522401f8002120400a8019003a00041cb80171702000c65b89c90ede002c0078edb0daa1bf4660891506be00b46644019a8d2000200ac00101de0004a3480010f120044380800b0ad2000c00b801d002a2ddc50f85a9097622cc45c936926ae0e5c6448a530daa2de4abe860101e253142948b4501a21d2c2998bb728821e848d886512ca201ac8ec4015803a02fc005815f003a00043c4800314a607340a28a45094216a42578cae8007000400180370039000e00b80190006006c0058563093e049404b9425001e196c83f91ab116e561c29888a5110605149fe8417039a143400a40038032002c00b800113922e040018481005202b4007801b012e045c0188cc117920c4c1c780d101ae0e5c0508249240e10cc422401b800200a43a580bd01c6031ca10836d0029006600b8001003222dc45292c3003616f4005817d024e00040e68145005202b400f874b1f2224dc04c8cc8803716f4005817d024e01d43f288b7258652540e640198016158c4ea80ee802f00046bc801d01f20044005800d001e322418091b511724d5c019401180020e3400b83230032004400e40198016057c05f81cd2842051452284a10b52127c05e8370802f0004240800f0f12))) (q (ReplayFast.packedGroup 2 0x3e469d800f003a0c0426391b516d622dc1c088a52586048c0a289370e961e8435280a9015e008481540078022008c6bc80110046002c00087a512961204147838100e10016001801118be008c0028d7917010016008800318be0054008800b0006317c011800105de330400292bb0f9a001a00ac00b001e) (q (ReplayFast.packedGroup 1 0x400a83cf006e315200ac00b000e057c0e78003003a07c40e68145148a12842d4849f00363152003c00b002200140018001000e26445b284810f12) (ReplayFast.packedGroup 0 0x58011000e000401185bd001a003c00480128003000c003800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39730 : (runProg 6 (evenMask 217) (s39730,get4 s39730 0) p39730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h64 h70 h78 h87 h88 h90 h93 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R (R Z7367 u16 16) u94 94),(R u1 Z3 1)⟩,⟨Z812,Z4734,Z812,Z812⟩,⟨(R u107 Z1830 107),(R (R Z5443 u29 29) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z167,Z3653,(R Z7485 u64 64),Z167⟩,⟨Z1035,Z4867,Z1035,Z1035⟩,⟨Z2018,Z5692,Z2018,Z2018⟩,⟨(R Z2678 u124 124),Z6863,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3866,(R (R Z7672 u64 64) u88 88),(R u87 Z345 87)⟩,⟨Z1221,(R (R Z5004 u29 29) u93 93),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5783 u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),Z4350,(R Z7791 u94 94),(R Z587 u16 16)⟩,⟨Z1572,(R (R (R Z5265 u29 29) u93 93) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z6304 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R Z7230 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z7389 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4779,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,(R (R Z5463 u29 29) u93 93),Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z6781 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3715,(R Z7567 u88 88),Z189⟩,⟨Z1097,Z4888,Z1097,Z1097⟩,⟨Z2050,(R (R Z5717 u29 29) u93 93),Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,Z4036,(R Z7694 u28 28),Z384⟩,⟨(R u26 Z1314 26),Z5024,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2205,Z5819,Z2205,Z2205⟩,⟨Z2868,(R (R Z7007 u70 70) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z610,Z4494,(R Z7845 u64 64),Z610⟩,⟨Z1627,(R Z5300 u124 124),Z1627,Z1627⟩,⟨(R u109 Z2326 109),(R Z6410 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7260 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R Z7426 u88 88),(R u65 Z69 65)⟩,⟨(R Z957 u23 23),Z4804,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1888,Z5494,Z1888,Z1888⟩,⟨(R u113 Z2604 113),(R Z6817 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z251,Z3765,(R Z7603 u94 94),Z251⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z2066,(R (R (R Z5735 u29 29) u93 93) u124 124),Z2066,Z2066⟩,⟨Z2772,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),Z4118,(R (R Z7738 u28 28) u94 94),(R u65 Z449 65)⟩,⟨Z1387,(R Z5051 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z5865,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4537 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5366 u29 29) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z6490 u64 64) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3261,(R (R Z7319 u16 16) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,(R Z7450 u28 28),(R u65 Z126 65)⟩,⟨Z995,(R (R Z4849 u29 29) u93 93),Z995,Z995⟩,⟨Z1959,(R (R Z5662 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2648,(R Z6843 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R Z323 u23 23),Z3820,(R (R (R Z7651 u28 28) u64 64) u88 88),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),Z4958,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2088,Z5757,Z2088,Z2088⟩,⟨Z2815,(R (R Z6962 u70 70) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4271 u29 29) u93 93),(R (R Z7765 u28 28) u64 64),(R u43 Z522 43)⟩,⟨Z1408,(R Z5219 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R Z6078 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),(R Z7180 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z753,Z4566,Z753,Z753⟩,⟨Z1777,Z5386,Z1777,Z1777⟩,⟨(R u49 Z2499 49),Z6658,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,(R Z7347 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R Z7371 u16 16),(R u1 Z18 1)⟩,⟨(R u78 Z816 78),Z4747,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1841,Z5448,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6756,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z3671,(R Z7506 u88 88),Z175⟩,⟨(R Z1040 u88 88),Z4872,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2023,Z5698,Z2023,Z2023⟩,⟨(R u49 Z2688 49),Z6871,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z3880,(R (R Z7677 u64 64) u88 88),Z354⟩,⟨(R Z1225 u23 23),(R (R Z5008 u29 29) u93 93),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5792,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R (R (R Z6992 u28 28) u70 70) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4360 u124 124),(R (R Z7796 u64 64) u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,Z5280,Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R Z6316 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7238 u28 28),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7396 u16 16) u64 64),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4788 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1874,Z5476,Z1874,Z1874⟩,⟨(R u113 Z2555 113),Z6787,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z193,Z3722,(R Z7572 u88 88),Z193⟩,⟨Z1101,(R Z4895 u124 124),Z1101,Z1101⟩,⟨Z2054,(R (R Z5721 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2746,(R (R Z6907 u28 28) u70 70),Z2746,Z2746⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4062,(R Z7701 u94 94),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1324 26),Z5029,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),Z5834,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z7016 u70 70),Z2874,Z2874⟩⟩,⟨⟨Z614,(R (R Z4516 u29 29) u93 93),Z614,Z614⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5306,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R Z7271 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R Z7430 u88 88),Z88⟩,⟨(R u87 Z967 87),Z4808,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1898 45),(R Z5500 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2614 113),(R Z6822 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3774,(R (R Z7634 u88 88) u94 94),Z270⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4936,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2076,(R (R (R Z5740 u29 29) u93 93) u124 124),Z2076,Z2076⟩,⟨Z2776,(R (R Z6937 u70 70) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u26 Z473 26),Z4208,(R Z7742 u28 28),(R u26 Z473 26)⟩,⟨Z1391,Z5199,Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z5978,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7109 u88 88) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R Z4542 u29 29) u93 93) u124 124),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1731,(R (R (R Z5370 u29 29) u93 93) u124 124),Z1731,Z1731⟩,⟨Z2479,(R Z6548 u28 28),Z2479,Z2479⟩,⟨(R u126 Z3293 126),(R (R Z7331 u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z139,Z3616,(R Z7454 u94 94),Z139⟩,⟨Z1002,(R (R Z4853 u29 29) u93 93),Z1002,Z1002⟩,⟨Z1967,Z5668,Z1967,Z1967⟩,⟨Z2653,(R Z6848 u94 94),Z2653,Z2653⟩⟩,⟨⟨Z330,Z3828,(R (R Z7655 u88 88) u94 94),Z330⟩,⟨(R (R u87 Z1197 87) u88 88),Z4962,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2092,Z5763,Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R Z6969 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4310,(R (R Z7775 u64 64) u94 94),(R u107 Z542 107)⟩,⟨Z1412,Z5249,Z1412,Z1412⟩,⟨(R u43 Z2252 43),(R Z6262 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),(R Z7192 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z772,Z4574,Z772,Z772⟩,⟨Z1781,Z5392,Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R (R Z7354 u16 16) u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7375 u16 16),(R u65 Z22 65)⟩,⟨Z820,Z4769,Z820,Z820⟩,⟨Z1850,(R (R Z5454 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3682,(R Z7526 u28 28),Z179⟩,⟨(R Z1065 u23 23),Z4878,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2038,(R (R Z5708 u29 29) u93 93),Z2038,Z2038⟩,⟨(R u49 Z2700 49),(R Z6880 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z360,Z3885,(R (R Z7681 u64 64) u88 88),Z360⟩,⟨(R Z1280 u29 29),Z5013,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2177,Z5798,Z2177,Z2177⟩,⟨Z2853,(R (R Z6997 u28 28) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R Z4470 u29 29) u93 93),Z7813,Z599⟩,⟨(R u87 Z1607 87),Z5285,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z7247 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z7410 u64 64),(R u1 Z39 1)⟩,⟨Z921,Z4792,Z921,Z921⟩,⟨Z1878,Z5481,Z1878,Z1878⟩,⟨Z2575,(R Z6796 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R (R Z7577 u64 64) u88 88),(R u1 Z201 1)⟩,⟨Z1105,(R Z4902 u124 124),Z1105,Z1105⟩,⟨Z2058,(R (R Z5726 u29 29) u93 93),Z2058,Z2058⟩,⟨(R Z2758 u62 62),(R (R Z6917 u16 16) u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4078 u29 29) u93 93),(R Z7711 u64 64),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5036,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2222 43),Z5842,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z7023 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z618,(R (R Z4524 u29 29) u93 93),Z618,Z618⟩,⟨Z1670,(R (R Z5316 u29 29) u93 93),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6448 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R Z7296 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R Z7435 u94 94),(R u1 Z100 1)⟩,⟨Z971,(R (R Z4838 u29 29) u93 93),Z971,Z971⟩,⟨(R u109 Z1930 109),(R (R Z5653 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R (R Z6828 u64 64) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3799,(R (R Z7642 u64 64) u88 88),Z300⟩,⟨(R u87 Z1185 87),Z4944,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2080,(R (R Z5746 u29 29) u93 93),Z2080,Z2080⟩,⟨(R u126 Z2780 126),(R Z6942 u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4232,(R Z7754 u28 28),(R u78 Z492 78)⟩,⟨Z1395,(R Z5205 u124 124),Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R Z6042 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u26 Z2961 26),(R Z7133 u28 28),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z738,(R (R Z4551 u29 29) u93 93),Z738,Z738⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨(R Z2483 u110 110),(R Z6596 u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 Z3304 126),(R (R Z7337 u16 16) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z152,Z3620,(R Z7459 u94 94),Z152⟩,⟨Z1017,(R (R Z4858 u29 29) u93 93),Z1017,Z1017⟩,⟨(R (R Z1991 u70 70) u110 110),Z5676,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2664,(R Z6852 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z334 87),Z3854,(R (R (R Z7659 u64 64) u88 88) u94 94),(R u87 Z334 87)⟩,⟨Z1213,Z4992,Z1213,Z1213⟩,⟨Z2096,Z5769,Z2096,Z2096⟩,⟨Z2827,(R (R (R Z6973 u70 70) u88 88) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R Z7779 u94 94),(R u107 Z551 107)⟩,⟨Z1456,Z5254,Z1456,Z1456⟩,⟨(R u107 Z2273 107),(R Z6272 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3045 107),Z7200,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨(R u43 Z1792 43),Z5399,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7358 u16 16) u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z7383 u16 16),(R u65 Z26 65)⟩,⟨Z828,Z4775,Z828,Z828⟩,⟨Z1859,(R (R Z5458 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6772 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z3688,(R Z7535 u94 94),Z185⟩,⟨Z1078,Z4883,Z1078,Z1078⟩,⟨Z2046,(R (R Z5712 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u113 Z2714 113),(R Z6890 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,(R (R Z4007 u29 29) u93 93),(R (R Z7686 u64 64) u88 88),Z369⟩,⟨(R Z1304 u90 90),Z5020,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,Z5810,Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R Z7003 u70 70) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z605,Z4476,Z7833,Z605⟩,⟨Z1617,Z5291,Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R Z6400 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3195 126),(R Z7254 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7419,(R u1 Z45 1)⟩,⟨Z932,(R Z4796 u124 124),Z932,Z932⟩,⟨Z1884,Z5487,Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7598 u94 94),(R u65 Z233 65)⟩,⟨Z1109,(R (R Z4926 u29 29) u93 93),Z1109,Z1109⟩,⟨Z2062,(R (R Z5731 u29 29) u93 93),Z2062,Z2062⟩,⟨(R u126 Z2768 126),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R (R Z7734 u28 28) u94 94),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),Z5042,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5854 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u88 88),(R Z7032 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4531 u29 29) u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5358,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6470 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3244,(R Z7305 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R Z7444 u28 28) u94 94),(R u65 Z116 65)⟩,⟨Z989,Z4844,Z989,Z989⟩,⟨Z1943,(R (R Z5657 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2642,(R (R Z6839 u28 28) u94 94),Z2642,Z2642⟩⟩,⟨⟨Z309,Z3813,(R (R Z7646 u28 28) u88 88),Z309⟩,⟨(R u87 Z1189 87),Z4951,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2084,Z5753,Z2084,Z2084⟩,⟨(R Z2809 u23 23),(R (R Z6950 u70 70) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4244 u124 124),(R Z7759 u28 28),(R u78 Z503 78)⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R (R Z6056 u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7173 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4558,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,Z5381,Z1771,Z1771⟩,⟨(R u49 Z2490 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3315 u124 124),(R (R (R Z7342 u16 16) u64 64) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7466,Z161⟩,⟨Z1025,Z4862,Z1025,Z1025⟩,⟨Z1996,(R Z5684 u124 124),Z1996,Z1996⟩,⟨Z2673,Z6858,Z2673,Z2673⟩⟩,⟨⟨Z341,Z3861,(R (R Z7666 u64 64) u88 88),Z341⟩,⟨Z1217,(R Z4999 u124 124),Z1217,Z1217⟩,⟨Z2100,Z5775,Z2100,Z2100⟩,⟨(R u87 Z2831 87),(R (R Z6977 u70 70) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4342,(R (R Z7786 u64 64) u94 94),(R u107 Z558 107)⟩,⟨(R Z1464 u124 124),(R (R Z5261 u29 29) u93 93),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4700 u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1818 107),Z5408,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z6732 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R (R Z7362 u16 16) u94 94),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z7368 u16 16) u94 94),(R u1 Z4 1)⟩,⟨Z813,Z4736,Z813,Z813⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u113 Z2520 113),(R Z6747 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z172,Z3654,(R Z7488 u64 64),Z172⟩,⟨(R Z1036 u88 88),Z4868,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2020,Z5693,Z2020,Z2020⟩,⟨(R Z2679 u124 124),(R Z6868 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3868,(R Z7673 u88 88),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),(R (R Z5005 u29 29) u93 93),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5785,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R (R Z6982 u28 28) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4354,(R Z7792 u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨Z1578,(R (R Z5267 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2303 45),Z6308,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 Z3117 45),(R Z7232 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7390 u16 16),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4780,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z5473,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z6783 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,Z3716,(R (R Z7568 u28 28) u88 88),Z190⟩,⟨Z1098,Z4890,Z1098,Z1098⟩,⟨Z2051,(R (R Z5718 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2731,(R Z6902 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z386,Z4054,(R Z7695 u28 28),Z386⟩,⟨(R u26 Z1315 26),Z5025,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2206 u110 110),Z5828,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2869,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z611,Z4496,(R Z7847 u64 64),Z611⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5302,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2327 109),(R Z6414 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7261 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7427 u88 88),(R u65 Z70 65)⟩,⟨(R Z958 u23 23),Z4805,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1889,Z5495,Z1889,Z1889⟩,⟨(R u113 Z2605 113),(R Z6818 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z3767,(R (R Z7604 u64 64) u94 94),Z263⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z2067,(R (R Z5737 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2773,(R Z6933 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z455,Z4194,(R (R Z7739 u28 28) u94 94),Z455⟩,⟨Z1388,(R Z5055 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2232 107),(R Z5867 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2930 113),(R Z7063 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4538 u29 29) u93 93),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5367 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6492 u64 64) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3262,(R (R Z7320 u16 16) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z7451 u28 28),(R u65 Z127 65)⟩,⟨Z996,(R (R Z4850 u29 29) u93 93),Z996,Z996⟩,⟨Z1962,Z5663,Z1962,Z1962⟩,⟨Z2649,(R Z6844 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R Z324 u23 23),Z3823,(R (R Z7652 u88 88) u94 94),(R Z324 u23 23)⟩,⟨(R u87 Z1194 87),Z4959,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2089,Z5760,Z2089,Z2089⟩,⟨Z2816,(R Z6964 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4272 u29 29) u93 93),(R (R Z7768 u28 28) u64 64),(R u43 Z525 43)⟩,⟨Z1409,Z5221,Z1409,Z1409⟩,⟨(R u43 Z2249 43),(R Z6086 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),(R (R Z7187 u16 16) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z755,Z4568,Z755,Z755⟩,⟨Z1778,(R Z5387 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2500 49),(R Z6672 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3322,(R Z7351 u16 16),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7372 u16 16),(R u65 Z19 65)⟩,⟨(R u78 Z817 78),(R Z4748 u124 124),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1843,Z5450,Z1843,Z1843⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3672,(R Z7507 u88 88),Z176⟩,⟨(R Z1041 u88 88),(R Z4873 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2026,Z5701,Z2026,Z2026⟩,⟨(R u49 Z2692 49),Z6872,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z356,Z3881,(R Z7678 u88 88),Z356⟩,⟨(R Z1226 u23 23),(R (R (R Z5009 u29 29) u93 93) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2155,(R Z5793 u124 124),Z2155,Z2155⟩,⟨Z2847,(R (R Z6993 u28 28) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z592,Z4366,(R Z7802 u64 64),Z592⟩,⟨(R u87 Z1603 87),Z5281,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2309 45),Z6332,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7239 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7399 u88 88),(R u1 Z36 1)⟩,⟨Z883,Z4789,Z883,Z883⟩,⟨Z1875,Z5477,Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6788,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R Z7573 u88 88),(R u1 Z195 1)⟩,⟨Z1102,Z4897,Z1102,Z1102⟩,⟨Z2055,(R (R (R Z5722 u29 29) u93 93) u124 124),Z2055,Z2055⟩,⟨Z2750,(R (R Z6908 u70 70) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4063,(R Z7703 u94 94),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1325 26),Z5032,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),(R Z5836 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z7018 u70 70),Z2877,Z2877⟩⟩,⟨⟨Z615,(R (R Z4518 u29 29) u93 93),Z615,Z615⟩,⟨Z1657,(R Z5307 u124 124),Z1657,Z1657⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R Z7282 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R Z7432 u88 88),(R u1 Z89 1)⟩,⟨(R u87 Z968 87),Z4809,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1918 109),(R Z5503 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z6823 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3793,(R Z7635 u88 88),(R Z271 u14 14)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z4941 u29 29) u93 93),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2077,(R (R Z5742 u29 29) u93 93),Z2077,Z2077⟩,⟨(R u126 Z2777 126),(R Z6939 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4210 u29 29) u93 93),(R Z7743 u28 28),(R u26 Z475 26)⟩,⟨Z1392,Z5201,Z1392,Z1392⟩,⟨(R u107 Z2237 107),(R Z5984 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z7112 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R Z4544 u29 29) u93 93) u124 124),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1742,(R (R Z5372 u29 29) u93 93),Z1742,Z1742⟩,⟨Z2480,(R (R Z6565 u28 28) u64 64),Z2480,Z2480⟩,⟨(R u126 Z3294 126),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z141,Z3617,(R Z7455 u94 94),Z141⟩,⟨Z1005,(R (R Z4854 u29 29) u93 93),Z1005,Z1005⟩,⟨Z1972,Z5671,Z1972,Z1972⟩,⟨Z2654,(R Z6849 u94 94),Z2654,Z2654⟩⟩,⟨⟨Z331,Z3829,(R (R Z7656 u88 88) u94 94),Z331⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4963 u124 124),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2093,Z5764,Z2093,Z2093⟩,⟨Z2821,(R (R Z6970 u64 64) u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z545 107),Z4312,(R Z7776 u94 94),(R u107 Z545 107)⟩,⟨Z1444,Z5251,Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R Z6264 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7193 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z773,Z4576,Z773,Z773⟩,⟨Z1782,Z5393,Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z6718 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R Z7355 u16 16) u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R (R Z7376 u16 16) u64 64),(R u65 Z23 65)⟩,⟨Z821,Z4772,Z821,Z821⟩,⟨Z1853,(R (R Z5455 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R (R Z6769 u16 16) u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3683,(R Z7527 u28 28),Z180⟩,⟨(R Z1067 u29 29),Z4879,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2041,(R (R Z5709 u29 29) u93 93),Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R Z6883 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z3886,(R Z7682 u88 88),Z363⟩,⟨Z1296,Z5014,Z1296,Z1296⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨Z2856,(R (R Z6998 u28 28) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z602,(R (R Z4471 u29 29) u93 93),(R Z7816 u64 64),Z602⟩,⟨Z1608,Z5287,Z1608,Z1608⟩,⟨(R u109 Z2319 109),(R Z6356 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3185 126),(R (R Z7248 u28 28) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7411 u88 88),(R u1 Z41 1)⟩,⟨Z922,Z4793,Z922,Z922⟩,⟨Z1879,Z5483,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z6797 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R Z7578 u28 28),(R u1 Z206 1)⟩,⟨Z1106,Z4921,Z1106,Z1106⟩,⟨Z2059,(R (R Z5727 u29 29) u93 93),Z2059,Z2059⟩,⟨(R Z2760 u62 62),(R (R Z6919 u16 16) u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z406,(R (R Z4079 u29 29) u93 93),(R Z7729 u64 64),Z406⟩,⟨Z1360,Z5038,Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z5843,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u88 88),(R (R Z7026 u64 64) u70 70),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4526 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5324 u124 124),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6456 u28 28) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3238,(R (R Z7297 u16 16) u28 28),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,Z7436,(R u1 Z101 1)⟩,⟨(R u87 Z979 87),Z4839,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),(R (R Z5654 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2633,(R Z6829 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z302,Z3800,(R (R (R Z7643 u28 28) u88 88) u94 94),Z302⟩,⟨(R u87 Z1186 87),Z4946,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2081,(R (R (R Z5747 u29 29) u93 93) u124 124),Z2081,Z2081⟩,⟨Z2783,(R Z6944 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z496 78),Z4234,(R Z7755 u28 28),(R u78 Z496 78)⟩,⟨Z1398,Z5207,Z1398,Z1398⟩,⟨(R u107 Z2241 107),(R Z6044 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u26 Z2962 26),(R Z7141 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4552 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,Z5377,Z1768,Z1768⟩,⟨(R Z2484 u110 110),(R (R Z6597 u64 64) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 Z3305 126),(R (R Z7338 u16 16) u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R (R Z7460 u64 64) u94 94),Z158⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5677 u124 124),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2666,(R Z6853 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z335,Z3858,(R Z7661 u88 88),Z335⟩,⟨Z1214,Z4993,Z1214,Z1214⟩,⟨Z2097,Z5770,Z2097,Z2097⟩,⟨(R u87 Z2828 87),(R (R Z6974 u70 70) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4336,(R (R Z7781 u64 64) u94 94),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5258 u29 29) u93 93),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3047 u124 124),(R Z7201 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4676,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u43 Z1801 43),(R Z5400 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),(R Z6725 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,(R (R Z7359 u16 16) u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R Z7384 u16 16),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4776,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,(R (R Z5459 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R Z6773 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z3707,(R (R Z7538 u64 64) u94 94),Z186⟩,⟨(R Z1093 u93 93),Z4884,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2047,(R (R Z5713 u29 29) u93 93),Z2047,Z2047⟩,⟨(R u113 Z2718 113),(R (R Z6891 u28 28) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,(R (R Z4008 u29 29) u93 93),(R (R Z7687 u64 64) u88 88),Z372⟩,⟨(R (R Z1305 u90 90) u93 93),Z5021,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),(R Z5811 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2865 u64 64),(R (R Z7004 u70 70) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z606,Z4485,Z7834,Z606⟩,⟨(R u87 Z1618 87),(R Z5295 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),(R Z6402 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7255 u28 28),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7423 u88 88),(R u65 Z63 65)⟩,⟨(R Z933 u90 90),Z4798,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u49 Z2591 49),(R Z6806 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7599 u94 94),(R u65 Z237 65)⟩,⟨Z1110,Z4928,Z1110,Z1110⟩,⟨Z2063,(R (R Z5732 u29 29) u93 93),Z2063,Z2063⟩,⟨(R u126 Z2769 126),(R (R Z6924 u16 16) u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4098,(R (R Z7735 u28 28) u94 94),(R u65 Z437 65)⟩,⟨(R Z1383 u28 28),Z5043,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2227 107),Z5856,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u88 88),(R (R Z7033 u64 64) u70 70),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4532 u29 29) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z5363 u29 29) u93 93),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3246,(R (R Z7306 u16 16) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z7445 u28 28),(R u65 Z117 65)⟩,⟨Z990,Z4845,Z990,Z990⟩,⟨Z1950,(R (R Z5658 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2645,(R Z6840 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z315,Z3816,(R (R Z7647 u28 28) u88 88),Z315⟩,⟨(R u87 Z1190 87),Z4954,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2085,Z5754,Z2085,Z2085⟩,⟨(R Z2810 u23 23),(R (R Z6959 u70 70) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z509 u90 90),Z4250,(R (R Z7762 u28 28) u64 64),(R Z509 u90 90)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨(R u43 Z2245 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R Z7177 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨Z1772,Z5382,Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6630,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,(R (R Z7343 u16 16) u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3649,(R Z7467 u64 64),Z162⟩,⟨Z1029,Z4863,Z1029,Z1029⟩,⟨Z2003,Z5686,Z2003,Z2003⟩,⟨(R Z2675 u124 124),Z6859,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3862,(R Z7667 u88 88),(R u87 Z342 87)⟩,⟨Z1218,Z5001,Z1218,Z1218⟩,⟨Z2101,Z5778,Z2101,Z2101⟩,⟨(R u87 Z2832 87),(R (R Z6978 u70 70) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z559,Z4344,(R Z7787 u94 94),Z559⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5262 u29 29) u93 93),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2298 45),Z6296,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3076 u28 28),(R Z7218 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z808,Z4708,Z808,Z808⟩,⟨(R u107 Z1819 107),Z5411,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6736 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R (R Z7364 u16 16) u94 94),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R (R (R Z7369 u16 16) u64 64) u94 94),(R u1 Z8 1)⟩,⟨(R u78 Z814 78),(R (R Z4740 u29 29) u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1837,Z5446,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z6752 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,Z3656,(R (R Z7502 u28 28) u88 88),Z173⟩,⟨(R Z1037 u88 88),Z4869,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2021,Z5694,Z2021,Z2021⟩,⟨(R Z2680 u124 124),Z6869,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z348,Z3870,(R Z7674 u88 88),Z348⟩,⟨(R Z1223 u23 23),(R (R Z5006 u29 29) u93 93),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R Z6984 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R Z589 u28 28),Z4356,(R (R Z7793 u64 64) u94 94),(R Z589 u28 28)⟩,⟨Z1579,Z5273,Z1579,Z1579⟩,⟨(R u45 Z2306 45),(R Z6312 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3119 45),(R Z7233 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7391 u16 16) u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4781 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z5474,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6784 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3719,(R (R Z7569 u88 88) u94 94),Z191⟩,⟨Z1099,(R Z4891 u124 124),Z1099,Z1099⟩,⟨Z2052,(R (R Z5719 u29 29) u93 93),Z2052,Z2052⟩,⟨Z2734,(R Z6904 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z388,Z4056,(R (R Z7696 u28 28) u64 64),Z388⟩,⟨(R u26 Z1316 26),(R Z5026 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2211 43),Z5831,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2871,(R Z7010 u70 70),Z2871,Z2871⟩⟩,⟨⟨Z612,(R (R Z4513 u29 29) u93 93),(R Z7848 u64 64),Z612⟩,⟨(R (R Z1649 u16 16) u64 64),Z5303,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6416 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3211,(R Z7263 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R Z7428 u88 88),(R u65 Z71 65)⟩,⟨(R Z959 u23 23),Z4806,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1890,(R Z5496 u124 124),Z1890,Z1890⟩,⟨(R u113 Z2612 113),(R (R Z6819 u28 28) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3769,(R Z7632 u64 64),(R Z268 u14 14)⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨Z2068,(R (R Z5738 u29 29) u93 93),Z2068,Z2068⟩,⟨(R u126 Z2774 126),(R (R Z6934 u70 70) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z459,Z4196,(R (R (R Z7740 u28 28) u64 64) u94 94),Z459⟩,⟨Z1389,(R (R Z5197 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z5972,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4539 u29 29) u93 93),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5368 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6500 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7323 u16 16) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R (R Z7452 u28 28) u64 64),(R u65 Z128 65)⟩,⟨Z999,(R (R Z4851 u29 29) u93 93),Z999,Z999⟩,⟨Z1964,Z5664,Z1964,Z1964⟩,⟨Z2650,(R Z6846 u28 28),Z2650,Z2650⟩⟩,⟨⟨Z328,Z3825,(R (R Z7653 u88 88) u94 94),Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z4960,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2090,Z5761,Z2090,Z2090⟩,⟨(R u87 Z2817 87),(R Z6966 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4274,(R Z7772 u94 94),(R u43 Z530 43)⟩,⟨Z1410,(R (R Z5247 u29 29) u93 93),Z1410,Z1410⟩,⟨(R u43 Z2250 43),(R (R Z6100 u64 64) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),(R Z7190 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z758,Z4570,Z758,Z758⟩,⟨Z1779,Z5389,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z6685 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,(R (R Z7352 u16 16) u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7373 u16 16),(R u65 Z20 65)⟩,⟨(R u78 Z818 78),Z4750,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1847,(R Z5451 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z6764 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3675,(R (R Z7511 u64 64) u88 88),Z177⟩,⟨(R (R Z1063 u23 23) u29 29),Z4875,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨(R u49 Z2694 49),(R Z6873 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,Z3883,(R Z7679 u88 88),Z357⟩,⟨Z1254,(R (R Z5011 u29 29) u93 93),Z1254,Z1254⟩,⟨Z2175,Z5796,Z2175,Z2175⟩,⟨Z2850,(R (R Z6994 u28 28) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z594,Z4368,Z7810,Z594⟩,⟨Z1605,(R Z5282 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2310 45),Z6336,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7240,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7401 u28 28),(R u1 Z37 1)⟩,⟨(R u26 Z894 26),Z4790,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1876,(R Z5478 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z6792 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3733,(R Z7574 u88 88),(R u1 Z199 1)⟩,⟨Z1103,(R Z4898 u124 124),Z1103,Z1103⟩,⟨Z2056,(R (R Z5724 u29 29) u93 93),Z2056,Z2056⟩,⟨(R Z2756 u62 62),(R Z6909 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4064,(R (R Z7704 u64 64) u94 94),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1326 26),(R Z5033 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2217 43),Z5838,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R Z7021 u64 64) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z616,(R (R Z4520 u29 29) u93 93),Z616,Z616⟩,⟨Z1658,Z5309,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6442,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7294 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R (R Z7433 u64 64) u88 88),(R u1 Z91 1)⟩,⟨(R u87 Z969 87),(R Z4810 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1924 109),Z5505,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z6824 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3794,(R Z7638 u88 88),(R Z272 u14 14)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4942,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2078,(R (R Z5743 u29 29) u93 93),Z2078,Z2078⟩,⟨(R u126 Z2778 126),(R Z6940 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4212 u29 29) u93 93),(R (R Z7747 u28 28) u64 64),(R u78 Z486 78)⟩,⟨Z1393,Z5203,Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z6006,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,(R (R Z7117 u64 64) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R Z4549 u29 29) u93 93),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1754,Z5373,Z1754,Z1754⟩,⟨Z2481,(R Z6586 u94 94),Z2481,Z2481⟩,⟨Z3298,(R (R (R Z7334 u16 16) u88 88) u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z146,Z3618,(R Z7456 u94 94),Z146⟩,⟨Z1008,(R (R Z4855 u29 29) u93 93),Z1008,Z1008⟩,⟨Z1981,Z5674,Z1981,Z1981⟩,⟨Z2660,(R Z6850 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z332 87),Z3830,(R (R Z7657 u88 88) u94 94),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4965,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2094,Z5767,Z2094,Z2094⟩,⟨(R u87 Z2822 87),(R (R Z6971 u70 70) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4326 u29 29) u93 93),(R Z7777 u94 94),(R u107 Z547 107)⟩,⟨Z1445,Z5252,Z1445,Z1445⟩,⟨(R u107 Z2270 107),(R Z6265 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),Z7194,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,Z4632,Z774,Z774⟩,⟨Z1784,(R Z5394 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R (R Z6719 u70 70) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R (R Z7356 u16 16) u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7377 u16 16),(R u65 Z24 65)⟩,⟨Z822,(R (R Z4773 u29 29) u93 93),Z822,Z822⟩,⟨Z1856,(R (R Z5456 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3684,(R Z7532 u94 94),Z182⟩,⟨(R u87 Z1071 87),(R Z4880 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2043,(R (R Z5710 u29 29) u93 93),Z2043,Z2043⟩,⟨(R u113 Z2712 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,Z3990,(R Z7683 u88 88),Z365⟩,⟨(R (R Z1301 u90 90) u93 93),Z5015,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2179,Z5806,Z2179,Z2179⟩,⟨Z2859,(R (R Z6999 u28 28) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z603,(R (R Z4472 u29 29) u93 93),(R Z7822 u64 64),Z603⟩,⟨(R u87 Z1615 87),Z5288,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2320 109),(R Z6364 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3186 126),(R Z7251 u28 28),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7413 u28 28),(R u1 Z42 1)⟩,⟨(R Z930 u90 90),Z4794,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1880,Z5484,Z1880,Z1880⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3759,(R (R Z7588 u28 28) u94 94),(R u65 Z231 65)⟩,⟨Z1107,Z4922,Z1107,Z1107⟩,⟨Z2060,(R (R Z5728 u29 29) u93 93),Z2060,Z2060⟩,⟨(R u126 Z2762 126),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4080 u29 29) u93 93),(R Z7732 u64 64),(R u1 Z414 1)⟩,⟨Z1371,(R Z5039 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2224 43),Z5846,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2889 u88 88),(R Z7027 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4528 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5352 u29 29) u93 93),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6458 u88 88) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3239,(R (R Z7298 u16 16) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,Z7442,(R u1 Z104 1)⟩,⟨(R u87 Z980 87),Z4840,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1936 109),(R (R Z5655 u29 29) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2636,Z6833,Z2636,Z2636⟩⟩,⟨⟨Z305,Z3810,(R (R Z7644 u28 28) u88 88),Z305⟩,⟨(R u87 Z1187 87),Z4948,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2082,(R (R Z5749 u29 29) u93 93),Z2082,Z2082⟩,⟨Z2787,(R (R Z6945 u64 64) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),Z4236,(R Z7757 u28 28),(R u78 Z498 78)⟩,⟨Z1399,Z5210,Z1399,Z1399⟩,⟨Z2242,(R Z6052 u70 70),Z2242,Z2242⟩,⟨(R u126 Z2978 126),(R (R Z7144 u64 64) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,Z5378,Z1769,Z1769⟩,⟨(R Z2485 u110 110),(R (R Z6598 u64 64) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7339 u16 16) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z7463,Z159⟩,⟨Z1019,Z4860,Z1019,Z1019⟩,⟨(R (R Z1994 u70 70) u110 110),Z5679,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2667,(R (R Z6855 u64 64) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z336 87),Z3859,(R Z7663 u88 88),(R u87 Z336 87)⟩,⟨Z1215,Z4994,Z1215,Z1215⟩,⟨Z2098,Z5773,Z2098,Z2098⟩,⟨(R u87 Z2829 87),(R (R Z6975 u70 70) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4338,(R Z7782 u94 94),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5259 u29 29) u93 93),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),Z7207,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z805 78),Z4680,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1807,Z5402,Z1807,Z1807⟩,⟨(R u113 Z2513 113),(R Z6727 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R (R Z7360 u16 16) u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3445,(R (R Z7387 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4777,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R (R Z5460 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2549 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3708,(R Z7545 u64 64),Z187⟩,⟨Z1095,Z4885,Z1095,Z1095⟩,⟨Z2048,(R (R (R Z5714 u29 29) u93 93) u124 124),Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4012,(R (R Z7688 u28 28) u94 94),(R Z377 u16 16)⟩,⟨(R u26 Z1312 26),Z5022,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2203 u110 110),Z5813,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2866 u64 64),(R (R Z7005 u70 70) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z607,Z4486,Z7837,Z607⟩,⟨(R Z1621 u93 93),Z5298,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2324 109),(R Z6404 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7256 u28 28) u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R (R Z7424 u28 28) u88 88),(R u65 Z64 65)⟩,⟨(R Z934 u90 90),Z4801,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1886,Z5490,Z1886,Z1886⟩,⟨(R u113 Z2602 113),(R Z6809 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7600 u94 94),(R u65 Z239 65)⟩,⟨Z1111,Z4929,Z1111,Z1111⟩,⟨Z2064,(R (R Z5733 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2770,(R (R Z6926 u16 16) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4106,(R (R Z7736 u28 28) u94 94),(R u65 Z440 65)⟩,⟨(R Z1384 u28 28),(R Z5044 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2228 107),(R Z5857 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4534 u29 29) u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5364 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z6478 u88 88),Z2435,Z2435⟩,⟨Z3258,(R (R Z7310 u16 16) u28 28),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3599,(R Z7448 u28 28),(R u65 Z118 65)⟩,⟨Z992,(R Z4846 u124 124),Z992,Z992⟩,⟨Z1955,(R (R Z5659 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2646,(R Z6841 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z318,Z3817,(R (R Z7648 u28 28) u88 88),Z318⟩,⟨(R u87 Z1191 87),(R (R Z4955 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2086,Z5755,Z2086,Z2086⟩,⟨(R Z2811 u23 23),(R Z6960 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z512,Z4252,(R Z7763 u28 28),Z512⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R (R Z6068 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3002 43),(R (R Z7178 u16 16) u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z751,Z4562,Z751,Z751⟩,⟨Z1774,Z5384,Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6638,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,(R (R Z7344 u16 16) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z164,Z3651,(R Z7478 u64 64),Z164⟩,⟨Z1030,Z4864,Z1030,Z1030⟩,⟨Z2006,Z5687,Z2006,Z2006⟩,⟨(R Z2676 u124 124),Z6860,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3863,(R Z7668 u88 88),(R u87 Z343 87)⟩,⟨Z1219,(R (R Z5002 u29 29) u93 93),Z1219,Z1219⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R (R Z6979 u70 70) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z565,Z4345,(R Z7788 u94 94),Z565⟩,⟨(R u26 Z1530 26),(R (R Z5263 u29 29) u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2299 45),Z6298,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7228 u28 28) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z810,Z4718,Z810,Z810⟩,⟨(R u107 Z1827 107),Z5414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z6737,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R (R Z7365 u16 16) u94 94),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z7370 u16 16),(R u1 Z11 1)⟩,⟨(R u78 Z815 78),Z4743,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1840,Z5447,Z1840,Z1840⟩,⟨Z2522,(R Z6754 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z174,Z3658,(R (R Z7503 u88 88) u94 94),Z174⟩,⟨(R Z1038 u88 88),Z4871,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨(R u49 Z2682 49),Z6870,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3875,(R Z7675 u88 88),Z353⟩,⟨(R Z1224 u23 23),(R (R Z5007 u29 29) u93 93),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5791,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,(R (R Z6991 u64 64) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4358 u124 124),(R (R Z7795 u64 64) u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨Z1582,Z5277,Z1582,Z1582⟩,⟨(R u45 Z2307 45),(R Z6314 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3127 u29 29) u62 62),(R Z7234 u88 88),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7392 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,Z5475,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6785,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,Z3721,(R Z7571 u88 88),Z192⟩,⟨Z1100,Z4894,Z1100,Z1100⟩,⟨Z2053,(R (R Z5720 u29 29) u93 93),Z2053,Z2053⟩,⟨Z2737,(R (R Z6905 u70 70) u88 88),Z2737,Z2737⟩⟩,⟨⟨Z397,Z4061,(R Z7697 u94 94),Z397⟩,⟨(R u26 Z1317 26),Z5028,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),(R Z5832 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R (R Z7015 u64 64) u70 70),Z2872,Z2872⟩⟩,⟨⟨Z613,(R (R Z4514 u29 29) u93 93),(R Z7850 u64 64),Z613⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5304 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2330 45),Z6418,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3226,(R (R Z7264 u64 64) u94 94),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3525,(R Z7429 u88 88),(R Z87 u70 70)⟩,⟨Z960,Z4807,Z960,Z960⟩,⟨(R u45 Z1892 45),Z5498,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R (R Z6820 u88 88) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3773,(R (R Z7633 u28 28) u88 88),(R Z269 u14 14)⟩,⟨Z1128,(R Z4934 u124 124),Z1128,Z1128⟩,⟨Z2069,(R (R Z5739 u29 29) u93 93),Z2069,Z2069⟩,⟨(R u126 Z2775 126),(R (R Z6936 u28 28) u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u26 Z462 26),Z4206,(R Z7741 u28 28),(R u26 Z462 26)⟩,⟨Z1390,Z5198,Z1390,Z1390⟩,⟨(R u107 Z2235 107),Z5976,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7108 u28 28) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z4540 u29 29) u93 93),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5369 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6528,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 Z3292 126),(R Z7328 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z7453 u94 94),(R u65 Z130 65)⟩,⟨Z1001,(R (R Z4852 u29 29) u93 93),Z1001,Z1001⟩,⟨Z1965,Z5666,Z1965,Z1965⟩,⟨Z2651,(R (R Z6847 u28 28) u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z329 87),Z3826,(R (R Z7654 u88 88) u94 94),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4961,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2091,Z5762,Z2091,Z2091⟩,⟨Z2818,(R Z6967 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z531 43),Z4276,(R Z7774 u94 94),(R u43 Z531 43)⟩,⟨Z1411,Z5248,Z1411,Z1411⟩,⟨(R u43 Z2251 43),(R (R Z6246 u16 16) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z7191,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z764,Z4572,Z764,Z764⟩,⟨Z1780,Z5390,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z6713 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R (R (R Z7353 u16 16) u28 28) u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7374 u16 16),(R u65 Z21 65)⟩,⟨(R u78 Z819 78),Z4768,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1849,Z5453,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z6765 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3680,(R Z7524 u28 28),Z178⟩,⟨(R (R Z1064 u23 23) u29 29),Z4876,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2032,(R Z5706 u124 124),Z2032,Z2032⟩,⟨(R u49 Z2699 49),(R Z6877 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z359,Z3884,(R Z7680 u88 88),Z359⟩,⟨(R u26 Z1258 26),Z5012,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨Z2852,(R (R Z6995 u28 28) u70 70),Z2852,Z2852⟩⟩,⟨⟨Z597,(R (R Z4469 u29 29) u93 93),(R Z7811 u64 64),Z597⟩,⟨(R u87 Z1606 87),Z5284,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2311 45),Z6344,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z7246,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7406,(R u1 Z38 1)⟩,⟨Z906,Z4791,Z906,Z906⟩,⟨Z1877,Z5480,Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z6794 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R Z7576 u88 88),(R u1 Z200 1)⟩,⟨Z1104,Z4900,Z1104,Z1104⟩,⟨Z2057,(R (R Z5725 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2757,(R Z6913 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4077 u29 29) u93 93),Z7710,(R Z404 u88 88)⟩,⟨(R u26 Z1327 26),Z5035,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2221 43),Z5839,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2880,(R Z7022 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z617,(R (R Z4522 u29 29) u93 93),Z617,Z617⟩,⟨Z1661,(R Z5311 u124 124),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7295 u16 16) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,(R Z7434 u28 28),(R u1 Z92 1)⟩,⟨Z970,Z4812,Z970,Z970⟩,⟨(R u109 Z1925 109),(R Z5507 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R Z6825 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z273 u14 14),Z3795,(R Z7639 u88 88),(R Z273 u14 14)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4943,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2079,(R (R (R Z5744 u29 29) u93 93) u124 124),Z2079,Z2079⟩,⟨Z2779,(R Z6941 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z489,Z4228,(R Z7751 u28 28),Z489⟩,⟨Z1394,Z5204,Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z6008,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2950 26),(R Z7131 u28 28),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z724,(R (R Z4550 u29 29) u93 93),Z724,Z724⟩,⟨Z1755,Z5374,Z1755,Z1755⟩,⟨(R Z2482 u110 110),(R Z6588 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3299,(R (R Z7335 u16 16) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z150,Z3619,(R Z7457 u94 94),Z150⟩,⟨(R Z1015 u28 28),(R (R (R Z4856 u29 29) u93 93) u124 124),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1990 u110 110),Z5675,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2661,(R Z6851 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z333,Z3831,(R (R Z7658 u88 88) u94 94),Z333⟩,⟨Z1212,(R (R Z4991 u29 29) u93 93),Z1212,Z1212⟩,⟨Z2095,Z5768,Z2095,Z2095⟩,⟨(R u87 Z2823 87),(R (R (R Z6972 u28 28) u70 70) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4328 u29 29) u93 93),(R Z7778 u94 94),(R u107 Z548 107)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R Z6270 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z7197,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z775,Z4670,Z775,Z775⟩,⟨(R u43 Z1789 43),Z5396,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R (R Z6721 u28 28) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R (R Z7357 u16 16) u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R (R Z7382 u16 16) u64 64),(R u65 Z25 65)⟩,⟨Z823,Z4774,Z823,Z823⟩,⟨Z1858,(R (R Z5457 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6771 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3686,(R Z7534 u94 94),Z184⟩,⟨(R u87 Z1072 87),Z4882,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2044,(R (R Z5711 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u113 Z2713 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,(R (R Z4006 u29 29) u93 93),(R (R Z7684 u64 64) u88 88),Z366⟩,⟨(R (R Z1302 u90 90) u93 93),Z5017,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2197,Z5807,Z2197,Z2197⟩,⟨(R Z2861 u64 64),(R (R Z7002 u70 70) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z604,Z4474,(R Z7826 u64 64),Z604⟩,⟨(R u87 Z1616 87),(R Z5289 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3189 126),(R Z7253 u28 28),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R Z7414 u94 94),(R u1 Z44 1)⟩,⟨(R Z931 u90 90),Z4795,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1882,(R Z5485 u124 124),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7595 u28 28),(R u65 Z232 65)⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨Z2061,(R (R (R Z5729 u29 29) u93 93) u124 124),Z2061,Z2061⟩,⟨Z2764,(R (R (R Z6922 u16 16) u28 28) u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z417 1),Z4082,(R (R Z7733 u28 28) u94 94),(R u1 Z417 1)⟩,⟨(R Z1381 u28 28),Z5041,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2225 43),Z5849,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u88 88),(R (R Z7030 u64 64) u70 70),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z4529 u29 29) u93 93),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R Z1674 u94 94),Z5353,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6460 u88 88) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3242,(R Z7301 u16 16),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R Z7443 u64 64),(R u65 Z115 65)⟩,⟨Z986,Z4843,Z986,Z986⟩,⟨Z1939,(R (R Z5656 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2639,(R Z6838 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z307,Z3811,(R (R Z7645 u28 28) u88 88),Z307⟩,⟨(R u87 Z1188 87),(R Z4949 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2083,(R (R (R Z5751 u29 29) u93 93) u124 124),Z2083,Z2083⟩,⟨Z2795,(R (R Z6949 u28 28) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z500,Z4240,(R (R Z7758 u28 28) u64 64),Z500⟩,⟨Z1400,(R (R Z5211 u29 29) u93 93),Z1400,Z1400⟩,⟨(R u43 Z2243 43),(R (R Z6054 u70 70) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z2989 126),Z7164,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4556,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(R Z5379 u124 124),Z1770,Z1770⟩,⟨Z2486,(R (R Z6599 u64 64) u94 94),Z2486,Z2486⟩,⟨Z3310,(R (R Z7340 u16 16) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7464,Z160⟩,⟨Z1024,Z4861,Z1024,Z1024⟩,⟨(R (R Z1995 u70 70) u110 110),Z5681,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2670,Z6857,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z340 87),Z3860,(R Z7665 u88 88),(R u87 Z340 87)⟩,⟨Z1216,Z4996,Z1216,Z1216⟩,⟨Z2099,Z5774,Z2099,Z2099⟩,⟨Z2830,(R (R Z6976 u70 70) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z557 107),Z4340,(R Z7783 u94 94),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5260 u29 29) u93 93),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R (R Z6291 u16 16) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7215 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4684 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1815 107),Z5407,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R (R (R Z7361 u16 16) u28 28) u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7388 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4778,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6779,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,Z3712,(R Z7551 u64 64),Z188⟩,⟨Z1096,(R Z4886 u124 124),Z1096,Z1096⟩,⟨Z2049,(R (R Z5716 u29 29) u93 93),Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R Z6895 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4020,(R Z7693 u28 28),(R Z378 u16 16)⟩,⟨(R u26 Z1313 26),Z5023,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2204 u110 110),Z5818,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2867,(R (R Z7006 u70 70) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z608,Z4487,Z7843,Z608⟩,⟨Z1625,Z5299,Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7257 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7425 u88 88) u94 94),(R u65 Z65 65)⟩,⟨Z936,(R (R Z4802 u29 29) u93 93),Z936,Z936⟩,⟨Z1887,(R Z5491 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2603 113),Z6812,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3764,(R Z7601 u94 94),(R Z244 u70 70)⟩,⟨Z1112,Z4930,Z1112,Z1112⟩,⟨Z2065,(R (R Z5734 u29 29) u93 93),Z2065,Z2065⟩,⟨(R u126 Z2771 126),(R (R Z6928 u16 16) u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4108,(R (R Z7737 u28 28) u94 94),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),Z5050,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),Z5859,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4536 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5365 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6480 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3260,(R Z7314 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R Z7449 u28 28),(R u65 Z125 65)⟩,⟨Z993,Z4848,Z993,Z993⟩,⟨Z1956,(R (R (R Z5660 u29 29) u93 93) u124 124),Z1956,Z1956⟩,⟨Z2647,(R Z6842 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R Z321 u23 23),Z3818,(R (R Z7650 u28 28) u88 88),(R Z321 u23 23)⟩,⟨(R u87 Z1192 87),Z4957,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2087,Z5756,Z2087,Z2087⟩,⟨(R Z2812 u23 23),(R (R Z6961 u28 28) u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4269 u29 29) u93 93),(R Z7764 u28 28),(R u43 Z519 43)⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R Z6074 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),(R (R Z7179 u16 16) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z752,Z4564,Z752,Z752⟩,⟨Z1775,Z5385,Z1775,Z1775⟩,⟨(R u49 Z2497 49),(R Z6650 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R Z7345 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z166,Z3652,Z7481,Z166⟩,⟨Z1031,(R Z4865 u124 124),Z1031,Z1031⟩,⟨Z2017,Z5688,Z2017,Z2017⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z344,Z3864,(R Z7669 u88 88),Z344⟩,⟨Z1220,(R (R Z5003 u29 29) u93 93),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5782,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2834,(R (R Z6980 u70 70) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4347,(R (R Z7790 u64 64) u94 94),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R Z5264 u29 29) u93 93),(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u45 Z2300 45),(R Z6302 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7229 u88 88) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z811,Z4720,Z811,Z811⟩,⟨(R u107 Z1828 107),(R Z5416 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z6739 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,(R (R Z7366 u16 16) u94 94),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39730 ok39730)
